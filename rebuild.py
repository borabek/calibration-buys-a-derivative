"""Rebuilds the project and says what holds. Start it with ./rebuild.sh, see README.md.

  ./rebuild.sh            locks, formal library, short checks, papers
  ./rebuild.sh all        the same with the long checks
  ./rebuild.sh locks      any of: locks lean checks long papers

The parts do not depend on each other. The formal library, the checks and the papers run at the same time.
The output of every step goes to rebuild_log/, for the build of Lean only errors and the last line. Nothing else is changed except the PDF files and the build folder of Lean.
A step ends as ok, FAILED or skipped, with the reason. The exit code is 0 only if nothing failed."""
import glob, hashlib, os, re, shutil, subprocess, sys, time, threading
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__)); os.chdir(ROOT); LOG = 'rebuild_log'; os.makedirs(LOG, exist_ok=True)
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
LONG = {'best_single', 'blend_limit', 'inner_values', 'conic_benchmark', 'damaged_certificates', 'damaged_design', 'damaged_loose', 'design_certificate', 'directions_law', 'exact_checks', 'few_directions', 'household_certificate',
        'loose_certificate', 'one_derivative_lower', 'one_derivative_upper', 'population_certificate', 'robust_certificate', 'scores_alike', 'variance_certificate', 'variance_ratio', 'weighted_certificate', 'why_pairs', 'worst_case_search'}
ARGS = {'engine': ['verify', '8', '1e-3'], 'private_variation': ['states'], 'one_derivative_lower': ['0,0.25,0.5,0.75'], 'worst_case_search': ['2', '5', '0']}
NEEDS = {'fields_second': 'data/fields/scores_uk.npz', 'stroke_second': 'data/stroke/ist.csv', 'damaged_certificates': 'data/robust_2023.npz', 'damaged_design': 'data/robust_2023.npz', 'damaged_loose': 'data/robust_2023.npz'}
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', LAKE_NO_CACHE='1')
for d in glob.glob('toolchain/lean-*/bin'): ENV['PATH'] = os.path.join(ROOT, d) + os.pathsep + ENV['PATH']
seen = []
def say(name, state, note=''):
    seen.append(state); print(f'{state:<8} {name:<34} {note}', flush=True)
def run(name, command, folder='.'):
    t = time.time()
    try:
        with open(f'{LOG}/{name}.txt', 'w') as f: code = subprocess.run(command, cwd=folder, env=ENV, stdout=f, stderr=subprocess.STDOUT).returncode
        return code, open(f'{LOG}/{name}.txt', errors='replace').read(), f'{time.time() - t:.0f} s'
    except OSError as e: return 1, str(e), f'{time.time() - t:.0f} s'

def build():
    """lake build, with only the messages that matter: the raw output repeats every trace and can reach gigabytes"""
    t = time.time(); kept = []; p = subprocess.Popen(['lake', 'build'], cwd='lean', env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    fresh = True
    while part := p.stdout.readline(4096):             # a very long line comes in pieces, and only its first piece is looked at
        if fresh and (re.search(rb'error|completed|PANIC', part) or part.startswith('✖'.encode())) and len(kept) < 200: kept.append(part.decode(errors='replace').rstrip())
        fresh = part.endswith(b'\n')
    text = '\n'.join(kept)
    with open(f'{LOG}/lean_build.txt', 'w') as f: f.write(text + '\n')
    return p.wait(), text, f'{time.time() - t:.0f} s'

def locks():
    good, bad, gone = 0, [], []
    for lock in sorted(glob.glob('study/*.lock')):
        for line in open(lock):
            m = re.match(r'([0-9a-f]{64})\s+\*?(.+)', line.strip())
            if not m: continue
            if not os.path.exists(m[2]): gone.append(m[2]); continue
            h = hashlib.sha256()
            with open(m[2], 'rb') as f:
                while x := f.read(1 << 22): h.update(x)
            if h.hexdigest() == m[1]: good += 1
            else: bad.append(m[2])
    left = [p for p in gone if not p.startswith('data/')]
    say('locked files', 'FAILED' if bad or left else 'ok', f'{good} unchanged' + (f', {len(gone) - len(left)} data files not here' if len(gone) > len(left) else '') + (f', changed: {bad}' if bad else '') + (f', missing: {left}' if left else ''))

def lean():
    if not shutil.which('lake', path=ENV['PATH']): return say('formal library', 'skipped', 'no lake found, see README.md')
    if not os.path.isdir('toolchain/mathlib4'): return say('formal library', 'skipped', 'no toolchain/mathlib4, see README.md')
    free = shutil.disk_usage('.').free / 1e9
    if not os.path.isdir('lean/.lake/build') and free < 3: return say('formal library', 'FAILED', f'a first build needs 3 GB of free disk space, {free:.1f} GB are left')
    code, text, t = build(); say('formal library, build', 'FAILED' if code else 'ok', t if not code else text.strip()[-200:])
    if code: return
    gaps = [p for p in glob.glob('lean/**/*.lean', recursive=True) if '.lake' not in p and re.search(r'^\s*axiom\b|\bsorry\b|\bnative_decide\b', open(p).read(), re.M)]
    say('formal library, open steps', 'FAILED' if gaps else 'ok', ', '.join(gaps) or 'none')
    code, text, t = run('lean_axioms', ['lake', 'env', 'lean', 'Axioms.lean'], 'lean')
    asked = len(re.findall(r'^#print axioms', open('lean/Axioms.lean').read(), re.M)); used = re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]", text, re.M); none = len(re.findall('does not depend on any axioms', text))
    odd = [n for n, a in used if not set(re.split(r',\s*', a.strip())) <= AXIOMS]
    say('formal library, axioms', 'FAILED' if code or odd or len(used) + none != asked else 'ok', f'{len(used) + none} of {asked} statements, standard axioms only' if not odd else f'other axioms in {odd}')

def check(name):
    need = NEEDS.get(name)
    if need and not os.path.exists(need): return say(f'checks/{name}', 'skipped', f'needs {need}')
    if name.startswith('damaged') and not os.path.exists('lean/.lake/build/lib/lean/BlendAudit.olean'): return say(f'checks/{name}', 'skipped', 'needs the formal library, run ./rebuild.sh lean first')
    code, text, t = run(name, [sys.executable, '-W', 'ignore', f'checks/{name}.py', *ARGS.get(name, [])]); say(f'checks/{name}', 'FAILED' if code else 'ok', t if not code else text.strip().split('\n')[-1][:120])
def checks(which, workers):
    names = sorted(os.path.basename(p)[:-3] for p in glob.glob('checks/*.py')); names = [n for n in names if n != 'common' and (n in LONG) == (which == 'long')]
    with ThreadPoolExecutor(workers) as pool: list(pool.map(check, names))

def papers():
    if not shutil.which('tectonic'): return say('papers', 'skipped', 'no tectonic found, see README.md')
    for name in ('paper', 'main', 'shifts', 'certificates', 'note', 'further', 'summary', 'project_plan', 'ten_day_plan'):
        if not os.path.exists(f'{name}.tex'): continue
        code, text, t = run(name, ['tectonic', '--keep-logs', '--outdir', LOG, f'{name}.tex']); log = open(f'{LOG}/{name}.log', errors='replace').read() if os.path.exists(f'{LOG}/{name}.log') else ''
        bad = code or 'undefined references' in log or re.search(r'(Reference|Citation) .* undefined', log); pages = re.search(r'\((\d+) pages?', log)
        if not bad: shutil.move(f'{LOG}/{name}.pdf', f'{name}.pdf')
        say(f'{name}.pdf', 'FAILED' if bad else 'ok', f'{pages[1]} page{"s" * (pages[1] != "1")}, {t}' if pages and not bad else text.strip()[-120:])

if __name__ == '__main__':
    t0 = time.time(); want = sys.argv[1:] or ['quick']; known = {'quick': ['locks', 'lean', 'checks', 'papers'], 'all': ['locks', 'lean', 'checks', 'long', 'papers']}
    parts = [p for w in want for p in known.get(w, [w])]
    if set(parts) - {'locks', 'lean', 'checks', 'long', 'papers'}: sys.exit(__doc__)
    ready = threading.Event()
    def library():
        try: lean()
        finally: ready.set()
    if 'lean' not in parts: ready.set()
    def python_checks():
        n = max(1, min(4, (os.cpu_count() or 2) // 2))
        if 'checks' in parts: checks('short', n)
        if 'long' in parts: ready.wait(); checks('long', n)  # some of them run a program of the library
    with ThreadPoolExecutor(4) as pool:
        jobs = [pool.submit(f) for f, on in ((locks, 'locks' in parts), (library, 'lean' in parts), (papers, 'papers' in parts), (python_checks, 'checks' in parts or 'long' in parts)) if on]
        for j in jobs: j.result()
    print(f"\n{seen.count('ok')} ok, {seen.count('FAILED')} failed, {seen.count('skipped')} skipped, {time.time() - t0:.0f} s"); sys.exit('FAILED' in seen)
