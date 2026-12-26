"""The installable package in package/: 1000 random files against an exact maximum over all faces of the box and against direct counting (package/tests/test_blendaudit.py),
and the web page against the package on 40 random tables (package/tests/test_page.py, needs node).
The demo is tested against the formula of its theorem (test_demo.js in docs/ or publish/docs/, needs node)."""
import os, shutil, subprocess, sys
os.environ['PYTHONPATH'] = os.path.join('package', 'src'); subprocess.run([sys.executable, 'package/tests/test_blendaudit.py', '50'], check=True)
if shutil.which('node'):
    subprocess.run([sys.executable, 'package/tests/test_page.py'], check=True)
    for p in ('docs/test_demo.js', 'publish/docs/test_demo.js'):
        if os.path.exists(p): subprocess.run(['node', p], check=True)
else: print('page not tested, node is not installed')
