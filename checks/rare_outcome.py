"""Exact test of the prevalence-free upper bound: loss in the scaled gap <= 1.72 p/m^2, with at most 16m groups.
A is the perfect score, whose centred curve is zero, so the whole loss comes from B."""
import sys
from exact_checks import *
from math import ceil, log2
def cumul(g, t, strict): return sum(sum(v) for s, v in g.items() if (s < t if strict else s <= t))
def rare_law(rng, p):
    pts = sorted({F(0), F(1)} | {F(rng.randint(1, 60), 2000) for _ in range(4)} | {F(rng.randint(3, 60), 100) for _ in range(2)}); z = [F(rng.choice([1, 2, 5])) / (1 + i) for i, _ in enumerate(pts)]; z[-1] = F(1, 200)
    M = sum(z); z = [v / M for v in z]; mu = sum(s * v for s, v in zip(pts, z))
    if mu > p: l = p / mu; z = [l * v for v in z]; z[0] += 1 - l
    else: l = (1 - p) / (1 - mu); z = [l * v for v in z]; z[-1] += 1 - l
    return {s: (s * v, (1 - s) * v) for s, v in zip(pts, z) if v}
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; rng = Random(seed); top = 0; cnt = 0; big = 0
for _ in range(3):
    n = 34; G = [({F(0): (F(0), 1 - q), F(1): (q, F(0))}, rare_law(rng, q)) for q in [F(rng.randint(1, 9), 400) for _ in range(n)]]
    r = [rng.randint(1, 9) for _ in G]; w = [F(v, sum(r)) for v in r]; A = [g[0] for g in G]; B = [g[1] for g in G]; Bw = mix(B, w); p = prev(Bw); assert mean(Bw) == p
    for m in (1, 2):
        I = ceil(2 * log2(m)); T = [p * 2 ** i for i in range(I + 1)]; rows = [[F(1)] * n, [prev(b) for b in B]]
        reg = [(F(0), T[0], m)] + [(T[i - 1], T[i], ceil(m * 2 ** (-(i - 1) / 3))) for i in range(1, I + 1)]
        for lo, hi, mi in reg:
            rows.append([cumul(b, hi, True) for b in B]); base = cumul(Bw, lo, True); tot = cumul(Bw, hi, True) - base
            for j in range(1, mi):
                t = next((s for s in sorted(Bw) if lo <= s < hi and cumul(Bw, s, False) >= base + tot * F(j, mi)), None)
                if t is not None: rows += [[cumul(b, t, False) for b in B], [cumul(b, t, True) for b in B]]
        dec = decompose(w, rows); D = lambda v: 2 * (scaled_auc(mix(B, v)) - scaled_auc(mix(A, v)))
        assert max(sum(x > 0 for x in v) for _, v in dec) <= 16 * m
        loss = D(w) - sum(l * D(v) for l, v in dec); assert loss <= F(172, 100) * p / m ** 2; top = max(top, float(loss / (F(172, 100) * p / m ** 2))); cnt += 1; big = max(big, len(rows))
print(f'seed {seed}: {cnt} exact checks at prevalence near 1%, no violation, largest loss/bound {top:.3f}, at most {big} equations')
