"""Certificates with survey weights and the floor under them, against exact enumeration and problems with a known answer.
1. The floor: the AUROC difference after a heavy household was added, from the definition; and the chance that a sample shows no change,
by enumerating all samples.  2. Random populations of households with weights, whose members depend on each other, some with a heavy household that a
sample rarely contains: the certified bound must lie above the true maximum over blends.  3. The floor against the certified bounds."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from itertools import product
import numpy as np
import weighted_certificate as wc
from variance_certificate import kernels, solve
from household_certificate import margins
rng = np.random.default_rng(19); t0 = time.time()
cred = lambda x: (np.sign(x[:, None] - x[None]) + 1) / 2

worst, least = 0, 9
for rep in range(2000):
    R, J, n = int(rng.integers(2, 6)), int(rng.integers(2, 5)), int(rng.integers(1, 5)); a, b = rng.integers(0, 4, (2, R)); H = rng.integers(0, 30, (J, 2 * R)) * (rng.random((J, 2 * R)) < .6); p = rng.dirichlet(np.ones(J)); T = p @ H
    if T[:R].sum() == 0 or T[R:].sum() == 0: continue
    tau, q = int(rng.integers(1, 200)), float(rng.uniform(0, .9)); z = int(rng.integers(R)); heavy = np.zeros(2 * R); heavy[z] = tau; T2 = (1 - q) * T + q * heavy
    gain = lambda T: T[:R] @ (cred(b) - cred(a)) @ T[R:] / (T[:R].sum() * T[R:].sum()); e = (cred(b) - cred(a))[z] @ T[R:] / T[R:].sum(); P = T[:R].sum(); worst = max(worst, abs(gain(T2) - ((1 - q) * P * gain(T) + q * tau * e) / ((1 - q) * P + q * tau)))
    p2 = np.r_[(1 - q) * p, q]; X = np.array(list(product(range(J + 1), repeat=n))); E = rng.random(len(X)) < rng.uniform(.1, .9); before = np.r_[p, 0][X].prod(1); after = p2[X].prod(1); least = min(least, (after @ E) - (1 - q)**n * (before @ E))
print(f'floor: 2000 cases, largest error of the formula {worst:.1e}; chance after the change minus (1-q)^n times the chance before: least {least:.1e}'); assert worst < 1e-12 and least > -1e-12

wc.CAP, wc.UNIT, wc.EDGES = 600, 10, np.array([25, 50, 75, 100, 150, 200, 300, 400, 600]); wc.U.size, wc.U.top = wc.EDGES / 10, 60.
def draw(prob, homes, N):
    """N[g] households of group g, person by person: household, kind, weight, group"""
    out = []; at = 0
    for g, n in enumerate(N):
        i = np.repeat(np.arange(len(homes)), rng.multinomial(n, prob[g])); m = np.array([len(z) for z, _ in homes])[i]; hh = np.repeat(np.arange(at, at + n), m); at += n; out.append((hh, np.concatenate([homes[j][0] for j in i]), np.concatenate([homes[j][1] for j in i]), np.full(len(hh), g)))
    return [np.concatenate(x) for x in zip(*out)]
gaps, none, above, under, rare = [], 0, 0, 0, 0; ts = (F(-1, 5), F(3, 5)); d05 = .05
for rep in range(48):
    K, q = int(rng.integers(2, 5)), int(rng.integers(3, 5)); r = q * q; k = kernels(q); J = 60; like = rng.dirichlet(np.full(2 * r, .3), 6); homes = []
    for _ in range(J): m = int(rng.integers(1, 4)); homes.append((rng.choice(2 * r, m, p=like[rng.integers(6)]), np.minimum(np.exp(rng.normal(2.5, .8, m)).astype(int) + 1, 190)))
    base = rng.dirichlet(np.ones(J)); prob = np.array([.7 * base + .3 * rng.dirichlet(np.ones(J)) for _ in range(K)]); N = np.exp(rng.uniform(np.log(8000), np.log(80000), K)).astype(int)
    if rep % 3 == 0:        # one kind of heavy household that a sample contains about once
        homes.append((np.array([int(k.sum(1).argmax())]), np.array([600]))); prob = np.c_[prob * (1 - 1 / N)[:, None], 1 / N]; rare += 1
    H = np.zeros((len(homes), 2 * r)); [np.add.at(H[j], z, w) for j, (z, w) in enumerate(homes)]; law = prob @ H; early = draw(prob, homes, np.full(K, 20000)); now = draw(prob, homes, N); z = np.where(rng.random(len(early[0])) < wc.SCORED, early[1], -1); look = np.arange(K)
    A, B = wc.Homes(early[0], z, early[2], look, early[3], r), wc.Homes(now[0], now[1], now[2], look, now[3], r); side = rng.permutation(B.n) % 2; sizes = [tuple(int(((B.g == g) & (side == s)).sum()) for s in (0, 1)) for g in range(K)]; kts = [margins(k, float(t)) for t in ts]
    try: knobs, gates, _ = wc.make_plan([wc.predict(A, K, kt) for kt in kts], kts, sizes, ts, F(1, 20)); x = solve(wc.ceilings(B, side, kts, ts, knobs, gates, K), 12)
    except (ValueError, AssertionError): x = None
    if x is None: none += 1; continue
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 3000), rng.dirichlet(np.full(K, .3), 3000)]); P, Q = law[:, :r], law[:, r:]; true = np.einsum('wg,wh,gh->w', W, W, P @ k @ Q.T) / np.einsum('wg,wh,gh->w', W, W, np.outer(P.sum(1), Q.sum(1))); bound = float(ts[0]) + x * float(ts[1] - ts[0]); gaps.append(bound - true.max()); above += gaps[-1] < 0; under += bound < wc.floors(law / 10, N, k, d05)[1].max()
print(f'{len(gaps)} random problems with a certificate, {none} without, {rare} with a rare heavy household: bound below the true maximum {above} times, below the floor {under} times; distance median {np.median(gaps):.3f}, least {min(gaps):.3f}'); assert above == 0 and under == 0 and len(gaps) > 24; print(f'{time.time() - t0:.0f}s')
