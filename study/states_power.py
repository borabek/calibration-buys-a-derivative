"""Expected strength of the state candidates with two more survey years. 2018 and 2019 only.
Each margin is averaged over the two years by its precision. The error for two new years is the 2019 error over sqrt(2)."""
import itertools, json, sys
from multiprocessing import Pool
from states_search import *
NAMES = np.unique(D18.ST)
def infl(a): S = sample(a[2]); s = scores(a); A, h = S.singles(s); return S.cross(s), A, h
def run(pair):
    A, B = pair; X = {}
    for y in (2018, 2019): S = sample(y); sa, sb = scores((*A, y)), scores((*B, y)); (a1, h1), (a2, h2) = S.singles(sa), S.singles(sb); X[y] = S, sa, sb, a1 - a2, S.se_groups(h1 - h2), S.cross(sb) - S.cross(sa)
    w = [1 / X[y][4]**2 for y in X]; lead = (w[0] * X[2018][3] + w[1] * X[2019][3]) / (w[0] + w[1]); zl = float((lead / (X[2019][4] / 2**.5)).min()); out = []
    def win(y, g): S, D = X[y][0], X[y][5]; v = np.zeros(51); v[list(g)] = S.share[list(g)]; v /= v.sum(); p = v @ S.p; return v @ D @ v / (p * (1 - p)), v
    U = [g for m in (2, 3) for g in itertools.combinations(range(51), m)]; q = [min(win(y, g)[0] for y in X) for g in U]
    for i in sorted(set(np.argsort(q)[::-1][:25]) | {U.index((8, 41))}):
        g = U[i]; e = []
        for y in X: d, v = win(y, g); S = X[y][0]; e.append((d, S.se(S.influence(X[y][2], v)[1] - S.influence(X[y][1], v)[1])))
        c = [1 / s**2 for _, s in e]; m = (c[0] * e[0][0] + c[1] * e[1][0]) / sum(c); out.append(dict(A='|'.join(A), B='|'.join(B), states=[int(NAMES[k]) for k in g], win18=e[0][0], win19=e[1][0], se19=e[1][1], expected=m, z_win=m / (e[1][1] / 2**.5), z_lead=zl))
    return out
if __name__ == '__main__':
    P = sorted({(tuple(r['A']), tuple(r['B'])) for r in json.load(open('results/states_search.json')) if min(r['lead']) > .003})
    print(len(P), 'pairs of versions')
    with Pool(4) as pool: R = [r for x in pool.map(run, P, chunksize=1) for r in x]
    json.dump(R, open('results/states_power.json', 'w'))
    for r in sorted(R, key=lambda r: -min(r['z_win'], r['z_lead']))[:16] + [r for r in R if r['states'] == [11, 46]]: print(f"{r['A']} vs {r['B']} {r['states']} win {r['win18']:.4f} {r['win19']:.4f} expected {r['expected']:.4f}: z win {r['z_win']:.1f}, z lead {r['z_lead']:.1f}")
