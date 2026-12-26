"""From the spread of the groups to a number of groups: what can be said on a survey, and why it cannot be two.

Bound with a constant.  Draw k groups independently from the best blend w.  The mean squared distance to w is s^2 / k,
so some blend of k groups loses at most s^2 / (2 p (1 - p) k), where s^2 is the spread of the laws of B on w.  Since
w is not known in advance, take the largest spread over all blends, R^2.  It is a concave problem.

spread_number.py        4, 8 and 16 groups with one spread: the best pair loses 2/3, 6/7 and 14/15 of the bound,
                        all with exact fractions, so no much better bound can use the spread alone
spread_number.py 2024   the bound for the groupings of the survey of 2024, after the fact, to results/spread_number.txt
"""
import itertools
import json
import sys
from fractions import Fraction as Q


def example(n):
    H = [[(-1) ** bin(i & g).count("1") for g in range(n)] for i in range(1, n)]     # rows orthogonal to each other and to one
    parts = 3 * (n - 1)                                                              # three parts for a row, of lengths 1, 2, 1 with signs +, -, +
    size = [Q(x, 4 * (n - 1)) for _ in range(n - 1) for x in (1, 2, 1)]
    sign = [x for _ in range(n - 1) for x in (1, -1, 1)]
    a = Q(1, 2 * parts)
    base = [Q(2 * j + 1, 2 * parts) for j in range(parts)]                           # equal steps, symmetric about 1/2
    dot = lambda f, g: sum(l * x * y for l, x, y in zip(size, f, g))
    F = [[base[j] + a * sign[j] * H[j // 3][g] for j in range(parts)] for g in range(n)]
    k = 2
    b = next(Q(x, 1000) for x in range(1001) if Q(x, 1000) ** 2 >= Q(n - k, k * (n - 1))) * a
    G = [base[j] + b * sign[j] for j in range(parts)]                                # score A: one law for all groups
    one = [1] * parts
    for f in F + [G]:
        assert all(x <= y for x, y in zip(f, f[1:])) and f[0] >= 0 and f[-1] <= 1    # distribution functions
        assert dot(f, one) == Q(1, 2)                                                # outcome rate 1/2 in every group
    mean = [sum(f[j] for f in F) / n for j in range(parts)]
    spread = sum(dot([x - m for x, m in zip(f, mean)], [x - m for x, m in zip(f, mean)]) for f in F) / n
    D = [[dot(f, g) for g in F] for f in F]
    assert spread == a * a and len({D[g][g] for g in range(n)}) == 1 and len({D[g][h] for g in range(n) for h in range(n) if g != h}) == 1
    win = lambda v: 2 * (sum(v[g] * v[h] * D[g][h] for g in v for h in v) * -1 + dot(G, G))   # AUC of B minus AUC of A at rate 1/2
    top = win({g: Q(1, n) for g in range(n)})
    pair = win({0: Q(1, 2), 1: Q(1, 2)})                                             # all pairs are alike, and equal shares are best
    bound = 2 * spread / k
    assert pair >= 0 and top > pair and top - pair == Q(n - k, n - 1) * bound
    # the law of A a little coarser than needed: subtract the rest so that no pair wins
    print(f"{n} groups, spread {float(a):.4f}: no pair does better than {float(pair):.7f}, all together reach {float(top):.6f};"
          f" the best pair loses {float(top - pair):.6f}, which is {Q(n - k, n - 1)} of the bound {float(bound):.6f}")


def survey(year):
    sys.path.insert(0, "study")
    import numpy as np
    from multiprocessing import Pool
    import groupings_2024 as s, prepare as base_, robust_data as rd
    from zoo_2018 import fit_scores
    rd.PATH.update({2024: "data/acs2024/csv_pus.zip"})
    T = rd.raw([year]).drop(columns=["home"]); d = base_.load(None, "data/adults.pkl"); s18 = d.ST.to_numpy(); part = base_.split(s18)
    known = json.load(open("results/groupings_2024.json"))["parts"]
    lines = [f"Survey of {year}, after the fact. s: largest spread over all blends. k: groups that the bound s^2 / (2 q k) needs for a loss of 2e-4 (q: smallest p(1-p) of a group).",
             "pair: bound for two groups. seen: largest loss of the best pair in the 56 comparisons. Medians and ranges over the eight scores B."]
    for cut in (50000, 200000):
        y = (T.PINCP.to_numpy() > cut * s.CPI[year] / s.CPI[2018]).astype(float)
        o = fit_scores(d, s18, (d.PINCP > cut).to_numpy().astype(int), part, cut, [(T, T.ST.to_numpy())], base_.NAMES)[0]
        for name, g in s.groupings(T).items():
            g = np.unique(g, return_inverse=True)[1]; n, k = np.bincount(g), np.bincount(g, y); keep = ((n >= 500) & (k >= 20) & (n - k >= 20))[g]
            h = np.unique(g[keep], return_inverse=True)[1]; K = h.max() + 1; z = y[keep]; p = np.bincount(h, z) / np.bincount(h); q = (p * (1 - p)).min()
            with Pool(6) as pool:
                L = pool.starmap(s.laws, [(o[m + "|global"][keep], z, h, K) for m in base_.NAMES], chunksize=1)
            R = []
            for l in L:
                t = np.unique(np.r_[0, 1, np.concatenate([v for v, _ in l])]); F = s.cdf(l, t[:-1]) * np.sqrt(np.diff(t)); D = F @ F.T; e = np.diag(D)
                w = np.full(K, 1 / K)                                    # largest e'w - w'Dw, with an upper bound from the slope
                for i in range(20000):
                    slope = e - 2 * D @ w; j = slope.argmax(); gap = slope[j] - slope @ w
                    if gap < 1e-3 * (e @ w - w @ D @ w): break
                    x = -w.copy(); x[j] += 1; w = w + min(1, gap / (2 * x @ D @ x)) * x
                R.append(e @ w - w @ D @ w + gap)
            R = np.array(R); loss = max(r["best"] - r["pair"] for r in known[f"{cut} {name}"]["comparisons"]); need = np.ceil(R / (2 * q * 2e-4))
            lines.append(f"{cut:>6} {name:<16} {K:>2} groups  s {np.median(np.sqrt(R)):.3f} ({np.sqrt(R.min()):.3f} to {np.sqrt(R.max()):.3f})  k {np.median(need):.0f} ({need.min():.0f} to {need.max():.0f})  pair {np.median(R / (4 * q)):.4f}  seen {max(loss, 0):.6f}")
            print(lines[-1], flush=True)
    open("results/spread_number.txt", "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        survey(int(sys.argv[1]))
    else:
        for n in (4, 8, 16):
            example(n)
