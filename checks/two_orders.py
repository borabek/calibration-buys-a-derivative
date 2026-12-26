"""Groups with one order on the left and an unrelated order on the right.

Every group has two values, one below and one above 1/2, each with mass 1/2, or with masses that change
from group to group.  The laws of one half increase along one list of the groups, those of the other half
along another list.  The theorem: some blend of k equal parts is within (c p^2 + (1-c) q^2) / (4 k^2) of the
population.  Here c is the cut, and p, q are the largest differences between two groups on the two sides.

The script follows the proof.  It cuts the groups into k cells along both lists, writes the table of the
shared weights as a mean of permutations, and draws one group for every cell of both lists.  The mean squared
distance is then a finite sum, and every step is done with exact fractions.
"""
import itertools
import random
from fractions import Fraction as Q


def cells(order, w, k):
    """k cells of weight 1/k along the list: share of each group in each cell, times k."""
    out = [[Q(0)] * len(w) for _ in range(k)]
    at = Q(0)
    for g in order:
        a, at = at, at + k * w[g]
        for i in range(k):
            out[i][g] = max(Q(0), min(at, Q(i + 1)) - max(a, Q(i)))
    return out


def permutations_of(table):
    """A table with rows and columns of sum one as a mean of permutations."""
    k, t, out = len(table), [r[:] for r in table], []
    while any(x for r in t for x in r):
        match = [None] * k

        def go(i, seen):
            for j in range(k):
                if t[i][j] and j not in seen:
                    seen.add(j)
                    if match[j] is None or go(match[j], seen):
                        match[j] = i
                        return True
            return False

        assert all(go(i, set()) for i in range(k))
        perm = {match[j]: j for j in range(k)}
        c = min(t[i][perm[i]] for i in range(k))
        for i in range(k):
            t[i][perm[i]] -= c
        out.append((c, perm))
    assert sum(c for c, _ in out) == 1
    return out


def one_case(rng, n, k, equal, bunched):
    w = [Q(rng.randint(1, 9)) for _ in range(n)]
    w = [x / sum(w) for x in w]
    def places(lo):
        grid = 60
        if bunched:      # most of the length lies between two neighbours in the middle
            pos = [Q(i, 4000) if i < n // 2 else Q(1, 2) - Q(n - i, 4000) for i in range(n)]
        else:
            pos = [Q(x, 2 * grid) for x in sorted(rng.sample(range(1, grid), n))]
        return [lo + x for x in pos]
    left, right = places(Q(0)), places(Q(1, 2))
    r2 = list(range(n))
    rng.shuffle(r2)
    b = [None] * n
    for place, g in enumerate(r2):
        b[g] = right[place]
    # mass on the left; if it changes it falls along the first list and grows along the second one
    if equal:
        m = [Q(1, 2)] * n
    else:
        lo, hi = Q(1, 4), Q(3, 4)
        m = sorted((lo + (hi - lo) * Q(rng.randint(0, 20), 20) for _ in range(n)), reverse=True)
        r2 = list(range(n))                         # both sides then need the order of the masses
        b = [right[i] for i in range(n)]
    F = lambda g, t: (m[g] if left[g] <= t else 0) + (1 - m[g] if b[g] <= t else 0)
    cuts = sorted({Q(0), Q(1, 2), Q(1), *left, *b})
    spans = [(x, y - x) for x, y in zip(cuts, cuts[1:])]
    p = max(F(g, t) - F(h, t) for t, _ in spans if t < Q(1, 2) for g in range(n) for h in range(n))
    q = max(F(g, t) - F(h, t) for t, _ in spans if t >= Q(1, 2) for g in range(n) for h in range(n))
    bound = (p * p + q * q) / (8 * k * k)
    X, Y = cells(range(n), w, k), cells(r2, w, k)
    for Z in (X, Y):
        assert all(sum(r) == 1 for r in Z) and all(sum(r[g] for r in Z) == k * w[g] for g in range(n))
    share = lambda i, j, g: X[i][g] * Y[j][g] / (k * w[g])
    table = [[sum(share(i, j, g) for g in range(n)) for j in range(k)] for i in range(k)]
    vals = {t: [F(g, t) for g in range(n)] for t, _ in spans}
    mean = {t: sum(w[g] * vals[t][g] for g in range(n)) for t, _ in spans}
    total, best, seen = Q(0), None, [Q(0)] * n
    for c, perm in permutations_of(table):
        law = [[(g, share(i, perm[i], g) / table[i][perm[i]]) for g in range(n) if share(i, perm[i], g)] for i in range(k)]
        for pick in itertools.product(*law):
            pr = c
            for _, x in pick:
                pr *= x
            d = sum(l * (Q(sum(vals[t][g] for g, _ in pick)) / k - mean[t]) ** 2 for t, l in spans)
            total += pr * d
            best = d if best is None else min(best, d)
            for g, _ in pick:
                seen[g] += pr / k
    assert seen == w, "the choice is not without bias"
    assert best <= total <= bound, (n, k, float(total), float(bound))
    return float(12 * k * k * total), float(12 * k * k * best), float(12 * k * k * bound), float(total / bound)


def main():
    rng = random.Random(20261226)
    rows = []
    for equal in (True, False):
        for bunched in (False, True):
            for n, k in ((5, 2), (6, 2), (6, 3), (8, 3), (7, 4)):
                for _ in range(6):
                    rows.append((equal, bunched, *one_case(rng, n, k, equal, bunched)))
    print(f"{len(rows)} families with exact fractions: every mean distance is below the bound, every choice is without bias")
    for equal in (True, False):
        for bunched in (False, True):
            r = [x for x in rows if x[0] == equal and x[1] == bunched]
            print(f"  masses {'equal ' if equal else 'change'}  places {'bunched' if bunched else 'random '}"
                  f"  12k^2 * mean distance at most {max(x[2] for x in r):.3f}, best blend at most {max(x[3] for x in r):.3f},"
                  f" bound up to {max(x[4] for x in r):.3f}, share of the bound used up to {max(x[5] for x in r):.2f}")
    assert all(x[4] <= 0.75 + 1e-12 for x in rows if x[0])


if __name__ == "__main__":
    main()
