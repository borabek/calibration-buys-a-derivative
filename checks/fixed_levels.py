"""Proves Proposition prop:fixedlevels: evenly spaced levels are not enough for the conjecture on the circle, whatever the shift.

A family has groups with masses on places of a circle, the lengths of the places and the weights of the blend w. Matched blends have
F_v(s_j) - F_v(s_0) = j / k at the places s_j where F_w has the levels (j + shift) / k. The cost is Var(F_v - F_w).
All bounds are proved for a whole interval of shifts at once. On it the entries of the matching equations are linear in the shift, so
a matched blend lies in the polytope that uses their largest and smallest values. A linear program proposes multipliers, and the
bound that follows from the multipliers is checked in exact fractions. Floating point numbers are never trusted."""
import itertools, sys, time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog


class Family:
    def __init__(self, mass, weight, length, k):
        a, b = sum(weight), sum(length); self.k = k; self.N, self.P = len(mass), len(length)
        self.w = [Q(x, a) for x in weight]; self.l = [Q(x, b) for x in length]
        self.F = [[sum(m[:p + 1], Q(0)) for p in range(self.P)] for m in mass]; assert all(f[-1] == 1 for f in self.F)
        self.Fw = [sum(w * f[p] for w, f in zip(self.w, self.F)) for p in range(self.P)]
        X = [[f[p] - self.Fw[p] for p in range(self.P)] for f in self.F]; m = [sum(l * x for l, x in zip(self.l, r)) for r in X]
        self.G = [[12 * k * k * (sum(l * x * y for l, x, y in zip(self.l, r, s)) - m[i] * m[j]) for j, s in enumerate(X)] for i, r in enumerate(X)]
        self.Gf = np.array(self.G, float)

    def matching(self, a, b):
        """Entries F_g(s_j) - F_g(s_0), j = 1..k-1, at the two ends of [a, b]; the levels keep their places between them."""
        out = []
        for t in (a, b):
            S = []
            for j in range(self.k):
                l, mid = (t + j) / self.k, ((a + b) / 2 + j) / self.k; q = next(p for p in range(self.P) if self.Fw[p] >= mid); L = self.Fw[q - 1] if q else Q(0)
                r = (l - L) / (self.Fw[q] - L); assert 0 <= r <= 1; S.append([(1 - r) * (f[q - 1] if q else 0) + r * f[q] for f in self.F])
            out.append([[x - y for x, y in zip(S[j], S[0])] for j in range(1, self.k)])
        hi = [[max(x, y) for x, y in zip(p, q)] for p, q in zip(*out)]; lo = [[min(x, y) for x, y in zip(p, q)] for p, q in zip(*out)]
        return hi, lo

    def breaks(self, end):
        return sorted({Q(0), end} | {t for t in ((self.k * c) % 1 for c in self.Fw) if t < end})


def bound(f, I, hi, lo, start, goal=None, cuts=12):
    """An exact lower bound for the cost of the matched blends of the groups I; infinite if one equation cannot hold."""
    k, n = f.k, len(I); need = [Q(j, k) for j in range(1, k)]; H = [[f.G[i][j] for j in I] for i in I]; Hf = f.Gf[np.ix_(I, I)]
    up = [[h[i] for i in I] for h in hi]; dn = [[h[i] for i in I] for h in lo]
    if any(max(u) < c or min(d) > c for u, d, c in zip(up, dn, need)): return None, start
    U, D, c = np.array(up, float), np.array(dn, float), np.array(need, float); pts = [np.asarray(start)]; best = Q(0); big = 1e4
    for _ in range(cuts):
        # least t + big * violation, where t lies above the tangents of the cost at the points
        T = np.array([2 * Hf @ x for x in pts]); r = np.array([x @ Hf @ x for x in pts]); z = np.zeros; m = k - 1; o = len(pts)
        A = np.block([[T, -np.ones((o, 1)), z((o, 2 * m))], [-U, z((m, 1)), -np.eye(m), z((m, m))], [D, z((m, 1)), z((m, m)), -np.eye(m)]])
        s = linprog(np.r_[z(n), 1, np.full(2 * m, big)], A_ub=A, b_ub=np.r_[r, -c, c], A_eq=[[1.] * n + [0.] * (1 + 2 * m)], b_eq=[1.], bounds=[(0, None)] * n + [(None, None)] + [(0, None)] * (2 * m), method='highs')
        if s.status: break
        y = [Q(round(max(0., -v) * 2 ** 40), 2 ** 40) for v in s.ineqlin.marginals]; al, mu, nu = y[:o], y[o:o + m], y[o + m:]; tot = sum(al)
        if tot > 0:
            # exact: cost(x) >= 2 p'Hx - p'Hp for every p, up x >= need, dn x <= need, x >= 0, sum x = 1
            al = [a / tot for a in al]; co = [Q(0)] * n; const = Q(0)
            for a, p in zip(al, pts):
                if a:
                    p = [Q(round(v * 2 ** 30), 2 ** 30) for v in p]; Hp = [sum(h * v for h, v in zip(row, p)) for row in H]
                    co = [u + 2 * a * v for u, v in zip(co, Hp)]; const -= a * sum(u * v for u, v in zip(p, Hp))
            for j in range(m):
                if mu[j]: co = [u - mu[j] * v for u, v in zip(co, up[j])]; const += mu[j] * need[j]
                if nu[j]: co = [u + nu[j] * v for u, v in zip(co, dn[j])]; const -= nu[j] * need[j]
            best = max(best, min(co) + const)
        if goal and best >= goal: break
        x = s.x[:n]
        if not goal and x @ Hf @ x < float(best) + 1e-3: break
        if goal and s.x[n + 1:].sum() < 1e-9 and x @ Hf @ x < goal: return best, x        # a blend below the goal: the interval is too long
        pts.append(x)
    return best, pts[-1]


def every_shift(f, end, goal, parts):
    """Proves cost >= goal for all matched blends of at most k groups at every shift in [0, end]."""
    todo = [(a + (b - a) * Q(i, n), a + (b - a) * Q(i + 1, n)) for a, b in zip(f.breaks(end), f.breaks(end)[1:]) for n in [max(1, round((b - a) * parts))] for i in range(n)]
    sets = list(itertools.combinations(range(f.N), f.k)); warm = {}; done = programs = 0
    while todo:
        a, b = todo.pop(); hi, lo = f.matching(a, b); ok = True; assert b - a > Q(1, 10 ** 5)
        for I in sets:
            v, x = bound(f, I, hi, lo, warm.get(I, np.full(f.k, 1 / f.k)), goal); warm[I] = x; programs += v is not None
            if v is not None and v < goal: ok = False; sets.remove(I); sets.insert(0, I); break
        if ok: done += 1
        else: todo += [(a, (a + b) / 2), ((a + b) / 2, b)]
    return done, programs


def mean(f, parts):
    """A lower bound for the integral over the shift of the least cost of a matched blend of at most k groups."""
    tot = Q(0)
    for a, b in zip(f.breaks(Q(1)), f.breaks(Q(1))[1:]):
        n = max(1, round((b - a) * parts))
        for i in range(n):
            s, t = a + (b - a) * Q(i, n), a + (b - a) * Q(i + 1, n); hi, lo = f.matching(s, t); low = None
            for I in itertools.combinations(range(f.N), f.k):
                v, _ = bound(f, I, hi, lo, np.full(f.k, 1 / f.k))
                if v is not None: low = v if low is None else min(low, v)
            tot += low * (t - s)
    return tot


def free(f):
    """The least cost over all blends of at most k groups, without levels (numerical)."""
    best = np.inf
    for r in range(1, f.k + 1):
        I = np.array(list(itertools.combinations(range(f.N), r))); A = f.Gf[I[:, :, None], I[:, None, :]] + 1e-12 * np.eye(r)
        x = np.linalg.solve(A, np.ones((len(I), r, 1)))[..., 0]; x /= x.sum(1, keepdims=True); ok = (x >= -1e-9).all(1)
        if ok.any(): best = min(best, np.einsum('ni,nij,nj->n', x[ok], A[ok], x[ok]).min())
    return best


O, H = Q(1), Q(1, 2)
five = [[O, 0, 0, 0, 0, 0], [0, 0, O, 0, 0, 0], [0, 0, 0, O, 0, 0], [0, 0, 0, 0, 0, O], [0, H, 0, 0, H, 0]]
small = Family(five, [4, 5, 5, 4, 5], [4, 1, 5, 1, 4, 1], 3)
unit = [r + [0] for r in five] + [[0] * 6 + [O]]
large = Family([r + [0] * 7 for r in unit] + [[0] * 7 + r for r in unit], [14, 13, 13, 14, 15, 15] * 2, [2, 3, 3, 3, 2, 3, 4] * 2, 7)

if __name__ == '__main__':
    t0 = time.time(); m = mean(small, 400)
    print(f'5 groups, k=3: the mean over the shifts of the best matched blend is at least {float(m):.4f} (proved, {time.time() - t0:.0f} s)', flush=True); assert m > Q(116, 100)
    t0 = time.time(); goal = Q(102, 100); done, programs = every_shift(large, Q(1, 2), goal, 100)
    print(f'12 groups, k=7: every matched blend at every shift costs at least {float(goal)} (proved, {done} intervals, {programs} programs, {time.time() - t0:.0f} s)', flush=True)
    print(f'without levels (numerical): {free(small):.3f} for k=3 and {free(large):.3f} for k=7; no violation of the conjecture', flush=True)
