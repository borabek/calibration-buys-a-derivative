"""Average precision with missing people inside the certificate. In every group people that the survey does not reach may add at most the share e to the positives and to the
negatives. Each household gets two extra members: e times its positive weight at the highest score of B and below all scores of A, and e times its negative weight at the highest score
of A and below all scores of B. A certificate with level t for these households gives t + 2 e / (1 + e) for every choice of the missing people (Lean: guarded_precision). Both scores
get one value below all others, so there are 13 values and not 12. Weights are multiplied by the denominator of e and stay whole numbers.
Usage: guarded_certificate.py OLD NEW regions|divisions|large:N e [a/b] [delta] [TAU]     e as a fraction, for example 1/100"""
import sys, time
from fractions import Fraction as F
import numpy as np, scipy.sparse as sp
import robust_certificate as rc
Q0, R0 = rc.Q, rc.R; rc.Q, rc.R = 13, 169
rc.auroc_tables.__defaults__ = (13,); rc.hits.__defaults__ = (13,); rc.ap_tables.__defaults__ = (13,)
import design_certificate as dc
Q, R = 13, 169
def guard(X, e):
    """households with the extra members; weights times the denominator of e"""
    n, k = e.denominator, e.numerator; X = X.tocoo(); z, o = X.col % R0, X.col // R0; a, b = z // Q0 + 1, z % Q0 + 1; top_a, top_b = a.max(), b.max(); m = X.shape[0]
    Y = sp.csr_matrix((X.data * n, (X.row, a * Q + b + R * o)), shape=(m, 2 * R)); P = np.bincount(X.row[o == 0], X.data[o == 0], m) * k; N = np.bincount(X.row[o == 1], X.data[o == 1], m) * k; i = np.arange(m)
    Y = (Y + sp.csr_matrix((np.r_[P, N], (np.r_[i, i], np.r_[np.full(m, top_b), R + top_a * Q + np.zeros(m, int)])), shape=(m, 2 * R))).tocsr(); Y.eliminate_zeros(); Y.sort_indices(); return Y, np.asarray(Y.sum(1)).ravel()
def open_guarded(tag, sets, e, rho=F(0), tau=rc.TAU):
    x = np.load(f'data/robust_{tag}.npz'); hh, z, w, st = x['hh'], x['z'], x['w'], x['st']; first = np.unique(hh, return_index=True)[1]; look, K = rc.groups_of(sets); rc.R = R0
    try: X, size = rc.cut(hh, z, w, tau)
    finally: rc.R = R
    kept = size.sum() / w.sum(); X, size = guard(X, e); n, k = e.denominator, e.numerator; d = rc.Sample(X, size, look[st[first]], x['cell'][first], K, 1, tau * (n + k), rc.edges_for(tau) * (n + k), rho); d.part[:] = 1; d.kept = kept; return d
def final(t, e): return t + 2 * e / (1 + e)
def run(old, new, sets, e, rho=F(0), delta=F(1, 20), tau=rc.TAU, keep=True, folder='results/guarded_'):
    t0 = time.time(); base = f"{folder}{new}_ap_{sets.replace(':', '_')}_e{e.numerator}-{e.denominator}" + (f'_w{rho.numerator}-{rho.denominator}' if rho else ''); out = dict(old=old, tag=new, metric='ap', sets=sets, tau=tau, rho=str(rho), missing=str(e), delta=str(delta), planned=None, bound=None, final=None, file=None, note='')
    try:
        p = dc.plan_all(open_guarded(old, sets, e, rho, tau), 'ap', rho, delta); out['planned'] = round(float(p.level), 4); d = open_guarded(new, sets, e, rho, tau)
        out.update(groups=d.K, households=int((d.g >= 0).sum()), kept=round(float(d.kept), 6), sample=round(float(rc.true_max(d, 'ap', parts=(1,))), 4)); bound, x, cert = dc.certify(d, p); out.update(bound=float(bound), final=round(float(final(bound, e)), 5))
        if keep: dc.write_plan(base + '_plan.txt', d, p); dc.write_sample(base + '_sample.txt', d, p, x, cert); out['file'] = base
    except (AssertionError, ValueError) as err: out['note'] = str(err) or 'no certificate'
    out['seconds'] = round(time.time() - t0); return out
if __name__ == '__main__':
    a = sys.argv[1:]; print(run(*a[:3], F(a[3]), F(a[4]) if len(a) > 4 else F(0), F(a[5]) if len(a) > 5 else F(1, 20), int(a[6]) if len(a) > 6 else rc.TAU), flush=True)
