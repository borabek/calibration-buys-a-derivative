"""Follow-up visits at which very different shares m_j of the people are seen. J* = (sum m_j)^2 / sum m_j^2 is the effective number of visits.
Upper bound: on a space of half the dimension the averaged form <y>^2 is at most C min(J*, M)/M |y|^2, so M/min(J*, M) times its median eigenvalue must stay bounded. Random orders of M groups, B has two values as in the reversals."""
from multiprocessing import Pool
import numpy as np
SHARES = {'equal': lambda j: 1. + 0 * j, 'j^-1/2': lambda j: j ** -.5, '1/j': lambda j: 1 / j, 'j^-2': lambda j: j ** -2., '0.8^j': lambda j: .8 ** j, 'one full, rest 1/20': lambda j: np.where(j == 1, 1, .05)}
def one(a):
    name, M, J = a; rng = np.random.default_rng(M + J); m = SHARES[name](np.arange(1., J + 1)); Q = np.zeros((M, M)); grid = (np.arange(4 * M) + .5) / (4 * M)
    for x in m:
        r = (2 * rng.permutation(M) + 1) / (2 * M); F = ((grid >= r[:, None] / 2) * .5 + (grid >= 1 - r[:, None] / 2) * .5); Q += x * x * (F @ F.T) / len(grid)
    C = np.eye(M) - 1 / M; e = np.linalg.eigvalsh(C @ Q @ C / (m ** 2).sum()); star = m.sum() ** 2 / (m ** 2).sum(); return name, M, J, star, np.median(e) * M / min(star, M), np.median(e) * M / min(J, M)
if __name__ == '__main__':
    with Pool(4) as pool: R = pool.map(one, [(n, M, J) for n in SHARES for M in (64, 256) for J in (4, 32, 256)], chunksize=1)
    for r in R: print('%-20s M %3d J %3d J* %6.1f: median eigenvalue x M/min(J*,M) %.4f, x M/min(J,M) %.4f' % r)
    assert max(r[4] for r in R) < .5; print('largest', round(max(r[4] for r in R), 4))
