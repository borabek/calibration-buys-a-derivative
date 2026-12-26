"""Data of one later survey year for design_certificate.py, made exactly as in robust_data.py (same models of 2018, same edges, same outcome).
design_data.py 2023 again      rebuilds a year that is already stored and compares every number
design_data.py 2024            the new year; the income threshold moves with the consumer price index, annual average 313.69 in 2024 against 251.11 in 2018"""
import sys, time
import numpy as np, pandas as pd
import robust_data as rd
from robust_data import CUT, PATH, levels, raw, save, score
PATH[2024] = 'data/acs2024/csv_pus.zip'; CUT[2024] = 50000 * 313.69 / 251.11
if __name__ == '__main__':
    t0 = time.time(); year = int(sys.argv[1]); again = 'again' in sys.argv; T = raw([year]); l = levels(score(T)); y = (T.PINCP.to_numpy() > CUT[year]).astype(int); hh = pd.factorize(T.home)[0]; w, st = T.PWGTP.to_numpy(), T.ST.to_numpy(); cell = pd.factorize(T.year.astype(np.int64) * 10**8 + T.ST.astype(np.int64) * 10**6 + T.PUMA)[0]
    if again:
        d = np.load(f'data/robust_{year}.npz'); z = l[0] * rd.Q + l[1] + rd.R * (1 - y); assert (d['z'] == z).all() and (d['w'] == w).all() and (d['st'] == st).all() and (np.unique(d['hh'], return_inverse=True)[1] == np.unique(hh, return_inverse=True)[1]).all(); print(year, len(z), 'adults: kinds, weights, states and households equal the stored ones')
    else: save(str(year), hh, *l, y, w, st, cell)
    print(f'{time.time() - t0:.0f}s')
