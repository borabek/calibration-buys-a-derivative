"""Households, adults and the heaviest household in the stored files: results/sample_sizes.txt. It only reads."""
import numpy as np
for y in (2022, 2023, 2024):
    d = np.load(f'data/robust_{y}.npz'); h = np.unique(d['hh'], return_inverse=True)[1]; print(y, 'households', h.max() + 1, 'working adults', len(h), 'heaviest household', int(np.bincount(h, weights=d['w']).max()), flush=True)
