# blendaudit

Does the better risk score stay better when the mix of groups changes? The program compares risk scores by AUROC on every mix in which each group keeps its share within limits. It returns the worst mix it finds and a bound that no allowed mix exceeds. The scores need not be calibrated.

## Install

In this folder:

```bash
pip install .
```

It needs Python 3.9 or later and numpy.

## Try it

```bash
blendaudit --example
```

```
Allowed blends: every group keeps its share up to a factor 1.5 (total movement 0.83)
  score_c is ahead of score_b by 0.01929 and can fall behind. Largest lead of score_b: found +0.00253, proved at most +0.00632. Blend: Valley 0.167 -> 0.250, ...
```

So `score_c` is the best score on the file, but if Valley and Lakes grow and West and Hills shrink, `score_b` overtakes it by 0.0025.

## Your own table

One row per person: a group, an outcome that is 0 or 1, and two or more scores. Higher scores must mean higher risk.

```bash
blendaudit people.csv --group region --outcome sick --scores score_a score_b --factor 1.5 --out report.json
```

* `--factor 1.5` lets every group change its share by up to that factor.
* `--limits limits.csv` sets the limits by hand, with the columns `group`, `low`, `high`, as shares between 0 and 1.
* `--no-all` leaves out the audit of all mixes, which takes longest.

Every group needs people with and without the outcome.

## Without installing anything

Open `src/blendaudit/page.html` in a browser, or write a copy with `blendaudit --page page.html`. The page calculates in the browser and is not allowed to open any connection, so the table stays on your computer. It covers small shifts, not all mixes.

## How to read the answer

* *stays ahead, proved*: no allowed mix changes the order.
* *can fall behind*: the mix that is printed changes it. You can recompute the AUROC on this mix with any other program.
* *not decided*: no such mix was found, but the bound does not exclude one.

The statements are exact for the people in the table, up to rounding errors. They do not include the uncertainty of a sample. With few outcomes per group, small differences are noise.

## Test

```bash
python tests/test_blendaudit.py
```

It compares 1000 random files with an exact maximum and with direct counting. The method and its proof are in `shifts.pdf` in the main folder.
