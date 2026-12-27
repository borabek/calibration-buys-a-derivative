# Calibration Buys a Derivative

[![checks](https://github.com/borabek/calibration-buys-a-derivative/actions/workflows/checks.yml/badge.svg)](https://github.com/borabek/calibration-buys-a-derivative/actions/workflows/checks.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25672952.svg)](https://doi.org/10.5281/zenodo.25672952)

**How many groups must an audit blend?** Bora Ilban Bayrakci, 2026. Not peer reviewed yet.

**In one sentence:** a risk model can be the better one in every hospital, and in every small mix of hospitals, and still be the worse one for all patients together. This project proves how large that hidden loss can be, and that it shrinks fast if the models give honest probabilities.

*Honest* means calibrated: of 100 patients with a predicted risk of 30%, 30 fall ill. *Better* is measured by the AUROC, the chance that a patient who falls ill had a higher score than one who does not.

Suppose model B is ahead in no mix of at most *k* hospitals. How far can it still be ahead for all patients together?

| Mixes checked, up to | Calibrated models: at most | Other models: can be |
|---|---|---|
| 5 hospitals | 0.0133 | 0.05 |
| 10 hospitals | 0.0033 | 0.025 |
| 20 hospitals | 0.0008 | 0.0125 |

Twice as many hospitals in a mix cut the danger to a quarter with calibration, and only to a half without. For the mean error one hospital at a time is enough, and for F1 pairs are.

**Try it:** in the [demo](https://borabek.github.io/calibration-buys-a-derivative/) you mix ten hospitals and watch the lead change hands. It is one page without a server, in [`docs/`](docs).

![Left: without calibration a win of 1/(4k) can stay hidden, with calibration at most 1/(3k²). Right: an exact reversal for k = 5, where B is ahead only on blends with more than five effective groups.](figure.svg)

| | |
|---|---|
| **Result** | If both scores are calibrated in every group, a hidden win in AUROC is at most 1/(3*k*²), for every *k* and any number of groups. Without calibration it is of order 1/*k*. Both orders are attained |
| **Reason** | For a calibrated score the AUROC is a quadratic functional of the distribution function. The jump kernel sgn(*s* − *s*′) is replaced by \|*s* − *s*′\|, which is one derivative smoother, and hiding a win becomes a quantisation problem |
| **Formal proofs** | 379 named statements verified in Lean 4 with Mathlib. Every theorem of the full account has a verified counterpart, and so have three further results in [`further.pdf`](further.pdf) |
| **Data** | Ten studies on income, stroke, health, loans, roads and hospitals, with plans locked before each test. 99 of 123 predictions held. The failures are reported in the papers |
| **Open** | The best constant for large *k*: between 1/6 and slightly below 1/3, conjectured to be 1/6 |

**Is this new?** [`whats_new.md`](whats_new.md) puts each claim next to the closest earlier work, and says how to check the project in 1 minute, 10 minutes or 30.

**Start with** the [one-page summary](summary.pdf), then the [main paper](main.pdf) (12 pages). The [full account](paper.pdf) has all proofs.

## What is here

| Path | Content |
|---|---|
| [`summary.pdf`](summary.pdf) | One page |
| [`main.pdf`](main.pdf) | The main paper: the law, its proof, the reversals, which calibration buys the gain, and the evidence |
| [`paper.pdf`](paper.pdf) | Full account: 34 pages of results, and an appendix with the longer proofs and the studies |
| [`shifts.pdf`](shifts.pdf) | Small shifts of a population: a law, a certificate, and a locked test on loans and roads |
| [`certificates.pdf`](certificates.pdf) | Certificates for the populations behind a survey |
| [`note.pdf`](note.pdf) | Four pages for readers outside the field: why pairs settle F1 but not the AUROC |
| [`further.pdf`](further.pdf) | Three further results: smooth families of groups, the limit in a random model, and calibration errors for vectors and general kernels. Verified in the same library. The papers do not depend on them |
| [`lean/`](lean) | Formal library. `BlendAudit.lean` lists the parts, `Axioms.lean` the named statements |
| [`docs/`](docs) | The demo, and the page that compares risk scores from a table. `node docs/test_demo.js` tests the demo against the formula of the theorem |
| [`package/`](package) | Installable program and web page that compares risk scores when the weights of the groups move within limits |
| [`tool/`](tool) | Audit of two scores over all blends, with a certificate that a second program tests in whole numbers |
| [`checks/`](checks) | Numerical and exact tests. The first lines of a script say what it tests. Two long ones, `few_directions` and `variance_ratio`, only measure: they print numbers and cannot fail |
| [`study/`](study) | Studies on real data, with the plans that were locked before the data was read (`prereg_*.md`) |
| [`results/`](results) | Stored output |
| [`whats_new.md`](whats_new.md) | What was known, what is new, and how to check it. The searches are in [`search_log.md`](search_log.md) |
| [`ledger.md`](ledger.md) | Which file and script each number comes from. Tested by `checks/ledger.py` |

## Three statements in Lean

The appendix "What is machine-checked" of `paper.pdf` lists every statement with its scope. Three places to start:

| Statement | Name in `lean/BlendAudit` |
|---|---|
| A hidden win is at most 1/(3*k*²), for every *k* ≥ 1 | `hidden_win_circle`, with *D* = 0, in `CircleLevels.lean` |
| The invisible reversal and its formula on every blend | `family_difference` and `invisible_reversal`, in `Reversal.lean` |
| The law with calibration errors, in both directions | `ranking_law_upper_error` in `RareLaw.lean`, `ranking_law_lower_error` in `ErrorLaw.lean` |

## Rebuild with one command

```bash
./rebuild.sh
```

It verifies the locked files, builds the formal library and lists its axioms, runs the short checks and compiles the papers and the note. `./rebuild.sh all` adds the long checks. Single parts: `locks`, `lean`, `checks`, `long`, `papers`. Every line of the report ends as `ok`, `FAILED` or `skipped` with the reason, and the full output is in `rebuild_log/`. A skipped step is not a passed step.

Every push runs the locked files, the short checks and the formal library with its axioms on a fresh Linux machine ([`checks.yml`](.github/workflows/checks.yml)). The papers and the long checks are run by hand.

## Audit your own scores

The input is a CSV file with one row per person: a group, an outcome 0 or 1, and two risk scores. For the example in `tool/`:

```bash
uv run --no-project -p 3.12 --with-requirements requirements.txt python tool/audit.py tool/example.csv --group region --outcome sick --a score_a --b score_b --out certificate.json
```

It prints the largest margin of B over A in a single group, on blends of two groups and on any blend, the blend itself, and a bound that holds for all blends. In the example A is better in each of the eight regions, and B wins by 0.0296 on a blend of two of them. The certificate can be tested by a second program that needs only Python and calculates in whole numbers:

```bash
python3 tool/check.py tool/example.csv certificate.json
```

Exchange the two scores to ask the question the other way round. Every group needs people with and without the outcome. The answer is exact for the rows in the file. It says nothing about sampling error: with few events per group most wins that a search finds are noise. For a population behind a sample see `certificates.pdf`.

## What has to be there

* [uv](https://docs.astral.sh/uv/) for Python 3.12. The versions of the packages are in `requirements.txt`.
* [Tectonic](https://tectonic-typesetting.github.io/) for the papers.
* Lean 4.37.1, either through [elan](https://github.com/leanprover/elan) or unpacked in `toolchain/`.
* Mathlib in `toolchain/mathlib4`, at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`:

```bash
git clone https://github.com/leanprover-community/mathlib4 toolchain/mathlib4
```

```bash
cd toolchain/mathlib4 && git checkout 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf && lake exe cache get
```

Mathlib with its build files takes several gigabytes. The first build of this library needs 3 GB of free disk space and took 20 minutes on four threads. Later builds take under a minute. The short checks and the papers take about a minute, the long checks about 20 minutes.

## The data

The person files of the American Community Survey are published by the US Census Bureau and are not part of the repository. The studies expect the one-year national person file `csv_pus.zip` of each year here:

| Year | Path |
|---|---|
| 2018 | `data/acs_pums_2018/csv_pus.zip` |
| 2019, 2022, 2023, 2024 | `data/acs2019/`, `data/acs2022/`, `data/acs2023/`, `data/acs2024/` |

Four studies use other public files. None of them needs an account or an agreement.

| Study | File | Path |
|---|---|---|
| `study/prereg_stroke.md` | [additional file 1](https://doi.org/10.1186/1745-6215-12-101) of Sandercock and others, Trials 12:101, 2011, licence CC BY | `data/stroke/ist.csv` |
| `study/prereg_health.md` | `LLCP2023XPT.zip` and `LLCP2024XPT.zip` of the [health survey BRFSS](https://www.cdc.gov/brfss/annual_data/annual_data.htm), Centers for Disease Control and Prevention | `data/health/` |
| `study/prereg_fields.md` | [7(a) loans](https://data.sba.gov/dataset/7a-504-foia), fiscal years 2000 to 2009 and 2010 to 2019, US Small Business Administration, state of 30 September 2026 | `data/fields/loans/` |
| the same | [Road safety data](https://www.data.gov.uk/dataset/cb7ae6f0-4be6-4935-9277-47e5ce24a11f/road-safety-data), collisions and casualties of 2021 to 2024, Department for Transport | `data/fields/roads_uk/` |
| the same | FARS, national files of 2018, 2019 and 2021 to 2024, National Highway Traffic Safety Administration, `static.nhtsa.gov` | `data/fields/roads_us/` |
| `study/prereg_ny_hosp.md` | SPARCS, hospital inpatient discharges, de-identified, of 2019 and 2021 to 2024, New York State Department of Health, [health.data.ny.gov](https://health.data.ny.gov). `study/ny_hosp.py` reads the open interface | `data/fields/ny_hosp/` |

Five checks need these files, or tables and scores made from them, and are skipped without them. All other checks run without any download. The registered runs in `study/` happen once and refuse to run again, so `rebuild.sh` does not touch them. Their stored results are in `results/`.

The large files of the stored certificates (1 GB) are not part of the repository either. The scripts in `study/` make them again from the public data.

## Citing

B. I. Bayrakci, *Calibration Buys a Derivative: How Many Groups Must an Audit Blend?*, 2026, [doi:10.5281/zenodo.25672952](https://doi.org/10.5281/zenodo.25672952). This number always leads to the latest version. Version 1.0.1 alone is [10.5281/zenodo.25672953](https://doi.org/10.5281/zenodo.25672953). GitHub's "Cite this repository" button gives the entry from [`CITATION.cff`](CITATION.cff).

## Licence

Copyright 2026 Bora Ilban Bayrakci. The code is under the [Apache License 2.0](LICENSE): everything in `lean/`, `checks/`, `study/`, `tool/` and `package/`, and the scripts in the main folder. The papers and their PDF files are not covered by it, all rights reserved for now. The public data keep the terms of their sources.

## Locks and time stamps

A `.lock` file holds the SHA-256 sums of a plan and of the code that it fixes. The `.tsq` and `.tsr` files next to it are the request to an outside time-stamp service and its answer. `./rebuild.sh locks` recomputes all sums. The predictions for the states of 2018 (`prereg_states.md`) have a checksum only, without an outside time stamp.

Two plans carry the number S13 by mistake: `prereg_groupings.md` (the same people in other groups) and `prereg_ny_hosp.md` (hospitals of New York State). They are different studies. Locked files are not changed, so the numbers stay.

## How far a statement has come

*Formal* means verified in Lean. *Paper* means a written proof that no other person has checked. The appendix "What is machine-checked" of `paper.pdf` lists which is which. Failed predictions stay in the papers and in `results/`.
