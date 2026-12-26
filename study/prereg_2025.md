# Study S7: population certificates on the 2025 survey, fixed before the file exists

Purpose: one more test of the certificates on a file that nobody could have seen, with the conditions of the 2024 study moved as far as the theorems allow.
In 2024 the variants with bunches, larger weight errors, no household cut and missing people were found after the main result was known. Here they are fixed first.

## What was known when this was written
The method was built on the files of 2018, 2019, 2022, 2023 and 2024. On 24 December 2026 the person file of 2025 was not on the server of the Census Bureau
(the request for `pums/2025/1-Year/csv_pus.zip` was answered with "not found"). No person record of 2025 is known to us.
A rehearsal with constants from 2023 on the file of 2024 gave the bounds in the table below. It confirms nothing.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_2025.lock`.

## Question
Two scores, gradient boosting (A) and naive Bayes (B), trained on 2018. How much better than A can B be on any blend of the groups?
A certified bound below zero means: A is better than B on every blend, by at least that much. "No certificate" is a possible outcome and is reported.

## Data
American Community Survey 2025, 1-year public use file for persons, `csv_pus.zip`, census.gov. Working adults as in the earlier studies.
Outcome: income above 50,000 dollars of 2018, moved with the consumer price index. The factor is the annual average of 2025 of the series CUUR0000SA0 of the
Bureau of Labor Statistics divided by 251.11. We had not confirmed that number when this was written, so it is an input of the script and will be reported with its source.
If the format of the file has changed, only the reading code is adapted, and the change is reported.

## Method, fixed in `survey_2025.py` and the files that it uses
- `data`, `run`, `check` and `verdict` are run once each, in this order. The script refuses a second run.
- Every constant comes from the 2024 file. The certificate uses all sampled households of 2025.
- Groups: 4 regions, 9 divisions, and the states with at least 10,000, 20,000 or 30,000 sampled households in 2019 (30, 17 and 10 states).
- Main family: eight certificates, error probability 1/160 each, 1/20 together, for samples without replacement inside strata, exact weights and a cut at 1000.
- Eighteen more, 1/20 each, no correction between them, reported whatever they show:
  bunches of at most D households with one random start; weights off by a share, in any pattern; no cut, with the cap 8000 on the weight of a household;
  a share of missing people, for average precision.
- `lean/CheckDesign.lean` and `lean/CheckLoose.lean` decide exactly. A result counts only if they accept the file.

## Predictions
Each says that the certified bound is at most the last number. They come from the planned levels, which use 2024 only, and from the rehearsal, with room for change.
"Condition" is D, the share of the weight error, the cap, or the share of missing people. For the main family it is the error probability.
We expect at least 22 of the 26 to hold. The least certain are average precision on 17 states in the main family, average precision on regions with weights off
by 1/20, and the AUROC on 17 states without a cut.

| Kind | Metric | Groups | Condition | Planned | Rehearsal on 2024 | Predicted at most |
|---|---|---|---|---|---|---|
| main | auroc | regions | 1/160 | -0.0813 | -0.081 | -0.075 |
| main | auroc | divisions | 1/160 | -0.0653 | -0.064 | -0.059 |
| main | auroc | large:20000 | 1/160 | -0.0514 | -0.051 | -0.045 |
| main | auroc | large:10000 | 1/160 | -0.0394 | -0.037 | -0.031 |
| main | ap | regions | 1/160 | -0.0941 | -0.091 | -0.085 |
| main | ap | divisions | 1/160 | -0.0623 | -0.056 | -0.050 |
| main | ap | large:30000 | 1/160 | -0.0684 | -0.056 | -0.052 |
| main | ap | large:20000 | 1/160 | -0.0137 | -0.009 | -0.001 |
| bunch | auroc | regions | 30 | -0.0509 | -0.052 | -0.045 |
| bunch | auroc | divisions | 7 | -0.0434 | -0.042 | -0.038 |
| bunch | auroc | large:20000 | 3 | -0.0352 | -0.033 | -0.028 |
| bunch | ap | regions | 10 | -0.0650 | -0.063 | -0.055 |
| bunch | ap | divisions | 2 | -0.0516 | -0.046 | -0.040 |
| weight | auroc | regions | 1/10 | -0.0376 | -0.042 | -0.034 |
| weight | auroc | divisions | 1/10 | -0.0230 | -0.027 | -0.019 |
| weight | auroc | large:20000 | 1/20 | -0.0333 | -0.035 | -0.028 |
| weight | auroc | large:10000 | 1/33 | -0.0324 | -0.029 | -0.026 |
| weight | ap | regions | 1/20 | -0.0033 | -0.05 | -0.003 |
| weight | ap | divisions | 1/50 | -0.0475 | -0.043 | -0.036 |
| cap | auroc | regions | 8000 | -0.0804 | -0.078 | -0.074 |
| cap | auroc | divisions | 8000 | -0.0567 | -0.054 | -0.050 |
| cap | auroc | large:20000 | 8000 | -0.0135 | -0.014 | -0.007 |
| cap | ap | regions | 8000 | -0.0892 | -0.086 | -0.080 |
| missing | ap | regions | 1/100 | -0.0451 | -0.0392 | -0.030 |
| missing | ap | divisions | 1/200 | -0.0403 | -0.03205 | -0.022 |
| missing | ap | large:30000 | 1/200 | -0.0459 | -0.03405 | -0.024 |

## What would count against the method
- Fewer than 22 predictions hold: the plan does not carry from one year to the next, and we say so.
- A certificate that is refused by the exact checker although the search found it: an error in our code, reported as such.
- A certified bound below the weighted value of the sample itself: an error in the method.

## Not covered
The survey is drawn systematically from sorted lists. The bounds hold if this behaves like draws inside strata or like bunches of the stated size.
Weights that are off by more, or more missing people, are outside this study.
