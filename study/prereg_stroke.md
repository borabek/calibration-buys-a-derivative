# Study S10: how many hospitals must an audit of models for stroke patients blend? Fixed before the patient file was downloaded

Author: Bora Ilban Bayrakci

Purpose: a first test of the claims of the paper on real hospitals. The larger study on intensive care (`hospitals_plan.md`) needs access that has not been granted yet. This study does not replace it and does not change it.

## What was known when this was written
The article that describes the data and its list of variables were read: 19,435 patients, 467 hospitals, 36 countries. The approximate share of patients who died or were dependent after six months is known from the literature and was used for the made-up table.
The patient file had not been downloaded or opened. The thresholds come from a made-up table and from small groups of the income survey of 2018, not from stroke patients.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_stroke.lock`.

## Data
International Stroke Trial, patients randomised between 1991 and 1996. P. Sandercock, M. Niewada, A. Czlonkowska, *The International Stroke Trial database*, Trials 12 (2011) 101, additional file 1, a CSV file under a Creative Commons Attribution licence. No registration or agreement is needed.
If the format differs from the published description, only the reading code is adapted, and the change is reported.

## People, groups and models, fixed in `stroke_hospitals.py`
- All patients with a known outcome after six months.
- Two outcomes: dead; dead or dependent.
- Seven models from what was known at randomisation: the predicted risk that is stored in the file, age alone, a bedside model (age, consciousness, type of stroke, number of deficits), a logistic model on all 21 variables, naive Bayes, a random forest and boosting. Treatment is not used.
- Every patient is scored by models that were fitted and calibrated on other patients, in five folds. Two versions of every model: calibrated for all patients, and with a shrunken shift for each hospital.
- Groups: hospitals in the first analysis, countries in the second. A group is used if each random half has at least 10 patients with the outcome and 10 without.
- 42 ordered pairs of models in two versions give 84 comparisons for each outcome and grouping, 336 in total.

## Measures
- **Loss**: certified upper bound on the best AUROC win over all blends, minus the exact win on the best pair of groups. It can be overstated but not understated, up to rounding errors of the computer.
- **Carried**: the best pair and the best blend are chosen on one half and compared on the other, both ways, and averaged.
- **Kept**: the mean win of the best blend on the half on which it was not chosen, divided by its mean win on the half on which it was chosen.
- **Criterion**: a bound on the extra win of any blend over the best pair that uses only the private variation of the groups, no search over blends.

## Predictions
1. Hospitals: the loss is above 0.001 in at most 8 of the 168 comparisons.
2. Countries: the loss is above 0.001 in at most 4 of the 168 comparisons.
3. In all four parts the mean of *carried* is between -0.001 and 0.001.
4. Hospitals: *kept* is below one half.
5. The criterion shows an extra win of at most 0.001 in at least 250 of the 336 comparisons.

If the loss is above 0.001 in more than 42 comparisons of hospitals, the claim that pairs are enough in practice is dropped for small groups.
Every failed prediction is reported in the summary of the paper.

| Rehearsal | Groups | Loss above 0.001 | Largest loss | Mean carried | Kept | Criterion |
|---|---|---|---|---|---|---|
| Made-up table, dead, hospitals | 48 | 0 of 84 | 0.00057 | -0.00019 | -0.05 | 78 of 84 |
| Made-up table, dead, countries | 36 | 0 of 84 | 0.00002 | 0.00000 | -0.05 | 84 of 84 |
| Made-up table, dead or dependent, hospitals | 89 | 0 of 84 | 0.00044 | -0.00079 | 0.11 | 61 of 84 |
| Made-up table, dead or dependent, countries | 36 | 0 of 84 | 0.00002 | 0.00007 | -0.15 | 84 of 84 |
| Income survey, small groups, four draws | 94 to 97 | 0 of 240 | 0.00031 | -0.00017 to 0.00007 | -0.03 to 0.15 | 205 of 240 |

## Not covered
The patients were treated in the 1990s, and the comparisons share models and patients, so 336 is not a number of independent tests. Nothing is said about care today or about the use of any model.
