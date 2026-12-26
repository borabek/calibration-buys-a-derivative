# Study S9: how many hospitals must an audit of mortality models blend?

Status on 24 December 2026: optional. The finished study on hospitals is the stroke trial (`prereg_stroke.md`). Nothing else in the project depends on this plan.

**Draft. Not registered and not locked.** The thresholds may still change until the entry in a public registry is made. After that nothing changes. No record of the full database has been read by the author. The code that reads the tables was tried on 24 December 2026 on the open demo of the database (version 2.0.1, 2,520 stays, Open Database License). Only the counts of people at each step and the names and ranges of columns were looked at, no outcome and no model: 2,520 stays, 2,111 adults with a first stay, 2,086 with a known outcome, 1,624 with a published risk and measurements, 1,404 after one stay per patient. The code needed no change.

Author: Bora Ilban Bayrakci

## Question
Two models predict death in hospital for patients in intensive care. An auditor compares them on every pair of hospitals. How much can the weaker model still win on a blend of more hospitals? And does a win that was found by a search over blends appear again on new patients?

## Data
eICU Collaborative Research Database, version 2.0, PhysioNet. According to its public description it covers more than 200,000 stays of more than 139,000 patients in 208 hospitals of the United States, 2014 and 2015.
Access needs a course on research with human data and a signed agreement. The author has to do both before this study can start.
Tables: `patient`, `hospital`, `apacheApsVar`, `apachePatientResult`. The names of tables and columns are taken from the public code repository of the database. If the format is different, only the reading code is adapted, and the change is reported.

## People and groups
- Adults, first unit stay of a hospital stay, known outcome, a published risk of version IVa between 0 and 1. One stay per patient, chosen by a fixed hash of the stay number.
- Each patient goes by a fixed hash to fitting (40%), calibration (20%) or one of two test halves (20% each).
- Groups, first analysis: hospitals with at least 10 deaths and 10 survivors in each test half.
- Groups, second analysis: region of the country and number of beds, with the same rule. These groups are larger and less noisy.
- The numbers of people that are left out at each step are reported.

## Models
The published risk. A logistic model on age and the acute physiology score. A logistic model, naive Bayes, a random forest and boosting on 23 measurements, indicators for missing ones, age and sex.
Every model is calibrated by isotonic regression in two versions: for all patients together, and with a shrunken shift for each hospital.
All ordered pairs of models in both versions give 60 comparisons in each analysis.

## Measures
- **Loss**: certified upper bound on the best AUROC win over all blends, minus the exact win on the best pair of groups. It can be overstated but not understated, up to rounding errors of the computer.
- **Carried**: the best pair and the best blend are chosen on one test half and compared on the other, both ways, and averaged.
- **Kept**: the mean win of the best blend on the half on which it was not chosen, divided by its mean win on the half on which it was chosen.

## Predictions
1. Hospitals: the loss is above 0.001 in at most 6 of the 60 comparisons.
2. Region and beds: the loss is above 0.001 in at most 3 of the 60 comparisons.
3. In both analyses the mean of *carried* is between -0.001 and 0.001.
4. Hospitals: *kept* is below one half. A search over blends of small hospitals finds mostly noise.

## What would count against the claims
- More than 15 comparisons with a loss above 0.001 in the first analysis: the claim that pairs are enough in practice is dropped for small groups.
- A mean of *carried* above 0.001: blends of many hospitals show something real that pairs miss.
- *Kept* above one half: the found wins are mostly real, and prediction 4 was wrong.
Every failed prediction is reported in the summary of the paper.

## Where the thresholds come from
Not from hospitals. The script was run on made-up tables in the format of the database, and the audit part on small groups cut out of the 2018 income survey.

| Rehearsal | Groups | Loss above 0.001 | Largest loss | Mean carried | Kept |
|---|---|---|---|---|---|
| Made-up tables, hospitals | 61 | 1 of 60 | 0.00102 | -0.00001 | -0.17 |
| Made-up tables, region and beds | 23 | 0 of 60 | 0.00002 | 0.00000 | 0.04 |
| Income survey, small groups, first draw | 22 | 0 of 60 | 0.00096 | 0.00000 | 0.05 |
| Second draw | 36 | 0 of 60 | 0.00008 | 0.00004 | 0.01 |
| Third draw | 26 | 1 of 60 | 0.00196 | 0.00000 | 0.19 |

Before the rehearsals we expected pairs to be less reliable in small groups. The rehearsals say otherwise, for a dull reason: with few events the differences between single groups are so noisy that one group alone is usually the best blend. The two measures on new patients were added because of this.

A smaller study on open data, hospitals of a stroke trial, was locked and run on the same day (`prereg_stroke.md`). Its five predictions held: 1 of 168 comparisons of hospitals had a loss above 0.001, and *kept* was 0.02. The thresholds above were written before that and have not been changed.

## Before the run
1. Access is granted to the author.
2. This file and the code named below are locked with checksums and an outside time stamp, and entered in a public registry.
3. `python study/hospitals.py run FOLDER` is started once. It refuses to start without the lock and refuses a second run.

Code to be locked: `study/hospitals.py`, `study/blend_audit.py`, `requirements.txt`.

## Not covered
The comparisons share models and patients, so 60 is not a number of independent tests. Nothing is said about hospitals outside the database, about other outcomes, or about the use of any model in care. Raw records and tables of single hospitals are not published. Only the summaries named here are.
