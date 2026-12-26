# Study S11: do two states come close to the best blend of all of them, for models of health? Fixed before the file of 2024 was downloaded

Author: Bora Ilban Bayrakci

Purpose: a test of the claim that audits of pairs miss little in practice (conjecture C3 of the plan) on another survey, with other questions and another outcome. All earlier tests used one survey about income.
The test on the income survey of 2025 (`prereg_2025.md`, `prereg_2025_pairs.md`) still waits for its file. This study does not replace it and does not change it.

## What was known when this was written
The file of 2024 is public, but it had not been downloaded or opened, and no table of its results had been looked up. Its list of variable names was read, to choose variables that exist in both years. It has records of 49 states, the District of Columbia, Guam, Puerto Rico and the Virgin Islands according to its public description.
The file of 2023 was used to write the code and for three rehearsals.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_health.lock`.

## Data
Behavioral Risk Factor Surveillance System, Centers for Disease Control and Prevention, telephone survey of adults, `LLCP2023XPT.zip` and `LLCP2024XPT.zip`. Every person counts once, survey weights are not used.
Two outcomes: ever told to have diabetes (without diabetes in pregnancy); own health called fair or poor. People without an answer are left out.

## Method, fixed in `health_2024.py` and the files that it uses
- Eight models on 19 variables (age, body mass index, sex, education, income, work, habits, access to care and four diseases or limits) are fitted on 45% and calibrated on 25% of the people of 2023, chosen at random. They are not refitted.
- Two versions of each model: calibrated for the whole country or inside each state. A state without records in 2023 keeps the calibration of the whole country.
- For each outcome and version all 56 ordered pairs of models are compared, 224 comparisons in total. The groups are the states and territories in the file.
- The loss is a certified upper bound on the best AUROC win over all blends, minus the exact win on the best pair of groups. An exact criterion decides for every triple of groups whether some blend of three beats every blend of two of them.
- The criterion of private variation bounds the extra win of any blend over the best pair without a search over blends.
- `run` is started once. The script refuses a second run.

## Predictions
1. The loss is above 0.0002 in at most 10 of the 224 comparisons.
2. No loss is above 0.001.
3. In each of the four parts three groups beat every pair among them in at most 1.5% of the triples, on average over the 56 comparisons.
4. The criterion shows an extra win of at most 0.0002 in at least 170 of the 224 comparisons.

The first three are those of the plan for 2025. If the loss is above 0.0002 in more than 56 comparisons, the claim is dropped.

| Rehearsal on 30% of 2023 | Loss above 0.0002 | Largest loss | Three beat two, by part | Criterion |
|---|---|---|---|---|
| Split 2023 | 4 of 224 | 0.000642 | 0.11%, 0.82%, 0.05%, 0.95% | 189 of 224 |
| Split 1 | 0 of 224 | 0.000164 | 0.17%, 0.57%, 0.05%, 0.79% | 188 of 224 |
| Split 2 | 5 of 224 | 0.001190 | 0.10%, 0.59%, 0.08%, 1.09% | 195 of 224 |

Prediction 2 failed in one of the three rehearsals. It was kept, because the file of 2024 is more than three times as large as a rehearsal, and small groups are the noisy ones.

## Not covered
The comparisons share models and people, so 224 is not a number of independent tests. Answers in a telephone survey are not diagnoses. The states answer different parts of the survey, but the variables used here belong to its core.
