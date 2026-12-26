# Study S5: population certificates on the 2022 and 2023 surveys

Purpose: the certificates on the 2019 survey had three weaknesses. The analysis was not fixed in advance. The first plan had failed and was changed after
seeing the data. Households were taken as independent with one law per group, and the weights as exact. Here the method is fixed first and run once on new data.

## What was known when this was written
All choices below were made on 2018 and 2019, so these years confirm nothing.
The 2022 and 2023 files were used once before, in study S3c: rankings of models with two to four features on the same outcome. It used the survey weights
and took households as the unit of its standard errors. Its results are known. No certificate was computed on these files and no score of the two models below.
The size of the survey in these years is public and similar to 2019.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_certificates.lock`.

## Question
Two scores, gradient boosting (A) and Naive Bayes (B), trained on 2018. How much better than A can B be on any blend of the groups?
A certified bound below zero means: A is better than B on every blend, by at least that much. "No certificate" is a possible outcome and is reported.

## Method, fixed in `robust_certificate.py`, `robust_data.py`, `robust_run.py`
- Both years together. Outcome: income above 50,000 dollars of 2018, moved with the consumer price index. Scores in twelve levels, with edges from 2018.
- A random fifth of the households (seed 2026) fixes every constant. The certificate uses only the other households. No margin between years is needed.
- The total weight of a household is cut at 1000. The certified population is the one with these weights. In 2019 the cut keeps 98.4% of the weight.
- Sampled households are independent draws. Those of one cell (year, state, PUMA) share a law; laws may differ between cells.
- Groups: 4 regions, 9 divisions, and the states with at least 10,000, 20,000 or 30,000 sampled households in 2019 (30, 17 and 10 states).
- `lean/CheckDraws.lean` decides exactly. A result counts only if it accepts the file.

Main family, error probability 1/160 each, 1/20 together:
AUROC on regions, divisions, 17 states, 30 states. Average precision on regions, divisions, 10 states, 17 states.

Variants of each, 1/20 each, reported whatever they show, no correction between them:
1. The weights after the cut are off by up to 1/50, in any pattern, also one that depends on the sample.
2. The joint law of the sample is up to 10^8 times the law of independent draws.
3. Weights cut at 2000.
4. 2022 alone. 5. 2023 alone.

## Predictions
Main family, from 2019 with every household counted twice, which is too hopeful, then rounded towards zero:
1. AUROC: regions at most -0.065, divisions at most -0.050, 17 states at most -0.030.
2. AUROC, 30 states: a certificate below zero. In 2019 alone there was none at this error probability.
3. Average precision: regions at most -0.080, divisions at most -0.055, 10 states at most -0.040.
4. Average precision, 17 states: no certificate.
5. With weights off by 1/50: certificates below zero for regions and divisions in both metrics.
6. With the factor 10^8: certificates below zero for regions in both metrics.

## Not covered
Drawing without replacement is covered only as far as the factor of variant 2 allows. The replicate weights of 2019 give errors of pair averages with a
median of 0.97 to 1.05 times those of independent households, and between 0.71 and 1.21 times for single pairs (`results/design_effect_2019.txt`).
The bounds hold for blends of the groups as sampled, not for people whom the survey does not reach.
