# Study S6: population certificates without independence, on the 2024 survey

Purpose: the certificates of study S5 were fixed in advance, but three limits were left. They treat the sampled households as independent, while the survey
draws them without replacement. They spend a fifth of the sample on the constants. Their data files had been used once before for another question.
Here the theorem covers sampling without replacement, all households are used, and the data are new.

## What was known when this was written
The method was built on the files of 2019, 2022 and 2023. Two rehearsals were seen and confirm nothing: a plan from 2022 applied to 2023
(`results/design_2023.txt`), and a plan from 2019 applied to 2022 (`results/design_2019_2022_first.txt`). In the second one the certificates for average precision failed, because one margin for
the flagged shares was too small for a change over three years. It was raised from 3% to 8% before this text was written.
The 2024 file is not on this computer. Only its size was asked from the server of the Census Bureau (602,847,146 bytes). No result on it is known to us.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_design.lock`.

## Question
Two scores, gradient boosting (A) and Naive Bayes (B), trained on 2018. How much better than A can B be on any blend of the groups?
A certified bound below zero means: A is better than B on every blend, by at least that much. "No certificate" is a possible outcome and is reported.

## Data
American Community Survey 2024, 1-year public use file for persons, `csv_pus.zip`, census.gov. Working adults as in the earlier studies, scored by
`design_data.py`. Outcome: income above 50,000 dollars of 2018, moved with the consumer price index (annual averages 251.11 and 313.69).
Scores in twelve levels, with edges from 2018. If the format of the file has changed, only the reading code is adapted, and the change is reported.

## Method, fixed in `design_certificate.py`, `design_run.py`, `design_data.py`, `design_cover.py`
- Every constant comes from the 2023 file. The certificate uses all households of 2024. The plan allows sums of 2024 to exceed those of 2023 by 10% plus five
  standard errors, and flagged shares to be 8% lower.
- Condition on the sample: a tame law. It holds for sampling without replacement inside any strata with any rates, and for independent draws. The groups are
  independent. The strata and rates need not be known. Systematic sampling from one random start is not covered.
- The total weight of a household is cut at 1000. The certified population is the one with these weights.
- Groups: 4 regions, 9 divisions, and the states with at least 10,000, 20,000 or 30,000 sampled households in 2019 (30, 17 and 10 states).
- `lean/CheckDesign.lean` decides exactly. A result counts only if it accepts the file.

Main family, error probability 1/160 each, 1/20 together:
AUROC on regions, divisions, 17 states, 30 states. Average precision on regions, divisions, 10 states, 17 states.

Variants of each, 1/20 each, reported whatever they show, no correction between them:
1. The weights after the cut are off by up to 1/50, in any pattern, also one that depends on the sample.
2. The joint law of the sample is up to 10^8 times the law of the design.
3. Weights cut at 2000.

People outside the survey: for the AUROC the bound t becomes 1 - (1 - t) / (1 + e)^2 if the missing people add at most the share e to the positives and to the
negatives of every group. For average precision it becomes t + 2 e + spill(e) + spill(h) with spill(x) = x log(1 + 1/x), if they add at most the share e to
the positives and negatives of mass at most h times the positives. `design_cover.py` reports the largest e that keeps the bound below zero. It also gives the bound for the full weights, with e = the largest share of weight
above the cut in any group and outcome. This share is an estimate from the sample, so that bound is not certified in full.

## Predictions
From the plan computed on 2023 and the rehearsal, rounded towards zero:
1. AUROC: regions at most -0.070, divisions at most -0.055, 17 states at most -0.040, 30 states at most -0.020.
2. Average precision: regions at most -0.085, divisions at most -0.055, 10 states at most -0.050.
3. Average precision, 17 states: a certificate below zero. This is the least certain one; the plan expects -0.009.
4. With weights off by 1/50: certificates below zero for all but average precision on 17 states.
5. With the factor 10^8: certificates below zero for the AUROC on regions, divisions and 17 states and for average precision on regions and divisions; none for
   the AUROC on 30 states and average precision on 17 states.
6. The cut at 1000 keeps between 98% and 99% of the weight, the cut at 2000 more than 99.8%.
7. With the cut at 2000 the AUROC bounds for the full weights are below zero for regions, divisions and 17 states, and those for
   average precision for regions and divisions.

## Not covered
The final weights of the survey are also adjusted for people who do not answer and to match known totals. Variant 1 allows for errors in the weights up to 1/50, and
larger ones are outside this study. The bounds hold for blends of the groups as sampled, except for the statements on missing people above.
