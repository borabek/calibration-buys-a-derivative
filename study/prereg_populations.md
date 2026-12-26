# Study S3b: reversals for real populations, and between scores calibrated in every group

Purpose: the two reversals of `prereg_2019.md` were not significant with survey weights, and in both the losing model A was not
calibrated in each group. This study aims at both limits.

## What was known when this was written
The 2019 file has been used once, for `study_2019.py`. That test covered the 51 states only. No other grouping of the 2019 people
and none of the comparisons below has been evaluated on 2019. All hypotheses were chosen by searching 2018 data over 8 groupings,
42 models and 175 ways to cut a score into categories. So 2018 cannot confirm them. For family S the 2019 data are less fresh:
related comparisons on the same two states were seen, and their wins had shrunk from 2018 to 2019.
The plan had promised new survey years and a public registry. This test uses 2019 and an outside time stamp instead.

## Method, fixed in `study_populations.py`
Models fitted on 2018. Survey weights everywhere. The standard error is the larger of two: households as the unit, and the 80
replicate weights of the Census Bureau. A reversal means: A ahead in EVERY group and B ahead on the blend. Its p-value is the
largest over all these comparisons. Holm's correction inside each family, one-sided 5%.
The blends are populations that exist: all working adults, or all working adults of two groups together.

## Predictions
- P, everybody. A is calibrated for the country and B inside each group, on 2018. At least 4 of 5 reversals are significant.
- S, states. The population of the District of Columbia and South Dakota together. At least 1 of 2 is significant.
- C, calibrated in every group. A and B are two ways to cut the score of one model into categories. Each category is scored by its own
  weighted outcome rate in its group in the 2019 data, at most four numbers per group. So both scores are calibrated in every group
  up to the sampling error of these rates. The replicate weights estimate the rates again each time. At least 3 of 5 are significant.
If no reversal in C is significant, the claim that calibrated rankings reverse in real data is refuted.
