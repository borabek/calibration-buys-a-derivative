# Studies S2 and S3: the 2019 survey

Fixed before any record of the 2019 file was read. The file was already on disk. Only its column names, its size and the
public data dictionary had been looked at. SHA-256 values and the time are in `prereg_2019.lock`, and an outside time stamp of
that lock file is in `prereg_2019.tsr`. Any later change of method is reported as a deviation.

## What is fixed
Everything comes from 2018: the models (trained on 200,000 people), both calibrations, the blends, the hypotheses and the code
(`study_2019.py`). The 2019 people are used only for testing, all of them, once.
Filters and outcomes are those of `prereg_states.md`. In 2019 the relationship variable has new codes. They are mapped to the
2018 codes as written in `study_2019.py`; the code 11 (roomer or boarder) has no separate counterpart in 2019.

## What went wrong in 2018, and what it changes here
Two of the three 2018 predictions failed. They stay on record as failures and are not tested again in their old form.
- P1 expected small certificates for locally calibrated scores. Local calibration moves the score distributions of the states
  apart, so it makes the certificate larger. The new prediction Q4 states this.
- P3 compared medians, but the win hidden from single states is zero for more than half of the pairs. The new prediction Q5 compares sums.
- The 2018 search for reversals compared scores of the same version only. A search over all versions found reversals in 2018.
  They were found by searching, so 2018 cannot confirm them. Q2 tests five of them.

## Predictions
- Q1. Of the five 2018 blends that beat each of their own states after correction, at least four do so again
  (one-sided 5%, Holm over 5). Fewer than three would refute the 2018 finding.
- Q2. At least three of these five reversals are significant. A reversal means: A beats B in every one of the 51 states and
  B beats A on the blend. Its p-value is the largest of the 52 one-sided p-values; Holm over 5 at 5%. None would refute the claim
  that real rankings reverse.
  1. logistic-3 global over logistic-2 local, half DC and half South Dakota
  2. logistic-3 global over logistic-2-state global, half DC and half South Dakota
  3. logistic-3 global over logistic-2-state local, half DC and half South Dakota
  4. boosting-3 global over logistic-3 local, 0.4 DC and 0.6 Mississippi
  5. extra-trees global over boosting-no-job local, half DC and half South Dakota
- Q3. For the common outcome, no win above 0.001 is hidden from pairs of states, in either version, certified.
- Q4. With global scores certificate(4) is below 0.001 for at least 80% of the 56 pairs, and it is larger with local scores for all 8 models.
- Q5. Common outcome: the sum of hidden(1) over the 56 pairs is at most half as large with local as with global scores.
  Rare outcome: it is larger with local than with global scores.
- Q6. In 2018, B was behind on every blend in the sample for 18 ordered pairs. The one-blend confidence bound settles at least 16 of them, at 95% each.

The five reversals share models, people and the District of Columbia, so they are not five independent findings.
A dry run of the code on the 2018 discovery and confirmation parts gave the expected result for all six. Those data were used to form the predictions.
