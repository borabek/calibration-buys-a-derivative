# Study S3c: do rankings reverse for the population of a few states?

Purpose: in study S3b neither of two reversals on the joint population of the District of Columbia and South Dakota was significant.
This study tests them again on the 2022 and 2023 surveys together, with one new hypothesis on three states.

## What was known when this was written
The 2022 and 2023 files were downloaded. Only the names of their columns were read. No record was read.
Hypotheses 1 and 2 are those of S3b, unchanged. They failed there on 2019 (corrected p 0.10 and 0.11).
Hypothesis 3 was chosen by a search over 2018 and 2019: 22 score versions, all unions of two or three states. So 2018 and 2019 cannot confirm it.
The programme plan had promised a public registry for this study. It is not in one. There is an outside time stamp on the checksums instead.

## Method, fixed in `study_states.py`
Models, calibration and score versions from 2018, not refitted. A is calibrated for the country, B inside each state.
Outcome: income above 50,000 dollars of 2018, converted with the consumer price index (annual averages 251.11, 292.66, 304.70).
Survey weights everywhere, both years with equal weight. The blend is the joint population of the named states.
The standard error is the larger of two: households as the unit, and the 80 replicate weights, one year at a time.
A reversal means: A ahead in all 51 states AND B ahead on the union. Its p-value is the largest of these 52. Holm's correction over the three, one-sided 5%.

1. A = logistic on age, education, hours, marital status. B = logistic on education, hours. DC and South Dakota.
2. The same A. B = boosting on age, education. DC and South Dakota.
3. A = boosting on education, hours. B = logistic on education, hours. Arkansas, Mississippi and New Jersey.

## Predictions
- At least one of hypotheses 1 and 2 is significant.
- Hypothesis 3 is significant.
From 2018 and 2019 the expected z values on the blend are 4.1, 2.9 and 8.5. The first two would be 2.3 and 1.7 if the win stays at its 2019 size.
A change of sign on the blend limits the claim about states to the surveyed people.

## Secondary, reported whatever they show
Each year alone, and the outcome at 50,000 current dollars. They do not change the verdicts.
