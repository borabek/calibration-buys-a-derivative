# Study S8: do two states come close to the best blend of all 51? Fixed before the 2025 survey file exists

Purpose: one test on new data of the claim that audits of pairs miss little in practice (conjecture C3 of the plan).
It was written after the main plan for 2025 (`prereg_2025.md`) had been locked, on the same day. It does not change that plan.

## What was known when this was written
On 24 December 2026 the person file of 2025 was not on the server of the Census Bureau (the request for `pums/2025/1-Year/csv_pus.zip` was answered with "not found").
No person record of 2025 is known to us.
The claim was found on the survey of 2018, after the fact: there no comparison had a loss above 0.0002. The same script was then run on the files of 2022, 2023 and 2024, which had been used in other studies.
These rehearsals are not confirmations: the thresholds below were chosen after all of them. The table shows them.
In 2022 and 2023 the loss was above 0.0002 in 2 and 5 comparisons, all for the higher income line. There blends of three or four states won by up to 0.0006 more than the best pair.
So pairs were not always enough, and the claim is only that this is rare and the loss small.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_2025_pairs.lock`.

## Data
American Community Survey 2025, 1-year public use file for persons, `csv_pus.zip`, census.gov. Working adults as in the earlier studies. Every person counts once, survey weights are not used.
Outcomes: income above 50,000 and above 200,000 dollars of 2018, moved with the consumer price index. The factor is the annual average of 2025 of the series
CUUR0000SA0 of the Bureau of Labor Statistics divided by 251.11. It is an input of the script and is reported with its source.
If the format of the file has changed, only the reading code is adapted, and the change is reported.

## Method, fixed in `pairs_2025.py` and the files that it uses
- Eight models are fitted and calibrated on 2018 and not refitted. Each has two versions, calibrated for the whole country or inside each state.
- For each outcome and version all 56 ordered pairs of models are compared, 224 comparisons in total. The groups are the 50 states and the District of Columbia.
- The loss of a comparison is an upper bound on the best AUROC win over all blends of the 51 groups, minus the win on the best pair of groups.
  The win on the best pair is computed by a closed formula. The upper bound comes from a convex relaxation and is valid up to rounding errors of the computer.
  So a loss can be overstated but not understated.
- For every triple of groups an exact criterion decides whether some blend of three beats every blend of two of them.
- `run` is started once. The script refuses a second run.

## Predictions
1. The loss is above 0.0002 in at most 10 of the 224 comparisons.
2. No loss is above 0.001.
3. In each of the four parts (two outcomes, two versions) three groups beat every pair among them in at most 1.5% of the 20,825 triples, on average over the 56 comparisons.

| Year | Loss above 0.0002 | Largest loss | Three beat two, by part |
|---|---|---|---|
| 2018, test part | 0 of 224 | 0.00018 | 0.13%, 0.86%, 0.07%, 0.55% |
| 2022 | 2 of 224 | 0.000598 | 0.11%, 0.69%, 0.09%, 0.96% |
| 2023 | 5 of 224 | 0.000466 | 0.11%, 0.78%, 0.08%, 1.13% |
| 2024 | 0 of 224 | 0.000108 | 0.08%, 0.80%, 0.08%, 1.03% |

## What would count against the claim
- More than 56 of the 224 comparisons with a loss above 0.0002: the claim is dropped, and we say so.
- 11 to 56, or a loss above 0.001: prediction 1 or 2 has failed, and the claim is reported as weaker than we thought.
- Prediction 3 fails: triples matter more often than in the years before. This is reported next to the claim.

## Not covered
This is about the people in the sample. Sampling error of the states is not modelled. The comparisons share models and people, so 224 is not a number of independent tests.
Nothing is said about other data, other groups or other metrics.
