# Study S12: small shifts and reversals in three new fields. Fixed before any later year was downloaded

Author: Bora Ilban Bayrakci

Purpose: one protocol for loans and for road casualties in two countries. Three questions for every field. Is a model that is ahead in every group behind on a blend of the groups? Can this order of two models change if every group keeps its weight up to a factor 1.5? How large can such a change be, with a certificate?

## What was known when this was written
Only the early years were downloaded and opened: loans approved in the fiscal years 2000 to 2009, British casualties of 2021 and 2022, American fatal crashes of 2018, 2019, 2021 and 2022. They were used to write the code and for the rehearsals below. No file, header or count of a later year was opened. General facts about the later years, such as national numbers of deaths, are public and widely known, but no result by group or by model was looked up.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_fields.lock`.

## Data
| Field | Source | Early years | Later years | Outcome | Groups |
|---|---|---|---|---|---|
| loans | US Small Business Administration, 7(a) loans, state of 30 September 2026 | fiscal years 2000 to 2009 | 2010 to 2014 | the loan was written off | states of the project; lenders |
| uk | Department for Transport, reported casualties | 2021, 2022 | 2023, 2024 | the casualty is severe or fatal | police forces |
| us | National Highway Traffic Safety Administration, FARS, people in fatal crashes | 2018, 2019, 2021, 2022 | 2023, 2024 | the person dies | states |

Cancelled loans and loans that are still open have no outcome and are left out. The length of the loan is not used as a variable, because it may have been changed after approval. People with unknown injuries are left out. A group is used if it has at least 200 outcomes of each kind in the later years.
The early files agree with published totals: 36,835, 36,355 and 43,230 deaths in 2018, 2019 and 2021 in the United States and 1,711 deaths in Great Britain in 2022. For 2022 the American file has 42,721 deaths and the first annual report had 42,514, a difference of 0.5%, because the file was closed later.

## Method, fixed in `fields.py`
Eight models per field are fitted on 60% and calibrated on 40% of the early records, at most 250,000 in total, chosen at random. Each is used in two versions, calibrated for the whole field or inside each group. This gives eight parts: loans by state, loans by lender, uk and us, each global and local. In a part all 56 ordered pairs of models are compared on the later years. The records are treated as a complete population, so there are no sampling errors in the statements, and none are claimed.
- `pair` is the best win over blends of two groups, exact. `upper` is a certified upper bound over all blends.
- `near` is the best win found over blends in which every group keeps its weight up to a factor 1.5. `near_up` is a certified upper bound on it.
- An order of two models *changes* if the model that is ahead today loses by more than 0.000001 within the factor 1.5. The factor is *certified harmless* if `near_up` is negative.
- `fields.py run FIELD` is started once for each field. The script refuses a second run. If a later file has another format and the script stops before any result, only the reading of the file is repaired, and the change is written down here below.

## Predictions
52 predictions are listed in `fields_verdict.py`, six for each of the eight parts and four on reversals. They were chosen after the rehearsals, with room for the change of years.

| Part | More than 0.0002 above the best pair, at most | Largest such win, at most | Orders of 28 that change | Certified harmless, at least | Best model today | It loses at most |
|---|---|---|---|---|---|---|
| uk global | 5 of 56 | 0.002 | 0 to 1 | 26 | boosting | 0.001 |
| uk local | 14 | 0.005 | 0 to 1 | 25 | boosting | 0.001 |
| loans, states, global | 3 | 0.001 | 0 to 5 | 21 | boosting | 0.002 |
| loans, states, local | 8 | 0.002 | 1 to 8 | 18 | boosting | 0.002 |
| loans, lenders, global | 3 | 0.001 | 3 to 14 | 13 | boosting | 0.003 |
| loans, lenders, local | 14 | 0.03 | 4 to 16 | 10 | boosting | 0.003 |
| us global | 2 | 0.0002 | 0 to 1 | 26 | boosting | 0.001 |
| us local | 2 | 0.0003 | 0 to 1 | 26 | boosting | 0.001 |

49 and 50. In loans with local calibration, for states and for lenders, some model is ahead in every group and behind on a blend.
51. One such pair for lenders is boosting against logistic-3.
52. In the four road parts there are at most 5 such pairs together.

**Rule.** If neither 49 nor 50 holds, the claim that such reversals occur in new years is dropped.

## Rehearsal
Fitted on the first early years (loans 2000 to 2006, uk 2021, us 2018 and 2019) and compared on the last (2007 to 2009, 2022, 2021 and 2022). The results are in `results/fields_rehearsal_*.json`. The 52 predictions hold there, which is no evidence, because they were chosen with these numbers in view.

## Not covered
The comparisons share models and records, so 56 is not a number of independent tests. The loans of 2010 to 2014 without an outcome are not a random part. Police forces record injuries with different systems. The recession lies in the early years of the loans, so the later years are easier to predict or harder, but not alike.

