# Study S13: death in hospital across all hospitals of New York State. Fixed before any later year was downloaded

Author: Bora Ilban Bayrakci

Purpose: the protocol of study S12 (`prereg_fields.md`, code `fields.py`, both unchanged) applied to a fourth field with many large groups. Study S9 (`hospitals_plan.md`) asked the same question for intensive care, but its data need a signed agreement. This study uses an open source instead, with all hospitals of one state. Three questions. Is a model that is ahead in every hospital behind on a blend of hospitals? Can this order change if every group keeps its weight up to a factor 1.5? How large can such a change be, with a certificate?

## What was known when this was written
Only the early years were downloaded and opened: discharges of 2019, 2021 and 2022. They were used to write the code and for the rehearsal below. No file, header or count of 2023 or 2024 was opened. The number of records of 2023 and 2024 shown in the public catalogue of the source, and its column names, which are the same for all years, were seen while the early years were looked up. No result by group or by model was looked up.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_ny_hosp.lock`.

## Data
New York State Department of Health, Statewide Planning and Research Cooperative System (SPARCS), de-identified inpatient discharges, one record per discharge, from the open data portal health.data.ny.gov, downloaded with selected columns on 25 December 2026.

| Years | Use | Discharges | Kept | Deaths | Hospitals |
|---|---|---|---|---|---|
| 2019 | fitting in the rehearsal and in the run | 2,339,462 | 1,744,552 | 49,250 | 207 |
| 2021, 2022 | target of the rehearsal; fitting in the run | 2,135,260 and 2,103,433 | 1,586,573 and 1,548,502 | 63,939 and 58,527 | 204 and 205 |
| 2023, 2024 | target of the run | not opened | | | |

The count of 2022 agrees with the count that the portal reports for that table. 2020 is left out because of the pandemic.

People: adults, not pregnancy or newborn (major diagnostic categories 14 and 15), hospital known, not transferred to another short-term hospital (the outcome is then unknown), risk of mortality known. Outcome: the patient died in hospital.
Groups: hospitals (permanent facility number); the eight health service areas; the major diagnostic categories. A group is used if it has at least 200 deaths and 200 survivors in the target, as in S12.
Features: age group, severity of illness, risk of mortality, sex, type of admission, emergency department, major diagnostic category, the 150 most frequent diagnosis related groups of 2019 (the rest in one class), medical or surgical, payer. The severity and the risk of mortality are computed from the diagnoses of the whole stay, as in published risk adjustment. So these are models for comparing hospitals afterwards, not for prediction at admission.
The comparison uses a fixed half of the discharges of the target years, drawn at random with the year as seed. This half is the population of all statements. The whole target does not fit in memory with the encoding of `fields.py`.

## Method
Exactly that of S12, by calling `fields.compare` without change: eight models fitted on 60% and calibrated on 40% of at most 250,000 early records, each in two versions, calibrated for the whole state or inside each group. In each of the six parts all 56 ordered pairs of models are compared. `ny_hosp.py run` is started once and refuses a second run. If a later file has another format and the script stops before any result, only the reading of the file is repaired, and the change is written down here below.

## Predictions
42 predictions are listed in `ny_hosp_verdict.py`, six for each of the six parts and six more. They were chosen after the rehearsal, with room for the change of years and for the larger fitting set.

| Part | More than 0.0002 above the best pair, at most | Largest such win, at most | Orders of 28 that change | Certified harmless, at least | Best model today | It loses at most |
|---|---|---|---|---|---|---|
| hospital global | 5 of 56 | 0.002 | 1 to 8 | 19 | forest or boosting | 0.002 |
| hospital local | 40 | 0.004 | 2 to 10 | 18 | forest or boosting | 0.003 |
| area global | 2 | 0.0005 | 1 to 8 | 20 | forest or boosting | 0.002 |
| area local | 20 | 0.005 | 1 to 8 | 20 | forest or boosting | 0.002 |
| mdc global | 12 | 0.004 | 1 to 8 | 20 | forest or boosting | 0.003 |
| mdc local | 16 | 0.005 | 1 to 8 | 20 | forest or boosting | 0.002 |

37. Hospitals, local calibration: in at least 5 pairs of models one model is ahead in every hospital and behind on a blend of hospitals.
38. Hospitals, calibration for the whole state: at least 1 such pair.
39. Hospitals, local calibration: boosting against logistic-3 is one such pair.
40. Service areas, both versions: no such pair.
41. In every part the certified bound is within 0.03 of the best blend found.
42. The safest model within the factor 1.5 is forest in at least 4 of the 6 parts.

**Rule.** If neither 37 nor 38 holds, the claim that such reversals between hospitals occur in new years is dropped.

## Rehearsal
Fitted on 2019 and compared on a fixed half of 2021 and 2022: 102 hospitals, 18 diagnostic categories and 8 areas are large enough. The results are in `results/ny_hosp_rehearsal.json` and `results/ny_hosp_rehearsal.txt`. The 42 predictions hold there, which is no evidence, because they were chosen with these numbers in view.

## Not covered
The comparisons share models and records, so 56 is not a number of independent tests. Hospitals differ in coding, and the risk of mortality is itself computed from codes. Nothing is said about the use of any model in care, about hospitals outside the state, or about deaths after discharge.
