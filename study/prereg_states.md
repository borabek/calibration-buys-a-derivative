# Study E2: hidden wins across US states

Written before the data file was downloaded. The SHA-256 of this file and the time are stored in
`prereg_states.lock`. Any later change of method is listed in the results as a deviation.

## Data
American Community Survey 2018, 1-year person file (`csv_pus.zip`, US Census Bureau).
Adults with AGEP > 16, PINCP > 100, WKHP > 0, PWGTP >= 1. Survey weights are not used.
Groups: 50 states and the District of Columbia, 51 groups.
Features: AGEP, COW, SCHL, MAR, OCCP, POBP, RELP, WKHP, SEX, RAC1P. The state is never a feature.

- Primary outcome: PINCP > 50000.
- Secondary, rare outcome: PINCP > 200000.

## Splits
Random within each state, seed 20261223: train 30%, calibration 30%, discovery 15%, confirmation 25%.
Code is developed on the discovery part only. The confirmation part is scored once.

## Models (8)
1. logistic regression, all features, categories one-hot encoded
2. logistic regression on AGEP, SCHL, WKHP only
3. Gaussian naive Bayes on numeric codes
4. decision tree, depth 6
5. random forest
6. extremely randomised trees
7. histogram gradient boosting
8. small neural network

At most 200,000 training rows per model. All 56 ordered pairs (A, B) of distinct models are audited.

## Two versions of every score
- `global`: isotonic calibration on the pooled calibration part, clipped to [0.001, 0.999].
- `local`: `global` followed by logistic recalibration of the logit inside each state (two parameters
  per state, fitted on the calibration part).

The second step is increasing inside each state, so both versions rank patients of one state in the
same order. Only comparisons between states change.

## Quantities
Each state's confirmation sample is treated as a finite population. Then the AUROC difference on a
blend w is an exact ratio of quadratic forms in w, whatever the calibration error and prevalences.
- hidden(k): best B-minus-A difference over all blends, minus the best over blends of at most k states.
- certificate(k): bound of the adaptive certificate theorem for model B, principal components, with
  max over states of 1 / (2 p (1 - p)).
- reversal: A is at least as good as B in every single state, and B is better on some blend.

## Predictions for the primary outcome on the confirmation part
- P1. With `local` scores, certificate(4) is below 0.001 for at least 80% of the 56 ordered pairs.
- P2. With `local` scores, hidden(2) is below 0.001 for all 56 ordered pairs.
- P3. The median of hidden(1) over the 56 ordered pairs is smaller with `local` than with `global`.

## Reported in any case
The same quantities for the rare outcome, the number of reversals in each version, calibration error
by state, and whether the blends found on the discovery part keep their advantage on the
confirmation part.
