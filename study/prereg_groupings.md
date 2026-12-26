# Study S13: do two groups still come close to the best blend when the groups differ more? Fixed before the analysis was run on the survey of 2024

Author: Bora Ilban Bayrakci

Purpose: conjecture C3 of the plan asks which property of real data makes pairs of groups enough. The proposed property is the relative spread of the score laws between groups. States differ little. Groups made from age, hours, education or occupation differ more, and there pairs should fail more often. The same people are divided in several ways, so the models and the outcome stay the same.

## What was known when this was written
The idea was found on the survey of 2018 after the fact, on 414,903 people: a pair lost more than 0.0002 in 0 of 112 comparisons for random groups, in 3 of 112 for the states, and in 41 of 336 for three groupings by personal characteristics. The limits of the classes were then rounded, and the code was rehearsed on 2022.
The file of 2024 was on disk. It had been used for certificates on nine divisions and for the rehearsal of the pairs of states, with other calibration. The groupings by age, hours, education and occupation had not been looked at in 2024.
This is not in a public registry. There is an outside time stamp on the checksums of all files named in `prereg_groupings.lock`.

## Method, fixed in `groupings_2024.py` and the files that it uses
- American Community Survey 2024, working people as in the other studies, every person counts once. Eight models fitted and calibrated on 2018, two income lines (50,000 and 200,000 dollars of 2018).
- Five groupings: 51 random groups; the 51 states; five age classes by seven classes of weekly hours; schooling by three age classes; occupation codes divided by 200. Groups need 500 people and 20 of each outcome.
- Inside every group each score is replaced by its monotone fit to the outcomes of the same people. So both scores are exactly calibrated in every group of the sample, as in the theory.
- For all 56 ordered pairs of models the loss is the best win found over all blends minus the exact win on the best pair of groups. The search over blends starts from many points and is not a certificate.
- The spread is the root mean square distance of the law of the winning score in a group from the mean law, over the norm of the mean centred law.
- `run` is started once. The script refuses a second run.

## Predictions for 2024
1. Random groups: a loss above 0.0002 in at most 1 of 112 comparisons.
2. States: in at most 8 of 112.
3. The three groupings by age and hours, schooling and age, and occupation together: in at least 17 of 336.
4. The share in these three together is at least twice the share for the states.
5. On both income lines each of the three has a larger median spread than the states.
6. No loss above 0.005.

If prediction 3 or 4 fails, the explanation is dropped.

| Rehearsal on 2022 | random | states | age x hours | education x age | occupation |
|---|---|---|---|---|---|
| Loss above 0.0002, of 112 | 0 | 1 | 16 | 16 | 9 |

## Not covered
Comparisons share models and people, so their number is not a number of independent tests. The fit inside groups uses the same outcomes as the test, so small groups look better separated than they are. This is the same for all groupings except for the sizes of the groups.
