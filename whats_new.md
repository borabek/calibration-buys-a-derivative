# What is new here, and what was known

No referee has read this work. Lean settles whether the formal statements are proved. It does not say whether they are new or matter. This page puts each main claim next to the closest earlier work that a literature search found, so that a reader can judge. A search that finds nothing is weak evidence, not proof of priority.

## Claim by claim

| Claim | Known before | What this project adds |
|---|---|---|
| The AUROC of a population is not an average of the AUROCs of its groups, and a lead in every group can reverse | Known. [Matos and others, 2026](https://arxiv.org/abs/2608.30568) go through 15 measures; [Movahhedrad and others, 2026](https://arxiv.org/abs/2611.19762) treat two models | Nothing |
| Reversals that pass every check of *m* groups | Known for general scores: Movahhedrad and others | Such reversals for scores that are calibrated in every group, with a formula for the lead on every mix |
| Without calibration the hidden win is of order 1/*k* | The upper bound is a standard sampling argument, and Movahhedrad and others give a certificate of order 1/*m* on a grid of weights | The exact order in *k* as a law with both directions |
| The AUROC of a calibrated score depends only on the distribution of the score | Known: [Wüthrich, 2022](https://arxiv.org/abs/2207.14372); [Tasche, 2025](https://arxiv.org/abs/2505.19068) | Its use on all mixes at once, which turns the hidden win into a quantisation error |
| A change of the outcome rate keeps a calibrated score calibrated and its AUROC the same | Known: Saerens and others, 2002; Tasche, 2025 | Its use on all groups together, which removes the outcome rates from the bound |
| **With calibration the hidden win is at most 1/(3*k*²)** | Not found. General theorems on sparse mixes give 1/*k* ([Mirrokni and others](https://arxiv.org/abs/1512.08602)), or 1/*k*² with a factor that grows with the dimension ([Tinarrage, 2026](https://arxiv.org/abs/2606.25854)). Kernel quadrature with convex weights ([Hayakawa and others, 2022](https://arxiv.org/abs/2107.09597); [Hayakawa, 2026](https://arxiv.org/abs/2605.05705)) treats points and has bounds that depend on the law. If every group is a single point, the rate 1/*k*² is classical | The rate for mixes of any given groups and for the comparison of two scores, with one constant for every number of groups and all outcome rates |
| Only the expected calibration error buys the faster rate | The measures are known (Kakade and Foster, 2008; [Błasiok and others, 2023](https://arxiv.org/abs/2211.16886)) | The law in the size of the error, and the proof that the distance to calibration and the smooth error buy nothing |
| Mixes with *k* equal parts lose one logarithm | The tool is known: discrepancy of several orders ([Franks](https://arxiv.org/abs/1811.01102)) | The passage to mixes of groups |

The full list of searches, with what was read and what was not, is in [`search_log.md`](search_log.md). The papers discuss these works in their sections on related work.

## What only others can judge

* Whether the uniform constant for arbitrary laws was already known to specialists in quadrature. The search did not find it.
* Whether the question matters in practice. On public data the hidden wins were real but small: a model that was ahead in every group fell behind on a mix by up to 0.028 in AUROC, and in most comparisons pairs of groups already came close to the best mix.
* The best constant for large *k*. It is open, between 1/6 and slightly below 1/3.

## Check it yourself

| Time | What to do | What it tells you |
|---|---|---|
| 1 minute | Open the [demo](https://borabek.github.io/calibration-buys-a-derivative/), mix five hospitals, then all ten | The effect exists, also for calibrated models |
| 5 minutes | Read the one page of [`summary.pdf`](summary.pdf) | The question, the answer and the idea |
| 10 minutes | Run the audit on `tool/example.csv` as described in the README, then the second program on its certificate | The bound can be computed for given data and tested in whole numbers |
| 30 minutes | Read the wording of `hidden_win_circle`, `invisible_reversal` and `ranking_law_upper_error` in `lean/BlendAudit`, and compare it with the text of `main.pdf` | The formal statements say what the paper says. This is the part that a computer cannot check |
| A few hours | Follow [`reading_guide.md`](reading_guide.md) | Whether the formal statements say what the texts say, and what is on paper only |

Errors, missing references and unclear passages are welcome as an [issue](https://github.com/borabek/calibration-buys-a-derivative/issues).
