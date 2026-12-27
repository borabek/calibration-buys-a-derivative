# Reading guide for a checker of the proofs

395 named statements are verified in Lean 4 (`lean/Axioms.lean`). Every theorem, proposition and corollary of `paper.pdf` has a verified counterpart, and so have the theorems of `further.pdf`, up to the points that the tables in these papers name. Such a proof needs no reading. What needs a reader is the wording: does the formal statement say what the text says? This page gives an order, with the places first where a wrong wording would do most harm.

| Order | Statement in the text | Formal statement | What to compare |
|---|---|---|---|
| 1 | The hidden win of a calibrated score, `main.pdf` | `hidden_win_circle` | The definitions of the AUROC, of a blend and of calibration in a group |
| 2 | The reversals, `main.pdf` | `invisible_reversal`, `ranking_law_upper_error` | Which blends the reversal hides from, and how the calibration error is measured |
| 3 | Dimension law and general kernels with a calibration error, `thm:dim` and `thm:kernelerror` in `further.tex` | `dimension_error_upper`, `dimension_error_lower`, `printed_error_upper`, `printed_error_lower` | The structure `SmoothField` with the condition that is printed, and `Spectrum` for the density of the kernel. The step to the condition that the proofs use, `IsField`, is `SmoothField.isField`. For the two named families of kernels see `exp_conditions` and `matern_conditions` |
| 4 | Limit of the best win in the random model, `thm:limit` in `further.tex` | `few_limit`, `all_limit`, `fewest_limit`, `limit_one`, `limit_equal`, `limit_exact`, `limit_small` | The definition `admissible` of the pairs of matrices, and `modelWin`. For correlated vectors `corr_limits` with `corrWin` |
| 5 | Smooth families, `prop:oneatom` in `further.tex` | `smooth_families`, `I_le_J`, `J_apart_one`, `J_apart_half`, `J_runs_one`, `J_runs_half`, `smooth_attained` | The structure `SmoothFamily`, which lists the conditions |
| 6 | Cells and general laws, `lem:adapt`, `lem:far`, `prop:adapt` and the remark after it in `further.tex` | `adaptive_cells`, `far_cell`, `matched_energy`, `matched_field`, `law_few_points` | The structure `Adapted` for the partition, `Matches` for equal moments, and the power of `l / max l dist`, which is the minimum in the text |

The printed proofs of the lower bounds in 3 and of `thm:limit`(a) in 4 are other ones than the formal proofs, and no independent reader has checked them. The same holds for `cor:shares`(b), the lower bound of `thm:main`, `prop:labelfree` and the upper bound of `thm:spread` in `paper.pdf`. If one of these printed proofs has a gap, the statement still stands, because the formal proof does not use it.

On paper only: the points that the tables name, the rest of `shifts.pdf` beyond its list of formal statements, and in `further.pdf` the sentence that the named kernels satisfy the smoothness condition in its printed form. Lean shows the condition that the proofs use directly for them. In `certificates.pdf` the inequalities are formal. The assumption on how the survey draws people is a condition and cannot be proved.

Each statement that can be tested numerically also has a script in `checks/` that tries to break it. If you find an error, please open an issue.
