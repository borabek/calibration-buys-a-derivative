# Reading guide for a checker of the proofs

317 named statements are verified in Lean and need no reading beyond their wording (`lean/Axioms.lean`, and the appendix "What is machine-checked" of `paper.pdf`). No independent reader has checked the rest. This page lists what is on paper only, in the order in which an error would do most harm.

| Order | Statement in `paper.pdf` | Label in `paper.tex` | Where to look first | What depends on it |
|---|---|---|---|---|
| 1 | Dimension; calibration error for general kernels | `thm:dim`, `thm:kernelerror`, `prop:adapt` | Corrections of the bumps by a finite Taylor step; the lower bound for true reversals | Table 1, line on vectors. The law `thm:kernel` itself is formal in both directions, and so is `thm:main` |
| 2 | Smooth families, with overlaps | `prop:oneatom` | The random shifts: independence at places where two inner values meet, and the set of places where they lie in one block | Support for the conjecture only |
| 3 | Limit of the best win in the random model | `thm:limit` | The density of the two matrices, and the second moment of the number of good tuples | The sharp number of groups. The order of that number, `thm:directions`, is formal |
| 4 | Ties and average precision for other smoothness, computation | `thm:ties`, `thm:univ`(b) and (c) in general form, `thm:approx` | Each is separate | Little else |

In `certificates.pdf` the inequalities are formal. The assumption on how the survey draws people is a condition and cannot be proved.

What was done instead of an independent reader so far. On 24 December 2026 the proofs then on paper were derived a second time, step by step and with all constants. No error was found. The proof of `prop:oneatom` was extended to overlaps after that; the new part was derived twice. The general form of `thm:kernelerror` was added later. It was gone through once more after it was written, not derived a second time, so it deserves the most care. Each statement above that can be tested numerically has a script in `checks/` that tries to break it. On 26 December 2026 most of the statements that this page used to list became formal, among them `thm:main`, `thm:rare`, `thm:const`(c), `cor:shares`(b) and `thm:directions`. For `cor:shares`(b), the lower bound of `thm:main` and `prop:labelfree` the formal proof is another one than the printed one, so the printed one has only been gone through. The upper bound of `thm:spread` is formal by another proof than the one printed, so the printed one also has only been gone through. All of this is weaker than an independent reader. If you find an error, the formal part does not depend on it.
