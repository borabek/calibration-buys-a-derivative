import Mathlib

/-!
# The calibration identity on a finite set of scores

`β s` is the mass at score `x s`, and `r s` is the outcome rate among people with that score.
The score is calibrated when `r = x`.
-/

open Finset

namespace BlendAudit

variable {S : Type*} [Fintype S]

/-- **Calibration identity** for any odd kernel `φ`, with calibration error `r - x`. -/
theorem calibration_identity (x r β : S → ℝ) (φ : ℝ → ℝ) (hφ : ∀ t, φ (-t) = -φ t) :
    ∑ s, ∑ t, (r s * β s) * ((1 - r t) * β t) * φ (x s - x t) =
      (∑ s, ∑ t, (x s - x t) * φ (x s - x t) * β s * β t) / 2 +
        ∑ s, (r s - x s) * β s * ∑ t, φ (x s - x t) * β t := by
  have anti : ∀ f : S → S → ℝ, (∀ s t, f t s = -f s t) → ∑ s, ∑ t, f s t = 0 := by
    intro f hf
    have h : ∑ s, ∑ t, f s t = -∑ s, ∑ t, f s t := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun s _ => by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => hf s t
    linarith
  have odd : ∀ s t, φ (x t - x s) = -φ (x s - x t) := fun s t => by
    rw [← hφ]; congr 1; ring
  have h1 := anti (fun s t => r s * r t * β s * β t * φ (x s - x t)) fun s t => by
    simp only [odd s t]; ring
  have h2 := anti (fun s t => (x s + x t) * φ (x s - x t) * β s * β t) fun s t => by
    simp only [odd s t]; ring
  have e : ∑ s, ∑ t, (r s * β s) * ((1 - r t) * β t) * φ (x s - x t) =
      ∑ s, ∑ t, ((x s - x t) * φ (x s - x t) * β s * β t / 2
        + (r s - x s) * β s * (φ (x s - x t) * β t)
        - r s * r t * β s * β t * φ (x s - x t)
        + (x s + x t) * φ (x s - x t) * β s * β t / 2) :=
    sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have h2' : ∑ s, ∑ t, (x s + x t) * φ (x s - x t) * β s * β t / 2 = 0 := by
    simp only [← sum_div]
    rw [h2, zero_div]
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, sum_div, mul_sum]
  rw [h1, h2']
  ring

end BlendAudit
