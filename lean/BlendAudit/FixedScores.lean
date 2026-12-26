import Mathlib

/-!
# Scores that are not updated

Everybody is seen at the first visit, an event ends the follow-up, and the event rate at visit `j` among people with score `s` is `h j * s`.
Two calibrated scores of this kind show the same event rates, and then their first moments agree.
-/

open Finset Polynomial

namespace BlendAudit

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Mean of a polynomial of the score. -/
noncomputable def meanOf (b x : S → ℝ) (p : ℝ[X]) : ℝ := ∑ s, b s * p.eval (x s)

/-- Share of people with score `X` who are still seen at visit `j`. -/
noncomputable def stay (h : ℕ → ℝ) (j : ℕ) : ℝ[X] := ∏ i ∈ range j, (1 - C (h i) * X)

lemma meanOf_sub (b x : S → ℝ) (p q : ℝ[X]) : meanOf b x (p - q) = meanOf b x p - meanOf b x q := by simp [meanOf, mul_sub, sum_sub_distrib]
lemma meanOf_C_mul (b x : S → ℝ) (c : ℝ) (p : ℝ[X]) : meanOf b x (C c * p) = c * meanOf b x p := by simp only [meanOf, eval_mul, eval_C, mul_sum]; exact sum_congr rfl fun s _ => by ring

lemma meanOf_expand (b x : S → ℝ) (p : ℝ[X]) : meanOf b x p = ∑ i ∈ range (p.natDegree + 1), p.coeff i * ∑ s, b s * x s ^ i := by
  simp only [meanOf, eval_eq_sum_range, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring

lemma factor_degree {c : ℝ} (hc : c ≠ 0) : (1 - C c * X : ℝ[X]).natDegree = 1 := by
  have : (1 - C c * X : ℝ[X]) = C (-c) * X + C 1 := by simp; ring
  rw [this]; exact natDegree_linear (neg_ne_zero.2 hc)

lemma stay_degree {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (j : ℕ) : (stay h j).natDegree = j ∧ stay h j ≠ 0 := by
  have ne : ∀ i, (1 - C (h i) * X : ℝ[X]) ≠ 0 := fun i z => by have := factor_degree (hh i).ne'; rw [z] at this; simp at this
  exact ⟨by rw [stay, natDegree_prod _ _ fun i _ => ne i]; simp [factor_degree (hh _).ne'], prod_ne_zero_iff.2 fun i _ => ne i⟩

/-- **Fixed scores have the same moments.** The hypothesis says that the two event rates at each of the first `J` visits are the same number. -/
theorem fixed_scores (b x : S → ℝ) (b' x' : T → ℝ) (hb : ∑ s, b s = 1) (hb' : ∑ s, b' s = 1) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i) (J : ℕ)
    (seen : ∀ j < J, meanOf b x (stay h j) ≠ 0)
    (rate : ∀ j < J, h j * meanOf b x (X * stay h j) / meanOf b x (stay h j) = h j * meanOf b' x' (X * stay h j) / meanOf b' x' (stay h j)) :
    ∀ i ≤ J, ∑ s, b s * x s ^ i = ∑ s, b' s * x' s ^ i := by
  have next : ∀ j, stay h (j + 1) = stay h j - C (h j) * (X * stay h j) := fun j => by rw [stay, prod_range_succ, ← stay]; ring
  have both : ∀ j ≤ J, meanOf b x (stay h j) = meanOf b' x' (stay h j) ∧ ∀ i < j, meanOf b x (X * stay h i) = meanOf b' x' (X * stay h i) := fun j => by
    induction j with
    | zero => exact fun _ => ⟨by simp [meanOf, stay, hb, hb'], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ j ih =>
      intro hj
      obtain ⟨a, c⟩ := ih (by omega)
      have r := rate j hj
      rw [← a, div_left_inj' (seen j hj)] at r
      have e := mul_left_cancel₀ (hh j).ne' r
      refine ⟨by rw [next, meanOf_sub, meanOf_sub, meanOf_C_mul, meanOf_C_mul, a, e], fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | rfl
      · exact c i q
      · exact e
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · simp [hb, hb']
    · obtain ⟨d, z⟩ := stay_degree hh i
      have D : (X * stay h i).natDegree = i + 1 := by rw [natDegree_X_mul z, d]
      have e := (both J le_rfl).2 i (by omega)
      rw [meanOf_expand, meanOf_expand, D, sum_range_succ _ (i + 1), sum_range_succ _ (i + 1)] at e
      have low : ∑ n ∈ range (i + 1), (X * stay h i).coeff n * ∑ s, b s * x s ^ n = ∑ n ∈ range (i + 1), (X * stay h i).coeff n * ∑ s, b' s * x' s ^ n :=
        sum_congr rfl fun n hn => by have := mem_range.1 hn; rw [ih n this (by omega)]
      rw [low] at e
      have lead : (X * stay h i).coeff (i + 1) ≠ 0 := by rw [← D]; exact leadingCoeff_ne_zero.2 (mul_ne_zero X_ne_zero z)
      exact mul_left_cancel₀ lead (add_left_cancel e)

end BlendAudit
