import BlendAudit.PrivateVariation

/-!
# What blending can add

With equal outcome rates the win of a blend of calibrated scores is, up to a constant factor, `‖a_v‖² - ‖b_v‖²`. So a blend beats the mean of its own groups by exactly the spread of the laws of B minus the spread
of the laws of A, and this is at most twice the product of the spread of B and the spread of the difference `a - b`.
-/

open Finset

namespace BlendAudit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- mean square distance of the groups from their blend -/
noncomputable def groupSpread (y : ι → H) (v : ι → ℝ) : ℝ := ∑ g, v g * ‖y g - blendVec y v‖ ^ 2

theorem groupSpread_eq (y : ι → H) {v : ι → ℝ} (hv : IsBlend v) : groupSpread y v = ∑ g, v g * ‖y g‖ ^ 2 - ‖blendVec y v‖ ^ 2 := by
  have hin : inner ℝ (blendVec y v) (blendVec y v) = ∑ g, v g * inner ℝ (y g) (blendVec y v) := by
    conv_lhs => rw [show blendVec y v = ∑ g, v g • y g from rfl]
    rw [sum_inner]; exact sum_congr rfl fun g _ => by rw [real_inner_smul_left]; rfl
  rw [real_inner_self_eq_norm_sq] at hin
  have : groupSpread y v = ∑ g, v g * ‖y g‖ ^ 2 - 2 * ∑ g, v g * inner ℝ (y g) (blendVec y v) + (∑ g, v g) * ‖blendVec y v‖ ^ 2 := by
    rw [groupSpread, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by rw [norm_sub_sq_real]; ring
  rw [this, ← hin, hv.2]; ring

/-- **Blending gains the difference of two spreads.** -/
theorem blend_gain (a b : ι → H) {v : ι → ℝ} (hv : IsBlend v) :
    ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 = ∑ g, v g * (‖a g‖ ^ 2 - ‖b g‖ ^ 2) + (groupSpread b v - groupSpread a v) := by
  rw [groupSpread_eq a hv, groupSpread_eq b hv]; simp only [mul_sub, sum_sub_distrib]; ring

/-- **At most the product.** The gain is at most `2 s t - t²`, where `s²` is the spread of B and `t²` the spread of the difference of the two scores. -/
theorem blend_gain_le (a b : ι → H) {v : ι → ℝ} (hv : IsBlend v) :
    groupSpread b v - groupSpread a v ≤ 2 * Real.sqrt (groupSpread b v) * Real.sqrt (groupSpread (fun g => a g - b g) v) - groupSpread (fun g => a g - b g) v := by
  set x : ι → H := fun g => b g - blendVec b v
  set z : ι → H := fun g => (a g - b g) - blendVec (fun g => a g - b g) v
  have ed : blendVec (fun g => a g - b g) v = blendVec a v - blendVec b v := by simp only [blendVec, smul_sub, sum_sub_distrib]
  have ea : ∀ g, a g - blendVec a v = x g + z g := fun g => by simp only [x, z, ed]; abel
  have e1 : groupSpread a v = groupSpread b v + 2 * ∑ g, v g * inner ℝ (x g) (z g) + groupSpread (fun g => a g - b g) v := by
    simp only [groupSpread, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by rw [ea g, norm_add_sq_real]; ring
  have cs : (∑ g, v g * inner ℝ (x g) (z g)) ^ 2 ≤ groupSpread b v * groupSpread (fun g => a g - b g) v := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun g _ => mul_nonneg (hv.1 g) (sq_nonneg _)) (fun g _ => mul_nonneg (hv.1 g) (sq_nonneg _)) fun g _ => ?_
    have h := abs_real_inner_le_norm (x g) (z g)
    have h2 : inner ℝ (x g) (z g) ^ 2 ≤ (‖x g‖ * ‖z g‖) ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    calc (v g * inner ℝ (x g) (z g)) ^ 2 = v g ^ 2 * inner ℝ (x g) (z g) ^ 2 := by ring
      _ ≤ v g ^ 2 * (‖x g‖ * ‖z g‖) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have s0 : 0 ≤ groupSpread b v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sq_nonneg _)
  have h := Real.abs_le_sqrt cs
  rw [Real.sqrt_mul s0] at h
  have := (abs_le.mp h).1
  rw [e1]; nlinarith

end BlendAudit
