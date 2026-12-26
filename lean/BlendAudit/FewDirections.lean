import BlendAudit.SharpUpper

/-!
# Few directions need few groups

The win of `B` is the square of the length of a blended vector of `A` minus the same for `B`. If the vectors of `B` vary between groups in `m` directions only, some best blend uses at most `m + 1` groups.
For `m = 1` a pair is always best.
-/

open Finset

namespace BlendAudit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The blended vector. -/
def blendVec (a : ι → H) (v : ι → ℝ) : H := ∑ g, v g • a g

lemma blendVec_comb (a : ι → H) (x y : ι → ℝ) (s t : ℝ) : blendVec a (s • x + t • y) = s • blendVec a x + t • blendVec a y := by
  simp only [blendVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib, smul_sum]

/-- **Few directions.** -/
theorem few_directions (a b : ι → H) (m : ℕ) (b₀ : H) (e : Fin m → H) (c : Fin m → ι → ℝ) (hb : ∀ g, b g = b₀ + ∑ j, c j g • e j) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 1 ∧ ‖blendVec a w‖ ^ 2 - ‖blendVec b w‖ ^ 2 ≤ ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 := by
  have form : ∀ v, IsBlend v → blendVec b v = b₀ + ∑ j, (∑ g, v g * c j g) • e j := fun v hv => by
    simp only [blendVec, hb, smul_add, sum_add_distrib, ← sum_smul, hv.2, one_smul, smul_sum, smul_smul]
    rw [sum_comm]; simp only [sum_smul]
  have hG : ConvexOn ℝ Set.univ fun v : ι → ℝ => ‖blendVec a v‖ ^ 2 := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    rw [blendVec_comb]
    have n := norm_add_le (s • blendVec a x) (t • blendVec a y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at n
    have q := pow_le_pow_left₀ (norm_nonneg _) n 2
    obtain rfl : t = 1 - s := by linarith
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖blendVec a x‖ - ‖blendVec a y‖))]
  obtain ⟨v, hv, hc, row, h⟩ := exists_sparse_rows' c _ hG w hw
  refine ⟨v, hv, by simpa using hc, ?_⟩
  have : blendVec b v = blendVec b w := by rw [form v hv, form w hw]; simp only [row]
  rw [this]; simpa using h

end BlendAudit
