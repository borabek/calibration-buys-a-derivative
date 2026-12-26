import BlendAudit.BestSingle

/-!
# Private variation

Why few groups can be enough, for given data and without a random model. The win of a blend is a convex function minus `‖y_v - y_u‖²`.
If every single group falls short of the win of the blend `u` by at least its own `‖y_g - y_u‖²`, no blend wins by more.
-/

open Finset

namespace BlendAudit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Private variation.** `q` plus the squared distance of `y_v` from a fixed vector is convex on blends. Then `q` is at most the largest value of that sum at a group. -/
theorem private_variation (q : (ι → ℝ) → ℝ) (y : ι → H) (c : H) (t : ℝ) (single : ι → ℝ)
    (hconv : ∀ v, IsBlend v → q v + ‖blendVec y v - c‖ ^ 2 ≤ ∑ g, v g * (single g + ‖y g - c‖ ^ 2))
    (hg : ∀ g, single g + ‖y g - c‖ ^ 2 ≤ t) {v : ι → ℝ} (hv : IsBlend v) : q v ≤ t := by
  have h1 := hconv v hv
  have h2 : ∑ g, v g * (single g + ‖y g - c‖ ^ 2) ≤ ∑ g, v g * t := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hg g) (hv.1 g)
  rw [← sum_mul, hv.2, one_mul] at h2
  nlinarith [sq_nonneg ‖blendVec y v - c‖]

/-- The form of the application: a linear part, a convex square and a concave square. -/
theorem private_variation_square (l : ι → ℝ) (x y : ι → H) (c : H) (t : ℝ)
    (hg : ∀ g, l g + ‖x g‖ ^ 2 - ‖y g‖ ^ 2 + ‖y g - c‖ ^ 2 ≤ t) {v : ι → ℝ} (hv : IsBlend v) :
    ∑ g, v g * l g + ‖blendVec x v‖ ^ 2 - ‖blendVec y v‖ ^ 2 ≤ t := by
  have hx : ‖blendVec x v‖ ^ 2 ≤ ∑ g, v g * ‖x g‖ ^ 2 := by
    have h := (convexOn_univ_norm (E := H)).pow (fun _ _ => norm_nonneg _) 2
    simpa [blendVec, smul_eq_mul] using h.map_sum_le (t := univ) (w := v) (p := x) (fun g _ => hv.1 g) hv.2 (fun _ _ => Set.mem_univ _)
  have hy : ∀ z : H, ‖z - c‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z c + ‖c‖ ^ 2 := fun z => norm_sub_sq_real z c
  have hin : inner ℝ (blendVec y v) c = ∑ g, v g * inner ℝ (y g) c := by
    simp [blendVec, sum_inner, inner_smul_left]
  have h2 : ∑ g, v g * (l g + ‖x g‖ ^ 2 - 2 * inner ℝ (y g) c + ‖c‖ ^ 2) ≤ ∑ g, v g * t :=
    sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by have := hg g; rw [hy] at this; linarith) (hv.1 g)
  rw [← sum_mul, hv.2, one_mul] at h2
  have h3 : ∑ g, v g * (l g + ‖x g‖ ^ 2 - 2 * inner ℝ (y g) c + ‖c‖ ^ 2)
      = ∑ g, v g * l g + ∑ g, v g * ‖x g‖ ^ 2 - 2 * ∑ g, v g * inner ℝ (y g) c + ‖c‖ ^ 2 := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [← sum_mul, hv.2, one_mul]; congr 2; exact sum_congr rfl fun g _ => by ring
  have h4 := hy (blendVec y v); rw [hin] at h4
  nlinarith [sq_nonneg ‖blendVec y v - c‖]

end BlendAudit
