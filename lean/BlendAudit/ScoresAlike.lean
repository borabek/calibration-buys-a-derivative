import BlendAudit.BestSingle

/-!
# Scores that vary alike

In every direction the pair of coordinates is a linear image of two independent variables: `a = √r (c x + s y)` and `b = x`, with `c² + s² = 1`.
One rotation of `(x, y)`, the same for all groups, removes the correlation `c` from the win of every blend. What is left is `p ‖X_v‖² - q ‖Y_v‖²`,
where `p` and `-q` are the eigenvalues of the covariance times `diag (1, -1)`.
That a rotation keeps two independent normal variables independent is proved in `AlikeNormal.lean`.
-/

open Finset

namespace BlendAudit

/-- the rotation -/
theorem alike_rotation {r c s p q : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hp : 0 < p) (hq : 0 < q)
    (h1 : q - p = 1 - r) (h2 : p * q = r * s ^ 2) :
    ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ p * C ^ 2 - q * S ^ 2 = r * c ^ 2 - 1 ∧ p * S ^ 2 - q * C ^ 2 = r * s ^ 2 ∧
      (p + q) * (C * S) = r * (c * s) := by
  have hpq : 0 < p + q := by positivity
  obtain rfl : r = 1 - q + p := by linarith
  have key : (q + (1 - q + p) * c ^ 2 - 1) * (p + 1 - (1 - q + p) * c ^ 2) = ((1 - q + p) * (c * s)) ^ 2 := by
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [hs] at h2; rw [mul_pow, mul_pow, hs]; linear_combination h2
  have sum : (q + (1 - q + p) * c ^ 2 - 1) + (p + 1 - (1 - q + p) * c ^ 2) = p + q := by ring
  set T := q + (1 - q + p) * c ^ 2 - 1 with hT
  set U := p + 1 - (1 - q + p) * c ^ 2 with hU
  set K := (1 - q + p) * (c * s) with hK
  have hT0 : 0 ≤ T := by
    by_contra h; push Not at h
    have : 0 < U := by linarith
    nlinarith [sq_nonneg K]
  have hs : (1 - q + p) * s ^ 2 = 1 - q + p - (1 - q + p) * c ^ 2 := by linear_combination (1 - q + p) * hcs
  rcases hT0.eq_or_lt with h | h
  · refine ⟨0, 1, by norm_num, ?_, ?_, ?_⟩
    · linarith
    · rw [hs]; linarith
    · have : K ^ 2 = 0 := by rw [← key, ← h, zero_mul]
      rw [pow_eq_zero_iff two_ne_zero] at this; rw [this]; ring
  · have hC : (√(T / (p + q))) ^ 2 = T / (p + q) := Real.sq_sqrt (by positivity)
    have hC0 : 0 < √(T / (p + q)) := Real.sqrt_pos.2 (by positivity)
    have hS : (K / ((p + q) * √(T / (p + q)))) ^ 2 = U / (p + q) := by
      rw [div_pow, ← key, mul_pow (p + q), hC]; field_simp
    refine ⟨√(T / (p + q)), K / ((p + q) * √(T / (p + q))), ?_, ?_, ?_, ?_⟩
    · rw [hC, hS, ← add_div, sum, div_self hpq.ne']
    · rw [hC, hS]; field_simp; rw [hT, hU]; ring
    · rw [hC, hS, hs]; field_simp; rw [hT, hU]; ring
    · field_simp

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma blendVec_two (x y : ι → H) (v : ι → ℝ) (α β : ℝ) :
    blendVec (fun g => α • x g + β • y g) v = α • blendVec x v + β • blendVec y v := by
  simp only [blendVec, smul_add, sum_add_distrib, smul_sum, smul_comm α, smul_comm β]

/-- **Scores that vary alike.** The same `C, S` serve all blends `v`, also those with signs. -/
theorem scores_alike {r c s p q : ℝ} (hr : 0 ≤ r) (hcs : c ^ 2 + s ^ 2 = 1) (hp : 0 < p) (hq : 0 < q)
    (h1 : q - p = 1 - r) (h2 : p * q = r * s ^ 2) :
    ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ ∀ (x y : ι → H) (v : ι → ℝ),
      ‖blendVec (fun g => √r • (c • x g + s • y g)) v‖ ^ 2 - ‖blendVec x v‖ ^ 2 =
        p * ‖blendVec (fun g => C • x g + S • y g) v‖ ^ 2 - q * ‖blendVec (fun g => (-S) • x g + C • y g) v‖ ^ 2 := by
  obtain ⟨C, S, h, e1, e2, e3⟩ := alike_rotation hcs hp hq h1 h2
  refine ⟨C, S, h, fun x y v => ?_⟩
  have ha : (fun g => √r • (c • x g + s • y g)) = fun g => (√r * c) • x g + (√r * s) • y g := by
    funext g; rw [smul_add, smul_smul, smul_smul]
  have expand : ∀ (α β : ℝ) (X Y : H), ‖α • X + β • Y‖ ^ 2 = α ^ 2 * ‖X‖ ^ 2 + 2 * (α * β) * inner ℝ X Y + β ^ 2 * ‖Y‖ ^ 2 := by
    intro α β X Y
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hr2 := Real.sq_sqrt hr
  rw [ha, blendVec_two, blendVec_two, blendVec_two, expand, expand, expand]
  linear_combination (c ^ 2 * ‖blendVec x v‖ ^ 2 + 2 * (c * s) * inner ℝ (blendVec x v) (blendVec y v) + s ^ 2 * ‖blendVec y v‖ ^ 2) * hr2
    - ‖blendVec x v‖ ^ 2 * e1 - ‖blendVec y v‖ ^ 2 * e2 - 2 * inner ℝ (blendVec x v) (blendVec y v) * e3

/-- the ratio `p / q` after the rotation -/
theorem alike_ratio {r s p q : ℝ} (hr : 0 < r) (hs : s ≠ 0) (hq : 0 < q) (h1 : q - p = 1 - r) (h2 : p * q = r * s ^ 2) :
    (1 - p / q) ^ 2 / (p / q) = (1 - r) ^ 2 / (r * s ^ 2) := by
  have hp : p ≠ 0 := by rintro rfl; have : 0 < r * s ^ 2 := by positivity
                        linarith
  rw [← h1, ← h2]; field_simp

end BlendAudit
