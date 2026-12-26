import BlendAudit.CalibrationError

/-!
# Continuous measures of calibration do not buy the derivative

A score is moved into a short window `[c - δ, c + δ]` by an increasing affine map. The order of the
people does not change, so neither does the AUROC on any blend. If every group has outcome rate
`c`, the constant `c` is calibrated in every group and lies within `δ` of the moved score for every
person. So the distance to calibration is at most `δ`, and the smooth calibration error, the
largest correlation of the error with a `1`-Lipschitz test function bounded by `1`, is at most
`2 δ`. Applied to the exact reversal for uncalibrated scores, this gives a reversal of size
`1 / (4 k)` that no blend of at most `k` groups sees, for every `δ > 0`.
-/

open Finset

namespace BlendAudit

namespace Score
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- The score moved into `[c - δ, c + δ]` by `x ↦ c - δ + 2 δ x`. -/
def squeeze (M : Score ι S) (c δ : ℝ) (h0 : δ ≤ c) (h1 : c + δ ≤ 1) (hδ : 0 ≤ δ) : Score ι S where
  x s := c - δ + 2 * δ * M.x s
  pos := M.pos
  neg := M.neg
  x_nonneg s := by have := M.x_nonneg s; nlinarith
  x_le_one s := by have := M.x_le_one s; nlinarith
  pos_nonneg := M.pos_nonneg
  neg_nonneg := M.neg_nonneg
  mass := M.mass

lemma credit_affine {a b m : ℝ} (hm : 0 < m) (q : ℝ) : credit (q + m * a) (q + m * b) = credit a b := by
  unfold credit
  have e1 : (q + m * b < q + m * a) ↔ b < a := by
    constructor
    · intro h; by_contra h'; nlinarith [not_lt.mp h']
    · intro h; nlinarith
  have e2 : (q + m * a = q + m * b) ↔ a = b := by
    constructor
    · intro h; have : m * (a - b) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    · intro h; rw [h]
  simp only [e1, e2]

variable (M : Score ι S) {c δ : ℝ} (h0 : δ ≤ c) (h1 : c + δ ≤ 1) (hδ : 0 < δ)

/-- The AUROC does not change on any blend. -/
theorem auroc_squeeze (w : ι → ℝ) : (M.squeeze c δ h0 h1 hδ.le).auroc w = M.auroc w := by
  have hm : (0:ℝ) < 2 * δ := by positivity
  simp only [auroc, prev, squeeze, credit_affine hm]

omit [Fintype ι] in
/-- Every person is within `δ` of the constant `c`. -/
lemma squeeze_near (s : S) : |(M.squeeze c δ h0 h1 hδ.le).x s - c| ≤ δ := by
  simp only [squeeze]
  have := M.x_nonneg s; have := M.x_le_one s
  rw [abs_le]; constructor <;> nlinarith

/-- **Distance to calibration.** The constant `c` is calibrated in every group of rate `c`, and the
mean distance of the moved score from it is at most `δ`. -/
theorem squeeze_distance (g : ι) :
    ∑ s, M.β g s * |(M.squeeze c δ h0 h1 hδ.le).x s - c| ≤ δ := by
  calc ∑ s, M.β g s * |(M.squeeze c δ h0 h1 hδ.le).x s - c| ≤ ∑ s, M.β g s * δ :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (M.squeeze_near h0 h1 hδ s) (M.β_nonneg g s)
    _ = δ := by rw [← sum_mul]; simp [β, M.mass g]

/-- **Smooth calibration error.** If the group has rate `c`, the error of the moved score has
correlation at most `2 δ` with every `1`-Lipschitz test function bounded by `1`. -/
theorem squeeze_smooth (g : ι) (hc : ∑ s, M.pos g s = c) (f : ℝ → ℝ)
    (hf : ∀ u v, |f u - f v| ≤ |u - v|) (hb : ∀ u, |f u| ≤ 1) :
    |∑ s, (M.pos g s - (M.squeeze c δ h0 h1 hδ.le).x s * M.β g s) *
        f ((M.squeeze c δ h0 h1 hδ.le).x s)| ≤ 2 * δ := by
  set y := (M.squeeze c δ h0 h1 hδ.le).x
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have split : ∑ s, (M.pos g s - y s * M.β g s) * f (y s) =
      ∑ s, (M.pos g s - c * M.β g s) * (f (y s) - f c) +
        ∑ s, (c - y s) * M.β g s * f (y s) := by
    have z : ∑ s, (M.pos g s - c * M.β g s) * f c = 0 := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum]
      simp [β, M.mass g, hc]
    have e : ∀ s, (M.pos g s - y s * M.β g s) * f (y s) =
        (M.pos g s - c * M.β g s) * (f (y s) - f c) + (c - y s) * M.β g s * f (y s) +
          (M.pos g s - c * M.β g s) * f c := fun s => by ring
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_add_distrib, z, add_zero]
  have t1 : |∑ s, (M.pos g s - c * M.β g s) * (f (y s) - f c)| ≤ δ := by
    calc _ ≤ ∑ s, |(M.pos g s - c * M.β g s) * (f (y s) - f c)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, M.β g s * δ := sum_le_sum fun s _ => by
          rw [abs_mul]
          have p0 := M.pos_nonneg g s; have n0 := M.neg_nonneg g s
          have e1 : |M.pos g s - c * M.β g s| ≤ M.β g s := by
            rw [abs_le]; simp only [β]; constructor <;> nlinarith
          have e2 : |f (y s) - f c| ≤ δ := (hf _ _).trans (M.squeeze_near h0 h1 hδ s)
          exact mul_le_mul e1 e2 (abs_nonneg _) (M.β_nonneg g s)
      _ = δ := by rw [← sum_mul]; simp [β, M.mass g]
  have t2 : |∑ s, (c - y s) * M.β g s * f (y s)| ≤ δ := by
    calc _ ≤ ∑ s, |(c - y s) * M.β g s * f (y s)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, M.β g s * δ := sum_le_sum fun s _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (M.β_nonneg g s), abs_sub_comm]
          have e1 := M.squeeze_near h0 h1 hδ s
          have e2 := hb (y s)
          have := M.β_nonneg g s
          calc |y s - c| * M.β g s * |f (y s)| ≤ δ * M.β g s * 1 := by
                apply mul_le_mul (mul_le_mul_of_nonneg_right e1 this) e2 (abs_nonneg _)
                positivity
            _ = M.β g s * δ := by ring
      _ = δ := by rw [← sum_mul]; simp [β, M.mass g]
  rw [split]
  calc _ ≤ |∑ s, (M.pos g s - c * M.β g s) * (f (y s) - f c)| +
        |∑ s, (c - y s) * M.β g s * f (y s)| := abs_add_le _ _
    _ ≤ 2 * δ := by linarith

end Score

/-- **Continuous measures of calibration do not buy the derivative.** For every `k ≥ 1` and every
`δ ∈ (0, 1/2]` there are `2 k` groups with outcome rate `1/2` and two scores that lie within `δ` of
the calibrated constant `1/2` for every person, so that their distance to calibration is at most `δ`
and their smooth calibration error at most `2 δ` in every group. Still `B` wins on no blend of at
most `k` groups and wins by `1 / (4 k)` on the uniform blend, the order of scores without any
calibration. -/
theorem continuous_measures_fail (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (A : Score (Fin (2 * k)) S)
      (B : Score (Fin (2 * k)) T),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      (∀ s, |A.x s - 1 / 2| ≤ δ) ∧ (∀ s, |B.x s - 1 / 2| ≤ δ) ∧
      (∀ g, ∑ s, A.β g s * |A.x s - 1 / 2| ≤ δ) ∧ (∀ g, ∑ s, B.β g s * |B.x s - 1 / 2| ≤ δ) ∧
      (∀ g (f : ℝ → ℝ), (∀ u v, |f u - f v| ≤ |u - v|) → (∀ u, |f u| ≤ 1) →
        |∑ s, (A.pos g s - A.x s * A.β g s) * f (A.x s)| ≤ 2 * δ ∧
        |∑ s, (B.pos g s - B.x s * B.β g s) * f (B.x s)| ≤ 2 * δ) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ B.auroc w - A.auroc w = 1 / (4 * k) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨A, B, h1, h2, -, -, h5⟩ := calibration_error_reversal k hk (1 / 2) 1 (by norm_num)
    (by norm_num) one_pos le_rfl
  have hmin : min 1 (1 / (2 * (1 / 2 : ℝ))) = 1 := by norm_num
  rw [hmin] at h5
  have a0 : δ ≤ 1 / 2 := hδ1
  have a1 : (1 / 2 : ℝ) + δ ≤ 1 := by linarith
  refine ⟨_, _, inferInstance, inferInstance, A.squeeze (1 / 2) δ a0 a1 hδ.le,
    B.squeeze (1 / 2) δ a0 a1 hδ.le, h1, h2, A.squeeze_near a0 a1 hδ, B.squeeze_near a0 a1 hδ,
    A.squeeze_distance a0 a1 hδ, B.squeeze_distance a0 a1 hδ,
    fun g f hf hb => ⟨A.squeeze_smooth a0 a1 hδ g (h1 g) f hf hb,
      B.squeeze_smooth a0 a1 hδ g (h2 g) f hf hb⟩, fun v hv hc => ?_, ?_⟩
  · rw [Score.auroc_squeeze A a0 a1 hδ, Score.auroc_squeeze B a0 a1 hδ]
    have k0 := h5 v hv
    have k1 := one_le_card_mul_sq v hv
    have k2 : ((supp v).card : ℝ) ≤ k := by exact_mod_cast hc
    have k3 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have k4 : 1 ≤ (k : ℝ) * ∑ i, v i ^ 2 := k1.trans (mul_le_mul_of_nonneg_right k2 k3)
    have k5 : 1 / (k : ℝ) ≤ ∑ i, v i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
    linarith
  · have hw : IsBlend (fun _ : Fin (2 * k) => 1 / ((2 * k : ℕ) : ℝ)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    refine ⟨_, hw, ?_⟩
    rw [Score.auroc_squeeze A a0 a1 hδ, Score.auroc_squeeze B a0 a1 hδ, h5 _ hw]
    have e : ∑ _i : Fin (2 * k), (1 / ((2 * k : ℕ) : ℝ)) ^ 2 = 1 / (2 * (k:ℝ)) := by
      simp; field_simp
    rw [e]; field_simp; ring

/-- **Calibration on every blend is calibration in every group.** The calibration error of a blend
is at most the largest calibration error of its groups, and a blend of perfectly calibrated groups
is perfectly calibrated. -/
theorem blend_calErr {ι S : Type*} [Fintype ι] [Fintype S] (M : Score ι S) {w : ι → ℝ}
    (hw : IsBlend w) {ε : ℝ} (h : ∀ g, M.calErr g ≤ ε) : ∑ s, |mix M.err w s| ≤ ε :=
  M.sum_err hw h

end BlendAudit
