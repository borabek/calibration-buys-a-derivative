import BlendAudit.Reversal

/-!
# A more informative calibrated score never loses

If two scores are calibrated in every group, and in every group `A` is more spread out than `B`
in the convex order, then `A` is at least as good as `B` in AUROC on every blend. Checking single
groups is then enough. A ranking of calibrated scores can reverse only where this order fails.
-/

open Finset

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

namespace Model

/-- Mean distance of the scores of a group from `t`. -/
def spread (M : Model ι S) (g : ι) (t : ℝ) : ℝ := ∑ s, M.β g s * |M.x s - t|

lemma gini_eq (M : Model ι S) (w : ι → ℝ) :
    M.gini w = ∑ g, ∑ h, w g * w h * ∑ s, M.β g s * M.spread h (M.x s) := by
  have e : ∀ s t, |M.x s - M.x t| * M.βw w s * M.βw w t =
      ∑ g, ∑ h, w g * w h * (M.β g s * (M.β h t * |M.x t - M.x s|)) := fun s t => by
    rw [mul_assoc]
    simp only [βw, sum_mul_sum]
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun h _ => by rw [abs_sub_comm (M.x t)]; ring
  simp only [gini, e, spread, mul_sum]
  calc _ = ∑ s, ∑ g, ∑ t, ∑ h, w g * w h * (M.β g s * (M.β h t * |M.x t - M.x s|)) :=
        sum_congr rfl fun s _ => sum_comm
    _ = ∑ g, ∑ s, ∑ t, ∑ h, w g * w h * (M.β g s * (M.β h t * |M.x t - M.x s|)) := sum_comm
    _ = ∑ g, ∑ s, ∑ h, ∑ t, w g * w h * (M.β g s * (M.β h t * |M.x t - M.x s|)) :=
        sum_congr rfl fun g _ => sum_congr rfl fun s _ => sum_comm
    _ = _ := sum_congr rfl fun g _ => sum_comm

end Model

/-- **A more informative calibrated score never loses**, on any blend of any number of groups. -/
theorem informative_never_loses (A : Model ι S) (B : Model ι T)
    (hp : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (h : ∀ g t, B.spread g t ≤ A.spread g t)
    {w : ι → ℝ} (hw : IsBlend w) (h0 : 0 < A.prev w) (h1 : A.prev w < 1) :
    B.auroc w ≤ A.auroc w := by
  have hprev : B.prev w = A.prev w := by simp only [Model.prev, hp]
  have cross : ∀ g h', ∑ t, B.β g t * B.spread h' (B.x t) ≤ ∑ s, A.β g s * A.spread h' (A.x s) :=
    fun g h' => by
    calc ∑ t, B.β g t * B.spread h' (B.x t)
        ≤ ∑ t, B.β g t * A.spread h' (B.x t) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h h' _) (B.β_nonneg g t)
      _ = ∑ s, A.β h' s * B.spread g (A.x s) := by
          simp only [Model.spread, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by
            rw [abs_sub_comm]; ring
      _ ≤ ∑ s, A.β h' s * A.spread g (A.x s) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h g _) (A.β_nonneg h' s)
      _ = ∑ s, A.β g s * A.spread h' (A.x s) := by
          simp only [Model.spread, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by
            rw [abs_sub_comm]; ring
  have hg : B.gini w ≤ A.gini w := by
    rw [B.gini_eq, A.gini_eq]
    exact sum_le_sum fun g _ => sum_le_sum fun h' _ =>
      mul_le_mul_of_nonneg_left (cross g h') (mul_nonneg (hw.1 g) (hw.1 h'))
  have hd : 0 < 4 * (A.prev w * (1 - A.prev w)) := by
    have := mul_pos h0 (sub_pos.mpr h1); linarith
  rw [A.auroc_gini hw h0 h1, B.auroc_gini hw (hprev ▸ h0) (hprev ▸ h1), hprev]
  have := div_le_div_of_nonneg_right hg hd.le
  linarith

end BlendAudit
