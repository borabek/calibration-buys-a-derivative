import BlendAudit.FewDirections
import BlendAudit.VisitsDraw

/-!
# The best single group

The win is `‖a_v‖² - ‖b_v‖²` for blended vectors. Let `g` be the group with the longest `a_g`. No blend beats group `g` by more than `‖b_g‖²`.
The group `g` is chosen without looking at `b`. So if the vectors `b` are shuffled among the groups, the mean of this bound is the mean of all `‖b_h‖²`, whatever the vectors `a` are.
-/

open Finset

namespace BlendAudit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma blendVec_norm_le (a : ι → H) {v : ι → ℝ} (hv : IsBlend v) {c : ℝ} (h : ∀ g, ‖a g‖ ≤ c) : ‖blendVec a v‖ ≤ c := by
  calc ‖blendVec a v‖ ≤ ∑ g, ‖v g • a g‖ := norm_sum_le _ _
    _ = ∑ g, v g * ‖a g‖ := sum_congr rfl fun g _ => by rw [norm_smul, Real.norm_of_nonneg (hv.1 g)]
    _ ≤ ∑ g, v g * c := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (hv.1 g)
    _ = c := by rw [← sum_mul, hv.2, one_mul]

/-- **The best single group.** -/
theorem best_single (a b : ι → H) (g : ι) (hg : ∀ h, ‖a h‖ ≤ ‖a g‖) (v : ι → ℝ) (hv : IsBlend v) :
    ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 ≤ (‖a g‖ ^ 2 - ‖b g‖ ^ 2) + ‖b g‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (blendVec_norm_le a hv hg) 2
  nlinarith [sq_nonneg ‖blendVec b v‖]

/-- **Shuffled groups.** One group `g` works for every assignment of the vectors `b`, and the bound has the mean of a random group. -/
theorem best_single_shuffled [DecidableEq ι] [Nonempty ι] (a b : ι → H) :
    ∃ g, (∀ (π : Equiv.Perm ι) (v : ι → ℝ), IsBlend v →
        ‖blendVec a v‖ ^ 2 - ‖blendVec (b ∘ π) v‖ ^ 2 ≤ (‖a g‖ ^ 2 - ‖b (π g)‖ ^ 2) + ‖b (π g)‖ ^ 2) ∧
      (∑ π : Equiv.Perm ι, ‖b (π g)‖ ^ 2) / Fintype.card (Equiv.Perm ι) = (∑ h, ‖b h‖ ^ 2) / Fintype.card ι := by
  obtain ⟨g, -, hg⟩ := exists_max_image univ (fun h => ‖a h‖) univ_nonempty
  refine ⟨g, fun π v hv => best_single a (b ∘ π) g (fun h => hg h (mem_univ h)) v hv, ?_⟩
  have same : ∀ h, ∑ π : Equiv.Perm ι, ‖b (π h)‖ ^ 2 = ∑ π : Equiv.Perm ι, ‖b (π g)‖ ^ 2 := fun h => by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap g h)) _ _ fun π => ?_
    simp
  have all : ∑ h, ∑ π : Equiv.Perm ι, ‖b (π h)‖ ^ 2 = Fintype.card (Equiv.Perm ι) * ∑ h, ‖b h‖ ^ 2 := by
    rw [sum_comm, sum_congr rfl fun π _ => Equiv.sum_comp π fun h => ‖b h‖ ^ 2]; simp
  rw [sum_congr rfl fun h _ => same h] at all
  simp only [sum_const, card_univ, nsmul_eq_mul] at all
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have p0 : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_div_iff p0 n0]; linarith

/-- One more draw from `w` keeps the mean vector and adds the spread. -/
lemma nudge_mean {w : ι → ℝ} (hw : IsBlend w) (c : ι → H) (x : ι → ℝ) (t : ℝ) : ∑ g, w g * ‖blendVec c (nudge w x t g)‖ ^ 2 = ‖blendVec c x‖ ^ 2 + t ^ 2 * ∑ g, w g * ‖c g - blendVec c w‖ ^ 2 := by
  have e : ∀ g, blendVec c (nudge w x t g) = blendVec c x + t • (c g - blendVec c w) := fun g => by
    classical
    have : ∀ h, nudge w x t g h • c h = x h • c h + (t • (if h = g then c h else 0) - t • (w h • c h)) := fun h => by
      simp only [nudge]; split_ifs <;> module
    simp only [blendVec, this, sum_add_distrib, sum_sub_distrib, ← smul_sum, sum_ite_eq', mem_univ, if_true, smul_sub]
  have z : ∑ g, w g * inner ℝ (blendVec c x) (c g - blendVec c w) = 0 := by
    have : ∑ g, w g • (c g - blendVec c w) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw.2, one_smul]; simp [blendVec]
    calc _ = inner ℝ (blendVec c x) (∑ g, w g • (c g - blendVec c w)) := by rw [inner_sum]; exact sum_congr rfl fun g _ => by rw [inner_smul_right]
      _ = 0 := by rw [this, inner_zero_right]
  have p : ∀ g, w g * ‖blendVec c (nudge w x t g)‖ ^ 2 = w g * ‖blendVec c x‖ ^ 2 + 2 * t * (w g * inner ℝ (blendVec c x) (c g - blendVec c w)) + t ^ 2 * (w g * ‖c g - blendVec c w‖ ^ 2) := fun g => by
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp only [p, sum_add_distrib, ← mul_sum, ← sum_mul, hw.2, z]; ring

/-- **Many groups cannot help much.** Some blend of at most `k` groups loses at most `r² / k`, if all `b_g` are within `r` of the origin. -/
theorem drawn_blend_loss (a b : ι → H) {r : ℝ} (hb : ∀ g, ‖b g‖ ≤ r) {k : ℕ} (hk : 1 ≤ k) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ ‖blendVec a w‖ ^ 2 - ‖blendVec b w‖ ^ 2 - r ^ 2 / k ≤ ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 := by
  have mean := fun c x t => nudge_mean (H := H) hw c x t
  have small : ∑ g, w g * ‖b g - blendVec b w‖ ^ 2 ≤ r ^ 2 := by
    have m := mean b 0 1
    have z : blendVec b (0 : ι → ℝ) = 0 := by simp [blendVec]
    have q : ∀ g, ‖b g - blendVec b w‖ ^ 2 = ‖b g‖ ^ 2 - 2 * inner ℝ (b g) (blendVec b w) + ‖blendVec b w‖ ^ 2 := fun g => norm_sub_sq_real _ _
    have i : ∑ g, w g * inner ℝ (b g) (blendVec b w) = ‖blendVec b w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; conv_rhs => rw [blendVec, sum_inner]
      exact sum_congr rfl fun g _ => by rw [real_inner_smul_left]; rfl
    have s : ∑ g, w g * ‖b g‖ ^ 2 ≤ r ^ 2 := by
      calc _ ≤ ∑ g, w g * r ^ 2 := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb g) 2) (hw.1 g)
        _ = r ^ 2 := by rw [← sum_mul, hw.2, one_mul]
    have e : ∑ g, w g * ‖b g - blendVec b w‖ ^ 2 = ∑ g, w g * ‖b g‖ ^ 2 - ‖blendVec b w‖ ^ 2 := by
      have : ∀ g, w g * ‖b g - blendVec b w‖ ^ 2 = w g * ‖b g‖ ^ 2 - 2 * (w g * inner ℝ (b g) (blendVec b w)) + w g * ‖blendVec b w‖ ^ 2 := fun g => by rw [q]; ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, i, hw.2]; ring
    rw [e]; nlinarith [sq_nonneg ‖blendVec b w‖]
  obtain ⟨v, hv, hc, h⟩ := draw_blend hw (fun v => ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2) (V := r ^ 2) (fun x t => by
    have : ∑ g, w g * (‖blendVec a (nudge w x t g)‖ ^ 2 - ‖blendVec b (nudge w x t g)‖ ^ 2) = ∑ g, w g * ‖blendVec a (nudge w x t g)‖ ^ 2 - ∑ g, w g * ‖blendVec b (nudge w x t g)‖ ^ 2 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
    simp only [this, mean]
    have n : 0 ≤ ∑ g, w g * ‖a g - blendVec a w‖ ^ 2 := sum_nonneg fun g _ => mul_nonneg (hw.1 g) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left small (sq_nonneg t), mul_nonneg (sq_nonneg t) n]) hk
  exact ⟨v, hv, hc, h⟩

end BlendAudit
