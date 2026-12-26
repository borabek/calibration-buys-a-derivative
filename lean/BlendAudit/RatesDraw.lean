import BlendAudit.VisitsDraw

/-!
# Any event rates: drawing groups

What a draw of `k` groups loses at a visit is at most the energy of the blend divided by `k`, and the energy is at most `p (1 - p)`.
So the loss has the same form as the number of pairs, and no event rate enters: the hidden win is at most `1 / (2 k)`.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The energy of a calibrated score is at most the share of pairs. -/
lemma energy_le_pairs (A : Model ι S) {v : ι → ℝ} (hv : IsBlend v) : energy A.toScore.x (mix A.toScore.β v) ≤ A.pairs v := by
  have mean := mean_upto A hv
  have nu := nice_upto A.toScore.x (mix A.toScore.β v)
  rw [Model.pairs]
  set m := A.prev v with hm
  have nS : Nice fun t => (1 - 2 * (1 - m)) * upto A.toScore.x (mix A.toScore.β v) t + (1 - m) ^ 2 := ((Nice.const _).mul nu).add (Nice.const _)
  have e : ∫ t in (0:ℝ)..1, ((1 - 2 * (1 - m)) * upto A.toScore.x (mix A.toScore.β v) t + (1 - m) ^ 2) = m * (1 - m) := by
    rw [intervalIntegral.integral_add ((Nice.const _).mul nu).integrable (Nice.const _).integrable, intervalIntegral.integral_const_mul, mean]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  rw [← e]
  refine intervalIntegral.integral_mono_on zero_le_one (nice_energy _ _).integrable nS.integrable fun t _ => ?_
  nlinarith [sq_nonneg (upto A.toScore.x (mix A.toScore.β v) t - (1 - m))]

/-- One draw loses at most `t²` times the energy of the blend from which it is made. -/
lemma energy_draw_self (M : Score ι S) {w : ι → ℝ} (hw : IsBlend w) (x : ι → ℝ) (t : ℝ) :
    energy M.x (mix M.β x) - t ^ 2 * energy M.x (mix M.β w) ≤ ∑ g, w g * energy M.x (mix M.β (nudge w x t g)) := by
  let U : (ι → ℝ) → ℝ → ℝ := fun v => upto M.x (mix M.β v)
  have nU : ∀ v, Nice (U v) := fun v => nice_upto _ _
  have nE : ∀ v, Nice fun s => U v s - U v s * U v s := fun v => (nU v).sub ((nU v).mul (nU v))
  have c0 : ∀ s g, 0 ≤ upto M.x (M.β g) s := fun s g => upto_nonneg (M.β_nonneg g) s
  have c1 : ∀ s g, upto M.x (M.β g) s ≤ 1 := fun s g => (upto_le (M.β_nonneg g) s).trans (M.mass g).le
  have pt : ∀ s, (U x s - U x s * U x s) - t ^ 2 * (U w s - U w s * U w s) ≤ ∑ g, w g * (U (nudge w x t g) s - U (nudge w x t g) s * U (nudge w x t g) s) := fun s => by
    have e : ∀ g, U (nudge w x t g) s = U x s + t * (upto M.x (M.β g) s - ∑ h, w h * upto M.x (M.β h) s) := fun g => by simp only [U, upto_mix]; exact nudge_lin ..
    simp only [e]
    rw [spread hw (U x s) t fun g => upto M.x (M.β g) s]
    have b : ∑ g, w g * upto M.x (M.β g) s ^ 2 ≤ U w s := by
      simp only [U, upto_mix]
      exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by nlinarith [c0 s g, c1 s g]) (hw.1 g)
    have a : U w s = ∑ g, w g * upto M.x (M.β g) s := by simp only [U, upto_mix]
    rw [← a]; nlinarith [sq_nonneg t]
  have int : ∑ g, w g * energy M.x (mix M.β (nudge w x t g)) = ∫ s in (0:ℝ)..1, ∑ g, w g * (U (nudge w x t g) s - U (nudge w x t g) s * U (nudge w x t g) s) := by
    rw [intervalIntegral.integral_finsetSum fun g _ => ((Nice.const (w g)).mul (nE _)).integrable]
    exact sum_congr rfl fun g _ => (intervalIntegral.integral_const_mul _ _).symm
  have nS : Nice fun s => ∑ g, w g * (U (nudge w x t g) s - U (nudge w x t g) s * U (nudge w x t g) s) := Nice.sum _ fun g _ => (Nice.const (w g)).mul (nE _)
  have l : energy M.x (mix M.β x) - t ^ 2 * energy M.x (mix M.β w) = ∫ s in (0:ℝ)..1, ((U x s - U x s * U x s) - t ^ 2 * (U w s - U w s * U w s)) := by
    rw [intervalIntegral.integral_sub (nE x).integrable ((Nice.const _).mul (nE w)).integrable, intervalIntegral.integral_const_mul]; rfl
  rw [int, l]
  exact intervalIntegral.integral_mono_on zero_le_one ((nE x).sub ((Nice.const _).mul (nE w))).integrable nS.integrable fun s _ => pt s

/-- **Any event rates, by drawing.** The hidden win over any number of visits is at most `1 / (2 k)`. No event rate enters. -/
theorem rates_draw {J : ℕ} (m : Fin J → ℝ) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w) :
    pooled m B w - pooled m A w ≤ D + 1 / (2 * k) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let E : Fin J → (ι → ℝ) → ℝ := fun j v => energy (B j).toScore.x (mix (B j).toScore.β v) - energy (A j).toScore.x (mix (A j).toScore.β v) - 2 * D * (B j).pairs v
  let F : (ι → ℝ) → ℝ := fun v => ∑ j, m j ^ 2 * E j v
  set q := ∑ j, m j ^ 2 * (B j).pairs w with hq
  have hF : ∀ x t, F x - t ^ 2 * q ≤ ∑ g, w g * F (nudge w x t g) := fun x t => by
    have : ∑ g, w g * F (nudge w x t g) = ∑ j, m j ^ 2 * ∑ g, w g * E j (nudge w x t g) := by
      simp only [F, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun g _ => by ring
    have q' : t ^ 2 * q = ∑ j, m j ^ 2 * (t ^ 2 * (B j).pairs w) := by rw [hq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, q', ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have b := energy_draw_self (B j).toScore hw x t
    have b' := mul_le_mul_of_nonneg_left (energy_le_pairs (B j) hw) (sq_nonneg t)
    have a := (energy_draw (A j).toScore hw x t).2
    have p := mul_le_mul_of_nonneg_left (pairs_draw (B j) hw x t) (by linarith : 0 ≤ 2 * D)
    have e : ∑ g, w g * E j (nudge w x t g) = ∑ g, w g * energy (B j).toScore.x (mix (B j).toScore.β (nudge w x t g)) - ∑ g, w g * energy (A j).toScore.x (mix (A j).toScore.β (nudge w x t g)) - 2 * D * ∑ g, w g * (B j).pairs (nudge w x t g) := by
      simp only [E, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
    rw [e]; simp only [E]; linarith
  obtain ⟨v, hv, hc, le⟩ := draw_blend hw F hF hk
  have form : ∀ u, IsBlend u → F u = 2 * (∑ j, m j ^ 2 * (B j).won u - ∑ j, m j ^ 2 * (A j).won u) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs u := fun u hu => by
    simp only [F, E, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [← won_energy (A j) (B j) (hAB j) hu]; ring
  have zero := form v hv ▸ pooled_nonpos m A B hAB hv (H v hv hc)
  rw [form w hw] at le
  rw [pooled_diff m A B hAB, div_le_iff₀ N0]
  have c : q / k = 2 * (1 / (2 * k) * q) := by field_simp
  linarith

end BlendAudit
