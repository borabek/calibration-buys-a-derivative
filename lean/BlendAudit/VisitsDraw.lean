import BlendAudit.Visits

/-!
# Drawing groups over visits

`k` groups drawn from a blend lose at most `1 / (4k)` of the energy at every visit, whatever the number of visits is.
The draw is made one group at a time, so no probability is needed.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

open Classical in
/-- Move from `x` by `t` towards the group `g` and away from `w`. -/
noncomputable def nudge (w x : ι → ℝ) (t : ℝ) (g : ι) : ι → ℝ := fun h => x h + t * ((if h = g then 1 else 0) - w h)

lemma nudge_lin (w x : ι → ℝ) (t : ℝ) (g : ι) (c : ι → ℝ) : ∑ h, nudge w x t g h * c h = ∑ h, x h * c h + t * (c g - ∑ h, w h * c h) := by
  classical
  have : ∀ h, nudge w x t g h * c h = x h * c h + (t * (if h = g then c h else 0) - t * (w h * c h)) := fun h => by simp only [nudge]; split_ifs <;> ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]; ring

/-- The mean of `y - y²` over the moves. -/
lemma spread {w : ι → ℝ} (hw : IsBlend w) (X t : ℝ) (c : ι → ℝ) :
    ∑ g, w g * ((X + t * (c g - ∑ h, w h * c h)) - (X + t * (c g - ∑ h, w h * c h)) * (X + t * (c g - ∑ h, w h * c h))) = (X - X * X) - t ^ 2 * (∑ g, w g * c g ^ 2 - (∑ g, w g * c g) ^ 2) := by
  set m := ∑ h, w h * c h with hm
  have e : ∀ g, w g * ((X + t * (c g - m)) - (X + t * (c g - m)) * (X + t * (c g - m))) =
      w g * ((X - t * m) - (X - t * m) ^ 2) + (w g * c g) * (t - 2 * t * (X - t * m)) - t ^ 2 * (w g * c g ^ 2) := fun g => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hw.2, ← hm]; ring

lemma spread_mem {w : ι → ℝ} (hw : IsBlend w) {c : ι → ℝ} (c0 : ∀ g, 0 ≤ c g) (c1 : ∀ g, c g ≤ 1) :
    0 ≤ ∑ g, w g * c g ^ 2 - (∑ g, w g * c g) ^ 2 ∧ ∑ g, w g * c g ^ 2 - (∑ g, w g * c g) ^ 2 ≤ 1 / 4 := by
  set m := ∑ h, w h * c h with hm
  have a : ∑ g, w g * (c g - m) ^ 2 = ∑ g, w g * c g ^ 2 - m ^ 2 := by
    have e : ∀ g, w g * (c g - m) ^ 2 = w g * c g ^ 2 - (w g * c g) * (2 * m) + w g * m ^ 2 := fun g => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hw.2, ← hm]; ring
  have b : ∑ g, w g * c g ^ 2 ≤ m := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by nlinarith [c0 g, c1 g]) (hw.1 g)
  exact ⟨by rw [← a]; exact sum_nonneg fun g _ => mul_nonneg (hw.1 g) (sq_nonneg _), by nlinarith [sq_nonneg (m - 1 / 2)]⟩

/-- One draw: the mean energy falls, by at most `t² / 4`. -/
lemma energy_draw (M : Score ι S) {w : ι → ℝ} (hw : IsBlend w) (x : ι → ℝ) (t : ℝ) :
    energy M.x (mix M.β x) - t ^ 2 / 4 ≤ ∑ g, w g * energy M.x (mix M.β (nudge w x t g)) ∧
      ∑ g, w g * energy M.x (mix M.β (nudge w x t g)) ≤ energy M.x (mix M.β x) := by
  let U : (ι → ℝ) → ℝ → ℝ := fun v => upto M.x (mix M.β v)
  have nU : ∀ v, Nice (U v) := fun v => nice_upto _ _
  have nE : ∀ v, Nice fun s => U v s - U v s * U v s := fun v => (nU v).sub ((nU v).mul (nU v))
  have c0 : ∀ s g, 0 ≤ upto M.x (M.β g) s := fun s g => upto_nonneg (M.β_nonneg g) s
  have c1 : ∀ s g, upto M.x (M.β g) s ≤ 1 := fun s g => (upto_le (M.β_nonneg g) s).trans (M.mass g).le
  have pt : ∀ s, ∑ g, w g * (U (nudge w x t g) s - U (nudge w x t g) s * U (nudge w x t g) s) =
      (U x s - U x s * U x s) - t ^ 2 * (∑ g, w g * upto M.x (M.β g) s ^ 2 - (∑ g, w g * upto M.x (M.β g) s) ^ 2) := fun s => by
    have := spread hw (U x s) t fun g => upto M.x (M.β g) s
    rw [← this]
    refine sum_congr rfl fun g _ => ?_
    have e : U (nudge w x t g) s = U x s + t * (upto M.x (M.β g) s - ∑ h, w h * upto M.x (M.β h) s) := by simp only [U, upto_mix]; exact nudge_lin ..
    rw [e]
  have int : ∑ g, w g * energy M.x (mix M.β (nudge w x t g)) = ∫ s in (0:ℝ)..1, ∑ g, w g * (U (nudge w x t g) s - U (nudge w x t g) s * U (nudge w x t g) s) := by
    rw [intervalIntegral.integral_finsetSum fun g _ => ((Nice.const (w g)).mul (nE _)).integrable]
    exact sum_congr rfl fun g _ => (intervalIntegral.integral_const_mul _ _).symm
  have nS : Nice fun s => ∑ g, w g * (U (nudge w x t g) s - U (nudge w x t g) s * U (nudge w x t g) s) := Nice.sum _ fun g _ => (Nice.const (w g)).mul (nE _)
  rw [int]
  constructor
  · have : energy M.x (mix M.β x) - t ^ 2 / 4 = ∫ s in (0:ℝ)..1, ((U x s - U x s * U x s) - t ^ 2 / 4) := by
      rw [intervalIntegral.integral_sub (nE x).integrable (Nice.const _).integrable]; simp [energy, U]
    rw [this]
    refine intervalIntegral.integral_mono_on zero_le_one ((nE x).sub (Nice.const _)).integrable nS.integrable fun s _ => ?_
    rw [pt]; nlinarith [(spread_mem hw (c0 s) (c1 s)).2, sq_nonneg t]
  · refine intervalIntegral.integral_mono_on zero_le_one nS.integrable (nE x).integrable fun s _ => ?_
    rw [pt]; nlinarith [(spread_mem hw (c0 s) (c1 s)).1, sq_nonneg t]

lemma pairs_draw (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w) (x : ι → ℝ) (t : ℝ) : ∑ g, w g * M.pairs (nudge w x t g) ≤ M.pairs x := by
  have c0 : ∀ g, 0 ≤ ∑ s, M.pos g s := M.rate_nonneg
  have c1 : ∀ g, ∑ s, M.pos g s ≤ 1 := fun g => by
    have := M.mass g; rw [sum_add_distrib] at this
    have := sum_nonneg fun s (_ : s ∈ univ) => M.neg_nonneg g s; linarith
  have e : ∀ g, M.pairs (nudge w x t g) = (M.prev x + t * ((∑ s, M.pos g s) - ∑ h, w h * ∑ s, M.pos h s)) - (M.prev x + t * ((∑ s, M.pos g s) - ∑ h, w h * ∑ s, M.pos h s)) * (M.prev x + t * ((∑ s, M.pos g s) - ∑ h, w h * ∑ s, M.pos h s)) := fun g => by
    have : M.prev (nudge w x t g) = M.prev x + t * ((∑ s, M.pos g s) - ∑ h, w h * ∑ s, M.pos h s) := nudge_lin ..
    rw [Model.pairs, this]; ring
  simp only [e]
  rw [spread hw (M.prev x) t fun g => ∑ s, M.pos g s, Model.pairs]
  nlinarith [(spread_mem hw c0 c1).1, sq_nonneg t]

/-- Some group is at least as good as the mean. -/
lemma exists_ge_mean {w : ι → ℝ} (hw : IsBlend w) (f : ι → ℝ) {a : ℝ} (h : a ≤ ∑ g, w g * f g) : ∃ g, a ≤ f g := by
  by_contra c
  push Not at c
  obtain ⟨g, hg⟩ : ∃ g, 0 < w g := by
    by_contra z
    push Not at z
    have : ∑ g, w g ≤ 0 := sum_nonpos fun g _ => z g
    rw [hw.2] at this; linarith
  have : ∑ g, w g * f g < ∑ g, w g * a := sum_lt_sum (fun g _ => mul_le_mul_of_nonneg_left (c g).le (hw.1 g)) ⟨g, mem_univ g, mul_lt_mul_of_pos_left (c g) hg⟩
  rw [← sum_mul, hw.2, one_mul] at this; linarith

/-- Draws one at a time. If one move of size `t` costs at most `t² V` in the mean, some `k` groups in equal parts lose at most `V / k`. -/
lemma draw_blend {w : ι → ℝ} (hw : IsBlend w) (F : (ι → ℝ) → ℝ) {V : ℝ} (hF : ∀ x t, F x - t ^ 2 * V ≤ ∑ g, w g * F (nudge w x t g)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ F w - V / k ≤ F v := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ k, ∃ u : ι → ℝ, (∀ g, 0 ≤ u g) ∧ ∑ g, u g = j ∧ (supp u).card ≤ j ∧ F w - j * (V / (k:ℝ) ^ 2) ≤ F fun h => (u h + ((k:ℝ) - j) * w h) / k := fun j => by
    induction j with
    | zero => exact fun _ => ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp [supp], by
        have : (fun h => ((0:ℝ) + ((k:ℝ) - ((0:ℕ):ℝ)) * w h) / k) = w := funext fun h => by push_cast; field_simp; ring
        rw [this]; simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨u, u0, us, uc, le⟩ := ih (by omega)
      obtain ⟨g, hg⟩ := exists_ge_mean hw _ (hF (fun h => (u h + ((k:ℝ) - j) * w h) / k) (1 / k))
      refine ⟨fun h => u h + if h = g then 1 else 0, fun h => add_nonneg (u0 h) (by split_ifs <;> norm_num), by rw [sum_add_distrib, us]; simp, ?_, ?_⟩
      · refine (card_le_card (t := insert g (supp u)) fun h hh => ?_).trans ((card_insert_le _ _).trans (by omega))
        simp only [supp, mem_filter, mem_univ, true_and, mem_insert] at hh ⊢
        by_contra c
        push Not at c
        exact hh (by simp [c.1, c.2])
      · have : (fun h => (u h + (if h = g then 1 else 0) + ((k:ℝ) - ((j + 1 : ℕ):ℝ)) * w h) / k) = nudge w (fun h => (u h + ((k:ℝ) - j) * w h) / k) (1 / k) g := funext fun h => by
          simp only [nudge]; push_cast; split_ifs <;> (field_simp; ring)
        rw [this]
        have q : (1 / (k:ℝ)) ^ 2 * V = V / (k:ℝ) ^ 2 := by field_simp
        rw [q] at hg; push_cast; linarith
  obtain ⟨u, u0, us, uc, le⟩ := step k le_rfl
  refine ⟨fun h => u h / k, ⟨fun h => div_nonneg (u0 h) k0.le, by rw [← sum_div, us, div_self k0.ne']⟩, (card_le_card fun h hh => ?_).trans uc, ?_⟩
  · simp only [supp, mem_filter, mem_univ, true_and] at hh ⊢
    exact fun c => hh (by simp [c])
  · have a : (fun h => (u h + ((k:ℝ) - k) * w h) / k) = fun h => u h / k := funext fun h => by ring
    have b : (k:ℝ) * (V / (k:ℝ) ^ 2) = V / k := by field_simp
    rw [a, b] at le; exact le

/-- **The hidden win over visits, by drawing.** It is at most `1 / (8 ρ (1 - ρ) k)`, for every number of visits. -/
theorem visits_draw {J : ℕ} (m : Fin J → ℝ) (hm : ∃ j, m j ≠ 0) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D ρ : ℝ} (hD : 0 ≤ D) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, ρ ≤ (B j).prev w ∧ (B j).prev w ≤ 1 - ρ) :
    pooled m B w - pooled m A w ≤ D + 1 / (8 * (ρ * (1 - ρ)) * k) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let E : Fin J → (ι → ℝ) → ℝ := fun j v => energy (B j).toScore.x (mix (B j).toScore.β v) - energy (A j).toScore.x (mix (A j).toScore.β v) - 2 * D * (B j).pairs v
  let F : (ι → ℝ) → ℝ := fun v => ∑ j, m j ^ 2 * E j v
  set q := ∑ j, m j ^ 2 with hq
  have hF : ∀ x t, F x - t ^ 2 * (q / 4) ≤ ∑ g, w g * F (nudge w x t g) := fun x t => by
    have : ∑ g, w g * F (nudge w x t g) = ∑ j, m j ^ 2 * ∑ g, w g * E j (nudge w x t g) := by
      simp only [F, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun g _ => by ring
    have q' : t ^ 2 * (q / 4) = ∑ j, m j ^ 2 * (t ^ 2 / 4) := by rw [← sum_mul, ← hq]; ring
    rw [this, q', ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have b := (energy_draw (B j).toScore hw x t).1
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
  have q0 : 0 < q := by obtain ⟨j, hj⟩ := hm; exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by positivity⟩
  have s0 : 0 < ρ * (1 - ρ) := mul_pos ρ0 (sub_pos.2 ρ1)
  have N : ρ * (1 - ρ) * q ≤ ∑ j, m j ^ 2 * (B j).pairs w := by
    rw [hq, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((B j).pairs_ge (rate j).1 (rate j).2) (sq_nonneg _)
  have N0 := (mul_pos s0 q0).trans_le N
  rw [form w hw] at le
  rw [pooled_diff m A B hAB, div_le_iff₀ N0]
  have c : q / 4 / k ≤ 2 * (1 / (8 * (ρ * (1 - ρ)) * k) * ∑ j, m j ^ 2 * (B j).pairs w) := by
    calc q / 4 / k = 2 * (1 / (8 * (ρ * (1 - ρ)) * k) * (ρ * (1 - ρ) * q)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  linarith

end BlendAudit
