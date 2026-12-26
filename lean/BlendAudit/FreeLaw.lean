import BlendAudit.Tilt

/-!
# Bounds for the hidden win without any outcome rate

If `B` wins by at most `D` on every blend of at most `k` groups, then it wins by at most `D + 1 / (2 k²)`, and by at most `D + 1 / (3 (k - 1)²)`, on every blend.
Outcome rates may differ between the groups in any way, and `D` may be negative. No equation is spent on the rates: the term `D p (1 - p)` can stay inside the convex function.
For `D < 0` this uses the square of the losing distribution function. The condition `-1/2 ≤ D` is no restriction, since calibrated scores have an AUROC between `1/2` and `1`.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The mean of the distribution function of a calibrated score is one minus the outcome rate. -/
lemma mean_upto (M : Model ι S) {v : ι → ℝ} (hv : IsBlend v) : ∫ t in (0:ℝ)..1, upto M.toScore.x (mix M.toScore.β v) t = 1 - M.prev v := by
  have hp : ∑ s, mix M.toScore.β v s * M.x s = M.prev v := by
    simp only [mix, Model.prev, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun s _ => ?_
    have := M.calibrated g s
    show v g * (M.pos g s + M.neg g s) * M.x s = _
    linear_combination -(v g) * this
  have : ∀ s, IntervalIntegrable (fun t => mix M.toScore.β v s * step (M.x s) t) volume 0 1 := fun s => ((Nice.const _).mul (Nice.step _)).integrable
  show ∫ t in (0:ℝ)..1, ∑ s, mix M.toScore.β v s * step (M.x s) t = _
  rw [intervalIntegral.integral_finsetSum fun s _ => this s]
  simp only [intervalIntegral.integral_const_mul, integral_step (M.x_nonneg _) (M.x_le_one _), mul_sub, mul_one, sum_sub_distrib, hp]
  rw [M.toScore.sum_β hv]

/-- The energy of a calibrated score is at most `1 - F` in the mean, which is the outcome rate, and at most `F` in the mean. -/
lemma energy_le_rate (M : Model ι S) {v : ι → ℝ} (hv : IsBlend v) :
    0 ≤ energy M.toScore.x (mix M.toScore.β v) ∧ energy M.toScore.x (mix M.toScore.β v) ≤ M.prev v ∧ energy M.toScore.x (mix M.toScore.β v) ≤ 1 - M.prev v := by
  have hb : ∀ s, 0 ≤ mix M.toScore.β v s := mix_nonneg M.toScore.β_nonneg hv.1
  have h0 := fun t => upto_nonneg (x := M.toScore.x) hb t
  have h1 := fun t => (upto_le (x := M.toScore.x) hb t).trans (M.toScore.sum_β hv).le
  have mean := mean_upto M hv
  have ni := (nice_energy M.toScore.x (mix M.toScore.β v)).integrable
  have nu := (nice_upto M.toScore.x (mix M.toScore.β v)).integrable
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_, ?_, ?_⟩
  · nlinarith [h0 t, h1 t]
  · have e : M.prev v = ∫ t in (0:ℝ)..1, (1 - upto M.toScore.x (mix M.toScore.β v) t) := by
      rw [intervalIntegral.integral_sub (Nice.const 1).integrable nu, mean]; simp
    rw [e]
    exact intervalIntegral.integral_mono_on zero_le_one ni ((Nice.const 1).sub (nice_upto _ _)).integrable fun t _ => by nlinarith [h0 t, h1 t]
  · rw [← mean]
    exact intervalIntegral.integral_mono_on zero_le_one ni nu fun t _ => by nlinarith [h0 t, h1 t]

/-- `r` rows and the total: `r + 1` groups, whatever the outcome rates are. -/
lemma cheap_free (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) {r : ℕ} {C : ℝ} (h : Cheap A.toScore B.toScore w r C) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ r + 1 → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) :
    B.auroc w - A.auroc w ≤ D + C / (2 * (B.prev w * (1 - B.prev w))) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨R, G, -, g1, g2, g3⟩ := h
  let M := fun v : ι → ℝ => ∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β v) t
  have nH := fun v : ι → ℝ => nice_upto A.toScore.x (mix A.toScore.β v)
  have linM : ∀ (a b : ℝ) (x y : ι → ℝ), M (a • x + b • y) = a * M x + b * M y := fun a b x y => by
    simp only [M]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((Nice.const a).mul (nH x)).integrable ((Nice.const b).mul (nH y)).integrable]
    exact intervalIntegral.integral_congr fun t _ => upto_comb ..
  have eM : ∀ v, IsBlend v → M v = 1 - B.prev v := fun v hv => by rw [← hprev]; exact mean_upto A hv
  have hG' : ConvexOn ℝ Set.univ fun v => G v - 2 * D * (M v - M v * M v) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have g := g3 x y a b ha hb hab
    simp only [smul_eq_mul]
    rw [linM]
    change G (a • x + b • y) + a * b * (M x - M y) ^ 2 ≤ _ at g
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg (by linarith : 0 ≤ 1 + 2 * D) (sq_nonneg (M x - M y)))]
  obtain ⟨v, hv, hc, hrow, hGv⟩ := exists_sparse_rows' R _ hG' w hw
  have hP : 0 < 2 * (B.prev w * (1 - B.prev w)) := by have := mul_pos h0 (sub_pos.2 h1); linarith
  by_contra hlt
  push Not at hlt
  have win := win_energy A B hw (hprev w) rfl h0 h1
  have big : C < 2 * (B.prev w * (1 - B.prev w)) * (B.auroc w - A.auroc w - D) := by
    have : C / (2 * (B.prev w * (1 - B.prev w))) < B.auroc w - A.auroc w - D := by linarith
    rw [div_lt_iff₀ hP] at this; linarith
  have ew : energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) = 2 * (B.prev w * (1 - B.prev w)) * (B.auroc w - A.auroc w) := by
    rw [win]; field_simp
  have gv := g2 v hv hrow
  have pos : 0 < energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) - 2 * D * (B.prev v - B.prev v * B.prev v) := by
    have hGv' : G w - 2 * D * (M w - M w * M w) ≤ G v - 2 * D * (M v - M v * M v) := hGv
    rw [eM w hw, eM v hv] at hGv'
    nlinarith
  obtain ⟨-, b1, b2⟩ := energy_le_rate B hv
  obtain ⟨a0, -, -⟩ := energy_le_rate A hv
  have r0 : 0 ≤ B.prev v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (B.rate_nonneg g)
  have r1 : B.prev v ≤ 1 := by
    rw [← sub_nonneg, B.one_sub_prev hv]
    exact sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sum_nonneg fun s _ => B.neg_nonneg g s)
  have p0 : 0 < B.prev v := by
    rcases r0.lt_or_eq with h | h
    · exact h
    · rw [← h] at pos b1; linarith
  have p1 : B.prev v < 1 := by
    rcases r1.lt_or_eq with h | h
    · exact h
    · rw [h] at pos b2; linarith
  have top := H v hv (by simpa using hc) p0 p1
  rw [win_energy A B hv (hprev v) rfl p0 p1, div_le_iff₀ (by have := mul_pos p0 (sub_pos.2 p1); linarith)] at top
  nlinarith

/-- Removing the outcome rate by the tilt: a bound at outcome rate `1/2` holds at every rate. -/
lemma at_one_half (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {k : ℕ} {D C : ℝ}
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    (base : ∀ (A' : Model ι S) (B' : Model ι T), (∀ g, ∑ s, A'.pos g s = ∑ s, B'.pos g s) → ∀ w, IsBlend w → B'.prev w = 1 / 2 →
      (∀ v, IsBlend v → (supp v).card ≤ k → 0 < B'.prev v → B'.prev v < 1 → B'.auroc v - A'.auroc v ≤ D) → B'.auroc w - A'.auroc w ≤ D + C)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : B.auroc w - A.auroc w ≤ D + C := by
  set c := (1 - B.prev w) / B.prev w with hcdef
  have hc : 0 < c := div_pos (by linarith) h0
  have same : ∀ g, A.weigh c g = B.weigh c g := fun g => by rw [A.weigh_eq, B.weigh_eq, hAB g]
  have bk : ∀ v, A.back c v = B.back c v := fun v => by funext g; simp only [Model.back, same]
  obtain ⟨u, hu, eu⟩ := B.exists_forth hc hw
  have key := base (A.tilt c hc) (B.tilt c hc) (fun g => by
      simp only [Model.tilt, ← sum_div, ← mul_sum, same, hAB g]) u hu (by
      have a := B.tilt_prev hc hu
      have b := B.tilt_prev' hc hu
      rw [eu] at a b
      have e : c * B.prev w = 1 - B.prev w := by rw [hcdef]; field_simp
      have : (B.tilt c hc).prev u = 1 - (B.tilt c hc).prev u := by rw [b, a, ← e]; ring
      linarith) fun v hv hs p0 p1 => by
      have W := B.back_pos hc hv
      rw [B.tilt_auroc hc hv, A.tilt_auroc hc hv, bk]
      refine H _ (B.back_blend hc hv) (by rw [B.supp_back hc hv]; exact hs) ?_ ?_
      · rw [B.tilt_prev hc hv] at p0
        exact (pos_iff_pos_of_mul_pos p0).1 (mul_pos hc W)
      · have q := sub_pos.2 p1
        rw [B.tilt_prev' hc hv] at q
        exact sub_pos.1 ((pos_iff_pos_of_mul_pos q).1 W)
  rwa [B.tilt_auroc hc hu, A.tilt_auroc hc hu, bk, eu] at key

/-- **The hidden win, plain levels.** No outcome rate enters. -/
theorem hidden_win (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : B.auroc w - A.auroc w ≤ D + 1 / (2 * (k:ℝ) ^ 2) := by
  refine at_one_half A B hAB H (fun A' B' hAB' u hu half H' => ?_) w hw h0 h1
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  refine (cheap_free A' B' hAB' u hu (by rw [half]; norm_num) (by rw [half]; norm_num) (equal_energy A'.toScore B'.toScore u hu r) hD H').trans (le_of_eq ?_)
  rw [half, div_div]; congr 2; push_cast; ring

/-- **The hidden win, shifted levels.** -/
theorem hidden_win_sharp (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 2 ≤ k) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : B.auroc w - A.auroc w ≤ D + 1 / (3 * ((k:ℝ) - 1) ^ 2) := by
  refine at_one_half A B hAB H (fun A' B' hAB' u hu half H' => ?_) w hw h0 h1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine (cheap_free A' B' hAB' u hu (by rw [half]; norm_num) (by rw [half]; norm_num) (shifted_energy A'.toScore B'.toScore u hu m (by omega)) hD H').trans (le_of_eq ?_)
  rw [half, div_div]; push_cast; rw [add_sub_cancel_right]; congr 2; ring

/-- No calibrated score wins by less than `-1/2`: the energy of a score is at most `p (1 - p)`. -/
lemma win_ge (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {v : ι → ℝ} (hv : IsBlend v)
    (h0 : 0 < B.prev v) (h1 : B.prev v < 1) : -(1 / 2) ≤ B.auroc v - A.auroc v := by
  have hp : A.prev v = B.prev v := sum_congr rfl fun g _ => by rw [hAB g]
  have P := mul_pos h0 (sub_pos.2 h1)
  have mean := mean_upto A hv
  have nu := nice_upto A.toScore.x (mix A.toScore.β v)
  have top : energy A.toScore.x (mix A.toScore.β v) ≤ B.prev v * (1 - B.prev v) := by
    set m := A.prev v with hm
    have nS : Nice fun t => (1 - 2 * (1 - m)) * upto A.toScore.x (mix A.toScore.β v) t + (1 - m) ^ 2 := ((Nice.const _).mul nu).add (Nice.const _)
    have e : ∫ t in (0:ℝ)..1, ((1 - 2 * (1 - m)) * upto A.toScore.x (mix A.toScore.β v) t + (1 - m) ^ 2) = m * (1 - m) := by
      rw [intervalIntegral.integral_add ((Nice.const _).mul nu).integrable (Nice.const _).integrable, intervalIntegral.integral_const_mul, mean]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
    rw [← hp, ← e]
    refine intervalIntegral.integral_mono_on zero_le_one (nice_energy _ _).integrable nS.integrable fun t _ => ?_
    nlinarith [sq_nonneg (upto A.toScore.x (mix A.toScore.β v) t - (1 - m))]
  rw [win_energy A B hv hp rfl h0 h1, le_div_iff₀ (by linarith)]
  linarith [(energy_le_rate B hv).1]

/-- Two groups can always be blended to the outcome rate of `w`, so the assumption on sparse blends forces `-1/2 ≤ D`. -/
lemma bound_ge (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 2 ≤ k) {D : ℝ}
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : -(1 / 2) ≤ D := by
  obtain ⟨v, hv, hc, hr, -⟩ := exists_sparse_rows' (fun (_ : Fin 1) g => ∑ s, B.pos g s) (fun _ => (0:ℝ)) (convexOn_const _ convex_univ) w hw
  have e : B.prev v = B.prev w := hr 0
  have hc' : (supp v).card ≤ k := by simp at hc; omega
  exact (win_ge A B hAB hv (e ▸ h0) (e ▸ h1)).trans (H v hv hc' (e ▸ h0) (e ▸ h1))

/-- **The gap.** Whatever the outcome rates are, a blend of at most `k ≥ 2` groups comes as close as one likes to within `min (1 / (2 k²)) (1 / (3 (k - 1)²))` of the win on any blend `w`. -/
theorem gap_bound (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 2 ≤ k)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) {η : ℝ} (hη : 0 < η) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ 0 < B.prev v ∧ B.prev v < 1 ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + min (1 / (2 * (k:ℝ) ^ 2)) (1 / (3 * ((k:ℝ) - 1) ^ 2)) + η := by
  by_contra hno
  push Not at hno
  set c := min (1 / (2 * (k:ℝ) ^ 2)) (1 / (3 * ((k:ℝ) - 1) ^ 2)) with hc
  have H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w - c - η :=
    fun v a b p q => by linarith [hno v a b p q]
  have hD := bound_ge A B hAB k hk H w hw h0 h1
  have a := hidden_win A B hAB k (by omega) hD H w hw h0 h1
  have b := hidden_win_sharp A B hAB k hk hD H w hw h0 h1
  rcases min_choice (1 / (2 * (k:ℝ) ^ 2)) (1 / (3 * ((k:ℝ) - 1) ^ 2)) with h | h <;> rw [← hc] at h <;> linarith

end BlendAudit
