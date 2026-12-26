import BlendAudit.KernelUpperLaw

/-!
# The sharp power for all kernels: upper bound
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

/-- The high frequencies weigh as much as the scale allows. -/
lemma Spectrum.scaled (h : Spectrum σ c₁ c₂ κ) (c2 : 0 ≤ c₂) (hσ : 0 < σ) {s : ℕ} (hs : σ ≤ s + 1) {a : ℝ} (ha : 0 < a) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    κ ξ * min 1 ((a * ‖ξ‖) ^ (2 * (s + 1))) ≤ c₂ * a ^ (2 * σ) * 2 ^ (2 * σ) * (1 + ‖a • ξ‖) ^ (-(2 * σ)) := by
  have n0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set t := a * ‖ξ‖ with ht
  have t0 : 0 < t := mul_pos ha n0
  have nt : ‖a • ξ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ha.le]
  have key : t ^ (-(2 * σ)) * min 1 (t ^ (2 * (s + 1))) ≤ 2 ^ (2 * σ) * (1 + t) ^ (-(2 * σ)) := by
    have two : (2:ℝ) ^ (2 * σ) * (1 + t) ^ (-(2 * σ)) = ((1 + t) / 2) ^ (-(2 * σ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; field_simp
    rw [two]
    rcases le_total t 1 with h1 | h1
    · have a1 : t ^ (2 * (s + 1)) ≤ t ^ (2 * σ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge t0 h1 (by push_cast; linarith)
      calc _ ≤ t ^ (-(2 * σ)) * t ^ (2 * σ) := by gcongr; exact (min_le_right _ _).trans a1
        _ = 1 := by rw [← Real.rpow_add t0]; simp
        _ ≤ _ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by linarith)
    · calc _ ≤ t ^ (-(2 * σ)) * 1 := by gcongr; exact min_le_left _ _
        _ = t ^ (-(2 * σ)) := mul_one _
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have sc : ‖ξ‖ ^ (-(2 * σ)) = a ^ (2 * σ) * t ^ (-(2 * σ)) := by
    rw [ht, Real.mul_rpow ha.le n0.le, ← mul_assoc, ← Real.rpow_add ha]; simp
  rw [nt]
  calc _ ≤ c₂ * ‖ξ‖ ^ (-(2 * σ)) * min 1 (t ^ (2 * (s + 1))) := by gcongr; exact h.high ξ hξ
    _ = c₂ * a ^ (2 * σ) * (t ^ (-(2 * σ)) * min 1 (t ^ (2 * (s + 1)))) := by rw [sc]; ring
    _ ≤ c₂ * a ^ (2 * σ) * (2 ^ (2 * σ) * (1 + t) ^ (-(2 * σ))) := by gcongr
    _ = _ := by ring

lemma Spectrum.plane_mem (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (j) : MemLp (plane κ m s j) 2 volume := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ms : MeasurableSet {ξ : Fin d → ℝ | (d:ℝ) * ‖ξ‖ ≤ m} := measurableSet_le (measurable_const.mul measurable_norm) measurable_const
  have me : Measurable (plane κ m s j) := by
    unfold plane
    refine Measurable.ite ms ?_ measurable_const
    split_ifs
    · exact h.wave_meas _
    · refine ((Complex.measurable_ofReal.comp h.meas.sqrt).mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_dot _)).mul_const _))).mul
        (measurable_const.mul (Finset.measurable_prod _ fun i _ => Complex.measurable_ofReal.comp (measurable_pi_apply _)))
  refine h.memLp me (M := 4 * (d * max 1 ‖centre m j.1‖) ^ 2 + (m:ℝ) ^ (2 * (j.2.1 : ℕ))) fun ξ => ?_
  have k := h.nonneg c0 ξ
  have w0 : 0 ≤ min 1 (‖ξ‖ ^ 2) * κ ξ := mul_nonneg (le_min zero_le_one (sq_nonneg _)) k
  unfold plane
  split_ifs with low hn
  · have e := wave_sub (κ := κ) (centre m j.1) 0 ξ k
    rw [wave_zero, sub_zero, sub_zero] at e
    rw [e]
    have := mul_le_mul_of_nonneg_right (one_sub_cos_le hd ξ (centre m j.1) (le_max_left _ _) (le_max_right _ _)) k
    have p : 0 ≤ (m:ℝ) ^ (2 * (j.2.1 : ℕ)) * (min 1 (‖ξ‖ ^ 2) * κ ξ) := mul_nonneg (by positivity) w0
    linarith
  · have rt : ‖(√(κ ξ) : ℂ)‖ ^ 2 = κ ξ := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt k]
    have xm : ‖ξ‖ ≤ m := by nlinarith [norm_nonneg ξ]
    set n := (j.2.1 : ℕ) with hn'
    have pr : ‖∏ i, (ξ (j.2.2 i) : ℂ)‖ ≤ ‖ξ‖ ^ n := by
      rw [norm_prod]
      calc _ ≤ ∏ _i : Fin n, ‖ξ‖ := by gcongr with i _; rw [Complex.norm_real]; exact norm_le_pi_norm ξ _
        _ = _ := by simp
    have fa : ‖Complex.I ^ n / (n.factorial : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos n) (by positivity)
    have q : ‖Complex.I ^ n / (n.factorial : ℂ) * ∏ i, (ξ (j.2.2 i) : ℂ)‖ ^ 2 ≤ (m:ℝ) ^ (2 * n) * min 1 (‖ξ‖ ^ 2) := by
      have a : ‖Complex.I ^ n / (n.factorial : ℂ) * ∏ i, (ξ (j.2.2 i) : ℂ)‖ ^ 2 ≤ (‖ξ‖ ^ n) ^ 2 := by
        rw [norm_mul]; exact pow_le_pow_left₀ (by positivity) ((mul_le_mul fa pr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) 2
      refine a.trans ?_
      rw [← pow_mul, mul_comm n 2]
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rcases le_total 1 (‖ξ‖ ^ 2) with g | g
      · rw [min_eq_left g, mul_one]; gcongr
      · rw [min_eq_right g, hl]
        calc ‖ξ‖ ^ (2 * l.succ) = ‖ξ‖ ^ (2 * l) * ‖ξ‖ ^ 2 := by rw [← pow_add]; rfl
          _ ≤ (m:ℝ) ^ (2 * l) * ‖ξ‖ ^ 2 := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m1 (by omega)) (sq_nonneg _)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, rt]
    calc _ ≤ κ ξ * ((m:ℝ) ^ (2 * n) * min 1 (‖ξ‖ ^ 2)) := mul_le_mul_of_nonneg_left q k
      _ = (m:ℝ) ^ (2 * n) * (min 1 (‖ξ‖ ^ 2) * κ ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) w0
  · simp only [norm_zero]; rw [zero_pow two_ne_zero]; positivity

/-- **All waves of the cube are close to a space of dimension `B m ^ d`.** -/
lemma Spectrum.approx (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (c2 : 0 ≤ c₂) (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) {m : ℕ} (hm : 1 ≤ m) {s : ℕ} (hs : σ ≤ s + 1)
    {x : Fin d → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    ‖h.vec c0 hd x - ∑ j, coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp‖ ^ 2 ≤
      4 * c₂ * 2 ^ (2 * σ) * (∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ))) * (d / m : ℝ) ^ (2 * σ - d) := by
  classical
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set a : ℝ := d / m with ha
  have a0 : 0 < a := by positivity
  have sums : ∀ t : Finset ((Fin d → Fin m) × (Σ n : Fin (s + 1), Fin n → Fin d)),
      ⇑(∑ j ∈ t, coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp) =ᵐ[volume] fun ξ => ∑ j ∈ t, (coeff m hm s j x : ℂ) * plane κ m s j ξ := fun t => by
    induction t using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Lp.coeFn_zero ..
    | insert j t hj ih =>
      rw [sum_insert hj]
      filter_upwards [Lp.coeFn_add (coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp) (∑ j ∈ t, coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp), ih,
        Lp.coeFn_smul (coeff m hm s j x) (h.plane_mem c0 hd hm s j).toLp, (h.plane_mem c0 hd hm s j).coeFn_toLp] with ξ e1 e2 e3 e4
      rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, e4, sum_insert hj, Complex.real_smul]
  have ae : ⇑(h.vec c0 hd x - ∑ j, coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp) =ᵐ[volume] fun ξ => wave κ x ξ - ∑ j, (coeff m hm s j x : ℂ) * plane κ m s j ξ := by
    filter_upwards [Lp.coeFn_sub (h.vec c0 hd x) (∑ j, coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp), sums univ, (h.wave_mem c0 hd x).coeFn_toLp] with ξ e1 e2 e3
    rw [e1, Pi.sub_apply, e2]; congr 1
  have nrm : ‖h.vec c0 hd x - ∑ j, coeff m hm s j x • (h.plane_mem c0 hd hm s j).toLp‖ ^ 2 = ∫ ξ, ‖wave κ x ξ - ∑ j, (coeff m hm s j x : ℂ) * plane κ m s j ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae.mono fun ξ hξ => by simp only [hξ]; exact real_inner_self_eq_norm_sq _)
  have jap : Integrable (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) := integrable_one_add_norm (by rw [finrank_fin_fun]; linarith)
  have japs : Integrable (fun ξ : Fin d → ℝ => (1 + ‖a • ξ‖) ^ (-(2 * σ))) := (integrable_comp_smul_iff volume (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) a0.ne').2 jap
  have val : ∫ ξ : Fin d → ℝ, (1 + ‖a • ξ‖) ^ (-(2 * σ)) = a ^ (-(d:ℝ)) * ∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ)) := by
    rw [Measure.integral_comp_smul volume (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) a, finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul, Real.rpow_neg a0.le, Real.rpow_natCast]
  have ne0 : ∀ᵐ ξ : Fin d → ℝ, ξ ≠ 0 := by simp [ae_iff, measure_singleton]
  rw [nrm]
  calc _ ≤ ∫ ξ : Fin d → ℝ, 4 * (c₂ * a ^ (2 * σ) * 2 ^ (2 * σ)) * (1 + ‖a • ξ‖) ^ (-(2 * σ)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => sq_nonneg _) (japs.const_mul _) (ne0.mono fun ξ hξ => ?_)
        have e := plane_error (κ := κ) hm hd s h0 h1 ξ (h.nonneg c0 ξ)
        have f := h.scaled c2 σ0 hs a0 hξ
        show _ ≤ 4 * (c₂ * a ^ (2 * σ) * 2 ^ (2 * σ)) * (1 + ‖a • ξ‖) ^ (-(2 * σ))
        linarith
    _ = 4 * c₂ * 2 ^ (2 * σ) * (∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ))) * (a ^ (2 * σ) * a ^ (-(d:ℝ))) := by rw [integral_const_mul, val]; ring
    _ = _ := by rw [← Real.rpow_add a0]; rfl

end BlendAudit
