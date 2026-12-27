import BlendAudit.MixedField
import BlendAudit.GaussWave

/-!
# Matérn kernels

The Matérn kernel of smoothness `ν > 0` is `(1 / Γ ν) ∫ t ^ (ν - 1) exp (-t - |z| ^ 2 / (4 t)) dt` over `t > 0`, which is `2 ^ (1 - ν) / Γ ν` times `|z| ^ ν K_ν |z|` with the Bessel function `K_ν`. One minus this kernel has the density
`c (1 + |ξ| ^ 2) ^ (-(ν + d / 2))`, so it satisfies `Spectrum` for every `ν > 0`. For `ν > 1 / 2` it belongs to a field that satisfies `IsField` with `q = 2 ν`. So both laws with calibration error hold for it. The case in which `q` is an even
integer, where a logarithm appears at the origin, is not special.
-/

open Finset MeasureTheory Set

namespace BlendAudit

variable {d : ℕ} {ν : ℝ}

/-- The Matérn kernel with smoothness `ν`. -/
noncomputable def matern (ν : ℝ) (z : Fin d → ℝ) : ℝ := (Real.Gamma ν)⁻¹ * ∫ t in Ioi (0:ℝ), t ^ (ν - 1) * Real.exp (-t) * Real.exp (-euclid z ^ 2 / (4 * t))

/-- Its density, up to the usual cosine transform. -/
noncomputable def maternDensity (d : ℕ) (ν : ℝ) (ξ : Fin d → ℝ) : ℝ := Real.Gamma (ν + d / 2) / (Real.pi ^ ((d:ℝ) / 2) * Real.Gamma ν) * (1 + euclid ξ ^ 2) ^ (-(ν + d / 2))

/-- The weight of its field. -/
noncomputable def maternWeight (ν : ℝ) (s : ℝ) : ℝ := (Real.Gamma ν)⁻¹ * ∫ t in Ioc (0:ℝ) (1 / (4 * s)), t ^ (ν - 1) * Real.exp (-t)

lemma gamma_int (h : 0 < ν) : IntegrableOn (fun t : ℝ => t ^ (ν - 1) * Real.exp (-t)) (Ioi 0) := by
  have := Real.GammaIntegral_convergent h
  exact this.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi

lemma gamma_val (ν : ℝ) (h : 0 < ν) : ∫ t in Ioi (0:ℝ), t ^ (ν - 1) * Real.exp (-t) = Real.Gamma ν := by
  rw [Real.Gamma_eq_integral h]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _

lemma maternWeight_ok (h : 0 < ν) : MixWeight (maternWeight ν) (2 * ν) (1 + (Real.Gamma ν)⁻¹ * (4 ^ (-ν) / ν)) where
  meas := by
    have G := gamma_int h
    have m : Measurable fun r : ℝ => ∫ t in Ioc (0:ℝ) r, t ^ (ν - 1) * Real.exp (-t) := by
      have c : Measurable fun p : ℝ × ℝ => (Ioc (0:ℝ) p.1).indicator (fun t => t ^ (ν - 1) * Real.exp (-t)) p.2 := by
        have e : (fun p : ℝ × ℝ => (Ioc (0:ℝ) p.1).indicator (fun t => t ^ (ν - 1) * Real.exp (-t)) p.2) = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator fun p => p.2 ^ (ν - 1) * Real.exp (-p.2) := by
          ext p; simp only [indicator, Set.mem_Ioc, mem_ofPred_eq]
        rw [e]
        exact Measurable.indicator (by fun_prop) (show MeasurableSet ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1}) from (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
      have := (StronglyMeasurable.integral_prod_right (f := fun r t : ℝ => (Set.Ioc (0:ℝ) r).indicator (fun t => t ^ (ν - 1) * Real.exp (-t)) t) (ν := volume) c.stronglyMeasurable).measurable
      simpa only [integral_indicator measurableSet_Ioc] using this
    exact (m.comp (measurable_const.div (measurable_const.mul measurable_id))).const_mul _
  nonneg := fun s _ => mul_nonneg (inv_nonneg.2 (Real.Gamma_pos_of_pos h).le) (setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)
  bdd := fun s _ => by
    have g := Real.Gamma_pos_of_pos h
    have : ∫ t in Ioc (0:ℝ) (1 / (4 * s)), t ^ (ν - 1) * Real.exp (-t) ≤ Real.Gamma ν := by
      rw [← gamma_val ν h]
      exact setIntegral_mono_set (gamma_int h) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)) (.of_forall fun _ hx => Set.Ioc_subset_Ioi_self hx)
    have a : maternWeight ν s ≤ 1 := by
      unfold maternWeight; rw [inv_mul_le_iff₀ g, mul_one]; exact this
    have : 0 ≤ (Real.Gamma ν)⁻¹ * (4 ^ (-ν) / ν) := by positivity
    linarith
  tail := fun s s0 => by
    have g := Real.Gamma_pos_of_pos h
    have r0 : 0 < 1 / (4 * s) := by positivity
    have P : IntegrableOn (fun t : ℝ => t ^ (ν - 1)) (Ioc 0 (1 / (4 * s))) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le r0.le]; exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have : ∫ t in Ioc (0:ℝ) (1 / (4 * s)), t ^ (ν - 1) * Real.exp (-t) ≤ 4 ^ (-ν) / ν * s ^ (-ν) := by
      refine (setIntegral_mono_on ((gamma_int h).mono_set Ioc_subset_Ioi_self) P measurableSet_Ioc fun t ht => mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (Real.exp_le_one_iff.2 (by linarith [ht.1]))).trans (le_of_eq ?_)
      rw [← intervalIntegral.integral_of_le r0.le, integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow h.ne', sub_zero, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) s0.le]; ring
    rw [show -(2 * ν / 2) = -ν by ring]
    have p := Real.rpow_nonneg s0.le (-ν)
    unfold maternWeight
    calc _ ≤ (Real.Gamma ν)⁻¹ * (4 ^ (-ν) / ν * s ^ (-ν)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ _ := by rw [add_mul, one_mul, mul_assoc]; linarith

/-- The field of the kernel. -/
noncomputable def maternField (ν : ℝ) : (Fin d → ℝ) → Fin d → ℝ := mixField (maternWeight ν)

lemma bell_part {u r : ℝ} (r0 : 0 ≤ r) : u * ∫ s in Ioc (0:ℝ) r, Real.exp (-s * u) = 1 - Real.exp (-(r * u)) := by
  rw [← intervalIntegral.integral_of_le r0, ← intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (f := fun s => -Real.exp (-s * u)) (f' := fun s => u * Real.exp (-s * u)) (fun s _ => by
    have h : HasDerivAt (fun s : ℝ => -s * u) (-1 * u) s := (hasDerivAt_neg s).mul_const u
    exact h.exp.neg.congr_deriv (by ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [this]; simp; ring

lemma heat_int (h : 0 < ν) (u : ℝ) (u0 : 0 ≤ u) : IntegrableOn (fun t : ℝ => t ^ (ν - 1) * Real.exp (-t) * Real.exp (-u / (4 * t))) (Ioi 0) := by
  refine (gamma_int h).mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
  have p : 0 ≤ t ^ (ν - 1) * Real.exp (-t) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right p (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

lemma one_sub_matern (h : 0 < ν) (z : Fin d → ℝ) : 1 - matern ν z = (Real.Gamma ν)⁻¹ * ∫ t in Ioi (0:ℝ), t ^ (ν - 1) * Real.exp (-t) * (1 - Real.exp (-euclid z ^ 2 / (4 * t))) := by
  have g := Real.Gamma_pos_of_pos h
  have e : ∫ t in Ioi (0:ℝ), t ^ (ν - 1) * Real.exp (-t) * (1 - Real.exp (-euclid z ^ 2 / (4 * t))) = Real.Gamma ν - ∫ t in Ioi (0:ℝ), t ^ (ν - 1) * Real.exp (-t) * Real.exp (-euclid z ^ 2 / (4 * t)) := by
    simp only [mul_sub, mul_one]
    rw [integral_sub (gamma_int h) (heat_int h _ (sq_nonneg _)), gamma_val ν h]
  rw [e, mul_sub, inv_mul_cancel₀ g.ne']; rfl

lemma matern_ker (h : 0 < ν) (z : Fin d → ℝ) : fieldKer (maternField ν) z = 1 - matern ν z := by
  rw [one_sub_matern h]
  unfold fieldKer maternField mixField
  rw [dotProduct_smul, smul_eq_mul, show z ⬝ᵥ z = euclid z ^ 2 by rw [euclid_sq, dotProduct]; exact sum_congr rfl fun i _ => (sq _).symm]
  rcases eq_or_ne z 0 with rfl | z0
  · simp [euclid_zero_iff.2 rfl]
  set u := euclid z ^ 2 with hu
  have u0 : 0 < u := pow_pos (euclid_pos z0) 2
  let g : ℝ → ℝ := fun t => t ^ (ν - 1) * Real.exp (-t)
  let F : ℝ → ℝ → ℝ := fun s t => {p : ℝ × ℝ | 4 * p.1 * p.2 ≤ 1}.indicator (fun p => Real.exp (-p.1 * u) * g p.2) (s, t)
  have mS : MeasurableSet {p : ℝ × ℝ | 4 * p.1 * p.2 ≤ 1} := measurableSet_le (by fun_prop) measurable_const
  have eI : IntegrableOn (fun s : ℝ => Real.exp (-s * u)) (Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0
    exact this.congr_fun (fun s _ => by ring_nf) measurableSet_Ioi
  have int : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (eI.mul_prod (gamma_int h)).indicator mS
  have sw := integral_integral_swap int
  have L : ∀ s ∈ Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), F s t = Real.exp (-s * u) * ∫ t in Ioc (0:ℝ) (1 / (4 * s)), g t := fun s (s0 : 0 < s) => by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    have : 4 * s * t ≤ 1 ↔ t ≤ 1 / (4 * s) := by rw [le_div_iff₀ (by positivity)]; constructor <;> intro <;> linarith
    simp only [F, indicator, Set.mem_Ioi, Set.mem_Ioc, mem_ofPred_eq, ← this]
    by_cases a : 0 < t <;> by_cases b : 4 * s * t ≤ 1 <;> simp only [a, b, and_self, and_true, true_and, and_false, false_and, if_true, if_false]
  have R : ∀ t ∈ Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), F s t = g t * ∫ s in Ioc (0:ℝ) (1 / (4 * t)), Real.exp (-s * u) := fun t (t0 : 0 < t) => by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    have : 4 * s * t ≤ 1 ↔ s ≤ 1 / (4 * t) := by rw [le_div_iff₀ (by positivity)]; constructor <;> intro <;> linarith
    simp only [F, indicator, Set.mem_Ioi, Set.mem_Ioc, mem_ofPred_eq, ← this]
    by_cases a : 0 < s <;> by_cases b : 4 * s * t ≤ 1 <;> simp only [a, b, and_self, and_true, true_and, and_false, false_and, if_true, if_false, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi L, setIntegral_congr_fun measurableSet_Ioi R] at sw
  have a : ∫ t in Ioi (0:ℝ), Real.exp (-t * u) * maternWeight ν t = (Real.Gamma ν)⁻¹ * ∫ t in Ioi (0:ℝ), g t * ∫ s in Ioc (0:ℝ) (1 / (4 * t)), Real.exp (-s * u) := by
    rw [← sw, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [maternWeight, g]; ring
  rw [a, mul_assoc, mul_comm _ u, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (t0 : 0 < t) => ?_
  have b := bell_part (u := u) (r := 1 / (4 * t)) (by positivity)
  rw [mul_left_comm, b, show -(1 / (4 * t) * u) = -u / (4 * t) by ring]

lemma japan_int {σ : ℝ} (hσ : (d:ℝ) / 2 < σ) : Integrable fun ξ : Fin d → ℝ => (1 + euclid ξ ^ 2) ^ (-σ) := by
  have σ0 : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  have jap : Integrable (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) := integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  refine (jap.const_mul (2 ^ σ)).mono' ((measurable_const.add (euclid_measurable.pow_const 2)).pow_const _).aestronglyMeasurable (.of_forall fun ξ => ?_)
  have n := norm_nonneg ξ
  have s := pow_le_pow_left₀ n (sup_le_euclid ξ) 2
  rw [Real.norm_of_nonneg (by positivity)]
  have b : (1 + ‖ξ‖) ^ 2 / 2 ≤ 1 + euclid ξ ^ 2 := by nlinarith [sq_nonneg (1 - ‖ξ‖)]
  calc _ ≤ ((1 + ‖ξ‖) ^ 2 / 2) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by positivity) b (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      congr 2; push_cast; ring

/-- The density satisfies the condition on the spectrum. -/
theorem matern_spectrum (hd : 1 ≤ d) (h : 0 < ν) : ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ Spectrum ((d + 2 * ν) / 2) c₁ c₂ (maternDensity d ν) := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set σ := ν + (d:ℝ) / 2 with hσ
  have σ0 : 0 < σ := by positivity
  have g1 := Real.Gamma_pos_of_pos h
  have g2 := Real.Gamma_pos_of_pos σ0
  set c := Real.Gamma σ / (Real.pi ^ ((d:ℝ) / 2) * Real.Gamma ν) with hc
  have c0 : 0 < c := by positivity
  have J := japan_int (d := d) (σ := σ) (by rw [hσ]; linarith)
  have me : Measurable (maternDensity d ν) := ((measurable_const.add (euclid_measurable.pow_const 2)).pow_const _).const_mul _
  have po : ∀ ξ : Fin d → ℝ, 0 ≤ (1 + euclid ξ ^ 2) ^ (-σ) := fun ξ => by positivity
  have le : ∀ ξ : Fin d → ℝ, min 1 (‖ξ‖ ^ 2) * maternDensity d ν ξ ≤ c * (1 + euclid ξ ^ 2) ^ (-σ) := fun ξ => mul_le_of_le_one_left (mul_nonneg c0.le (po ξ)) (min_le_left _ _)
  have I : Integrable fun ξ : Fin d → ℝ => min 1 (‖ξ‖ ^ 2) * maternDensity d ν ξ :=
    (J.const_mul c).mono' ((measurable_const.min (measurable_norm.pow_const 2)).mul me).aestronglyMeasurable (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (show 0 ≤ min 1 (‖ξ‖ ^ 2) * maternDensity d ν ξ from mul_nonneg (by positivity) (mul_nonneg c0.le (po ξ)))]; exact le ξ)
  have J0 : 0 ≤ ∫ ξ : Fin d → ℝ, c * (1 + euclid ξ ^ 2) ^ (-σ) := integral_nonneg fun ξ => mul_nonneg c0.le (po ξ)
  have e : -(2 * ((d + 2 * ν) / 2)) = 2 * -σ := by rw [hσ]; ring
  have sq : ∀ {x : ℝ}, 0 ≤ x → (x ^ 2) ^ (-σ) = x ^ (2 * -σ) := fun hx => by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  refine ⟨c * (d:ℝ) ^ (2 * -σ), c + ∫ ξ : Fin d → ℝ, c * (1 + euclid ξ ^ 2) ^ (-σ), by positivity, by positivity, me, fun ξ => ?_, fun ξ hξ => ?_, I, ?_⟩
  · have n := norm_nonneg ξ
    rw [e, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← sq (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) c0.le
    have := pow_le_pow_left₀ (euclid_nonneg ξ) (euclid_le_sup hd ξ) 2
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) n]
  · have n := norm_pos_iff.2 hξ
    rw [e, ← sq n.le]
    have s := pow_le_pow_left₀ n.le (sup_le_euclid ξ) 2
    calc _ ≤ c * (‖ξ‖ ^ 2) ^ (-σ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) c0.le
      _ ≤ _ := by gcongr; linarith
  · exact (integral_mono I (J.const_mul c) le).trans (by linarith)

/-- One minus the Matérn kernel is the kernel of this density. -/
theorem matern_kern (h : 0 < ν) (z : Fin d → ℝ) : kern (maternDensity d ν) z = 1 - matern ν z := by
  rw [one_sub_matern h]
  set σ := ν + (d:ℝ) / 2 with hσ
  have σ0 : 0 < σ := by positivity
  have g1 := Real.Gamma_pos_of_pos h
  have g2 := Real.Gamma_pos_of_pos σ0
  have pp := Real.pi_pos
  let F : (Fin d → ℝ) → ℝ → ℝ := fun ξ t => (1 - Real.cos (ξ ⬝ᵥ z)) * (t ^ (σ - 1) * Real.exp (-((1 + euclid ξ ^ 2) * t)))
  have v0 : ∀ ξ : Fin d → ℝ, 0 < 1 + euclid ξ ^ 2 := fun ξ => by positivity
  have V : ∀ ξ : Fin d → ℝ, ∫ t in Ioi (0:ℝ), t ^ (σ - 1) * Real.exp (-((1 + euclid ξ ^ 2) * t)) = Real.Gamma σ * (1 + euclid ξ ^ 2) ^ (-σ) := fun ξ => by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi σ0 (v0 ξ), one_div, Real.inv_rpow (v0 ξ).le, ← Real.rpow_neg (v0 ξ).le, mul_comm]
  have VI : ∀ ξ : Fin d → ℝ, IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-((1 + euclid ξ ^ 2) * t))) (Ioi 0) := fun ξ => by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := 1 + euclid ξ ^ 2) (by linarith) one_pos (v0 ξ)
    simpa only [Real.rpow_one, neg_mul] using this
  have cs : ∀ ξ : Fin d → ℝ, 0 ≤ 1 - Real.cos (ξ ⬝ᵥ z) ∧ 1 - Real.cos (ξ ⬝ᵥ z) ≤ 2 := fun ξ => ⟨by linarith [Real.cos_le_one (ξ ⬝ᵥ z)], by linarith [Real.neg_one_le_cos (ξ ⬝ᵥ z)]⟩
  have mD := measurable_dot z
  have mE := euclid_measurable (d := d)
  have mF : Measurable (Function.uncurry F) := by
    have a : Measurable fun p : (Fin d → ℝ) × ℝ => p.1 ⬝ᵥ z := mD.comp measurable_fst
    have b : Measurable fun p : (Fin d → ℝ) × ℝ => euclid p.1 := mE.comp measurable_fst
    unfold F; simp only [Function.uncurry_def]; fun_prop
  have nn : ∀ ξ : Fin d → ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ F ξ t := fun ξ t (t0 : 0 < t) => mul_nonneg (cs ξ).1 (by positivity)
  have int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff mF.aestronglyMeasurable).2 ⟨.of_forall fun ξ => (VI ξ).const_mul (1 - Real.cos (ξ ⬝ᵥ z)), ?_⟩
    have e : (fun ξ : Fin d → ℝ => ∫ t in Ioi (0:ℝ), ‖Function.uncurry F (ξ, t)‖) = fun ξ => (1 - Real.cos (ξ ⬝ᵥ z)) * (Real.Gamma σ * (1 + euclid ξ ^ 2) ^ (-σ)) := funext fun ξ => by
      rw [← V, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => Real.norm_of_nonneg (nn ξ t ht)
    rw [e]
    refine (((japan_int (d := d) (σ := σ) (by rw [hσ]; linarith)).const_mul (Real.Gamma σ)).const_mul 2).mono' (by fun_prop) (.of_forall fun ξ => ?_)
    have p : 0 ≤ Real.Gamma σ * (1 + euclid ξ ^ 2) ^ (-σ) := by have := v0 ξ; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (cs ξ).1 p)]
    exact mul_le_mul_of_nonneg_right (cs ξ).2 p
  have sw := integral_integral_swap int
  have R : ∀ t ∈ Ioi (0:ℝ), ∫ ξ : Fin d → ℝ, F ξ t = Real.pi ^ ((d:ℝ) / 2) * (t ^ (ν - 1) * Real.exp (-t) * (1 - Real.exp (-euclid z ^ 2 / (4 * t)))) := fun t (t0 : 0 < t) => by
    obtain ⟨I1, V1⟩ := gauss_wave_all t0 z
    obtain ⟨I2, V2⟩ := gauss_wave_all t0 (0 : Fin d → ℝ)
    simp only [dotProduct_zero, Real.cos_zero, one_mul] at I2 V2
    rw [euclid_zero_iff.2 rfl] at V2
    have e : (fun ξ => F ξ t) = fun ξ => t ^ (σ - 1) * Real.exp (-t) * (Real.exp (-t * euclid ξ ^ 2) - Real.cos (ξ ⬝ᵥ z) * Real.exp (-t * euclid ξ ^ 2)) := funext fun ξ => by
      have : Real.exp (-((1 + euclid ξ ^ 2) * t)) = Real.exp (-t) * Real.exp (-t * euclid ξ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      simp only [F, this]; ring
    rw [e, integral_const_mul, integral_sub I2 I1, V1, V2]
    have p : t ^ (σ - 1) * (Real.pi / t) ^ ((d:ℝ) / 2) = Real.pi ^ ((d:ℝ) / 2) * t ^ (ν - 1) := by
      rw [Real.div_rpow pp.le t0.le, mul_div_assoc', div_eq_iff (by positivity), mul_assoc, ← Real.rpow_add t0, mul_comm]; congr 2; rw [hσ]; ring
    have z1 : Real.exp (-0 ^ 2 / (4 * t)) = 1 := by simp
    rw [z1]
    calc _ = t ^ (σ - 1) * (Real.pi / t) ^ ((d:ℝ) / 2) * (Real.exp (-t) * (1 - Real.exp (-euclid z ^ 2 / (4 * t)))) := by ring
      _ = _ := by rw [p]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi R, integral_const_mul] at sw
  have k : kern (maternDensity d ν) z = (Real.pi ^ ((d:ℝ) / 2) * Real.Gamma ν)⁻¹ * ∫ ξ : Fin d → ℝ, ∫ t in Ioi (0:ℝ), F ξ t := by
    unfold kern; rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [F]; rw [integral_const_mul, V]; simp only [maternDensity]; rw [← hσ, div_eq_mul_inv]; ring
  rw [k, sw, mul_inv]
  have : Real.pi ^ ((d:ℝ) / 2) ≠ 0 := by positivity
  rw [mul_assoc, mul_left_comm (Real.Gamma ν)⁻¹, ← mul_assoc, inv_mul_cancel₀ this, one_mul]

/-- **Matérn kernels** of smoothness `ν > 1 / 2` satisfy both conditions of the kernel law with calibration error, with `q = 2 ν`. -/
theorem matern_conditions (hd : 1 ≤ d) (h : 1 / 2 < ν) : (∀ z : Fin d → ℝ, fieldKer (maternField ν) z = 1 - matern ν z) ∧ (∀ z, kern (maternDensity d ν) z = 1 - matern ν z) ∧
    (∃ (D : ℕ) (C : ℝ), 0 < C ∧ IsField (maternField ν : (Fin d → ℝ) → Fin d → ℝ) (2 * ν - 1) D C) ∧ ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ Spectrum ((d + 2 * ν) / 2) c₁ c₂ (maternDensity d ν) := by
  have h0 : 0 < ν := by linarith
  exact ⟨matern_ker h0, matern_kern h0, mix_field (maternWeight_ok h0) hd (by linarith), matern_spectrum hd h0⟩

/-- A field and a density for the same kernel give both bounds. -/
theorem both_bounds {Φ : (Fin d → ℝ) → Fin d → ℝ} {q C c₁ c₂ : ℝ} {D : ℕ} {dens : (Fin d → ℝ) → ℝ} (hd : 1 ≤ d) (h1 : 1 < q) (C0 : 0 < C) (hΦ : IsField Φ (q - 1) D C) (c1 : 0 < c₁) (c2 : 0 < c₂) (spec : Spectrum ((d + q) / 2) c₁ c₂ dens)
    (ker : ∀ z, fieldKer Φ z = kern dens z) :
    (∃ c, 0 < c ∧ ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (x : S → Fin d → ℝ) (y : T → Fin d → ℝ), (∀ s, InCube (x s)) → (∀ t, InCube (y t)) →
      ∀ (β : ι → S → ℝ) (α : ι → T → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g t, 0 ≤ α g t) → (∀ g, ∑ s, β g s = 1) → (∀ g, ∑ t, α g t = 1) →
      ∀ (u : ι → S → Fin d → ℝ) (o : ι → T → Fin d → ℝ) (ε : ℝ), (∀ g, ∑ s, β g s * euclid (u g s - x s) ≤ ε) → (∀ g, ∑ t, α g t * euclid (o g t - y t) ≤ ε) →
      ∀ (k : ℕ) (E : ℝ), 1 ≤ k → (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β u v - fieldConc Φ y α o v ≤ E) →
      ∀ w, IsBlend w → fieldConc Φ x β u w - fieldConc Φ y α o w ≤ E + c * ((k:ℝ) ^ (-(1 + q / d)) + ε * (k:ℝ) ^ (-(1 + (q - 1) / d)))) ∧
    ∃ c, 0 < c ∧ ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 ≤ ε → ε ≤ 1 →
      ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ) (u : S → Fin d → ℝ), (∀ s, InCube (x s)) ∧ (∀ s, InCube (u s)) ∧
        (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * u s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
        (∀ g, ∑ s, β g s * euclid (u s - x s) ≤ ε) ∧
        (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β (fun _ => u) v - fieldConc Φ x α (fun _ => x) v ≤ 0) ∧
        ∃ w, IsBlend w ∧ c * ((k:ℝ) ^ (-(1 + q / d)) + ε * (k:ℝ) ^ (-(1 + (q - 1) / d))) ≤ fieldConc Φ x β (fun _ => u) w - fieldConc Φ x α (fun _ => x) w := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · obtain ⟨c, c0, H⟩ := field_error_upper hd (by linarith : 0 < q - 1) C0 D
    refine ⟨c, c0, fun ι S T _ _ _ x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hE w hw => ?_⟩
    have := H _ hΦ ι S T x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hE w hw
    rwa [sub_add_cancel] at this
  · rw [show q - 1 = 2 * ((d + q) / 2) - d - 1 by ring] at hΦ
    have := kernel_error_lower hd (by linarith) c1 c2 spec C0 hΦ ker
    rwa [show 2 * ((d + q) / 2) / (d:ℝ) = 1 + q / d by field_simp, show (2 * ((d + q) / 2) - 1) / (d:ℝ) = 1 + (q - 1) / d by field_simp; ring] at this

end BlendAudit
