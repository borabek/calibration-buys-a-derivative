import BlendAudit.KernelSharpUpper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Energy of signed weights on a lattice

Weights `ν` with sum zero on different points of a lattice of width `a` have energy at least `c₁ (1 + π / a) ^ (-2σ) (2π / a) ^ d ∑ ν²`.
Only the frequencies of one period are used. There the waves of different lattice points are orthogonal.
-/

open Finset MeasureTheory
open scoped Real

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

/-- One period of the frequencies. -/
noncomputable def period (d : ℕ) (a : ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Ioc (-(π / a)) (π / a)

lemma period_meas (a : ℝ) : MeasurableSet (period d a) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma wave_int {a : ℝ} (ha : 0 < a) (z : ℤ) : ∫ t in Set.Ioc (-(π / a)) (π / a), Complex.exp (((a * z : ℝ) : ℂ) * Complex.I * t) = if z = 0 then ((2 * π / a : ℝ) : ℂ) else 0 := by
  have le : -(π / a) ≤ π / a := by have := div_pos Real.pi_pos ha; linarith
  rw [← intervalIntegral.integral_of_le le]
  split_ifs with h
  · subst h; simp; ring
  · have c0 : ((a * z : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast mul_ne_zero ha.ne' (by exact_mod_cast h)) Complex.I_ne_zero
    rw [integral_exp_mul_complex c0, div_eq_zero_iff]; left
    have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have e1 : ((a * z : ℝ) : ℂ) * Complex.I * ((π / a : ℝ) : ℂ) = z * (π * Complex.I) := by push_cast; field_simp
    have e2 : ((a * z : ℝ) : ℂ) * Complex.I * ((-(π / a) : ℝ) : ℂ) = z * (π * Complex.I) - z * (2 * π * Complex.I) := by push_cast; field_simp; ring
    rw [e1, e2, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, sub_self]

/-- The waves of different lattice points are orthogonal on a period. -/
lemma period_cos {a : ℝ} (ha : 0 < a) (z : Fin d → ℤ) : ∫ ξ in period d a, Real.cos (ξ ⬝ᵥ (a • fun i => (z i : ℝ))) = if z = 0 then (2 * π / a) ^ d else 0 := by
  have prod : ∀ ξ : Fin d → ℝ, Complex.exp ((ξ ⬝ᵥ (a • fun i => (z i : ℝ)) : ℝ) * Complex.I) = ∏ i, Complex.exp (((a * z i : ℝ) : ℂ) * Complex.I * ξ i) := fun ξ => by
    rw [← Complex.exp_sum]; congr 1; simp only [dotProduct, Pi.smul_apply, smul_eq_mul]; push_cast; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  have full : ∫ ξ in period d a, Complex.exp ((ξ ⬝ᵥ (a • fun i => (z i : ℝ)) : ℝ) * Complex.I) = if z = 0 then (((2 * π / a) ^ d : ℝ) : ℂ) else 0 := by
    simp only [prod, period]
    rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun (i : Fin d) (t : ℝ) => Complex.exp (((a * z i : ℝ) : ℂ) * Complex.I * t))]
    simp only [wave_int ha]
    split_ifs with h
    · subst h; simp [div_pow]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have fin : IsFiniteMeasure (volume.restrict (period d a)) := ⟨by
    rw [Measure.restrict_apply_univ, period, volume_pi_pi]; exact ENNReal.prod_lt_top fun i _ => by simp⟩
  have int : Integrable (fun ξ : Fin d → ℝ => Complex.exp ((ξ ⬝ᵥ (a • fun i => (z i : ℝ)) : ℝ) * Complex.I)) (volume.restrict (period d a)) :=
    Integrable.of_bound ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_dot _)).mul_const _)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ξ => by simp only [Complex.norm_exp_ofReal_mul_I]; exact le_rfl)
  have re := congrArg Complex.re full
  have sw : (∫ ξ in period d a, Complex.exp ((ξ ⬝ᵥ (a • fun i => (z i : ℝ)) : ℝ) * Complex.I)).re = ∫ ξ in period d a, Real.cos (ξ ⬝ᵥ (a • fun i => (z i : ℝ))) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re int]; exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => Complex.exp_ofReal_mul_I_re _)
  rw [← sw, re]; split_ifs
  · exact Complex.ofReal_re _
  · rfl

/-- **Lower bound for the energy on a lattice.** -/
theorem Spectrum.lattice {S : Type*} [Fintype S] (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (σ0 : 0 < σ) {a : ℝ} (ha : 0 < a) (o : Fin d → ℝ) (Z : S → Fin d → ℤ)
    (inj : Function.Injective Z) (x : S → Fin d → ℝ) (hx : ∀ s, x s = o + a • fun i => (Z s i : ℝ)) (ν : S → ℝ) (hν : ∑ s, ν s = 0) :
    c₁ * (1 + π / a) ^ (-(2 * σ)) * (2 * π / a) ^ d * ∑ s, ν s ^ 2 ≤ -∑ s, ∑ t, ν s * ν t * kern κ (x s - x t) := by
  classical
  let f : (Fin d → ℝ) → ℝ := fun ξ => ∑ s, ∑ t, ν s * ν t * Real.cos (ξ ⬝ᵥ (x s - x t))
  have fsq : ∀ ξ, f ξ = (∑ s, ν s * Real.cos (ξ ⬝ᵥ x s)) ^ 2 + (∑ s, ν s * Real.sin (ξ ⬝ᵥ x s)) ^ 2 := fun ξ => by
    simp only [f, sq, sum_mul_sum, ← sum_add_distrib, dotProduct_sub, Real.cos_sub]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have f0 : ∀ ξ, 0 ≤ f ξ := fun ξ => by rw [fsq]; positivity
  have zero : ∑ s, ∑ t, ν s * ν t = 0 := by rw [← sum_mul_sum, hν, zero_mul]
  have pt : ∀ ξ, ∑ s, ∑ t, -(ν s * ν t) * ((1 - Real.cos (ξ ⬝ᵥ (x s - x t))) * κ ξ) = f ξ * κ ξ := fun ξ => by
    have : ∑ s, ∑ t, -(ν s * ν t) * ((1 - Real.cos (ξ ⬝ᵥ (x s - x t))) * κ ξ) = f ξ * κ ξ - (∑ s, ∑ t, ν s * ν t) * κ ξ := by
      simp only [f, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    rw [this, zero, zero_mul, sub_zero]
  have ints : ∀ s t, Integrable fun ξ => -(ν s * ν t) * ((1 - Real.cos (ξ ⬝ᵥ (x s - x t))) * κ ξ) := fun s t => (h.kern_int c0 hd _).const_mul _
  have total : -∑ s, ∑ t, ν s * ν t * kern κ (x s - x t) = ∫ ξ, f ξ * κ ξ := by
    simp only [← pt]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => ints s t, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t _ => ints s t, ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by rw [integral_const_mul, kern]; ring
  have fint : Integrable fun ξ => f ξ * κ ξ := by
    simp only [← pt]; exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => ints s t
  have fin : IsFiniteMeasure (volume.restrict (period d a)) := ⟨by
    rw [Measure.restrict_apply_univ, period, volume_pi_pi]; exact ENNReal.prod_lt_top fun i _ => by simp⟩
  have cint : ∀ z, Integrable (fun ξ : Fin d → ℝ => Real.cos (ξ ⬝ᵥ z)) (volume.restrict (period d a)) := fun z =>
    Integrable.of_bound (Real.measurable_cos.comp (measurable_dot z)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ => Real.abs_cos_le_one _)
  have perf : ∫ ξ in period d a, f ξ = (2 * π / a) ^ d * ∑ s, ν s ^ 2 := by
    simp only [f]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (cint _).const_mul _, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t _ => (cint _).const_mul _, sum_eq_single s]
    · rw [integral_const_mul]
      have : x s - x s = a • fun i => (((0 : Fin d → ℤ) i : ℤ) : ℝ) := by ext i; simp
      rw [this, period_cos ha, ite_eq_left rfl]; ring
    · intro t _ ht
      rw [integral_const_mul]
      have : x s - x t = a • fun i => (((Z s - Z t) i : ℤ) : ℝ) := by rw [hx, hx]; ext i; simp; ring
      rw [this, period_cos ha, ite_eq_right (sub_ne_zero.2 fun e => ht (inj e).symm), mul_zero]
    · simp
  have lowκ : ∀ ξ ∈ period d a, c₁ * (1 + π / a) ^ (-(2 * σ)) ≤ κ ξ := fun ξ hξ => by
    refine le_trans ?_ (h.low ξ)
    have pa := div_pos Real.pi_pos ha
    have n : ‖ξ‖ ≤ π / a := (pi_norm_le_iff_of_nonneg pa.le).2 fun i => by
      have := hξ i (Set.mem_univ i); rw [Real.norm_eq_abs, abs_le]; exact ⟨this.1.le, this.2⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) c0.le
  rw [total]
  set l := c₁ * (1 + π / a) ^ (-(2 * σ)) with hl
  have fper : IntegrableOn f (period d a) := integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (cint _).const_mul _
  have mono : ∫ ξ in period d a, l * f ξ ≤ ∫ ξ in period d a, f ξ * κ ξ :=
    setIntegral_mono_on (f := fun ξ => l * f ξ) (g := fun ξ => f ξ * κ ξ) (fper.const_mul l) fint.integrableOn (period_meas a) fun ξ hξ => by
      show l * f ξ ≤ f ξ * κ ξ
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (lowκ ξ hξ) (f0 ξ)
  have big : ∫ ξ in period d a, f ξ * κ ξ ≤ ∫ ξ, f ξ * κ ξ := setIntegral_le_integral fint (Filter.Eventually.of_forall fun ξ => mul_nonneg (f0 ξ) (h.nonneg c0 ξ))
  have e : l * (2 * π / a) ^ d * ∑ s, ν s ^ 2 = ∫ ξ in period d a, l * f ξ := by rw [integral_const_mul, perf]; ring
  rw [e]; exact mono.trans big

set_option maxHeartbeats 1000000 in
/-- The kernel is small near zero, uniformly in the density. -/
lemma kern_small (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c2 : 0 < c₂) {ε : ℝ} (hε : 0 < ε) : ∃ r, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ (κ : (Fin d → ℝ) → ℝ) (c₁ : ℝ), 0 < c₁ → Spectrum σ c₁ c₂ κ →
    ∀ z, ‖z‖ ≤ r → kern κ z ≤ ε := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  set I0 := ∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ))
  have I1 : 0 ≤ I0 := integral_nonneg fun η => by positivity
  set W := 2 * c₂ * 2 ^ (2 * σ) * I0 with hW
  have W0 : 0 ≤ W := by positivity
  have γ0 : 0 < 2 * σ - d := by linarith
  set s := ⌈σ⌉₊
  have hs : σ ≤ s + 1 := (Nat.le_ceil σ).trans (by linarith)
  obtain ⟨b, b0, b1, hb⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ W * b ^ (2 * σ - d) ≤ ε / 2 := by
    refine ⟨min 1 ((ε / (2 * (W + 1))) ^ ((2 * σ - d)⁻¹)), by positivity, min_le_left _ _, ?_⟩
    calc W * (min 1 ((ε / (2 * (W + 1))) ^ ((2 * σ - d)⁻¹))) ^ (2 * σ - d) ≤ W * ((ε / (2 * (W + 1))) ^ ((2 * σ - d)⁻¹)) ^ (2 * σ - d) := by gcongr; exact min_le_right _ _
      _ = W * (ε / (2 * (W + 1))) := by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ γ0.ne', Real.rpow_one]
      _ ≤ (W + 1) * (ε / (2 * (W + 1))) := by gcongr; linarith
      _ = _ := by field_simp
  obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ d ^ 2 * r ^ 2 / b ^ 2 * c₂ ≤ ε / 2 := by
    refine ⟨min (1 / 4) (√(ε * b ^ 2 / (2 * (d ^ 2 * c₂)))), by positivity, min_le_left _ _, ?_⟩
    have : (min (1 / 4) (√(ε * b ^ 2 / (2 * (d ^ 2 * c₂))))) ^ 2 ≤ ε * b ^ 2 / (2 * (d ^ 2 * c₂)) :=
      (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc _ ≤ d ^ 2 * (ε * b ^ 2 / (2 * (d ^ 2 * c₂))) / b ^ 2 * c₂ := by gcongr
      _ = _ := by field_simp
  refine ⟨r, r0, r1, fun κ c₁ c0 h z hz => ?_⟩
  have jap : Integrable (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) := integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  have japs : Integrable (fun ξ : Fin d → ℝ => (1 + ‖b • ξ‖) ^ (-(2 * σ))) := (integrable_comp_smul_iff volume (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) b0.ne').2 jap
  have val : ∫ ξ : Fin d → ℝ, (1 + ‖b • ξ‖) ^ (-(2 * σ)) = b ^ (-(d:ℝ)) * I0 := by
    rw [Measure.integral_comp_smul volume (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) b, Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul, Real.rpow_neg b0.le, Real.rpow_natCast]
  have pt : ∀ ξ, (1 - Real.cos (ξ ⬝ᵥ z)) * κ ξ ≤ d ^ 2 * r ^ 2 / b ^ 2 * (min 1 (‖ξ‖ ^ 2) * κ ξ) + 2 * (c₂ * b ^ (2 * σ) * 2 ^ (2 * σ)) * (1 + ‖b • ξ‖) ^ (-(2 * σ)) := fun ξ => by
    have k := h.nonneg c0 ξ
    have w0 : 0 ≤ min 1 (‖ξ‖ ^ 2) * κ ξ := mul_nonneg (le_min zero_le_one (sq_nonneg _)) k
    by_cases hi : b * ‖ξ‖ ≤ 1
    · have a1 : 1 - Real.cos (ξ ⬝ᵥ z) ≤ d ^ 2 * r ^ 2 / b ^ 2 * min 1 (‖ξ‖ ^ 2) := by
        have p := Real.one_sub_sq_div_two_le_cos (x := ξ ⬝ᵥ z)
        have q : (ξ ⬝ᵥ z) ^ 2 ≤ d ^ 2 * r ^ 2 * ‖ξ‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow, ← mul_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ((dot_le ξ z).trans ?_) 2
          calc (d:ℝ) * (‖ξ‖ * ‖z‖) ≤ d * (‖ξ‖ * r) := by gcongr
            _ = _ := by ring
        have m : ‖ξ‖ ^ 2 ≤ 1 / b ^ 2 * min 1 (‖ξ‖ ^ 2) := by
          have ib : 1 ≤ 1 / b ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_one₀ b0.le b1
          rcases le_total 1 (‖ξ‖ ^ 2) with g | g
          · rw [min_eq_left g, mul_one, le_div_iff₀ (by positivity)]
            have := pow_le_one₀ (n := 2) (by positivity) hi
            nlinarith
          · rw [min_eq_right g]; exact le_mul_of_one_le_left (sq_nonneg _) ib
        have : d ^ 2 * r ^ 2 * ‖ξ‖ ^ 2 ≤ d ^ 2 * r ^ 2 * (1 / b ^ 2 * min 1 (‖ξ‖ ^ 2)) := by gcongr
        have e : d ^ 2 * r ^ 2 * (1 / b ^ 2 * min 1 (‖ξ‖ ^ 2)) = d ^ 2 * r ^ 2 / b ^ 2 * min 1 (‖ξ‖ ^ 2) := by ring
        nlinarith [sq_nonneg (ξ ⬝ᵥ z)]
      have := mul_le_mul_of_nonneg_right a1 k
      have t : 0 ≤ 2 * (c₂ * b ^ (2 * σ) * 2 ^ (2 * σ)) * (1 + ‖b • ξ‖) ^ (-(2 * σ)) := by positivity
      linarith
    · have ne : ξ ≠ 0 := by rintro rfl; simp at hi
      have f := h.scaled c2.le σ0 hs b0 ne
      rw [min_eq_left (one_le_pow₀ (not_le.1 hi).le), mul_one] at f
      have : (1 - Real.cos (ξ ⬝ᵥ z)) * κ ξ ≤ 2 * κ ξ := mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (ξ ⬝ᵥ z)]) k
      have t : 0 ≤ d ^ 2 * r ^ 2 / b ^ 2 * (min 1 (‖ξ‖ ^ 2) * κ ξ) := by positivity
      linarith
  calc kern κ z ≤ ∫ ξ, (d ^ 2 * r ^ 2 / b ^ 2 * (min 1 (‖ξ‖ ^ 2) * κ ξ) + 2 * (c₂ * b ^ (2 * σ) * 2 ^ (2 * σ)) * (1 + ‖b • ξ‖) ^ (-(2 * σ))) :=
        integral_mono (h.kern_int c0 hd z) ((h.int.const_mul _).add (japs.const_mul _)) pt
    _ = d ^ 2 * r ^ 2 / b ^ 2 * (∫ ξ, min 1 (‖ξ‖ ^ 2) * κ ξ) + W * (b ^ (2 * σ) * b ^ (-(d:ℝ))) := by
        rw [integral_add (h.int.const_mul _) (japs.const_mul _), integral_const_mul, integral_const_mul, val]; ring
    _ ≤ d ^ 2 * r ^ 2 / b ^ 2 * c₂ + W * b ^ (2 * σ - d) := by
        rw [← Real.rpow_add b0, ← sub_eq_add_neg]; exact add_le_add (mul_le_mul_of_nonneg_left h.int_le (by positivity)) le_rfl
    _ ≤ _ := by linarith

/-- The kernel is large at the far corner, uniformly in the density. -/
lemma kern_corner (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c1 : 0 < c₁) : ∃ g, 0 < g ∧ ∀ (κ : (Fin d → ℝ) → ℝ) (c₂ : ℝ), Spectrum σ c₁ c₂ κ → g ≤ kern κ fun _ => 1 := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have jap : Integrable (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) := integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  let f : (Fin d → ℝ) → ℝ := fun ξ => (1 - Real.cos (ξ ⬝ᵥ fun _ => 1)) * (c₁ * (1 + ‖ξ‖) ^ (-(2 * σ)))
  have cd : Continuous fun ξ : Fin d → ℝ => ξ ⬝ᵥ fun _ => (1:ℝ) := by unfold dotProduct; fun_prop
  have n0 : ∀ ξ : Fin d → ℝ, 0 ≤ c₁ * (1 + ‖ξ‖) ^ (-(2 * σ)) := fun ξ => by positivity
  have co : Continuous f := (continuous_const.sub (Real.continuous_cos.comp cd)).mul
    (continuous_const.mul ((continuous_const.add continuous_norm).rpow_const fun ξ => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg ξ)))))
  have fi : Integrable f := by
    refine ((jap.const_mul c₁).const_mul 2).mono' co.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [Real.cos_le_one (ξ ⬝ᵥ fun _ => 1)]) (n0 ξ))]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (ξ ⬝ᵥ fun _ => 1)]) (n0 ξ)
  have pos : 0 < ∫ ξ, f ξ := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := fun _ => π / d) co fi (fun ξ => mul_nonneg (by linarith [Real.cos_le_one (ξ ⬝ᵥ fun _ => 1)]) (n0 ξ)) ?_
    have : (fun _ : Fin d => π / d) ⬝ᵥ (fun _ => (1:ℝ)) = π := by simp [dotProduct]; field_simp
    simp only [f, this, Real.cos_pi]; positivity
  refine ⟨_, pos, fun κ c₂ h => integral_mono fi (h.kern_int c1 hd _) fun ξ => ?_⟩
  exact mul_le_mul_of_nonneg_left (h.low ξ) (by linarith [Real.cos_le_one (ξ ⬝ᵥ fun _ => 1)])

end BlendAudit
