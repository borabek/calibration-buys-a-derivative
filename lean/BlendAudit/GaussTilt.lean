import Mathlib

/-!
# Gaussian laws with a covariance matrix as tilted standard laws

For a positive definite matrix `S` the centred Gaussian law with covariance `S` has the density `exp ((x ⬝ x - x ⬝ S⁻¹ x - log det S) / 2)` with respect to the standard Gaussian law.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace ENNReal MatrixOrder

namespace BlendAudit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the density, twice. -/
noncomputable def tilt2 (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ x - x ⬝ᵥ S⁻¹ *ᵥ x - Real.log S.det

/-- The constant of the standard Gaussian density. -/
noncomputable def gaussC (ι : Type*) [Fintype ι] : ℝ := ((2 * Real.pi) ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) / 2 : ℝ))⁻¹

lemma gaussC_pos : 0 < gaussC ι := by unfold gaussC; positivity

lemma std_density : stdGaussian (EuclideanSpace ℝ ι) = (volume : Measure (EuclideanSpace ℝ ι)).withDensity fun x => ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2))) := by
  have cpos := gaussC_pos (ι := ι)
  have key : ∀ t : EuclideanSpace ℝ ι, ∫ v, (gaussC ι * Real.exp (-(‖v‖ ^ 2 / 2)) : ℝ) • Complex.exp (⟪v, t⟫ * Complex.I) = Complex.exp (-‖t‖ ^ 2 / 2) := fun t => by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι) (b := 1 / 2) (by norm_num) Complex.I t
    have e : ∀ v : EuclideanSpace ℝ ι, (gaussC ι * Real.exp (-(‖v‖ ^ 2 / 2)) : ℝ) • Complex.exp (⟪v, t⟫ * Complex.I) = (gaussC ι : ℂ) * Complex.exp (-(1 / 2) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := fun v => by
      rw [Complex.real_smul, Complex.exp_add]; push_cast; rw [real_inner_comm]; ring_nf
    simp only [e]; rw [integral_const_mul, h]
    have c : (gaussC ι : ℂ) * ((Real.pi : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℂ) / 2) = 1 := by
      have : ((Real.pi : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℂ) / 2) = (((2 * Real.pi) ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by positivity)]; push_cast; congr 1; ring
      rw [this, gaussC, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    rw [← mul_assoc, c, one_mul, Complex.I_sq]; congr 1; ring
  have md : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2))) := by fun_prop
  have int : ∀ t : EuclideanSpace ℝ ι, ∫ v, Complex.exp (⟪v, t⟫ * Complex.I) ∂(volume.withDensity fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2)))) = Complex.exp (-‖t‖ ^ 2 / 2) := fun t => by
    rw [integral_withDensity_eq_integral_toReal_smul md (.of_forall fun x => ENNReal.ofReal_lt_top), ← key t]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only; rw [ENNReal.toReal_ofReal (by positivity)]
  have ig : Integrable fun x : EuclideanSpace ℝ ι => gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2)) := by
    by_contra n
    have h := key 0
    have : ∫ v : EuclideanSpace ℝ ι, (gaussC ι * Real.exp (-(‖v‖ ^ 2 / 2)) : ℝ) • Complex.exp (⟪v, (0 : EuclideanSpace ℝ ι)⟫ * Complex.I) = ((∫ v : EuclideanSpace ℝ ι, gaussC ι * Real.exp (-(‖v‖ ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; refine integral_congr_ae (.of_forall fun v => ?_); simp
    rw [this, integral_undef n] at h; simp at h
  have fin : IsFiniteMeasure (volume.withDensity fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2)))) := isFiniteMeasure_withDensity_ofReal ig.2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply, int t]

/-- **The density of a Gaussian law.** -/
theorem gauss_density {S : Matrix ι ι ℝ} (hS : S.PosDef) : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).withDensity fun x => ENNReal.ofReal (Real.exp (tilt2 S x / 2)) := by
  set R := CFC.sqrt S with hR
  have RR : R * R = S := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have Rs : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have dd : R.det * R.det = S.det := by rw [← det_mul, RR]
  have dS := hS.det_pos
  have dR : R.det ≠ 0 := fun h => by rw [h] at dd; simp at dd; linarith
  have uR : IsUnit R.det := isUnit_iff_ne_zero.2 dR
  let T := toEuclideanCLM (𝕜 := ℝ) R
  let T' := toEuclideanCLM (𝕜 := ℝ) R⁻¹
  have TT : ∀ x, T' (T x) = x := fun x => by
    have : (T' * T) x = x := by simp only [T, T']; rw [← map_mul, nonsing_inv_mul _ uR, map_one]; rfl
    exact this
  have TT' : ∀ x, T (T' x) = x := fun x => by
    have : (T * T') x = x := by simp only [T, T']; rw [← map_mul, mul_nonsing_inv _ uR, map_one]; rfl
    exact this
  have nrm : ∀ x, ‖T' x‖ ^ 2 = x ⬝ᵥ S⁻¹ *ᵥ x := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    have e : ∀ i, (T' x) i = (R⁻¹ *ᵥ x) i := fun i => rfl
    have : ∑ i, (T' x) i ^ 2 = (R⁻¹ *ᵥ x) ⬝ᵥ (R⁻¹ *ᵥ x) := by simp only [dotProduct, e, sq]
    rw [this, dotProduct_mulVec, vecMul_mulVec, ← RR, Matrix.mul_inv_rev, transpose_nonsing_inv, Rs, ← dotProduct_mulVec]
  have det : LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = R.det := by
    have : (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = toLpLin 2 2 R := rfl
    rw [this]; simp
  have d0 : LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0 := by rw [det]; exact dR
  have vol := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (EuclideanSpace ℝ ι)) d0
  rw [det] at vol
  have cpos := gaussC_pos (ι := ι)
  have m1 : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2))) := by fun_prop
  have m2 : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (Real.exp (tilt2 S x / 2)) := by
    have : Continuous fun x : EuclideanSpace ℝ ι => tilt2 S x := by unfold tilt2 dotProduct mulVec dotProduct; fun_prop
    exact ((this.div_const 2).rexp).measurable.ennreal_ofReal
  have mT : Measurable T := T.continuous.measurable
  have mT' : Measurable T' := T'.continuous.measurable
  have law : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map T := by
    unfold multivariateGaussian; simp only [zero_add]; rfl
  rw [law, std_density]
  have pt : ∀ x : EuclideanSpace ℝ ι, ENNReal.ofReal |R.det⁻¹| * ENNReal.ofReal (gaussC ι * Real.exp (-(‖T' x‖ ^ 2 / 2))) = ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2))) * ENNReal.ofReal (Real.exp (tilt2 S x / 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : |R.det⁻¹| = Real.exp (-(Real.log S.det / 2)) := by
      rw [← dd, ← sq, ← sq_abs, Real.log_pow, abs_inv, Real.exp_neg]
      push_cast; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 dR)]
    have e2 : ‖x‖ ^ 2 = x ⬝ᵥ x := by rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
    rw [e1, nrm, e2, tilt2, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  refine Measure.ext fun s ms => ?_
  rw [Measure.map_apply mT ms, withDensity_apply _ (mT ms), withDensity_apply _ ms, setLIntegral_withDensity_eq_setLIntegral_mul _ m1 m2 ms]
  have m3 : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussC ι * Real.exp (-(‖T' x‖ ^ 2 / 2))) := m1.comp mT'
  have step : ∫⁻ x in T ⁻¹' s, ENNReal.ofReal (gaussC ι * Real.exp (-(‖x‖ ^ 2 / 2))) = ∫⁻ x in s, ENNReal.ofReal (gaussC ι * Real.exp (-(‖T' x‖ ^ 2 / 2))) ∂((volume : Measure (EuclideanSpace ℝ ι)).map T) := by
    rw [setLIntegral_map ms m3 mT]; simp only [TT]
  rw [step, show (volume : Measure (EuclideanSpace ℝ ι)).map T = _ from vol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ m3]
  simp only [pt]; rfl

end BlendAudit
