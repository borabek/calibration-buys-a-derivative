import BlendAudit.GaussTilt

/-!
# Linear images and empirical covariance matrices of Gaussian vectors

A vector on `ι × Fin m` stands for `m` independent vectors on `ι`. Its Gram matrix is the empirical covariance.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace ENNReal

namespace BlendAudit

section maps
variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- Reading a vector at the places `e`. -/
noncomputable def readAt (e : κ → κ') (x : EuclideanSpace ℝ κ') : EuclideanSpace ℝ κ := toLp 2 fun i => x (e i)

omit [DecidableEq κ] [DecidableEq κ'] [Fintype κ] [Fintype κ'] in
@[simp] lemma pull_apply (e : κ → κ') (x : EuclideanSpace ℝ κ') (i : κ) : readAt e x i = x (e i) := rfl

omit [DecidableEq κ] [DecidableEq κ'] in
lemma pull_meas (e : κ → κ') : Measurable (readAt e) := by unfold readAt; fun_prop

lemma quad_pull (e : κ → κ') (S : Matrix κ' κ' ℝ) (t : κ → ℝ) :
    (fun a => ∑ i, if e i = a then t i else 0) ⬝ᵥ S *ᵥ (fun a => ∑ i, if e i = a then t i else 0) = t ⬝ᵥ S.submatrix e e *ᵥ t := by
  have h : ∀ (f : κ' → ℝ), ∑ a, (∑ i, if e i = a then t i else 0) * f a = ∑ i, t i * f (e i) := fun f => by
    simp only [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]; simp
  have h' : ∀ (f : κ' → ℝ), ∑ a, f a * (∑ i, if e i = a then t i else 0) = ∑ i, f (e i) * t i := fun f => by
    simp only [Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]; simp
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [h]; simp only [h']

/-- Some coordinates of a Gaussian vector. -/
theorem gauss_pull (e : κ → κ') {S : Matrix κ' κ' ℝ} (hS : S.PosSemidef) : (multivariateGaussian 0 S).map (readAt e) = multivariateGaussian 0 (S.submatrix e e) := by
  have p : IsProbabilityMeasure ((multivariateGaussian 0 S).map (readAt e)) := (Measure.isProbabilityMeasure_map_iff (pull_meas e).aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian (hS.submatrix e), charFun_apply, integral_map (pull_meas e).aemeasurable (by fun_prop)]
  let s : EuclideanSpace ℝ κ' := toLp 2 fun a => ∑ i, if e i = a then t i else 0
  have : ∀ x : EuclideanSpace ℝ κ', ⟪readAt e x, t⟫ = ⟪x, s⟫ := fun x => by
    simp only [PiLp.inner_apply, pull_apply, s, RCLike.inner_apply, conj_trivial, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; simp
  simp only [this]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  simp only [inner_zero_right, s]
  rw [quad_pull]

/-- Linear images of a standard Gaussian vector. -/
theorem std_lin (A : Matrix κ κ' ℝ) : (stdGaussian (EuclideanSpace ℝ κ')).map (fun x => toLp 2 (A *ᵥ x.ofLp)) = multivariateGaussian 0 (A * Aᵀ) := by
  have mA : Measurable fun x : EuclideanSpace ℝ κ' => (toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ) := by
    have : Continuous fun x : EuclideanSpace ℝ κ' => (toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ) := by unfold mulVec dotProduct; fun_prop
    exact this.measurable
  have p : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ κ')).map fun x => (toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ)) := (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
  have pA : (A * Aᵀ).PosSemidef := by have := posSemidef_self_mul_conjTranspose A; rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian pA, charFun_apply, integral_map mA.aemeasurable (by fun_prop)]
  let s : EuclideanSpace ℝ κ' := toLp 2 (Aᵀ *ᵥ t.ofLp)
  have e : ∀ x : EuclideanSpace ℝ κ', ⟪(toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ), t⟫ = ⟪x, s⟫ := fun x => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, s]
    rw [dotProduct_mulVec, ← mulVec_transpose]
  simp only [e]
  rw [← charFun_apply, charFun_stdGaussian]
  have n : ‖s‖ ^ 2 = t ⬝ᵥ (A * Aᵀ) *ᵥ t := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∑ i, s i ^ 2 = (Aᵀ *ᵥ t.ofLp) ⬝ᵥ (Aᵀ *ᵥ t.ofLp) := by simp only [dotProduct, sq]; rfl
    rw [this, ← mulVec_mulVec, dotProduct_mulVec t.ofLp A, ← mulVec_transpose]
  rw [← Complex.ofReal_pow, n]; simp [neg_div]

lemma std_pull {e : κ → κ'} (he : Function.Injective e) : (stdGaussian (EuclideanSpace ℝ κ')).map (readAt e) = stdGaussian (EuclideanSpace ℝ κ) := by
  rw [← multivariateGaussian_zero_one, ← multivariateGaussian_zero_one, gauss_pull e PosSemidef.one, submatrix_one e he]

end maps

section copies
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The covariance matrix of `m` independent copies. -/
def copies (m : ℕ) (S : Matrix ι ι ℝ) : Matrix (ι × Fin m) (ι × Fin m) ℝ := blockDiagonal fun _ => S

omit [Fintype ι] in
lemma copies_one : copies m (1 : Matrix ι ι ℝ) = 1 := blockDiagonal_one

lemma copies_mul (S T : Matrix ι ι ℝ) : copies m (S * T) = copies m S * copies m T := blockDiagonal_mul _ _

lemma copies_det (S : Matrix ι ι ℝ) : (copies m S).det = S.det ^ m := by simp [copies, det_blockDiagonal]

lemma copies_quad (S : Matrix ι ι ℝ) (x : ι × Fin m → ℝ) : x ⬝ᵥ copies m S *ᵥ x = ∑ l, (fun i => x (i, l)) ⬝ᵥ S *ᵥ (fun i => x (i, l)) := by
  simp only [dotProduct, mulVec, copies, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

lemma copies_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) : (copies m S).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · have := hS.isHermitian; rw [IsHermitian, copies, blockDiagonal_conjTranspose]; congr 1; funext l; exact this
  · rw [star_trivial, copies_quad]
    obtain ⟨⟨i, l⟩, h⟩ := Function.ne_iff.1 hx
    have q := fun l => hS.posSemidef.dotProduct_mulVec_nonneg fun i => x (i, l)
    simp only [star_trivial] at q
    refine Finset.sum_pos' (fun l _ => q l) ⟨l, Finset.mem_univ l, ?_⟩
    have := hS.dotProduct_mulVec_pos (x := fun i => x (i, l)) fun h' => h (congrFun h' i)
    rwa [star_trivial] at this

lemma copies_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) : (copies m S)⁻¹ = copies m S⁻¹ :=
  inv_eq_right_inv (by rw [← copies_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne'), copies_one])

/-- The empirical covariance matrix. -/
noncomputable def empCov (x : ι × Fin m → ℝ) : Matrix ι ι ℝ := of fun i j => (∑ l, x (i, l) * x (j, l)) / m

/-- The exponent of the density as a function of the empirical covariance. -/
noncomputable def slope (S G : Matrix ι ι ℝ) : ℝ := ((1 - S⁻¹) * G).trace - Real.log S.det

omit [DecidableEq ι] in
lemma quad_gram (hm : 0 < m) (S : Matrix ι ι ℝ) (x : ι × Fin m → ℝ) : ∑ l, (fun i => x (i, l)) ⬝ᵥ S *ᵥ (fun i => x (i, l)) = m * (S * empCov x).trace := by
  have m0 : (m:ℝ) ≠ 0 := by positivity
  have a : ∀ l, (fun i => x (i, l)) ⬝ᵥ S *ᵥ (fun i => x (i, l)) = ∑ i, ∑ j, S i j * (x (j, l) * x (i, l)) := fun l => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have b : (m:ℝ) * (S * empCov x).trace = ∑ i, ∑ j, S i j * ∑ l, x (j, l) * x (i, l) := by
    simp only [trace, diag]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [empCov, of_apply]; field_simp
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma tilt_copies (hm : 0 < m) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : ι × Fin m → ℝ) : tilt2 (copies m S) x = m * slope S (empCov x) := by
  have q1 := (copies_quad (m := m) (1 : Matrix ι ι ℝ) x).trans (quad_gram hm _ x)
  rw [copies_one, one_mulVec] at q1
  rw [tilt2, copies_inv hS, copies_quad, quad_gram hm, copies_det, Real.log_pow, q1, slope, sub_mul, trace_sub]; ring

omit [Fintype ι] in
lemma gram_meas : Measurable fun x : EuclideanSpace ℝ (ι × Fin m) => empCov (m := m) x := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [empCov, of_apply]; fun_prop

end copies

end BlendAudit
