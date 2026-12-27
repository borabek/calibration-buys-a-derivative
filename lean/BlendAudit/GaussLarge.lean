import BlendAudit.GaussMaps

/-!
# The empirical covariance matrix converges
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Topology
open scoped RealInnerProductSpace ENNReal MatrixOrder

namespace BlendAudit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fourth moment. -/
noncomputable def fourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

lemma mem4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  refine this.congr (.of_forall fun x => ?_)
  simp only [id, Real.norm_eq_abs]; exact Even.pow_abs (by decide) x

lemma one_coord {κ : Type*} [Fintype κ] (a : κ) {f : ℝ → ℝ} (hf : Continuous f) : ∫ x : κ → ℝ, f (x a) ∂(Measure.pi fun _ => gaussianReal 0 1) = ∫ x, f x ∂gaussianReal 0 1 := by
  have ev : MeasurePreserving (fun x : κ → ℝ => x a) (Measure.pi fun _ => gaussianReal 0 1) (gaussianReal 0 1) := measurePreserving_eval _ a
  have := integral_map (μ := Measure.pi fun _ : κ => gaussianReal 0 1) ev.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [ev.map_eq] at this; exact this.symm

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
/-- One entry of the empirical covariance of a standard vector is close to its mean. -/
lemma entry_close (m0 : 0 < m) (i j : ι) {δ : ℝ} (δ0 : 0 < δ) :
    (Measure.pi fun _ : ι × Fin m => gaussianReal 0 1) {x | δ ≤ |empCov (m := m) x i j - (1 : Matrix ι ι ℝ) i j|} ≤ ENNReal.ofReal (fourth / (δ ^ 2 * m)) := by
  set P := Measure.pi fun _ : ι × Fin m => gaussianReal 0 1 with hP
  let Y : Fin m → (ι × Fin m → ℝ) → ℝ := fun l x => x (i, l) * x (j, l)
  have ind : iIndepFun (fun (a : ι × Fin m) (x : ι × Fin m → ℝ) => x a) P := iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have ev : ∀ a, MeasurePreserving (fun x : ι × Fin m → ℝ => x a) P (gaussianReal 0 1) := fun a => measurePreserving_eval _ a
  have i4 : ∀ a, Integrable (fun x : ι × Fin m → ℝ => x a ^ 4) P := fun a => (ev a).integrable_comp_of_integrable mem4
  have e4 : ∀ a, ∫ x : ι × Fin m → ℝ, x a ^ 4 ∂P = fourth := fun a => one_coord a (f := fun x => x ^ 4) (by fun_prop)
  have mY : ∀ l, Measurable (Y l) := fun l => by fun_prop
  have sqle : ∀ l x, Y l x ^ 2 ≤ (x (i, l) ^ 4 + x (j, l) ^ 4) / 2 := fun l x => by
    simp only [Y]; nlinarith [sq_nonneg (x (i, l) ^ 2 - x (j, l) ^ 2)]
  have isq : ∀ l, Integrable (fun x => Y l x ^ 2) P := fun l => (((i4 (i, l)).add (i4 (j, l))).div_const 2).mono' ((mY l).pow_const 2).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sqle l x)
  have L2 : ∀ l, MemLp (Y l) 2 P := fun l => (memLp_two_iff_integrable_sq (mY l).aestronglyMeasurable).2 (isq l)
  have var : ∀ l, Var[Y l; P] ≤ fourth := fun l => by
    have v1 : Var[Y l; P] ≤ ∫ x, Y l x ^ 2 ∂P := by
      have := variance_le_expectation_sq (μ := P) (X := Y l) (mY l).aestronglyMeasurable
      simpa only [Pi.pow_apply] using this
    have i5 : Integrable (fun x : ι × Fin m → ℝ => (x (i, l) ^ 4 + x (j, l) ^ 4) / 2) P := ((i4 (i, l)).add (i4 (j, l))).div_const 2
    have v2 : ∫ x, Y l x ^ 2 ∂P ≤ ∫ x, (x (i, l) ^ 4 + x (j, l) ^ 4) / 2 ∂P := integral_mono (isq l) i5 (sqle l)
    have v3 : ∫ x, (x (i, l) ^ 4 + x (j, l) ^ 4) / 2 ∂P = (fourth + fourth) / 2 := by rw [integral_div, integral_add (i4 _) (i4 _), e4, e4]
    linarith
  have mean : ∀ l, ∫ x, Y l x ∂P = (1 : Matrix ι ι ℝ) i j := fun l => by
    by_cases h : i = j
    · subst h
      simp only [Y]; rw [one_coord (i, l) (f := fun x => x * x) (by fun_prop), one_apply_eq]
      have v := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at v
      simpa [sq, integral_id_gaussianReal] using v
    · rw [one_apply_ne h]
      have := (ind.indepFun (i := (i, l)) (j := (j, l)) fun k => h (Prod.ext_iff.1 k).1).integral_fun_mul_eq_mul_integral (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
      simp only [Y]; rw [this]
      rw [one_coord (i, l) (f := fun x => x) (by fun_prop), integral_id_gaussianReal, zero_mul]
  have pw : Set.Pairwise (↑(Finset.univ : Finset (Fin m))) fun l l' => Y l ⟂ᵢ[P] Y l' := fun l _ l' _ ne => by
    have := ind.indepFun_prodMk_prodMk (fun a => measurable_pi_apply a) (i, l) (j, l) (i, l') (j, l') (by simp [ne]) (by simp [ne]) (by simp [ne]) (by simp [ne])
    exact this.comp (φ := fun z : ℝ × ℝ => z.1 * z.2) (ψ := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) (by fun_prop)
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have vs : Var[∑ l, Y l; P] ≤ m * fourth := by
    rw [IndepFun.variance_sum (fun l _ => L2 l) pw]
    refine (Finset.sum_le_sum fun l _ => var l).trans_eq ?_; simp
  have cheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun l _ => L2 l) (mul_pos mr δ0)
  have es : ∫ x, (∑ l, Y l) x ∂P = m * (1 : Matrix ι ι ℝ) i j := by
    simp only [Finset.sum_apply]; rw [integral_finsetSum _ fun l _ => (L2 l).integrable one_le_two]; simp [mean]
  rw [es] at cheb
  refine (measure_mono fun x hx => ?_).trans (cheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_ofPred_eq, Finset.sum_apply] at hx ⊢
    have : ∑ l, Y l x - m * (1 : Matrix ι ι ℝ) i j = m * (empCov (m := m) x i j - (1 : Matrix ι ι ℝ) i j) := by simp only [empCov, of_apply, Y]; field_simp
    rw [this, abs_mul, abs_of_pos mr]; exact mul_le_mul_of_nonneg_left hx mr.le
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have f0 : 0 ≤ fourth := integral_nonneg fun x => by positivity
    calc _ ≤ m * fourth * (δ ^ 2 * m) := by gcongr
      _ = _ := by ring

/-- **The law of large numbers for the empirical covariance.** -/
theorem gram_close {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {U : Set (Matrix ι ι ℝ)} (hU : U ∈ 𝓝 S) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (multivariateGaussian 0 (copies m S)) {x | empCov (m := m) x ∉ U} ≤ ENNReal.ofReal ε := by
  set R := CFC.sqrt S with hR
  have RR : R * R = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have Rs : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have cV : Continuous fun G : Matrix ι ι ℝ => R * G * R := by fun_prop
  have hV : (fun G : Matrix ι ι ℝ => R * G * R) ⁻¹' (interior U) ∈ 𝓝 (1 : Matrix ι ι ℝ) := cV.continuousAt.preimage_mem_nhds (by simpa [RR] using interior_mem_nhds.2 hU)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ G : Matrix ι ι ℝ, (∀ i j, |G i j - (1 : Matrix ι ι ℝ) i j| < δ) → R * G * R ∈ interior U := by
    have : (fun G : ι → ι → ℝ => R * (of G) * R) ⁻¹' (interior U) ∈ 𝓝 (fun i j => (1 : Matrix ι ι ℝ) i j) := hV
    obtain ⟨δ, δ0, h⟩ := Metric.mem_nhds_iff.1 this
    refine ⟨δ, δ0, fun G hG => h (a := fun i j => G i j) ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff δ0]; intro i
    rw [dist_pi_lt_iff δ0]; exact hG i
  have f0 : 0 ≤ fourth := integral_nonneg fun x => by positivity
  have lim : Tendsto (fun m : ℕ => (Fintype.card (ι × ι) : ℝ) * (fourth / (δ ^ 2 * m))) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => (Fintype.card (ι × ι) : ℝ) * (fourth / δ ^ 2) / m) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    refine this.congr fun m => ?_
    rw [mul_div_assoc, div_div]
  filter_upwards [lim.eventually_lt_const ε0, eventually_gt_atTop 0] with m hm m0
  have law : multivariateGaussian 0 (copies m S) = (stdGaussian (EuclideanSpace ℝ (ι × Fin m))).map fun x => toLp 2 (copies m R *ᵥ x.ofLp) := by
    rw [std_lin]; congr 1
    have ct : (copies m R)ᵀ = copies m R := by unfold copies; rw [blockDiagonal_transpose, Rs]
    rw [ct, ← copies_mul, RR]
  have g : ∀ x : ι × Fin m → ℝ, empCov (m := m) (copies m R *ᵥ x) = R * empCov x * R := fun x => by
    ext i j
    have e : ∀ i l, (copies m R *ᵥ x) (i, l) = ∑ k, R i k * x (k, l) := fun i l => by
      simp only [mulVec, dotProduct, copies, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have lhs : empCov (m := m) (copies m R *ᵥ x) i j = ∑ a, ∑ b, R i a * R j b * ((∑ l, x (a, l) * x (b, l)) / m) := by
      simp only [empCov, of_apply, e, Finset.sum_mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_div_assoc, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have rhs : (R * empCov (m := m) x * R) i j = ∑ b, ∑ a, R i a * R j b * ((∑ l, x (a, l) * x (b, l)) / m) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show R b j = R j b from congrFun (congrFun Rs j) b]; simp only [empCov, of_apply]; ring
    rw [lhs, rhs, Finset.sum_comm]
  have mg : Measurable fun x : EuclideanSpace ℝ (ι × Fin m) => (toLp 2 (copies m R *ᵥ x.ofLp) : EuclideanSpace ℝ (ι × Fin m)) := by
    have : Continuous fun x : EuclideanSpace ℝ (ι × Fin m) => (toLp 2 (copies m R *ᵥ x.ofLp) : EuclideanSpace ℝ (ι × Fin m)) := by unfold mulVec dotProduct; fun_prop
    exact this.measurable
  have oU : IsOpen (interior U) := isOpen_interior
  have gm : Measurable fun x : EuclideanSpace ℝ (ι × Fin m) => empCov (m := m) x := gram_meas
  have big : MeasurableSet {x : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) x ∉ interior U} := (gm oU.measurableSet).compl
  have sub : {x : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) x ∉ U} ⊆ {x | empCov (m := m) x ∉ interior U} := fun x hx h => hx (interior_subset h)
  refine (measure_mono sub).trans ?_
  rw [law, ← map_pi_eq_stdGaussian, Measure.map_map mg (by fun_prop), Measure.map_apply (mg.comp (by fun_prop)) big]
  calc _ ≤ (Measure.pi fun _ : ι × Fin m => gaussianReal 0 1) (⋃ a : ι × ι, {x | δ ≤ |empCov (m := m) x a.1 a.2 - (1 : Matrix ι ι ℝ) a.1 a.2|}) := by
        refine measure_mono fun x hx => ?_
        by_contra n
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at n
        refine hx ?_
        change empCov (m := m) (copies m R *ᵥ x) ∈ interior U
        rw [g]; exact hδ _ fun i j => n (i, j)
    _ ≤ ∑ a : ι × ι, ENNReal.ofReal (fourth / (δ ^ 2 * m)) := (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ => entry_close m0 a.1 a.2 δ0)
    _ = ENNReal.ofReal ((Fintype.card (ι × ι) : ℝ) * (fourth / (δ ^ 2 * m))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hm.le

end BlendAudit
