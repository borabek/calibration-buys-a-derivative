import BlendAudit.GaussMaps

/-!
# Tuples of groups in a Gaussian model

`Δ` is the index set of all vectors of the model. A tuple of groups chooses some of them by an injective map `a : ι → Δ`. A tilt of the law of the chosen vectors is a tilt of the whole law. This gives the
probability that the empirical covariance of a tuple is unusual, and the joint probability for two tuples that share some vectors.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace ENNReal

namespace BlendAudit

section embed
variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (a : κ → κ')

/-- The matrix of the map `a`. -/
def placeMat : Matrix κ' κ ℝ := of fun u i => if u = a i then 1 else 0

lemma placeMat_mulVec (x : κ' → ℝ) : (placeMat a)ᵀ *ᵥ x = fun i => x (a i) := by
  funext i; simp [placeMat, mulVec, dotProduct]

variable {a} in
lemma placeMat_self (ha : Function.Injective a) : (placeMat a)ᵀ * placeMat a = 1 := by
  ext i j; rw [Matrix.mul_apply]; simp only [transpose_apply, placeMat, of_apply, Matrix.one_apply]; simp [ha.eq_iff, eq_comm]

/-- The covariance matrix `S` at the places `a`, independent standard coordinates elsewhere. -/
def embed (S : Matrix κ κ ℝ) : Matrix κ' κ' ℝ := 1 + placeMat a * (S - 1) * (placeMat a)ᵀ

variable {a} (ha : Function.Injective a) {S : Matrix κ κ ℝ}
include ha

omit [DecidableEq κ'] in
lemma sq_part (x : κ' → ℝ) : ∑ i, x (a i) ^ 2 ≤ ∑ u, x u ^ 2 := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := a) (f := fun u => x u ^ 2) fun i _ j _ h => ha h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

omit ha in
lemma embed_quad (x : κ' → ℝ) : x ⬝ᵥ embed a S *ᵥ x = x ⬝ᵥ x + ((fun i => x (a i)) ⬝ᵥ S *ᵥ (fun i => x (a i)) - (fun i => x (a i)) ⬝ᵥ fun i => x (a i)) := by
  rw [embed, add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (placeMat a), ← mulVec_transpose, placeMat_mulVec, sub_mulVec, one_mulVec, dotProduct_sub]

lemma embed_pos (hS : S.PosDef) : (embed a S).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · have h : Sᵀ = S := by have := hS.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, embed]
    simp only [transpose_add, transpose_one, transpose_mul, transpose_transpose, transpose_sub, h, Matrix.mul_assoc]
  · rw [star_trivial, embed_quad]
    have p : x ⬝ᵥ x = ∑ u, x u ^ 2 := by simp only [dotProduct, sq]
    have p' : (fun i => x (a i)) ⬝ᵥ (fun i => x (a i)) = ∑ i, x (a i) ^ 2 := by simp only [dotProduct, sq]
    have le := sq_part ha x
    by_cases h : (fun i => x (a i)) = 0
    · rw [h]; simp only [zero_dotProduct, sub_zero, add_zero]
      have := dotProduct_star_self_pos_iff.2 hx; rwa [star_trivial] at this
    · have := hS.dotProduct_mulVec_pos h
      rw [star_trivial] at this; rw [p, p']; linarith

lemma embed_det (S : Matrix κ κ ℝ) : (embed a S).det = S.det := by
  rw [embed, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, placeMat_self ha, Matrix.mul_one]; congr 1; abel

lemma embed_inv (hS : S.PosDef) : (embed a S)⁻¹ = embed a S⁻¹ := by
  refine inv_eq_right_inv ?_
  have u := mul_nonsing_inv S (isUnit_iff_ne_zero.2 hS.det_pos.ne')
  have e : placeMat a * (S - 1) * (placeMat a)ᵀ * (placeMat a * (S⁻¹ - 1) * (placeMat a)ᵀ) = placeMat a * ((S - 1) * (S⁻¹ - 1)) * (placeMat a)ᵀ := by
    calc _ = placeMat a * (S - 1) * ((placeMat a)ᵀ * placeMat a) * (S⁻¹ - 1) * (placeMat a)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [placeMat_self ha, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have z : (S - 1) + (S⁻¹ - 1) + (S - 1) * (S⁻¹ - 1) = 0 := by rw [Matrix.sub_mul, Matrix.mul_sub, u, Matrix.mul_one, Matrix.one_mul]; abel
  rw [embed, embed, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, e]
  calc _ = 1 + placeMat a * ((S - 1) + (S⁻¹ - 1) + (S - 1) * (S⁻¹ - 1)) * (placeMat a)ᵀ := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = 1 := by rw [z]; simp

/-- The tilt of the chosen coordinates is the tilt of the whole vector. -/
lemma embed_tilt (hS : S.PosDef) (x : κ' → ℝ) : tilt2 (embed a S) x = tilt2 S fun i => x (a i) := by
  rw [tilt2, embed_inv ha hS, embed_quad, embed_det ha, tilt2]; ring

end embed

section two
variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

lemma tilt_meas (S : Matrix κ κ ℝ) : Measurable fun x : EuclideanSpace ℝ κ => ENNReal.ofReal (Real.exp (tilt2 S x / 2)) := by
  have : Continuous fun x : EuclideanSpace ℝ κ => tilt2 S x := by unfold tilt2 dotProduct mulVec dotProduct; fun_prop
  exact ((this.div_const 2).rexp).measurable.ennreal_ofReal

/-- A tilt of the vectors at the places `a`, seen at the places `b`. -/
theorem tilt_seen {a b : κ → κ'} (ha : Function.Injective a) {S : Matrix κ κ ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ κ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (tilt2 S (readAt a x) / 2)) * f (readAt b x) ∂(stdGaussian (EuclideanSpace ℝ κ')) = ∫⁻ y, f y ∂(multivariateGaussian 0 ((embed a S).submatrix b b)) := by
  rw [← gauss_pull b (embed_pos ha hS).posSemidef, lintegral_map hf (pull_meas b), gauss_density (embed_pos ha hS)]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul (stdGaussian (EuclideanSpace ℝ κ')) (tilt_meas (embed a S)) (hf.comp (pull_meas b))).symm
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, embed_tilt ha hS]; rfl

end two

section tuples
variable {ι Δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] {m : ℕ}

/-- A tuple in all `m` coordinates. -/
def placeAll (a : ι → Δ) (z : ι × Fin m) : Δ × Fin m := (a z.1, z.2)

omit [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] in
lemma lift_inj {a : ι → Δ} (ha : Function.Injective a) : Function.Injective (placeAll (m := m) a) := fun z z' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h; exact Prod.ext (ha h1) h2

/-- The matrix `S` on the set `T`, the identity elsewhere. -/
def onSet (T : ι → Prop) [DecidablePred T] (S : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 + diagonal (fun i => if T i then 1 else 0) * (S - 1) * diagonal fun i => if T i then 1 else 0

/-- The matrix of a tuple seen from another tuple. -/
lemma embed_seen {a b : ι → Δ} (hb : Function.Injective b) (T : ι → Prop) [DecidablePred T] (h : ∀ i j, b i = a j ↔ i = j ∧ T i) (S : Matrix ι ι ℝ) :
    (embed (placeAll (m := m) a) (copies m S)).submatrix (placeAll b) (placeAll b) = copies m (onSet T S) := by
  have pl : ∀ (z : ι × Fin m) (w : ι × Fin m), placeMat (placeAll (m := m) a) (placeAll b z) w = if z = w ∧ T z.1 then 1 else 0 := fun z w => by
    simp only [placeMat, of_apply, placeAll, Prod.mk.injEq, h, Prod.ext_iff]
    refine if_congr ?_ rfl rfl; tauto
  ext z w
  have c1 : copies m S - 1 = copies m (S - 1) := by unfold copies; rw [← blockDiagonal_one, ← blockDiagonal_sub]; rfl
  have key : (placeMat (placeAll (m := m) a) * copies m (S - 1) * (placeMat (placeAll (m := m) a))ᵀ : Matrix (Δ × Fin m) (Δ × Fin m) ℝ) (placeAll b z) (placeAll b w) = if T z.1 ∧ T w.1 then copies m (S - 1) z w else 0 := by
    simp only [Matrix.mul_apply, transpose_apply, pl, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    by_cases hz : T z.1 <;> by_cases hw : T w.1 <;> simp [hz, hw]
  rw [submatrix_apply, embed, Matrix.add_apply, c1, key]
  have o : (1 : Matrix (Δ × Fin m) (Δ × Fin m) ℝ) (placeAll b z) (placeAll b w) = if z.2 = w.2 then (1 : Matrix ι ι ℝ) z.1 w.1 else 0 := by
    by_cases e : z = w
    · rw [e, one_apply_eq, if_pos rfl, one_apply_eq]
    · rw [one_apply_ne fun h' => e (lift_inj hb h')]
      by_cases e2 : z.2 = w.2
      · rw [if_pos e2, one_apply_ne fun e1 => e (Prod.ext e1 e2)]
      · rw [if_neg e2]
  rw [o]
  simp only [copies, onSet, blockDiagonal_apply, Matrix.add_apply, diagonal_mul, mul_diagonal]
  by_cases h2 : z.2 = w.2 <;> by_cases hz : T z.1 <;> by_cases hw : T w.1 <;> simp [h2, hz, hw]

variable (Δ m) in
/-- The random model: independent standard normal coordinates. -/
noncomputable def model : Measure (EuclideanSpace ℝ (Δ × Fin m)) := stdGaussian _

instance : IsProbabilityMeasure (model Δ m) := by unfold model; infer_instance

/-- The empirical covariance matrix of a tuple. -/
noncomputable def tupleGram (a : ι → Δ) (x : EuclideanSpace ℝ (Δ × Fin m)) : Matrix ι ι ℝ := empCov (m := m) (readAt (placeAll a) x)

/-- The likelihood ratio of a tuple. -/
noncomputable def likeRatio (S : Matrix ι ι ℝ) (a : ι → Δ) (x : EuclideanSpace ℝ (Δ × Fin m)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (m * slope S (tupleGram a x) / 2))

lemma ratio_eq (hm : 0 < m) {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → Δ) (x : EuclideanSpace ℝ (Δ × Fin m)) : likeRatio S a x = ENNReal.ofReal (Real.exp (tilt2 (copies m S) (readAt (placeAll a) x) / 2)) := by
  rw [likeRatio, tilt_copies hm hS]; rfl

/-- **One tuple.** An event for the empirical covariance on which the slope is large has a small probability. -/
theorem one_tuple (hm : 0 < m) {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ι → Δ} (ha : Function.Injective a) (c : ℝ) :
    model Δ m {x | c ≤ slope S (tupleGram a x)} ≤ ENNReal.ofReal (Real.exp (-(m * c / 2))) := by
  have h := tilt_seen (κ' := Δ × Fin m) (a := placeAll a) (b := placeAll a) (lift_inj ha) (copies_pos (m := m) hS) (f := fun _ => 1) measurable_const
  have p : IsProbabilityMeasure (multivariateGaussian 0 ((embed (placeAll (m := m) a) (copies m S)).submatrix (placeAll a) (placeAll a))) := inferInstance
  simp only [mul_one, lintegral_const, measure_univ] at h
  have m1 : Measurable fun x : EuclideanSpace ℝ (Δ × Fin m) => ENNReal.ofReal (Real.exp (tilt2 (copies m S) (readAt (placeAll a) x) / 2)) := (tilt_meas _).comp (pull_meas _)
  have mk := mul_meas_ge_le_lintegral (μ := stdGaussian (EuclideanSpace ℝ (Δ × Fin m))) m1 (ENNReal.ofReal (Real.exp (m * c / 2)))
  rw [h] at mk
  have sub : {x : EuclideanSpace ℝ (Δ × Fin m) | c ≤ slope S (tupleGram a x)} ⊆ {x | ENNReal.ofReal (Real.exp (m * c / 2)) ≤ ENNReal.ofReal (Real.exp (tilt2 (copies m S) (readAt (placeAll a) x) / 2))} := fun x hx => by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [tilt_copies hm hS]
    have : (m:ℝ) * c ≤ m * slope S (tupleGram a x) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    simp only [tupleGram] at this; linarith
  have e0 : ENNReal.ofReal (Real.exp (m * c / 2)) ≠ 0 := by simp [Real.exp_pos]
  calc _ ≤ _ := measure_mono sub
    _ ≤ (ENNReal.ofReal (Real.exp (m * c / 2)))⁻¹ := by rw [← one_div]; exact ENNReal.le_div_iff_mul_le (.inl e0) (.inl ENNReal.ofReal_ne_top) |>.2 (by rw [mul_comm]; exact mk)
    _ = _ := by rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

/-- The counted event. -/
noncomputable def tupleHit (S : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℝ)) (a : ι → Δ) (x : EuclideanSpace ℝ (Δ × Fin m)) : ℝ≥0∞ := likeRatio S a x * U.indicator 1 (tupleGram a x)

lemma hit_meas {S : Matrix ι ι ℝ} (hm : 0 < m) (hS : S.PosDef) {U : Set (Matrix ι ι ℝ)} (hU : MeasurableSet U) (a : ι → Δ) : Measurable (tupleHit (m := m) S U a) := by
  unfold tupleHit
  refine Measurable.mul ?_ ((measurable_one.indicator hU).comp (gram_meas.comp (pull_meas _)))
  have e : likeRatio (m := m) S a = fun x => ENNReal.ofReal (Real.exp (tilt2 (copies m S) (readAt (placeAll a) x) / 2)) := funext (ratio_eq hm hS a)
  rw [e]; exact (tilt_meas _).comp (pull_meas _)

/-- The mean number of hits is the probability of the event under the tilted law. -/
theorem tupleHit_mean (hm : 0 < m) {S : Matrix ι ι ℝ} (hS : S.PosDef) {U : Set (Matrix ι ι ℝ)} (hU : MeasurableSet U) {a : ι → Δ} (ha : Function.Injective a) :
    ∫⁻ x, tupleHit S U a x ∂(model Δ m) = multivariateGaussian 0 (copies m S) {y | empCov (m := m) y ∈ U} := by
  have mU : MeasurableSet {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∈ U} := gram_meas hU
  have h := tilt_seen (κ' := Δ × Fin m) (a := placeAll a) (b := placeAll a) (lift_inj ha) (copies_pos (m := m) hS) (f := {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∈ U}.indicator 1) (measurable_one.indicator mU)
  rw [lintegral_indicator_one mU] at h
  have s : (embed (placeAll (m := m) a) (copies m S)).submatrix (placeAll a) (placeAll a) = copies m S := by
    rw [embed_seen ha (fun _ => True) (fun i j => by simp [ha.eq_iff]) S]; congr 1; simp [onSet]
  rw [s] at h; rw [← h]
  refine lintegral_congr fun x => ?_
  rw [tupleHit, ratio_eq hm hS]; rfl

/-- **Two tuples** that share the vectors in `T`. -/
theorem hit_two (hm : 0 < m) {S : Matrix ι ι ℝ} (hS : S.PosDef) {U : Set (Matrix ι ι ℝ)} (hU : MeasurableSet U) {a b : ι → Δ} (ha : Function.Injective a) (hb : Function.Injective b) (T : ι → Prop) [DecidablePred T]
    (h : ∀ i j, b i = a j ↔ i = j ∧ T i) (hT : (onSet T S).PosDef) {c : ℝ} (hc : ∀ G ∈ U, slope (onSet T S) G ≤ c) :
    ∫⁻ x, tupleHit S U a x * tupleHit S U b x ∂(model Δ m) ≤ ENNReal.ofReal (Real.exp (m * c / 2)) := by
  let f : EuclideanSpace ℝ (ι × Fin m) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (tilt2 (copies m S) y / 2)) * U.indicator 1 (empCov (m := m) y)
  have mf : Measurable f := (tilt_meas _).mul ((measurable_one.indicator hU).comp gram_meas)
  have ind : ∀ G : Matrix ι ι ℝ, U.indicator (1 : Matrix ι ι ℝ → ℝ≥0∞) G ≤ 1 := fun G => Set.indicator_le_self' (fun _ _ => bot_le) G |>.trans le_rfl
  have s1 : ∫⁻ x, tupleHit S U a x * tupleHit S U b x ∂(model Δ m) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (tilt2 (copies m S) (readAt (placeAll a) x) / 2)) * f (readAt (placeAll b) x) ∂(stdGaussian (EuclideanSpace ℝ (Δ × Fin m))) := by
    refine lintegral_mono fun x => ?_
    rw [tupleHit, tupleHit, ratio_eq hm hS, ratio_eq hm hS]
    exact mul_le_mul' (mul_le_of_le_one_right bot_le (ind _)) le_rfl
  refine s1.trans ?_
  rw [tilt_seen (lift_inj ha) (copies_pos hS) mf, embed_seen hb T h, gauss_density (copies_pos hT), lintegral_withDensity_eq_lintegral_mul _ (tilt_meas _) mf]
  have p : IsProbabilityMeasure (multivariateGaussian 0 (copies m S)) := inferInstance
  have one : ∫⁻ y : EuclideanSpace ℝ (ι × Fin m), ENNReal.ofReal (Real.exp (tilt2 (copies m S) y / 2)) ∂(stdGaussian (EuclideanSpace ℝ (ι × Fin m))) = 1 := by
    have := measure_univ (μ := multivariateGaussian 0 (copies m S))
    rwa [gauss_density (copies_pos hS), withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  calc _ ≤ ∫⁻ y : EuclideanSpace ℝ (ι × Fin m), ENNReal.ofReal (Real.exp (m * c / 2)) * ENNReal.ofReal (Real.exp (tilt2 (copies m S) y / 2)) ∂(stdGaussian (EuclideanSpace ℝ (ι × Fin m))) := by
        refine lintegral_mono fun y => ?_
        simp only [Pi.mul_apply, f]
        by_cases hy : empCov (m := m) y ∈ U
        · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
          rw [tilt_copies hm hT]
          have : (m:ℝ) * slope (onSet T S) (empCov (m := m) y) ≤ m * c := mul_le_mul_of_nonneg_left (hc _ hy) (Nat.cast_nonneg _)
          linarith
        · rw [Set.indicator_of_notMem hy]; simp
    _ = _ := by rw [lintegral_const_mul _ (tilt_meas _), one, mul_one]

end tuples

end BlendAudit
