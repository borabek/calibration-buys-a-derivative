import Mathlib

/-!
# Tails of sums of independent standard normal variables
-/

open Finset MeasureTheory ProbabilityTheory

namespace BlendAudit

/-- Independent standard normal variables, one for each index. -/
noncomputable abbrev normals (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma normals_indep (ι : Type*) [Fintype ι] : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (normals ι) := iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

lemma normals_law {ι : Type*} [Fintype ι] (i : ι) : HasLaw (fun ω : ι → ℝ => ω i) (gaussianReal 0 1) (normals ι) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq⟩

/-! ### One square -/

lemma square_exp {s : ℝ} (hs : s < 1 / 2) : ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * s))⁻¹ := by
  have p : 0 < 1 - 2 * s := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (s * x ^ 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := fun x => by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, smul_eq_mul, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp only [this]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  have : 1 / 2 - s ≠ 0 := by linarith
  have := Real.pi_ne_zero
  field_simp

lemma square_int {s : ℝ} (hs : s < 1 / 2) : Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [square_exp hs]
  exact inv_ne_zero (Real.sqrt_ne_zero'.2 (by linarith))

/-- `(1 - 2 s)^(-1/2) ≤ exp (s + 2 s²)` for `|s| ≤ 1/4`. -/
lemma root_exp {s : ℝ} (h : |s| ≤ 1 / 4) : (√(1 - 2 * s))⁻¹ ≤ Real.exp (s + 2 * s ^ 2) := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  have p : 0 < 1 - 2 * s := by linarith
  have key : 1 ≤ (1 - 2 * s) * Real.exp (2 * s + 4 * s ^ 2) := by
    have q := Real.quadratic_le_exp_of_nonneg (x := 2 * s + 4 * s ^ 2)
    rcases le_or_gt 0 s with hs | hs
    · have q := q (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left q p.le, mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) hs, mul_nonneg (mul_nonneg hs hs) (mul_nonneg hs hs), mul_nonneg (mul_nonneg hs hs) (sub_nonneg.2 h1)]
    · -- with `y = -2 s` in `(0, 1/2]` the claim is `exp (y - y²) ≤ 1 + y`
      have e : Real.exp (2 * s + 4 * s ^ 2) = (Real.exp (-(2 * s + 4 * s ^ 2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [e, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
      have b := Real.exp_bound_div_one_sub_of_interval (x := -(2 * s + 4 * s ^ 2)) (by nlinarith) (by nlinarith)
      refine b.trans ?_
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [mul_nonneg (sq_nonneg s) (neg_nonneg.2 hs.le)]
  have : (√(1 - 2 * s))⁻¹ = √((1 - 2 * s)⁻¹) := (Real.sqrt_inv _).symm
  rw [this, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have e : ((2:ℕ):ℝ) * (s + 2 * s ^ 2) = 2 * s + 4 * s ^ 2 := by push_cast; ring
  rw [e, inv_le_iff_one_le_mul₀ p, mul_comm]; exact key

/-! ### Sums of squares -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}

lemma squares_side {X : Fin m → Ω → ℝ} (ind : iIndepFun X μ) (mea : ∀ i, Measurable (X i)) (law : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {s τ : ℝ} (hs : |s| ≤ 1 / 4) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (h0 : 0 ≤ s) :
    μ.real {ω | m * τ ≤ sg * ∑ i, (X i ω ^ 2 - 1)} ≤ Real.exp (-(m * (s * τ - 2 * s ^ 2))) := by
  have sq1 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have as : |sg * s| ≤ 1 / 4 := by rcases hsg with rfl | rfl <;> simpa using hs
  have lt : sg * s < 1 / 2 := by have := (abs_le.1 as).2; linarith
  let Y : Fin m → Ω → ℝ := fun i ω => sg * (X i ω ^ 2 - 1)
  have Yi : iIndepFun Y μ := ind.comp (fun _ x => sg * (x ^ 2 - 1)) fun _ => by fun_prop
  have Ym : ∀ i, Measurable (Y i) := fun i => by have := mea i; simp only [Y]; fun_prop
  have ex : ∀ i ω, Real.exp (s * Y i ω) = Real.exp (-(sg * s)) * Real.exp (sg * s * X i ω ^ 2) := fun i ω => by rw [← Real.exp_add]; congr 1; simp only [Y]; ring
  have comp : ∀ i, Integrable (fun ω => Real.exp (sg * s * X i ω ^ 2)) μ := fun i => by
    have := square_int lt
    rw [← (law i).map_eq] at this
    exact this.comp_measurable (mea i)
  have Yint : ∀ i, Integrable (fun ω => Real.exp (s * Y i ω)) μ := fun i => by simp only [ex]; exact (comp i).const_mul _
  have Ymgf : ∀ i, mgf (Y i) μ s ≤ Real.exp (2 * s ^ 2) := fun i => by
    rw [mgf]; simp only [ex]; rw [integral_const_mul]
    have : ∫ ω, Real.exp (sg * s * X i ω ^ 2) ∂μ = (√(1 - 2 * (sg * s)))⁻¹ := by
      rw [← square_exp lt, ← (law i).map_eq, integral_map (mea i).aemeasurable (by fun_prop)]
    rw [this]
    calc _ ≤ Real.exp (-(sg * s)) * Real.exp (sg * s + 2 * (sg * s) ^ 2) := mul_le_mul_of_nonneg_left (root_exp as) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; rw [mul_pow, sq1]; ring
  have big := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i, Y i) (t := s) (m * τ) h0 (Yi.integrable_exp_mul_sum Ym fun i _ => Yint i)
  rw [Yi.mgf_sum Ym] at big
  have set : {ω | m * τ ≤ sg * ∑ i, (X i ω ^ 2 - 1)} = {ω | m * τ ≤ (∑ i, Y i) ω} := by ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_apply, Y, mul_sum]
  rw [set]
  refine big.trans ?_
  calc _ ≤ Real.exp (-s * (m * τ)) * ∏ _i : Fin m, Real.exp (2 * s ^ 2) := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => Ymgf i) (Real.exp_pos _).le
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- **A sum of squares of independent standard normal variables is near its mean.** -/
theorem squares_tail {X : Fin m → Ω → ℝ} (ind : iIndepFun X μ) (mea : ∀ i, Measurable (X i)) (law : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    μ.real {ω | m * η ≤ |∑ i, (X i ω ^ 2 - 1)|} ≤ 2 * Real.exp (-(m * η ^ 2 / 8)) := by
  have hs : |η / 4| ≤ 1 / 4 := by rw [abs_of_nonneg (by positivity)]; linarith
  have a := squares_side ind mea law (τ := η) hs 1 (Or.inl rfl) (by positivity)
  have b := squares_side ind mea law (τ := η) hs (-1) (Or.inr rfl) (by positivity)
  have e : Real.exp (-(m * (η / 4 * η - 2 * (η / 4) ^ 2))) = Real.exp (-(m * η ^ 2 / 8)) := by congr 1; ring
  rw [e] at a b
  refine (measureReal_mono (μ := μ) (s₂ := {ω | m * η ≤ 1 * ∑ i, (X i ω ^ 2 - 1)} ∪ {ω | m * η ≤ -1 * ∑ i, (X i ω ^ 2 - 1)}) fun ω h => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
  simp only [Set.mem_ofPred_eq] at h
  rcases le_abs.1 h with h | h
  · exact Or.inl (show m * η ≤ 1 * ∑ i, (X i ω ^ 2 - 1) by linarith)
  · exact Or.inr (show m * η ≤ -1 * ∑ i, (X i ω ^ 2 - 1) by linarith)

/-- A weighted sum of independent standard normal variables. -/
theorem linear_tail {X : Fin m → Ω → ℝ} (ind : iIndepFun X μ) (mea : ∀ i, Measurable (X i)) (law : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (c : Fin m → ℝ) {A τ : ℝ} (hA : 0 < A) (hc : ∑ i, c i ^ 2 ≤ A ^ 2) (h0 : 0 ≤ τ) :
    μ.real {ω | τ ≤ |∑ i, c i * X i ω|} ≤ 2 * Real.exp (-(τ ^ 2 / (2 * A ^ 2))) := by
  have side : ∀ d : Fin m → ℝ, ∑ i, d i ^ 2 ≤ A ^ 2 → μ.real {ω | τ ≤ ∑ i, d i * X i ω} ≤ Real.exp (-(τ ^ 2 / (2 * A ^ 2))) := fun d hd => by
    let Y : Fin m → Ω → ℝ := fun i ω => d i * X i ω
    have Yi : iIndepFun Y μ := ind.comp (fun i x => d i * x) fun _ => by fun_prop
    have Ym : ∀ i, Measurable (Y i) := fun i => by have := mea i; simp only [Y]; fun_prop
    set t := τ / A ^ 2 with ht
    have t0 : 0 ≤ t := by positivity
    have Yint : ∀ i, Integrable (fun ω => Real.exp (t * Y i ω)) μ := fun i => by
      have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * d i)
      rw [← (law i).map_eq] at this
      have := this.comp_measurable (mea i)
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp, Y]; congr 1; ring
    have Ymgf : ∀ i, mgf (Y i) μ t = Real.exp (t ^ 2 / 2 * d i ^ 2) := fun i => by
      have h := mgf_gaussianReal (law i) (t * d i)
      have : mgf (Y i) μ t = mgf (X i) μ (t * d i) := by unfold mgf; congr 1; funext ω; simp only [Y]; congr 1; ring
      rw [this, h]; congr 1; simp; ring
    have big := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i, Y i) (t := t) τ t0 (Yi.integrable_exp_mul_sum Ym fun i _ => Yint i)
    rw [Yi.mgf_sum Ym] at big
    simp only [Ymgf, ← Real.exp_sum, ← mul_sum, ← Real.exp_add, Finset.sum_apply] at big
    refine big.trans (Real.exp_le_exp.2 ?_)
    have : t ^ 2 / 2 * ∑ i, d i ^ 2 ≤ t ^ 2 / 2 * A ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    rw [ht]; field_simp; ring
  have a := side c hc
  have b := side (fun i => -c i) (by simpa using hc)
  refine (measureReal_mono (μ := μ) (s₂ := {ω | τ ≤ ∑ i, c i * X i ω} ∪ {ω | τ ≤ ∑ i, -c i * X i ω}) fun ω h => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
  simp only [Set.mem_ofPred_eq] at h
  rcases le_abs.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (show τ ≤ ∑ i, -c i * X i ω by simpa only [neg_mul, sum_neg_distrib] using h)

end

end BlendAudit
