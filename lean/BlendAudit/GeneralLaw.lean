import BlendAudit.DimensionLaw

/-!
# Every probability law on the cube is close to a law on few points

For `0 < q < 2` every probability law on the cube is within squared energy distance `C m ^ (-(1 + q / d))` of a weighted law on at most `m` points of the cube. Nothing is assumed on the law.
-/

open Finset MeasureTheory

namespace BlendAudit

section energy
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The squared energy distance is the squared distance of the means. -/
lemma mean_energy {J : Type*} [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ] {φ : X → H} (I : Integrable φ μ) (I2 : Integrable (fun y => ‖φ y‖ ^ 2) μ) (x : J → X) {v : J → ℝ} (v1 : ∑ i, v i = 1) :
    2 * ‖∑ i, v i • φ (x i) - ∫ y, φ y ∂μ‖ ^ 2 = 2 * ∑ i, v i * ∫ y, ‖φ (x i) - φ y‖ ^ 2 ∂μ - ∑ i, ∑ j, v i * v j * ‖φ (x i) - φ (x j)‖ ^ 2 - ∫ y, ∫ y', ‖φ y - φ y'‖ ^ 2 ∂μ ∂μ := by
  set b := ∫ y, φ y ∂μ with hb
  set M := ∫ y, ‖φ y‖ ^ 2 ∂μ with hM
  set a := ∑ i, v i • φ (x i) with ha
  have one : ∀ h : H, ∫ y, ‖h - φ y‖ ^ 2 ∂μ = ‖h‖ ^ 2 - 2 * inner ℝ h b + M := fun h => by
    have Ih : Integrable (fun y => inner ℝ h (φ y)) μ := I.const_inner h
    have : ∀ y, ‖h - φ y‖ ^ 2 = (‖h‖ ^ 2 - 2 * inner ℝ h (φ y)) + ‖φ y‖ ^ 2 := fun y => norm_sub_sq_real _ _
    simp only [this]
    rw [integral_add (f := fun y => ‖h‖ ^ 2 - 2 * inner ℝ h (φ y)) ((integrable_const _).sub (Ih.const_mul 2)) I2, integral_sub (integrable_const _) (Ih.const_mul 2), integral_const_mul, integral_inner I h, ← hb, ← hM]; simp
  have two : ∫ y, ∫ y', ‖φ y - φ y'‖ ^ 2 ∂μ ∂μ = 2 * M - 2 * ‖b‖ ^ 2 := by
    have Ib : Integrable (fun y => inner ℝ (φ y) b) μ := I.inner_const b
    simp only [one]
    rw [integral_add (f := fun y => ‖φ y‖ ^ 2 - 2 * inner ℝ (φ y) b) (I2.sub (Ib.const_mul 2)) (integrable_const _), integral_sub I2 (Ib.const_mul 2), integral_const_mul]
    have : ∫ y, inner ℝ (φ y) b ∂μ = ‖b‖ ^ 2 := by
      simp only [real_inner_comm b]; rw [integral_inner I b, real_inner_self_eq_norm_sq]
    rw [this]; simp; ring
  have ab : ∑ i, v i * inner ℝ (φ (x i)) b = inner ℝ a b := by rw [ha, sum_inner]; exact sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
  have aa : ∑ i, ∑ j, v i * v j * inner ℝ (φ (x i)) (φ (x j)) = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ha, sum_inner]
    exact sum_congr rfl fun i _ => by rw [inner_sum]; exact sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right]; ring
  set N := ∑ i, v i * ‖φ (x i)‖ ^ 2 with hN
  have s1 : ∑ i, v i * (‖φ (x i)‖ ^ 2 - 2 * inner ℝ (φ (x i)) b + M) = N - 2 * inner ℝ a b + M := by
    have e : ∀ i, v i * (‖φ (x i)‖ ^ 2 - 2 * inner ℝ (φ (x i)) b + M) = v i * ‖φ (x i)‖ ^ 2 - 2 * (v i * inner ℝ (φ (x i)) b) + v i * M := fun i => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ab, v1, one_mul]; rw [← hN]
  have s2 : ∑ i, ∑ j, v i * v j * ‖φ (x i) - φ (x j)‖ ^ 2 = 2 * N - 2 * ‖a‖ ^ 2 := by
    have e : ∀ i j, v i * v j * ‖φ (x i) - φ (x j)‖ ^ 2 = v i * ‖φ (x i)‖ ^ 2 * v j + v i * (v j * ‖φ (x j)‖ ^ 2) - 2 * (v i * v j * inner ℝ (φ (x i)) (φ (x j))) := fun i j => by rw [norm_sub_sq_real]; ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, aa, v1]; rw [← hN]; ring
  rw [s2, two]
  simp only [one]
  rw [s1, norm_sub_sq_real]; ring

end energy

variable {d : ℕ} {q : ℝ}

/-- **Few points suffice for every law.** For `0 < q < 2` there is a constant `C` such that every probability law `μ` on the cube is within squared energy distance `C m ^ (-(1 + q / d))` of a weighted law
on at most `m` points of the cube. -/
theorem law_few_points (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ C, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ], (∀ᵐ y ∂μ, ∀ i, 0 ≤ y i ∧ y i ≤ 1) → ∀ m : ℕ, 1 ≤ m →
    ∃ (J : Type) (_ : Fintype J) (x : J → Fin d → ℝ) (v : J → ℝ), Fintype.card J ≤ m ∧ (∀ j i, 0 ≤ x j i ∧ x j i ≤ 1) ∧ (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      2 * ∑ j, v j * ∫ y, euclid (x j - y) ^ q ∂μ - ∑ j, ∑ j', v j * v j' * euclid (x j - x j') ^ q - ∫ y, ∫ y', euclid (y - y') ^ q ∂μ ∂μ ≤ C * (m:ℝ) ^ (-(1 + q / d)) := by
  classical
  obtain ⟨c, c0, hc⟩ := round_kern hd h0 h2
  obtain ⟨c₁, c₂, p1, p2, h⟩ := round_spectrum hd h0 h2
  obtain ⟨A, A0, hA⟩ := spaces (d := d) (σ := (d + q) / 2) (c₂ := c₂) hd (by linarith) p2
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
  let φ : (Fin d → ℝ) → H := h.vec p1 hd
  have dist : ∀ x y, ‖φ x - φ y‖ ^ 2 = 2 * c * euclid (x - y) ^ q := fun x y => by rw [h.dist_vec p1 hd, hc]; ring
  let K : Set (Fin d → ℝ) := {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}
  have small : ∀ y ∈ K, ‖φ y‖ ^ 2 ≤ 4 * d ^ 2 * c₂ := fun y hy => h.vec_small p1 hd (fun i => (hy i).1) fun i => (hy i).2
  set B := 4 * (d:ℝ) ^ 2 * c₂ with hB
  have B0 : 0 < B := by positivity
  have cont : Continuous φ := by
    have cE : Continuous (euclid : (Fin d → ℝ) → ℝ) := by unfold euclid; fun_prop
    refine continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have e : ∀ x, ‖φ x - φ y‖ = √(2 * c * euclid (x - y) ^ q) := fun x => by rw [← dist, Real.sqrt_sq (norm_nonneg _)]
    simp only [e]
    have : Continuous fun x => √(2 * c * euclid (x - y) ^ q) := Real.continuous_sqrt.comp (continuous_const.mul ((cE.comp (continuous_id.sub continuous_const)).rpow_const fun _ => .inr h0.le))
    have t := this.tendsto y
    rwa [sub_self, euclid_zero_iff.2 rfl, Real.zero_rpow h0.ne', mul_zero, Real.sqrt_zero] at t
  have pw : -((2 * (((d:ℝ) + q) / 2) - d) / d) = -(q / d) := by ring
  refine ⟨(4096 * A + 2 + 4 * B * 4 ^ (1 + q / d)) / c, by positivity, fun μ _ hμ m hm => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set ρ := (m:ℝ) ^ (-(1 + q / d)) with hρ
  have ρ0 : 0 < ρ := by positivity
  have I : Integrable φ μ := Integrable.of_bound cont.aestronglyMeasurable (√B) (hμ.mono fun y hy => Real.le_sqrt_of_sq_le (small y hy))
  have I2 : Integrable (fun y => ‖φ y‖ ^ 2) μ := Integrable.of_bound (cont.norm.pow 2).aestronglyMeasurable B (hμ.mono fun y hy => by rw [Real.norm_of_nonneg (by positivity)]; exact small y hy)
  -- the statement in the Hilbert space
  suffices key : ∃ (J : Type) (_ : Fintype J) (x : J → Fin d → ℝ) (v : J → ℝ), Fintype.card J ≤ m ∧ (∀ j, x j ∈ K) ∧ (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧ ‖∑ j, v j • φ (x j) - ∫ y, φ y ∂μ‖ ^ 2 ≤ (4096 * A + 2 + 4 * B * 4 ^ (1 + q / d)) * ρ by
    obtain ⟨J, i1, x, v, a1, a2, a3, a4, a5⟩ := key
    refine ⟨J, i1, x, v, a1, a2, a3, a4, ?_⟩
    have e := mean_energy μ I I2 x a4
    simp only [dist, integral_const_mul] at e
    have s1 : ∑ i, v i * (2 * c * ∫ y, euclid (x i - y) ^ q ∂μ) = 2 * c * ∑ i, v i * ∫ y, euclid (x i - y) ^ q ∂μ := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have s2 : ∑ i, ∑ j, v i * v j * (2 * c * euclid (x i - x j) ^ q) = 2 * c * ∑ i, ∑ j, v i * v j * euclid (x i - x j) ^ q := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [s1, s2] at e
    rw [div_mul_eq_mul_div, le_div_iff₀ c0]
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ y, φ y ∂μ := ⟨_, rfl⟩
  rw [← hb]
  have mem : b ∈ closure (convexHull ℝ (φ '' K)) := by
    rw [hb]
    exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure (hμ.mono fun y hy => subset_closure (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)) I
  obtain ⟨w', hw', near'⟩ := Metric.mem_closure_iff.1 mem (√ρ) (Real.sqrt_pos.2 ρ0)
  obtain ⟨ι, _, w, z, w0, w1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hw'
  choose x hx ex using hz
  simp only [← ex] at near'
  have hw : IsBlend w := ⟨w0, w1⟩
  let g : ι → H := fun i => φ (x i)
  have n1 : ‖blendVec g w - b‖ ^ 2 ≤ ρ := by
    rw [dist_comm, dist_eq_norm] at near'
    exact (pow_le_pow_left₀ (norm_nonneg _) near'.le 2).trans_eq (Real.sq_sqrt ρ0.le)
  have tri : ∀ u : H, ‖u - b‖ ^ 2 ≤ 2 * ‖u - blendVec g w‖ ^ 2 + 2 * ρ := fun u => by
    have t := norm_add_le (u - blendVec g w) (blendVec g w - b)
    rw [sub_add_sub_cancel] at t
    nlinarith [sq_nonneg (‖u - blendVec g w‖ - ‖blendVec g w - b‖), pow_le_pow_left₀ (norm_nonneg _) t 2]
  by_cases h4 : 4 ≤ m
  · let G : (ι → ℝ) → ℝ := fun v => 2 * inner ℝ (blendVec g v) (blendVec g w)
    have hG : ConvexOn ℝ Set.univ G := ⟨convex_univ, fun v _ z _ p t _ _ _ => le_of_eq (by simp only [G, blendVec_comb, inner_add_left, real_inner_smul_left, smul_eq_mul]; ring)⟩
    obtain ⟨v, hv, v1, v2⟩ := hilbert_rounds G hG g (fun n => A * (n:ℝ) ^ (-(q / d))) hm (fun n hn => mul_pos A0 (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _))
      (fun n hn => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos m0 (by exact_mod_cast hn) (by have : 0 ≤ q / d := by positivity
                                                                                                        linarith)) A0.le) (fun n hn => by
        obtain ⟨M, e, f, hM, hf⟩ := hA _ c₁ p1 h n (h4.trans hn)
        refine ⟨M, fun j i => e j (x i), f, hM, fun i => ?_⟩
        have := hf (x i) (fun j => (hx i j).1) fun j => (hx i j).2
        rwa [pw] at this) w hw
    have close : ‖blendVec g v - blendVec g w‖ ^ 2 ≤ 2048 * A * ρ := by
      have r : 2048 * (A * (m:ℝ) ^ (-(q / d))) / m = 2048 * A * ρ := by
        rw [hρ, show -(1 + q / d) = -(q / d) - 1 by ring, Real.rpow_sub_one m0.ne']; ring
      simp only [G, r, real_inner_self_eq_norm_sq] at v2
      rw [norm_sub_sq_real]; linarith
    refine ⟨{i // i ∈ supp v}, inferInstance, fun i => x i, fun i => v i, by simpa using v1, fun i => hx i, fun i => hv.1 i, ?_, ?_⟩
    · rw [← hv.2, sum_coe_sort (supp v) v]
      exact sum_subset (subset_univ _) fun i _ hi => by simpa [supp] using hi
    · have : ∑ i : {i // i ∈ supp v}, v i • φ (x i) = blendVec g v := by
        rw [sum_coe_sort (supp v) fun i => v i • φ (x i)]
        exact sum_subset (subset_univ _) fun i _ hi => by rw [show v i = 0 by simpa [supp] using hi, zero_smul]
      rw [this]
      have := tri (blendVec g v)
      have : 0 ≤ 4 * B * 4 ^ (1 + q / d) * ρ := by positivity
      nlinarith
  · have ms : (m:ℝ) ≤ 4 := by exact_mod_cast (not_le.1 h4).le
    have one : 1 ≤ (4:ℝ) ^ (1 + q / d) * ρ := by
      rw [hρ, Real.rpow_neg m0.le, ← div_eq_mul_inv, one_le_div (by positivity)]; exact Real.rpow_le_rpow m0.le ms (by positivity)
    obtain ⟨i, -, -⟩ := exists_ne_zero_of_sum_ne_zero (by rw [w1]; exact one_ne_zero : ∑ i, w i ≠ 0)
    refine ⟨Unit, inferInstance, fun _ => x i, fun _ => 1, by simpa using hm, fun _ => hx i, fun _ => zero_le_one, by simp, ?_⟩
    have a := small _ (hx i)
    have b1 : ‖b‖ ^ 2 ≤ B := by
      rw [hb]
      have : ‖∫ y, φ y ∂μ‖ ≤ √B := by
        have := norm_integral_le_of_norm_le_const (μ := μ) (f := φ) (C := √B) (hμ.mono fun y hy => Real.le_sqrt_of_sq_le (small y hy))
        simpa using this
      exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (Real.sq_sqrt B0.le)
    have t := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (φ (x i)) b) 2
    have u : ‖φ (x i) - b‖ ^ 2 ≤ 4 * B := by nlinarith [sq_nonneg (‖φ (x i)‖ - ‖b‖)]
    simp only [one_smul, univ_unique, sum_singleton]
    have : 4 * B ≤ 4 * B * (4 ^ (1 + q / d) * ρ) := le_mul_of_one_le_right (by positivity) one
    have : 0 ≤ (4096 * A + 2) * ρ := by positivity
    nlinarith

end BlendAudit
