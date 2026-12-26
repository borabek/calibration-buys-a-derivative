import BlendAudit.RateFree

/-!
# The constant in the upper bound

Cut the law of `B` at the shifted levels `(ϑ + j) / m`. For a uniform shift the mean of
`(F - c) (d - F)` is `1 / (6 m²)` at every value of `F`, so some shift loses at most
`1 / (12 p (1 - p) m²)` in AUROC. The plain levels `j / m` lose at most `1 / (8 p (1 - p) m²)` and
need one group less. At outcome rate `1/2` in every group this is `1 / (3 m²)` on
`m + 1` groups.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Shifted levels -/

/-- `r (1 - r)` for the fractional part `r`. -/
noncomputable def hump (y : ℝ) : ℝ := Int.fract y * (1 - Int.fract y)

lemma hump_bounds (y : ℝ) : 0 ≤ hump y ∧ hump y ≤ 1 := by
  have h0 := Int.fract_nonneg y
  have h1 := (Int.fract_lt_one y).le
  refine ⟨mul_nonneg h0 (by linarith), ?_⟩
  show Int.fract y * (1 - Int.fract y) ≤ 1
  nlinarith

lemma measurable_hump : Measurable hump :=
  measurable_fract.mul (measurable_const.sub measurable_fract)

lemma hump_periodic : Function.Periodic hump 1 := fun y => by simp [hump]

lemma hump_fract (y ϑ : ℝ) : hump (y - Int.fract ϑ) = hump (y - ϑ) := by
  have : y - Int.fract ϑ = y - ϑ + (⌊ϑ⌋ : ℤ) := by rw [Int.fract]; ring
  rw [hump, hump, this, Int.fract_add_intCast]

lemma integral_hump : ∫ y in (0:ℝ)..1, hump y = 1 / 6 := by
  have : ∫ y in (0:ℝ)..1, hump y = ∫ y in (0:ℝ)..1, (y - y ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    show hump y = _
    rw [hump, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]; ring
  rw [this, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _)]
  simp; norm_num

lemma integral_shift (y : ℝ) : ∫ ϑ in (0:ℝ)..1, hump (y - ϑ) = 1 / 6 := by
  rw [intervalIntegral.integral_comp_sub_left hump y]
  have := hump_periodic.intervalIntegral_add_eq (y - 1) 0
  rw [sub_add_cancel, zero_add, integral_hump] at this
  rw [sub_zero, this]

/-- Some shift is at least as good as the mean. -/
lemma exists_shift {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ ϑ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∫ t in (0:ℝ)..1, hump (f t - ϑ) ≤ 1 / 6 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hm : Measurable (Function.uncurry fun ϑ t : ℝ => hump (f t - ϑ)) :=
    measurable_hump.comp ((hf.comp measurable_snd).sub measurable_fst)
  have hi : Integrable (Function.uncurry fun ϑ t : ℝ => hump (f t - ϑ)) (μ.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (by norm_num) (hump_bounds (f z.2 - z.1)).1, (hump_bounds _).2⟩
  obtain ⟨ϑ, h⟩ := exists_le_integral hi.integral_prod_left
  have e : ∫ ϑ, ∫ t, hump (f t - ϑ) ∂μ ∂μ = 1 / 6 := by
    rw [integral_integral_swap hi]
    have : ∀ t, ∫ ϑ, hump (f t - ϑ) ∂μ = 1 / 6 := fun t => by
      rw [← integral_shift (f t), intervalIntegral.integral_of_le zero_le_one]
    simp [this]
  refine ⟨Int.fract ϑ, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  simp only [hump_fract]
  rw [intervalIntegral.integral_of_le zero_le_one, ← e]
  exact h

/-- The levels `0, ϑ/m, (ϑ+1)/m, …, (ϑ+m-1)/m, 1`. -/
noncomputable def shl (m : ℕ) (ϑ : ℝ) (i : ℕ) : ℝ := min 1 (max 0 ((ϑ + i - 1) / m))

section levels
variable {m : ℕ} {ϑ : ℝ}

lemma shl_zero (h1 : ϑ < 1) : shl m ϑ 0 = 0 := by
  have : (ϑ + (0:ℕ) - 1) / (m:ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) (Nat.cast_nonneg _)
  rw [shl, max_eq_left this]; norm_num

lemma shl_top (hm : 1 ≤ m) (h0 : 0 ≤ ϑ) : shl m ϑ (m + 1) = 1 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have : 1 ≤ (ϑ + (m + 1 : ℕ) - 1) / (m:ℝ) := by rw [le_div_iff₀ hm0]; push_cast; linarith
  rw [shl, min_eq_left (this.trans (le_max_right _ _))]

lemma shl_mono (i j : ℕ) (h : i ≤ j) : shl m ϑ i ≤ shl m ϑ j := by
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

lemma shl_nonneg (i : ℕ) : 0 ≤ shl m ϑ i := le_min zero_le_one (le_max_left _ _)
lemma shl_le_one (i : ℕ) : shl m ϑ i ≤ 1 := min_le_left _ _

/-- On a cell the product is at most a hump. -/
lemma shl_cell (hm : 1 ≤ m) (i : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : shl m ϑ i ≤ y) (h2 : y ≤ shl m ϑ (i + 1)) :
    (y - shl m ϑ i) * (shl m ϑ (i + 1) - y) ≤ hump (m * y - ϑ) / (m:ℝ) ^ 2 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hh : 0 ≤ hump (m * y - ϑ) / (m:ℝ) ^ 2 := div_nonneg (hump_bounds _).1 (by positivity)
  by_cases hy : y = 1
  · have : shl m ϑ (i + 1) - y ≤ 0 := by linarith [shl_le_one (m := m) (ϑ := ϑ) (i + 1)]
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) this).trans hh
  by_cases hy' : y = 0
  · have : y - shl m ϑ i ≤ 0 := by linarith [shl_nonneg (m := m) (ϑ := ϑ) i]
    exact (mul_nonpos_of_nonpos_of_nonneg this (by linarith)).trans hh
  have lt1 : y < 1 := lt_of_le_of_ne hy1 hy
  have gt0 : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy')
  have a1 : (ϑ + i - 1) / m ≤ shl m ϑ i := by
    rcases min_choice 1 (max 0 ((ϑ + i - 1) / (m:ℝ))) with h | h
    · exfalso; rw [shl, h] at h1; linarith
    · rw [shl, h]; exact le_max_right _ _
  have a2 : shl m ϑ (i + 1) ≤ (ϑ + i) / m := by
    have e : (ϑ + (i + 1 : ℕ) - 1) / (m:ℝ) = (ϑ + i) / m := by push_cast; ring
    rw [shl, e] at h2 ⊢
    rcases max_choice 0 ((ϑ + i) / (m:ℝ)) with h | h
    · exfalso; rw [h] at h2; linarith [min_le_right (1:ℝ) 0]
    · rw [h]; exact min_le_right _ _
  set r := m * y - ϑ - (i:ℝ) + 1 with hr
  have b1 : y - (ϑ + i - 1) / m = r / m := by rw [hr]; field_simp; ring
  have b2 : (ϑ + i) / m - y = (1 - r) / m := by rw [hr]; field_simp; ring
  have r0 : 0 ≤ r := by
    have : 0 ≤ r / m := by rw [← b1]; linarith
    by_contra hc
    exact absurd (div_neg_of_neg_of_pos (not_le.mp hc) hm0) (not_lt.mpr this)
  have r1 : r ≤ 1 := by
    have : 0 ≤ (1 - r) / m := by rw [← b2]; linarith
    by_contra hc
    exact absurd (div_neg_of_neg_of_pos (by linarith : 1 - r < 0) hm0) (not_lt.mpr this)
  have e : hump (m * y - ϑ) = r * (1 - r) := by
    have e1 : m * y - ϑ = r + ((i:ℤ) - 1 : ℤ) := by rw [hr]; push_cast; ring
    rw [hump, e1, Int.fract_add_intCast]
    rcases r1.eq_or_lt with h | h
    · rw [h]; simp
    · rw [Int.fract_eq_self.mpr ⟨r0, h⟩]
  rw [e]
  calc (y - shl m ϑ i) * (shl m ϑ (i + 1) - y) ≤ (r / m) * ((1 - r) / m) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (div_nonneg r0 hm0.le)
    _ = _ := by field_simp

end levels

/-- The levels `j / m`. -/
noncomputable def eql (m : ℕ) (i : ℕ) : ℝ := min 1 ((i:ℝ) / m)

lemma eql_cell {m : ℕ} (i : ℕ) {y : ℝ}
    (h1 : eql m i ≤ y) (h2 : y ≤ eql m (i + 1)) :
    (y - eql m i) * (eql m (i + 1) - y) ≤ 1 / (4 * (m:ℝ) ^ 2) := by
  have a0 : (0:ℝ) ≤ 1 / m := by positivity
  have h : eql m (i + 1) - eql m i ≤ 1 / m := by
    have e : ((i + 1 : ℕ) : ℝ) / m = i / m + 1 / m := by push_cast; ring
    rw [eql, eql, e]
    rcases min_choice 1 ((i:ℝ) / m) with h | h
    · rw [h]; linarith [min_le_left (1:ℝ) ((i:ℝ) / m + 1 / m)]
    · rw [h]; linarith [min_le_right (1:ℝ) ((i:ℝ) / m + 1 / m)]
  have e : 1 / (4 * (m:ℝ) ^ 2) = (1 / m) ^ 2 / 4 := by ring
  rw [e]
  nlinarith [sq_nonneg (eql m (i + 1) - y - (y - eql m i)),
    mul_self_le_mul_self (by linarith : 0 ≤ eql m (i + 1) - eql m i) h]

lemma nice_levels {r : ℕ} (τ : Fin r → ℝ) (Q : ℕ → ℝ) (h0 : ∀ i, 0 ≤ Q i) (h1 : ∀ i, Q i ≤ 1)
    (i : ℕ) : Nice fun t => Q (idx τ t + i) := by
  have hm : Measurable fun t => idx τ t := by
    have e : (fun t => idx τ t) = fun t => ∑ j, if τ j ≤ t then 1 else 0 := by
      funext t; rw [idx, card_filter]
    rw [e]
    exact Finset.measurable_fun_sum _ fun j _ =>
      Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact ⟨(measurable_from_top (f := fun n => Q (n + i))).comp hm, 1,
    fun t => abs_le.mpr ⟨by linarith [h0 (idx τ t + i)], h1 _⟩⟩

/-! ### The law -/

section upper
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- A blend that keeps one number per row, and does not lower a convex function. -/
lemma exists_sparse_rows' {J : Type*} [Fintype J] (R : J → ι → ℝ) (G : (ι → ℝ) → ℝ)
    (hG : ConvexOn ℝ Set.univ G) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J + 1 ∧
      (∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g) ∧ G w ≤ G v := by
  let ℓ : Unit ⊕ J → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl _ => total
    | .inr j => lin (R j)
  have hcv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i)
      have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl ())
    (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1
    (hG.subset (Set.subset_univ _) hcv)
  have hcard : Fintype.card (Unit ⊕ J) = Fintype.card J + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
  refine ⟨v, ⟨v1, ?_⟩, hcard ▸ v3, fun j => ?_, v4⟩
  · have := v2 (.inl ())
    simpa [ℓ, hw.2] using this
  · have := v2 (.inr j)
    simpa [ℓ] using this

/-- There are `r` rows and a convex function that is below the energy gap when the rows agree, and
loses at most `C` at `w`. The last part says how convex it is: a square of the mean of the other
distribution function can be taken away. -/
def Cheap (A : Score ι S) (B : Score ι T) (w : ι → ℝ) (r : ℕ) (C : ℝ) : Prop :=
  ∃ (R : Fin r → ι → ℝ) (G : (ι → ℝ) → ℝ), ConvexOn ℝ Set.univ G ∧
    energy B.x (mix B.β w) - energy A.x (mix A.β w) - C ≤ G w ∧
    (∀ v, IsBlend v → (∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g) →
      G v ≤ energy B.x (mix B.β v) - energy A.x (mix A.β v)) ∧
    ∀ (v z : ι → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → G (a • v + b • z) + a * b *
      ((∫ t in (0:ℝ)..1, upto A.x (mix A.β v) t) - ∫ t in (0:ℝ)..1, upto A.x (mix A.β z) t) ^ 2 ≤
        a * G v + b * G z

/-- The energy version for any levels `Q 0 = 0 ≤ Q 1 ≤ … ≤ Q (r + 1) = 1`, when `c y` bounds the
product in the cell of `y`. -/
lemma levels_energy (A : Score ι S) (B : Score ι T) (w : ι → ℝ) (hw : IsBlend w) (r : ℕ)
    (Q : ℕ → ℝ) (q0 : ∀ i, 0 ≤ Q i) (q1 : ∀ i, Q i ≤ 1) (qm : ∀ i j, i ≤ j → Q i ≤ Q j)
    (qz : Q 0 = 0) (top : Q (r + 1) = 1) (c : ℝ → ℝ)
    (nh : Nice fun t => c (upto B.x (mix B.β w) t))
    (hc : ∀ i y, 0 ≤ y → y ≤ 1 → Q i ≤ y → y ≤ Q (i + 1) → (y - Q i) * (Q (i + 1) - y) ≤ c y)
    (C : ℝ) (hC : ∫ t in (0:ℝ)..1, c (upto B.x (mix B.β w) t) ≤ C) : Cheap A B w r C := by
  have := B.nonempty hw
  have hb := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg B.β_nonneg hv.1
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := B.x) (n := r) (hb hw) Q (fun j _ => q0 j)
    (fun j _ => by rw [B.sum_β hw]; exact q1 j)
  let F := fun v : ι → ℝ => upto B.x (mix B.β v)
  let H := fun v : ι → ℝ => upto A.x (mix A.β v)
  let g := fun (v : ι → ℝ) (t : ℝ) => ((F v t - F v t * F v t) - (H v t - H v t * H v t)) -
    (F v t - Q (idx τ t + 0)) * (Q (idx τ t + 1) - F v t)
  have nC : ∀ v, Nice fun t =>
      (F v t - Q (idx τ t + 0)) * (Q (idx τ t + 1) - F v t) := fun v =>
    ((nice_upto _ _).sub (nice_levels τ Q q0 q1 0)).mul ((nice_levels τ Q q0 q1 1).sub (nice_upto _ _))
  have nD : ∀ v, Nice fun t => (F v t - F v t * F v t) - (H v t - H v t * H v t) := fun v =>
    (nice_energy _ _).sub (nice_energy _ _)
  have nG : ∀ v, Nice (g v) := fun v => (nD v).sub (nC v)
  have cell : ∀ v, IsBlend v → Reach B.x (mix B.β v) τ θ Q → ∀ t,
      Q (idx τ t) ≤ F v t ∧ F v t ≤ Q (idx τ t + 1) := fun v hv h t =>
    (h.cell hθ (hb hv) (fun i j hij _ => qm i j hij) qz
      ((B.sum_β hv).trans top.symm) t).1
  refine ⟨fun j g => split B.x (B.β g) (τ j) (θ j), fun v => ∫ t in (0:ℝ)..1, g v t, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun v _ z _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((Nice.const a).mul (nG v)).integrable
        ((Nice.const b).mul (nG z)).integrable]
    refine intervalIntegral.integral_mono_on zero_le_one (nG _).integrable
      (((Nice.const a).mul (nG v)).add ((Nice.const b).mul (nG z))).integrable fun t _ => ?_
    simp only [g, F, H]
    rw [upto_comb, upto_comb]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (mul_self_nonneg (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t))]
  · rw [energy_sub]
    show _ ≤ ∫ t in (0:ℝ)..1, g w t
    simp only [g]
    rw [intervalIntegral.integral_sub (nD w).integrable (nC w).integrable]
    have c1 : ∫ t in (0:ℝ)..1, (F w t - Q (idx τ t + 0)) * (Q (idx τ t + 1) - F w t) ≤
        ∫ t in (0:ℝ)..1, c (F w t) := by
      refine intervalIntegral.integral_mono_on zero_le_one (nC w).integrable nh.integrable
        fun t _ => ?_
      have := cell w hw hR t
      rw [add_zero]
      exact hc _ _ (upto_nonneg (hb hw) t) ((upto_le (hb hw) t).trans (B.sum_β hw).le) this.1 this.2
    simp only [F, H] at c1 ⊢
    linarith
  · intro v hv hrow
    have hRv : Reach B.x (mix B.β v) τ θ Q := fun j => by
      rw [← hR j, split_mix, split_mix]; exact hrow j
    rw [energy_sub]
    refine intervalIntegral.integral_mono_on zero_le_one (nG v).integrable (nD v).integrable
      fun t _ => ?_
    have := cell v hv hRv t
    have := mul_nonneg (sub_nonneg.mpr this.1) (sub_nonneg.mpr this.2)
    simp only [g, add_zero]
    linarith
  · intro v z a b ha hb hab
    have nH := fun v : ι → ℝ => nice_upto A.x (mix A.β v)
    set m := (∫ t in (0:ℝ)..1, H v t) - ∫ t in (0:ℝ)..1, H z t with hm
    have nS : Nice fun t => 2 * m * (H v t - H z t) - m ^ 2 :=
      ((Nice.const (2 * m)).mul ((nH v).sub (nH z))).sub (Nice.const (m ^ 2))
    have e : ∫ t in (0:ℝ)..1, (2 * m * (H v t - H z t) - m ^ 2) = m ^ 2 := by
      rw [intervalIntegral.integral_sub ((Nice.const (2 * m)).mul ((nH v).sub (nH z))).integrable
        (Nice.const (m ^ 2)).integrable, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (nH v).integrable (nH z).integrable, ← hm]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
    show (∫ t in (0:ℝ)..1, g (a • v + b • z) t) + a * b * m ^ 2 ≤ _
    rw [← e, ← intervalIntegral.integral_const_mul (a * b), ← intervalIntegral.integral_const_mul a,
      ← intervalIntegral.integral_const_mul b,
      ← intervalIntegral.integral_add (nG _).integrable ((Nice.const (a * b)).mul nS).integrable,
      ← intervalIntegral.integral_add ((Nice.const a).mul (nG v)).integrable
        ((Nice.const b).mul (nG z)).integrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((nG _).add ((Nice.const (a * b)).mul nS)).integrable
      (((Nice.const a).mul (nG v)).add ((Nice.const b).mul (nG z))).integrable fun t _ => ?_
    simp only [g, F, H]
    rw [upto_comb, upto_comb]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (mul_self_nonneg (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t - m))]

/-- Shifted levels: `m` rows cost `1 / (6 m²)`. -/
lemma shifted_energy (A : Score ι S) (B : Score ι T) (w : ι → ℝ) (hw : IsBlend w) (m : ℕ)
    (hm : 1 ≤ m) : Cheap A B w m (1 / (6 * (m:ℝ) ^ 2)) := by
  obtain ⟨ϑ, t0, t1, hϑ⟩ := exists_shift (f := fun t => m * upto B.x (mix B.β w) t)
    (measurable_const.mul (nice_upto B.x (mix B.β w)).1)
  have nh : Nice fun t => hump (m * upto B.x (mix B.β w) t - ϑ) / (m:ℝ) ^ 2 := by
    have : Nice fun t => hump (m * upto B.x (mix B.β w) t - ϑ) :=
      ⟨measurable_hump.comp ((measurable_const.mul (nice_upto B.x (mix B.β w)).1).sub_const _),
        1, fun t => abs_le.mpr ⟨le_trans (by norm_num) (hump_bounds _).1, (hump_bounds _).2⟩⟩
    simpa [div_eq_mul_inv] using this.mul (Nice.const ((m:ℝ) ^ 2)⁻¹)
  refine levels_energy A B w hw m (shl m ϑ) shl_nonneg shl_le_one shl_mono (shl_zero t1)
    (shl_top hm t0) (fun y => hump (m * y - ϑ) / (m:ℝ) ^ 2) nh
    (fun i y h0 h1 h2 h3 => shl_cell hm i h0 h1 h2 h3) _ ?_
  rw [intervalIntegral.integral_div]
  refine (div_le_div_of_nonneg_right hϑ (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Plain levels: `m - 1` rows cost `1 / (4 m²)`. -/
lemma equal_energy (A : Score ι S) (B : Score ι T) (w : ι → ℝ) (hw : IsBlend w) (r : ℕ) :
    Cheap A B w r (1 / (4 * ((r:ℝ) + 1) ^ 2)) := by
  have h0 : (0:ℝ) < (r:ℝ) + 1 := by positivity
  refine levels_energy A B w hw r (eql (r + 1)) (fun i => le_min zero_le_one (by positivity))
    (fun i => min_le_left _ _) (fun i j h => min_le_min le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))) (by simp [eql])
    (by rw [eql, div_self (by push_cast; exact h0.ne'), min_self])
    (fun _ => 1 / (4 * (((r + 1 : ℕ) : ℝ)) ^ 2)) (Nice.const _)
    (fun i y _ _ h2 h3 => eql_cell i h2 h3) _ ?_
  simp

/-- From energies to AUROC, for calibrated scores. -/
lemma win_energy (A : Model ι S) (B : Model ι T) {v : ι → ℝ} {p : ℝ} (hv : IsBlend v)
    (hA : A.prev v = p) (hB : B.prev v = p) (h0 : 0 < p) (h1 : p < 1) :
    B.auroc v - A.auroc v =
      (energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v)) /
      (2 * (p * (1 - p))) := by
  have dA : A.toScore.drift v = 0 :=
    abs_nonpos_iff.mp (A.toScore.drift_abs hv fun g => (A.toScore_calErr g).le)
  have dB : B.toScore.drift v = 0 :=
    abs_nonpos_iff.mp (B.toScore.drift_abs hv fun g => (B.toScore_calErr g).le)
  rw [← A.toScore_auroc, ← B.toScore_auroc, A.toScore.auroc_energy (p := p) hv hA h0 h1,
    B.toScore.auroc_energy (p := p) hv hB h0 h1, dA, dB, add_zero, add_zero]
  ring

/-- `r` rows, the total and the outcome rate: `r + 2` groups. -/
lemma cheap_law (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) {r : ℕ} {C : ℝ}
    (h : Cheap A.toScore B.toScore w r C) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ r + 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + C / (2 * (B.prev w * (1 - B.prev w))) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨R, G, hG, g1, g2, -⟩ := h
  obtain ⟨v, hv, hc, hr, hrow, hGv⟩ := exists_sparse_rows (fun g => ∑ s, B.pos g s) R G hG w hw
  have hpv : B.prev v = B.prev w := hr
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (by linarith)
  refine ⟨v, hv, by simpa using hc, hpv, ?_⟩
  rw [win_energy A B hw (hprev w) rfl h0 h1, win_energy A B hv ((hprev v).trans hpv) hpv h0 h1,
    ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [g2 v hv hrow]) (by linarith)

/-- When all groups have the outcome rate `p`, `r + 1` groups are enough. -/
lemma cheap_law_equal (A : Model ι S) (B : Model ι T) (p : ℝ) (h0 : 0 < p) (h1 : p < 1)
    (hA : ∀ g, ∑ s, A.pos g s = p) (hB : ∀ g, ∑ s, B.pos g s = p) (w : ι → ℝ) (hw : IsBlend w)
    {r : ℕ} {C : ℝ} (h : Cheap A.toScore B.toScore w r C) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ r + 1 ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + C / (2 * (p * (1 - p))) := by
  have rA : ∀ v, IsBlend v → A.prev v = p := fun v hv => by
    simp only [Model.prev, hA, ← sum_mul, hv.2, one_mul]
  have rB : ∀ v, IsBlend v → B.prev v = p := fun v hv => by
    simp only [Model.prev, hB, ← sum_mul, hv.2, one_mul]
  obtain ⟨R, G, hG, g1, g2, -⟩ := h
  obtain ⟨v, hv, hc, hrow, hGv⟩ := exists_sparse_rows' R G hG w hw
  have hP : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  refine ⟨v, hv, by simpa using hc, ?_⟩
  rw [win_energy A B hw (rA w hw) (rB w hw) h0 h1, win_energy A B hv (rA v hv) (rB v hv) h0 h1,
    ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [g2 v hv hrow]) (by linarith)

/-- **Plain levels.** Blends of at most `k` groups lose at most `1 / (8 p (1 - p) (k - 1)²)`. -/
theorem plain_law (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (k : ℕ) (hk : 2 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v +
        1 / (8 * (B.prev w * (1 - B.prev w)) * ((k:ℝ) - 1) ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  obtain ⟨v, hv, hc, hp, h⟩ := cheap_law A B hAB w hw h0 h1 (equal_energy A.toScore B.toScore w hw r)
  refine ⟨v, hv, hc, hp, h.trans (le_of_eq ?_)⟩
  rw [div_div]; congr 2; push_cast; ring

/-- Plain levels when all groups have the outcome rate `p`. -/
theorem plain_law_equal (A : Model ι S) (B : Model ι T) (p : ℝ) (h0 : 0 < p) (h1 : p < 1)
    (hA : ∀ g, ∑ s, A.pos g s = p) (hB : ∀ g, ∑ s, B.pos g s = p) (w : ι → ℝ) (hw : IsBlend w)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 1 / (8 * (p * (1 - p)) * (k:ℝ) ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨v, hv, hc, h⟩ := cheap_law_equal A B p h0 h1 hA hB w hw
    (equal_energy A.toScore B.toScore w hw r)
  refine ⟨v, hv, hc, h.trans (le_of_eq ?_)⟩
  rw [div_div]; congr 2; push_cast; ring

/-- **Shifted levels.** Blends of at most `m + 2` groups lose at most `1 / (12 p (1 - p) m²)`. -/
theorem shifted_law (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v +
        1 / (12 * (B.prev w * (1 - B.prev w)) * (m:ℝ) ^ 2) := by
  obtain ⟨v, hv, hc, hp, h⟩ := cheap_law A B hAB w hw h0 h1
    (shifted_energy A.toScore B.toScore w hw m hm)
  refine ⟨v, hv, hc, hp, h.trans (le_of_eq ?_)⟩
  rw [div_div]; congr 2; ring

/-- Shifted levels when all groups have the outcome rate `p`: `m + 1` groups are enough. -/
theorem shifted_law_equal (A : Model ι S) (B : Model ι T) (p : ℝ) (h0 : 0 < p) (h1 : p < 1)
    (hA : ∀ g, ∑ s, A.pos g s = p) (hB : ∀ g, ∑ s, B.pos g s = p) (w : ι → ℝ) (hw : IsBlend w)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 1 ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 1 / (12 * (p * (1 - p)) * (m:ℝ) ^ 2) := by
  obtain ⟨v, hv, hc, h⟩ := cheap_law_equal A B p h0 h1 hA hB w hw
    (shifted_energy A.toScore B.toScore w hw m hm)
  refine ⟨v, hv, hc, h.trans (le_of_eq ?_)⟩
  rw [div_div]; congr 2; ring

/-- **The constant at outcome rate one half.** Blends of at most `k` groups lose at most
`1 / (3 (k - 1)²)`. -/
theorem sharp_upper (A : Model ι S) (B : Model ι T) (hA : ∀ g, ∑ s, A.pos g s = 1 / 2)
    (hB : ∀ g, ∑ s, B.pos g s = 1 / 2) (w : ι → ℝ) (hw : IsBlend w) (k : ℕ) (hk : 2 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 1 / (3 * ((k:ℝ) - 1) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨v, hv, hc, h⟩ := shifted_law_equal A B (1 / 2) (by norm_num) (by norm_num) hA hB w hw m
    (by omega)
  refine ⟨v, hv, hc, h.trans (le_of_eq ?_)⟩
  push_cast
  rw [add_sub_cancel_right]
  congr 2; ring

end upper
end BlendAudit
