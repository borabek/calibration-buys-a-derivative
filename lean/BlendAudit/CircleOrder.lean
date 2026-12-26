import BlendAudit.OrderedGroups

/-!
# Groups in cyclic order

Compare distribution functions only up to a constant. Then the two ends of `[0, 1]` play no role, and the running weights of a blend can be rounded to `k` equally spaced levels with a random
shift, none of them lost at the ends. If the distribution functions decrease along the list, or more generally close up to a circle, the squared distance to the nearest constant is at most
`1 / (12 k²)` for a good shift. Points on a line are always in such an order, and for them the bound is the best possible.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- Summation by parts on a circle. -/
lemma by_parts_circle (e Φ : ℕ → ℝ) (N : ℕ) (h : e (N + 1) = e 0) :
    ∑ g ∈ range (N + 1), (e (g + 1) - e g) * Φ g = ∑ g ∈ range N, e (g + 1) * (Φ g - Φ (g + 1)) + e 0 * (1 - (Φ 0 - Φ N)) - e 0 := by
  have a : ∀ n, ∑ g ∈ range n, (e (g + 1) - e g) * Φ g = ∑ g ∈ range n, e (g + 1) * (Φ g - Φ (g + 1)) + e n * Φ n - e 0 * Φ 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring
  rw [a, sum_range_succ, h]; ring

/-- Running weights rounded to shifted multiples of `1 / k`. -/
noncomputable def shiftRound (k : ℕ) (ϑ y : ℝ) : ℝ := (⌊k * y - ϑ⌋ + 1) / k

lemma shiftRound_error {k : ℕ} (hk : 1 ≤ k) (ϑ y : ℝ) : (shiftRound k ϑ y - y - (1 / 2 - ϑ) / k) ^ 2 = near ((k * y - 1 / 2) - ϑ) / k ^ 2 := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have : k * y - 1 / 2 - ϑ + 1 / 2 = k * y - ϑ := by ring
  rw [near, this, Int.fract, shiftRound]; field_simp; ring

/-- Signed distance to the nearest integer. -/
noncomputable def saw (y : ℝ) : ℝ := Int.fract (y + 1 / 2) - 1 / 2

lemma near_saw (y : ℝ) : near y = saw y ^ 2 := rfl

lemma saw_periodic : Function.Periodic saw 1 := fun y => by
  have : y + 1 + 1 / 2 = y + 1 / 2 + 1 := by ring
  rw [saw, saw, this, Int.fract_add_one]

lemma measurable_saw : Measurable saw := (measurable_fract.comp (measurable_id.add_const _)).sub_const _

lemma integral_saw_shift (y : ℝ) : ∫ ϑ in (0:ℝ)..1, saw (y - ϑ) = 0 := by
  have h := saw_periodic.intervalIntegral_add_eq (-(1 / 2)) (y - 1)
  rw [intervalIntegral.integral_comp_sub_left saw y, sub_zero]
  rw [sub_add_cancel] at h
  rw [← h]
  have : ∫ y in (-(1 / 2):ℝ)..(-(1 / 2) + 1), saw y = ∫ y in (-(1 / 2):ℝ)..(-(1 / 2) + 1), y := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    show saw y = _
    rw [saw, Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring
  rw [this, integral_id]; norm_num

/-- One shift is good for a weighted sum of squares and a linear term together, since the linear term vanishes in the mean. -/
lemma exists_saw_shift (n : ℕ) (y c a : ℕ → ℝ) :
    ∃ ϑ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∑ g ∈ range n, (near (y g - ϑ) * c g + saw (y g - ϑ) * a g) ≤ 1 / 12 * ∑ g ∈ range n, c g := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have i1 : ∀ g, Integrable (fun ϑ => near (y g - ϑ) * c g) μ := fun g => by
    refine (Integrable.of_bound (measurable_near.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)).mul_const _
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (by norm_num) (near_bounds (y g - z)).1, (near_bounds _).2⟩
  have i2 : ∀ g, Integrable (fun ϑ => saw (y g - ϑ) * a g) μ := fun g => by
    refine (Integrable.of_bound (measurable_saw.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)).mul_const _
    rw [Real.norm_eq_abs]
    have h0 := Int.fract_nonneg (y g - z + 1 / 2); have h1 := Int.fract_lt_one (y g - z + 1 / 2)
    show |saw (y g - z)| ≤ 1
    exact abs_le.mpr ⟨by rw [saw]; linarith, by rw [saw]; linarith⟩
  obtain ⟨ϑ, h⟩ := exists_le_integral (μ := μ) (integrable_finsetSum (range n) fun g _ => (i1 g).add (i2 g))
  rw [integral_finsetSum _ fun g _ => (i1 g).add (i2 g)] at h
  have e : ∀ g, ∫ ϑ, ((fun ϑ => near (y g - ϑ) * c g) + fun ϑ => saw (y g - ϑ) * a g) ϑ ∂μ = 1 / 12 * c g := fun g => by
    rw [integral_add' (i1 g) (i2 g), integral_mul_const, integral_mul_const, ← integral_near_shift (y g)]
    have := integral_saw_shift (y g)
    rw [intervalIntegral.integral_of_le zero_le_one] at this ⊢
    rw [this, zero_mul, add_zero]
  simp only [e] at h
  have ar : ∀ g, y g - Int.fract ϑ = y g - ϑ + (⌊ϑ⌋ : ℤ) := fun g => by rw [Int.fract]; ring
  have f1 : ∀ g, near (y g - Int.fract ϑ) = near (y g - ϑ) := fun g => by rw [ar]; simpa using (near_periodic.int_mul ⌊ϑ⌋) (y g - ϑ)
  have f2 : ∀ g, saw (y g - Int.fract ϑ) = saw (y g - ϑ) := fun g => by rw [ar]; simpa using (saw_periodic.int_mul ⌊ϑ⌋) (y g - ϑ)
  exact ⟨Int.fract ϑ, Int.fract_nonneg _, Int.fract_lt_one _, by simpa only [f1, f2, mul_sum, Pi.add_apply] using h⟩

lemma shiftRound_saw {k : ℕ} (hk : 1 ≤ k) (ϑ y : ℝ) : shiftRound k ϑ y - y - (1 / 2 - ϑ) / k = -(saw ((k * y - 1 / 2) - ϑ) / k) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have : k * y - 1 / 2 - ϑ + 1 / 2 = k * y - ϑ := by ring
  rw [saw, this, Int.fract, shiftRound]; field_simp; ring

/-- **Rounding on the circle.** `W` are the running weights and `Φ g` the distribution function of group `g`. The mean over the shifts is the old blend, so any linear function `ℓ` of the blend can
be added at no cost. -/
theorem circle_rounding_along (N k : ℕ) (hk : 1 ≤ k) (W : ℕ → ℝ) (W0 : W 0 = 0) (Wn : W (N + 1) = 1) (Wm : Monotone W) (Φ : ℕ → ℝ → ℝ) (hΦ : ∀ g, Nice (Φ g))
    (down : ∀ g < N, ∀ t, Φ (g + 1) t ≤ Φ g t) (close : ∀ t, Φ 0 t ≤ Φ N t + 1) (ℓ : ℕ → ℝ) :
    ∃ (U : ℕ → ℝ) (c : ℝ), U (N + 1) - U 0 = 1 ∧ (∀ g, U g ≤ U (g + 1)) ∧ (∀ g h, W g = W h → U g = U h) ∧ ((range (N + 1)).filter fun g => U (g + 1) ≠ U g).card ≤ k ∧
      (∫ t in (0:ℝ)..1, (∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t - c) ^ 2) +
        ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * ℓ g ≤ 1 / (12 * k ^ 2) := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let d : ℕ → ℝ → ℝ := fun g t => if g < N then Φ g t - Φ (g + 1) t else 1 - (Φ 0 t - Φ N t)
  have d0 : ∀ g t, 0 ≤ d g t := fun g t => by
    simp only [d]; split_ifs with h
    · linarith [down g h t]
    · linarith [close t]
  have nd : ∀ g, Nice (d g) := fun g => by
    by_cases h : g < N
    · have : d g = fun t => Φ g t - Φ (g + 1) t := by funext t; simp [d, h]
      rw [this]; exact (hΦ g).sub (hΦ _)
    · have : d g = fun t => 1 - (Φ 0 t - Φ N t) := by funext t; simp [d, h]
      rw [this]; exact (Nice.const 1).sub ((hΦ 0).sub (hΦ N))
  have sd : ∀ t, ∑ g ∈ range (N + 1), d g t = 1 := fun t => by
    have : ∑ g ∈ range N, d g t = ∑ g ∈ range N, (Φ g t - Φ (g + 1) t) := sum_congr rfl fun g hg => by simp [d, mem_range.1 hg]
    rw [sum_range_succ, this, sum_range_sub' fun g => Φ g t]; simp [d]
  let c : ℕ → ℝ := fun g => ∫ t in (0:ℝ)..1, d g t
  let l : ℕ → ℝ := fun g => if g < N then ℓ g - ℓ (g + 1) else -(ℓ 0 - ℓ N)
  have sc : ∑ g ∈ range (N + 1), c g = 1 := by
    rw [← intervalIntegral.integral_finsetSum fun g _ => (nd g).integrable]; simp [sd]
  obtain ⟨ϑ, h0, h1, hϑ⟩ := exists_saw_shift (N + 1) (fun g => k * W (g + 1) - 1 / 2) c fun g => -(k * l g)
  let U : ℕ → ℝ := fun g => shiftRound k ϑ (W g)
  have Un : U (N + 1) - U 0 = 1 := by
    have : (k:ℝ) * 1 - ϑ = (k * 0 - ϑ) + (k : ℤ) := by push_cast; ring
    simp only [U, shiftRound, W0, Wn, this, Int.floor_add_intCast]; push_cast; field_simp; ring
  have Um : ∀ g, U g ≤ U (g + 1) := fun g => by
    have : (⌊k * W g - ϑ⌋ : ℝ) ≤ ⌊k * W (g + 1) - ϑ⌋ := by exact_mod_cast Int.floor_mono (by nlinarith [Wm (Nat.le_succ g)])
    simp only [U, shiftRound]; gcongr
  let e : ℕ → ℝ := fun g => U g - W g - (1 / 2 - ϑ) / k
  have ee : e (N + 1) = e 0 := by simp only [e, W0, Wn]; linarith
  refine ⟨U, -e 0, Un, Um, fun g h a => by simp only [U, a], ?_, ?_⟩
  · have one : ∀ g ∈ (range (N + 1)).filter fun g => U (g + 1) ≠ U g, 1 / (k:ℝ) ≤ U (g + 1) - U g := fun g hg => by
      have ne := (mem_filter.1 hg).2
      have lt : U g < U (g + 1) := lt_of_le_of_ne (Um g) ne.symm
      simp only [U, shiftRound] at lt ⊢
      rw [div_lt_div_iff_of_pos_right k0] at lt
      have : ⌊k * W g - ϑ⌋ + 1 ≤ ⌊k * W (g + 1) - ϑ⌋ := by
        have : (⌊k * W g - ϑ⌋ : ℝ) < ⌊k * W (g + 1) - ϑ⌋ := by linarith
        exact_mod_cast this
      have : (⌊k * W g - ϑ⌋ : ℝ) + 1 ≤ ⌊k * W (g + 1) - ϑ⌋ := by exact_mod_cast this
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) k0.le
    have a := card_nsmul_le_sum _ _ _ one
    have b : ∑ g ∈ (range (N + 1)).filter (fun g => U (g + 1) ≠ U g), (U (g + 1) - U g) ≤ ∑ g ∈ range (N + 1), (U (g + 1) - U g) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => sub_nonneg.2 (Um g)
    rw [sum_range_sub, Un] at b
    rw [nsmul_eq_mul, mul_one_div] at a
    have := (div_le_one k0).1 (a.trans b)
    exact_mod_cast this
  · let f : ℕ → ℝ := fun g => e (g + 1)
    have err : ∀ g, f g ^ 2 = near (k * W (g + 1) - 1 / 2 - ϑ) / k ^ 2 := fun g => shiftRound_error hk ϑ (W (g + 1))
    have pt : ∀ t, (∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t - -e 0) ^ 2 ≤ ∑ g ∈ range (N + 1), near (k * W (g + 1) - 1 / 2 - ϑ) / k ^ 2 * d g t := fun t => by
      have s1 : ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t - -e 0 = ∑ g ∈ range (N + 1), f g * d g t := by
        have a : ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t = ∑ g ∈ range (N + 1), (e (g + 1) - e g) * Φ g t :=
          sum_congr rfl fun g _ => by simp only [e]; ring
        have b : ∑ g ∈ range N, f g * d g t = ∑ g ∈ range N, e (g + 1) * (Φ g t - Φ (g + 1) t) := sum_congr rfl fun g hg => by simp [f, d, mem_range.1 hg]
        rw [a, by_parts_circle e (fun g => Φ g t) N ee, sum_range_succ, b]; simp [f, d, ee]
      have s2 := weighted_square (N + 1) f fun g => d g t
      simp only [abs_of_nonneg (d0 _ t), sd, one_mul] at s2
      rw [s1]; exact s2.trans (le_of_eq (sum_congr rfl fun g _ => by rw [err]))
    have nl : Nice fun t => ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t - -e 0 := (Nice.sum _ fun g _ => (Nice.const _).mul (hΦ g)).sub (Nice.const _)
    have nr : ∀ g, Nice fun t => near (k * W (g + 1) - 1 / 2 - ϑ) / k ^ 2 * d g t := fun g => (Nice.const _).mul (nd g)
    have lin : ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * ℓ g = 1 / k ^ 2 * ∑ g ∈ range (N + 1), saw (k * W (g + 1) - 1 / 2 - ϑ) * -(k * l g) := by
      have a : ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * ℓ g = ∑ g ∈ range (N + 1), (e (g + 1) - e g) * ℓ g :=
        sum_congr rfl fun g _ => by simp only [e]; ring
      have b : ∑ g ∈ range N, f g * l g = ∑ g ∈ range N, e (g + 1) * (ℓ g - ℓ (g + 1)) := sum_congr rfl fun g hg => by simp [f, l, mem_range.1 hg]
      have h : ∑ g ∈ range (N + 1), (e (g + 1) - e g) * ℓ g = ∑ g ∈ range (N + 1), f g * l g := by
        rw [by_parts_circle e ℓ N ee, sum_range_succ, b]; simp only [f, l, ee, lt_irrefl, if_false]; ring
      rw [a, h, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      have : f g = -(saw ((k * W (g + 1) - 1 / 2) - ϑ) / k) := shiftRound_saw hk ϑ (W (g + 1))
      rw [this]; field_simp
    have sq' : ∫ t in (0:ℝ)..1, (∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t - -e 0) ^ 2 ≤ 1 / k ^ 2 * ∑ g ∈ range (N + 1), near (k * W (g + 1) - 1 / 2 - ϑ) * c g := by
     calc _ ≤ ∫ t in (0:ℝ)..1, ∑ g ∈ range (N + 1), near (k * W (g + 1) - 1 / 2 - ϑ) / k ^ 2 * d g t :=
          intervalIntegral.integral_mono_on zero_le_one (by simpa only [sq] using (nl.mul nl).integrable) (Nice.sum _ fun g _ => nr g).integrable fun t _ => pt t
       _ = 1 / k ^ 2 * ∑ g ∈ range (N + 1), near (k * W (g + 1) - 1 / 2 - ϑ) * c g := by
          rw [intervalIntegral.integral_finsetSum fun g _ => (nr g).integrable, mul_sum]
          refine sum_congr rfl fun g _ => ?_
          rw [intervalIntegral.integral_const_mul]; ring
    rw [lin]
    rw [sum_add_distrib, sc] at hϑ
    calc _ ≤ 1 / (k:ℝ) ^ 2 * (∑ g ∈ range (N + 1), near (k * W (g + 1) - 1 / 2 - ϑ) * c g + ∑ g ∈ range (N + 1), saw (k * W (g + 1) - 1 / 2 - ϑ) * -(k * l g)) := by
          rw [mul_add]; exact add_le_add_left sq' _
      _ ≤ 1 / (k:ℝ) ^ 2 * (1 / 12 * 1) := mul_le_mul_of_nonneg_left hϑ (by positivity)
      _ = 1 / (12 * k ^ 2) := by ring

end BlendAudit
