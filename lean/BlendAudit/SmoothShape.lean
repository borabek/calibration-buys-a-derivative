import BlendAudit.SmoothLoss

/-!
# How large the constant of a smooth family can be

`J` is the integral of `∑ j, q j ^ 2 |x j'|`. Always `I ^ 3 ≤ J`. If no two values pass the same place, or if the masses are constant and every value runs in one direction, then `J ≤ 1`, and `J ≤ 1 / 2`
if all outcome rates are one half.
-/

open MeasureTheory Set

namespace BlendAudit

namespace SmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P L : Type*} [Fintype P] [Fintype L] (f : SmoothFamily P L E)

/-- The total strength of the steps. -/
noncomputable def J : ℝ := ∑ i, ∫ t in (0:ℝ)..1, f.H i t

lemma J0 : 0 ≤ f.J := Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg zero_le_one fun t _ => f.H0 i t

omit [Fintype P] in
lemma ii {g : ℝ → ℝ} (h : ContinuousOn g (Icc 0 1)) : IntervalIntegrable g volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rwa [uIcc_of_le zero_le_one]

/-- **The constant is at most `J`.** -/
theorem I_le_J (one : ∑ i, ∫ t in (0:ℝ)..1, f.w i t = 1) : f.I ^ 3 ≤ f.J := by
  have key : ∀ a : ℝ, 0 < a → 3 * f.I ≤ 2 * a + f.J / a ^ 2 := fun a a0 => by
    have point : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 3 * f.cells i t ≤ 2 * a * f.w i t + f.H i t / a ^ 2 := fun i t ht => by
      set x := a * f.w i t with hx
      set y := f.H i t / a ^ 2 with hy
      have x0 : 0 ≤ x := mul_nonneg a0.le (f.w0 i t ht)
      have y0 : 0 ≤ y := div_nonneg (f.H0 i t) (by positivity)
      have c3 : f.cells i t ^ 3 = x ^ 2 * y := by rw [f.cells3, hx, hy]; field_simp
      have : f.cells i t ^ 3 ≤ ((2 * x + y) / 3) ^ 3 := by
        rw [c3]; nlinarith [mul_nonneg (sq_nonneg (y - x)) (by positivity : 0 ≤ y + 8 * x)]
      have := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) this
      calc _ ≤ 2 * x + y := by linarith
        _ = _ := by rw [hx]; ring
    have iw := fun i => ii (f.wcont i); have iH := fun i => ii (f.Hcont i); have ic := fun i => ii (f.cells_cont i)
    calc 3 * f.I = ∑ i, ∫ t in (0:ℝ)..1, 3 * f.cells i t := by rw [I, Finset.mul_sum]; simp only [intervalIntegral.integral_const_mul]
      _ ≤ ∑ i, ∫ t in (0:ℝ)..1, (2 * a * f.w i t + f.H i t / a ^ 2) := Finset.sum_le_sum fun i _ => intervalIntegral.integral_mono_on zero_le_one ((ic i).const_mul 3) (((iw i).const_mul _).add ((iH i).div_const _)) (point i)
      _ = ∑ i, (2 * a * ∫ t in (0:ℝ)..1, f.w i t) + ∑ i, (∫ t in (0:ℝ)..1, f.H i t) / a ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_add ((iw i).const_mul _) ((iH i).div_const _), intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
      _ = _ := by rw [← Finset.mul_sum, one, mul_one, ← Finset.sum_div, J]
  have I0 := f.I0; have J0 := f.J0
  rcases J0.eq_or_lt with h | h
  · have : f.I ≤ 0 := by
      by_contra n; push Not at n
      have := key f.I n; rw [← h, zero_div] at this; linarith
    rw [← h, le_antisymm this I0]; norm_num
  · rcases I0.eq_or_lt with h' | h'
    · rw [← h']; norm_num; exact h.le
    · have := key f.I h'
      have : f.I ≤ f.J / f.I ^ 2 := by linarith
      rw [le_div_iff₀ (by positivity)] at this
      calc _ = f.I * f.I ^ 2 := by ring
        _ ≤ _ := this

omit [Fintype P] in
/-- The path of a value covers its range once. -/
lemma path (i : P) (j : L) {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s) :
    ∫ t in (0:ℝ)..1, g (f.x i j t) * |f.dx i j t| = ∫ s in uIoc (f.x i j 0) (f.x i j 1), g s := by
  have cv : ∫ t in (0:ℝ)..1, (g ∘ f.x i j) t * f.dx i j t = ∫ s in (f.x i j 0)..(f.x i j 1), g s := by
    refine intervalIntegral.integral_comp_mul_deriv'' ?_ (fun t ht => ?_) ?_ cg.continuousOn
    · rw [uIcc_of_le zero_le_one]; exact f.xcont i j
    · rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact ((f.der i j t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    · rw [uIcc_of_le zero_le_one]; exact f.dcont i j
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  rcases f.mono i j with h | h
  · have pos : ∀ t ∈ uIcc (0:ℝ) 1, g (f.x i j t) * |f.dx i j t| = (g ∘ f.x i j) t * f.dx i j t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have := h.derivWithin_nonneg (x := t)
      rw [(f.der i j t ht).derivWithin (ud t ht)] at this
      rw [abs_of_nonneg this]; rfl
    rw [intervalIntegral.integral_congr pos, cv, intervalIntegral.integral_of_le (h m0 m1 zero_le_one), uIoc_of_le (h m0 m1 zero_le_one)]
  · have neg : ∀ t ∈ uIcc (0:ℝ) 1, g (f.x i j t) * |f.dx i j t| = -((g ∘ f.x i j) t * f.dx i j t) := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have := h.derivWithin_nonpos (x := t)
      rw [(f.der i j t ht).derivWithin (ud t ht)] at this
      rw [abs_of_nonpos this, Function.comp]; ring
    rw [intervalIntegral.integral_congr neg, intervalIntegral.integral_neg, cv, intervalIntegral.integral_of_ge (h m0 m1 zero_le_one), uIoc_of_ge (h m0 m1 zero_le_one), neg_neg]

omit [Fintype P] in
lemma strand_int (i : P) (j : L) : IntervalIntegrable (fun t => f.q i j t ^ 2 * |f.dx i j t|) volume 0 1 := ii (((f.qcont i j).pow 2).mul (f.dcont i j).abs)

lemma J_eq : f.J = ∑ i, ∑ j, ∫ t in (0:ℝ)..1, f.q i j t ^ 2 * |f.dx i j t| := by
  unfold J H; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ => f.strand_int i j

/-- If no place is passed by two values, `J` is at most the integral of any bound for the squares of the masses. -/
theorem J_apart (apart : ∀ a b : P × L, a ≠ b → volume (f.x a.1 a.2 '' Icc 0 1 ∩ f.x b.1 b.2 '' Icc 0 1) = 0) {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ s, 0 ≤ g s) (hg : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, f.q i j t ^ 2 ≤ g (f.x i j t)) :
    f.J ≤ ∫ s in Icc (0:ℝ) 1, g s := by
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  let U : P × L → Set ℝ := fun a => uIoc (f.x a.1 a.2 0) (f.x a.1 a.2 1)
  have im : ∀ a, U a ⊆ f.x a.1 a.2 '' Icc 0 1 := fun a => by
    have := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := f.x a.1 a.2) (by rw [uIcc_of_le zero_le_one]; exact f.xcont a.1 a.2)
    rw [uIcc_of_le zero_le_one] at this
    exact uIoc_subset_uIcc.trans this
  have in01 : ∀ a, U a ⊆ Icc (0:ℝ) 1 := fun a s hs => by obtain ⟨t, ht, rfl⟩ := im a hs; exact f.mem _ _ _ ht
  have ig : IntegrableOn g (Icc (0:ℝ) 1) := cg.continuousOn.integrableOn_Icc
  rw [J_eq, ← Fintype.sum_prod_type (f := fun a : P × L => ∫ t in (0:ℝ)..1, f.q a.1 a.2 t ^ 2 * |f.dx a.1 a.2 t|)]
  calc _ ≤ ∑ a : P × L, ∫ s in U a, g s := Finset.sum_le_sum fun a _ => by
        rw [← f.path a.1 a.2 cg g0]
        exact intervalIntegral.integral_mono_on zero_le_one (f.strand_int a.1 a.2) (ii ((cg.comp_continuousOn (f.xcont a.1 a.2)).mul (f.dcont a.1 a.2).abs)) fun t ht => mul_le_mul_of_nonneg_right (hg _ _ t ht) (abs_nonneg _)
    _ = ∫ s in ⋃ a, U a, g s := by
        rw [integral_iUnion_ae (fun a => measurableSet_uIoc.nullMeasurableSet) (fun a b ab => measure_mono_null (inter_subset_inter (im a) (im b)) (apart a b ab)) (ig.mono_set (iUnion_subset in01)), tsum_fintype]
    _ ≤ _ := setIntegral_mono_set ig (.of_forall g0) (Filter.Eventually.of_forall fun s hs => iUnion_subset in01 hs)

/-- **No place passed twice.** -/
theorem J_apart_one (apart : ∀ a b : P × L, a ≠ b → volume (f.x a.1 a.2 '' Icc 0 1 ∩ f.x b.1 b.2 '' Icc 0 1) = 0) : f.J ≤ 1 := by
  refine (f.J_apart apart (g := fun _ => 1) continuous_const (fun _ => zero_le_one) fun i j t ht => pow_le_one₀ (f.q0 i j t ht) (f.q1 i j t ht)).trans ?_
  simp

/-- If the mean score is one half, a large mass cannot be far out. -/
lemma mass_bound {ι : Type*} [Fintype ι] {q x : ι → ℝ} {G : ℝ} (q0 : ∀ j, 0 ≤ q j) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) (G0 : 0 ≤ G) (s1 : ∑ j, q j + G ≤ 1) (half : ∑ j, q j * x j + (1 - ∑ j, q j - G) = 1 / 2) (j : ι) :
    q j * max (x j) (1 - x j) ≤ 1 / 2 := by
  have a : q j * x j ≤ ∑ j, q j * x j := Finset.single_le_sum (f := fun j => q j * x j) (fun j _ => mul_nonneg (q0 j) (x0 j)) (Finset.mem_univ j)
  have b : q j * (1 - x j) ≤ ∑ j, q j * (1 - x j) := Finset.single_le_sum (f := fun j => q j * (1 - x j)) (fun j _ => mul_nonneg (q0 j) (by linarith [x1 j])) (Finset.mem_univ j)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at b
  rcases max_cases (x j) (1 - x j) with h | h <;> rw [h.1] <;> linarith

lemma far_pos (s : ℝ) : 0 < max s (1 - s) := by
  rcases le_total s (1 / 2) with h | h
  · exact lt_max_of_lt_right (by linarith)
  · exact lt_max_of_lt_left (by linarith)

lemma far_cont : Continuous fun s : ℝ => 1 / (4 * max s (1 - s) ^ 2) := by
  have c1 : Continuous fun s : ℝ => max s (1 - s) := continuous_id.max (continuous_const.sub continuous_id)
  have c2 : Continuous fun s : ℝ => 4 * max s (1 - s) ^ 2 := continuous_const.mul (c1.pow 2)
  exact continuous_const.div₀ c2 fun s => (mul_pos four_pos (pow_pos (far_pos s) 2)).ne'

lemma half_integral : ∫ s in Icc (0:ℝ) 1, 1 / (4 * max s (1 - s) ^ 2) = 1 / 2 := by
  have c := far_cont
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have e1 : ∫ s in (0:ℝ)..1 / 2, 1 / (4 * max s (1 - s) ^ 2) = 1 / 4 := by
    have d : ∀ s ∈ uIcc (0:ℝ) (1 / 2), HasDerivAt (fun s : ℝ => 1 / 4 * (1 - s)⁻¹) (1 / (4 * max s (1 - s) ^ 2)) s := fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      have n : (1 - s) ≠ 0 := by linarith [hs.2]
      rw [max_eq_right (by linarith [hs.2])]
      exact ((((hasDerivAt_id s).const_sub 1).inv n).const_mul (1 / 4)).congr_deriv (by simp only [id]; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]; norm_num
  have e2 : ∫ s in (1 / 2:ℝ)..1, 1 / (4 * max s (1 - s) ^ 2) = 1 / 4 := by
    have d : ∀ s ∈ uIcc (1 / 2:ℝ) 1, HasDerivAt (fun s : ℝ => -(1 / 4) * s⁻¹) (1 / (4 * max s (1 - s) ^ 2)) s := fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      have n : s ≠ 0 := by linarith [hs.1]
      rw [max_eq_left (by linarith [hs.1])]
      exact ((hasDerivAt_inv n).const_mul (-(1 / 4))).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]; norm_num
  rw [e1, e2]; norm_num

/-- **No place passed twice, all outcome rates one half.** -/
theorem J_apart_half (apart : ∀ a b : P × L, a ≠ b → volume (f.x a.1 a.2 '' Icc 0 1 ∩ f.x b.1 b.2 '' Icc 0 1) = 0) (far : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, f.q i j t * max (f.x i j t) (1 - f.x i j t) ≤ 1 / 2) : f.J ≤ 1 / 2 := by
  rw [← half_integral]
  refine f.J_apart apart (g := fun s => 1 / (4 * max s (1 - s) ^ 2)) far_cont (fun s => by positivity) fun i j t ht => ?_
  have p := far_pos (f.x i j t)
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (mul_nonneg (f.q0 i j t ht) p.le) (far i j t ht) 2
  nlinarith

lemma J_const {c : L → ℝ} (hc : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, f.q i j t = c j) : f.J = ∑ j, c j ^ 2 * ∑ i, |f.x i j 1 - f.x i j 0| := by
  rw [J_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := f.path i j (g := fun _ => 1) continuous_const fun _ => zero_le_one
  have v : ∫ _s in uIoc (f.x i j 0) (f.x i j 1), (1:ℝ) = |f.x i j 1 - f.x i j 0| := by simp [uIoc, measureReal_def, max_sub_min_eq_abs']; rw [abs_sub_comm]
  rw [v] at h; rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [hc i j t ht]; ring

/-- **Constant masses, every value runs in one direction.** The values may pass the same places in any way. The number `∑ i, |x i j 1 - x i j 0|` is the length of the whole path of the value `j`. -/
theorem J_runs_one {c : L → ℝ} (c0 : ∀ j, 0 ≤ c j) (c1 : ∑ j, c j ≤ 1) (hc : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, f.q i j t = c j) (run : ∀ j, ∑ i, |f.x i j 1 - f.x i j 0| ≤ 1) : f.J ≤ 1 := by
  rw [f.J_const hc]
  refine (Finset.sum_le_sum fun j _ => ?_).trans c1
  have : c j ≤ 1 := (Finset.single_le_sum (f := c) (fun j _ => c0 j) (Finset.mem_univ j)).trans c1
  calc _ ≤ c j ^ 2 * 1 := mul_le_mul_of_nonneg_left (run j) (sq_nonneg _)
    _ ≤ c j := by nlinarith [c0 j]

/-- **Constant masses, one direction, all outcome rates one half.** The path of the value `j` is at most as long as the distance of two of its places. -/
theorem J_runs_half {c : L → ℝ} (c0 : ∀ j, 0 ≤ c j) (c1 : ∑ j, c j ≤ 1) (hc : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, f.q i j t = c j)
    (run : ∀ j, ∃ a b : P × ℝ, a.2 ∈ Icc (0:ℝ) 1 ∧ b.2 ∈ Icc (0:ℝ) 1 ∧ ∑ i, |f.x i j 1 - f.x i j 0| ≤ f.x b.1 j b.2 - f.x a.1 j a.2)
    (far : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, f.q i j t * max (f.x i j t) (1 - f.x i j t) ≤ 1 / 2) : f.J ≤ 1 / 2 := by
  rw [f.J_const hc]
  have one : ∀ j, c j ^ 2 * ∑ i, |f.x i j 1 - f.x i j 0| ≤ c j / 2 := fun j => by
    obtain ⟨a, b, ha, hb, h⟩ := run j
    set r := ∑ i, |f.x i j 1 - f.x i j 0|
    have r0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have fa := far a.1 j a.2 ha; have fb := far b.1 j b.2 hb
    rw [hc _ _ _ ha] at fa; rw [hc _ _ _ hb] at fb
    have ga := (mul_le_mul_of_nonneg_left (le_max_right (f.x a.1 j a.2) _) (c0 j)).trans fa
    have gb := (mul_le_mul_of_nonneg_left (le_max_left (f.x b.1 j b.2) (1 - f.x b.1 j b.2)) (c0 j)).trans fb
    have key : c j * (1 + r) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h (c0 j)]
    have r1 : r ≤ 1 := h.trans (by linarith [(f.mem b.1 j b.2 hb).2, (f.mem a.1 j a.2 ha).1])
    rcases le_total (c j) (1 / 2) with k | k
    · nlinarith [mul_nonneg (c0 j) (by linarith : 0 ≤ 1 / 2 - c j), mul_nonneg (mul_nonneg (c0 j) (c0 j)) (by linarith : 0 ≤ 1 - r)]
    · nlinarith [mul_nonneg (c0 j) (by linarith : 0 ≤ 1 - c j * (1 + r)), mul_nonneg (c0 j) (by linarith : 0 ≤ c j - 1 / 2)]
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [← Finset.sum_div]; linarith

/-- In a group with outcome rate one half a large mass cannot be far out. -/
theorem far_of_half [MeasurableSpace P] [MeasurableSingletonClass P] {f : SmoothFamily P L ℝ} (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1)
    (half : ∀ g, ∫ s, (s:ℝ) ∂f.score g = 1 / 2) (i : P) (j : L) : ∀ t ∈ Icc (0:ℝ) 1, f.q i j t * max (f.x i j t) (1 - f.x i j t) ≤ 1 / 2 := fun t ht => by
  have h := half (i, ⟨t, ht⟩)
  rw [score_int G0 sum1] at h
  simp only [Icc.coe_zero, Icc.coe_one, mul_zero, add_zero, mul_one] at h
  exact mass_bound (q := fun j => f.q i j t) (x := fun j => f.x i j t) (fun j => f.q0 i j t ht) (fun j => (f.mem i j t ht).1) (fun j => (f.mem i j t ht).2) (G0 i t ht) (sum1 i t ht) h j

end SmoothFamily

end BlendAudit
