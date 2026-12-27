import BlendAudit.SmoothAttained

/-!
# The limit `1 / 12` is attained

For the family of `SmoothAttained` the loss of the best blend of `k` groups, times `k ^ 2`, tends to `1 / 12`.
-/

open MeasureTheory Set ProbabilityTheory unitInterval

namespace BlendAudit

namespace BestFamily

lemma beta_left (g : Unit × I) : Measurable (beta g) := by
  unfold beta; exact measurable_const.mul ((Measurable.ite measurableSet_Ici measurable_const measurable_const).sub measurable_const)

lemma beta_right (s : ℝ) : Measurable fun g => beta g s := by
  have m : Measurable fun g : Unit × I => (g.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  unfold beta; exact ((im_meas.comp m).div_const 2).mul ((Measurable.ite (measurableSet_le m measurable_const) measurable_const measurable_const).sub (measurable_const.sub m))

section blend
variable (v : Measure (Unit × I)) [IsProbabilityMeasure v]

/-- The centred distribution function of the score B in a blend. -/
noncomputable def mean (s : ℝ) : ℝ := ∫ g, beta g s ∂v

omit [IsProbabilityMeasure v] in
lemma mean_meas [SFinite v] : Measurable (mean v) :=
  (StronglyMeasurable.integral_prod_right (f := fun s g => beta g s) (beta_meas.comp measurable_swap).stronglyMeasurable).measurable

lemma mean_abs (s : ℝ) : |mean v s| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := v) (f := fun g => beta g s) (C := 1) (.of_forall fun g => by rw [Real.norm_eq_abs]; exact beta_abs g s)
  simpa [mean] using this

lemma prod_int {φ : ℝ → ℝ} (mφ : Measurable φ) (bφ : ∀ s ∈ Ioc (0:ℝ) 1, |φ s| ≤ 1) : Integrable (Function.uncurry fun (g : Unit × I) (s : ℝ) => beta g s * φ s) (v.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  refine Integrable.of_bound (C := 1) ((beta_meas.mul (mφ.comp measurable_snd)).aestronglyMeasurable) ?_
  have : ∀ᵐ z : (Unit × I) × ℝ ∂(v.prod (volume.restrict (Ioc (0:ℝ) 1))), z.2 ∈ Ioc (0:ℝ) 1 := by
    have h := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)))
    exact Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [this] with z hz
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (beta_abs _ _) (bφ _ hz) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma mean_swap {φ : ℝ → ℝ} (mφ : Measurable φ) (bφ : ∀ s ∈ Ioc (0:ℝ) 1, |φ s| ≤ 1) :
    ∫ g, (∫ s in (0:ℝ)..1, beta g s * φ s) ∂v = ∫ s in (0:ℝ)..1, mean v s * φ s := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap (prod_int v mφ bφ)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [mean, integral_mul_const]

lemma part_int {φ : ℝ → ℝ} (mφ : Measurable φ) (bφ : ∀ s ∈ Ioc (0:ℝ) 1, |φ s| ≤ 1) : Integrable (fun g => ∫ s in (0:ℝ)..1, beta g s * φ s) v := by
  simp only [intervalIntegral.integral_of_le zero_le_one]; exact (prod_int v mφ bφ).integral_prod_left

lemma bestCurve_meas : Measurable bestCurve := by
  unfold bestCurve
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

lemma bestCurve_bound : ∀ s ∈ Ioc (0:ℝ) 1, |bestCurve s| ≤ 1 := fun _ hs => bestCurve_abs (Ioc_subset_Icc_self hs)

/-- The strength of A in a blend. -/
lemma strength : ∫ g, aa g.2 ∂v = 3 / 10 + 10 / 3 * ((∫ s in (0:ℝ)..1, mean v s * bestCurve s) - 7 / 96) := by
  have i := part_int v bestCurve_meas bestCurve_bound
  have e : ∀ g : Unit × I, aa g.2 = (3 / 10 - 10 / 3 * (7 / 96)) + 10 / 3 * ∫ s in (0:ℝ)..1, beta g s * bestCurve s := fun g => by rw [beta_curve]; unfold aa; ring
  simp only [e]
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul, mean_swap v bestCurve_meas bestCurve_bound]; simp; ring

seal fB fA in
/-- The win on a blend. -/
lemma win_eq : lawPrev fB.score v = 1 / 2 ∧ lawWin fB.score fA.score v = 2 * ((3 / 10 + 10 / 3 * ((∫ s in (0:ℝ)..1, mean v s * bestCurve s) - 7 / 96)) ^ 2 - ∫ s in (0:ℝ)..1, mean v s ^ 2) := by
  have mB := SmoothFamily.score_markov GB0 GB1
  have mA := SmoothFamily.score_markov GA0 GA1
  have p : lawPrev fB.score v = 1 / 2 := by
    rw [lawPrev, kernel_mix fB.score (by fun_prop) v]; simp only [rateB]; simp
  refine ⟨p, ?_⟩
  have bB : big (fB.score ∘ₘ v) (fB.score ∘ₘ v) = 3 / 4 - ∫ s in (0:ℝ)..1, mean v s ^ 2 := by
    rw [big_mix]; simp only [twoB]
    have inner : ∀ g : Unit × I, ∫ h, (3 / 4 - ∫ s in (0:ℝ)..1, beta g s * beta h s) ∂v = 3 / 4 - ∫ s in (0:ℝ)..1, beta g s * mean v s := fun g => by
      have m := beta_left g
      have i := part_int v m fun s _ => beta_abs g s
      have c : (fun h : Unit × I => 3 / 4 - ∫ s in (0:ℝ)..1, beta g s * beta h s) = fun h => 3 / 4 - ∫ s in (0:ℝ)..1, beta h s * beta g s := funext fun h => by
        congr 1; exact intervalIntegral.integral_congr fun s _ => mul_comm _ _
      have c' : ∫ s in (0:ℝ)..1, mean v s * beta g s = ∫ s in (0:ℝ)..1, beta g s * mean v s := intervalIntegral.integral_congr fun s _ => mul_comm _ _
      rw [c, integral_sub (integrable_const _) i, mean_swap v m fun s _ => beta_abs g s, c', integral_const, probReal_univ, one_smul]
    simp only [inner]
    have b : ∀ s ∈ Ioc (0:ℝ) 1, |mean v s| ≤ 1 := fun s _ => mean_abs v s
    rw [integral_sub (integrable_const _) (part_int v (mean_meas v) b), mean_swap v (mean_meas v) b]; simp [sq]
  have bA : big (fA.score ∘ₘ v) (fA.score ∘ₘ v) = 3 / 4 - (∫ g, aa g.2 ∂v) ^ 2 := by
    rw [big_mix]; simp only [twoA]
    have ia : Integrable (fun g : Unit × I => aa g.2) v := by
      have m : Measurable fun g : Unit × I => aa g.2 := by
        have : Measurable aa := by
          unfold aa ell; have := im_meas; fun_prop
        exact this.comp (measurable_subtype_coe.comp measurable_snd)
      refine Integrable.of_bound (C := 1) m.aestronglyMeasurable (.of_forall fun g => ?_)
      have := aa_mem g.2.2; rw [Real.norm_eq_abs, abs_of_nonneg this.1]; linarith
    have inner : ∀ g : Unit × I, ∫ h, (3 / 4 - aa g.2 * aa h.2) ∂v = 3 / 4 - aa g.2 * ∫ h, aa h.2 ∂v := fun g => by
      rw [integral_sub (integrable_const _) (ia.const_mul _), integral_const_mul]; simp
    simp only [inner]
    rw [integral_sub (integrable_const _) (ia.mul_const _), integral_mul_const]; simp [sq]
  have a := win_level (A := fA.score) (B := fB.score) (p := fun _ => 1 / 2) (t := 0) rateA rateB v (by rw [p]; norm_num) (by rw [p]; norm_num)
  rw [win_form rateA rateB, bB, bA, p, strength] at a
  linarith

end blend

/-! ### The full blend -/

lemma fB_one : ∑ i, ∫ t in (0:ℝ)..1, fB.w i t = 1 := by
  have h := SmoothFamily.half_integral
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  have e : ∀ t : ℝ, fB.w () t = 2 * (1 / (4 * max t (1 - t) ^ 2)) := fun t => by
    have := (mx_pos t).ne'
    change (mx t)⁻¹ ^ 2 / 2 = 2 * (1 / (4 * mx t ^ 2)); field_simp; norm_num
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change ∫ t in (0:ℝ)..1, fB.w () t = 1
  simp only [e]; rw [intervalIntegral.integral_const_mul, h]; norm_num

/-- The full blend has the curve as its centred distribution function. -/
lemma mean_full {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : mean fB.full s = bestCurve s := by
  have m := beta_right s
  unfold mean
  rw [fB.full_int m (fun g => beta_abs g s) (ψ := fun _ t => im t / 2 * ((if t ≤ s then 1 else 0) - (1 - t))) fun _ _ => rfl]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change ∫ t in (0:ℝ)..1, im t ^ 2 / 2 * (im t / 2 * ((if t ≤ s then 1 else 0) - (1 - t))) = _
  have imc : Continuous im := by
    unfold im mx; exact (continuous_id.max (continuous_const.sub continuous_id)).inv₀ fun t => (mx_pos t).ne'
  have c3 : Continuous fun t => im t ^ 3 / 4 := (imc.pow 3).div_const 4
  have e : ∀ t : ℝ, im t ^ 2 / 2 * (im t / 2 * ((if t ≤ s then 1 else 0) - (1 - t))) = (if t ≤ s then 1 else 0) * (im t ^ 3 / 4) - im t ^ 3 / 4 * (1 - t) := fun t => by ring
  have i1 : IntervalIntegrable (fun t => (if t ≤ s then 1 else 0) * (im t ^ 3 / 4)) volume 0 1 := by
    have := c3.intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this ⊢
    refine Integrable.bdd_mul (c := 1) this (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable (.of_forall fun s => ?_)
    split_ifs <;> simp
  have i2 : IntervalIntegrable (fun t => im t ^ 3 / 4 * (1 - t)) volume 0 1 := (c3.mul (by fun_prop)).intervalIntegrable _ _
  simp only [e]; rw [intervalIntegral.integral_sub i1 i2]
  -- the antiderivatives on the two sides
  have L0 : ∀ a b : ℝ, a ≤ b → b ≤ 1 / 2 → ∫ t in a..b, im t ^ 3 / 4 = 1 / (8 * (1 - b) ^ 2) - 1 / (8 * (1 - a) ^ 2) := fun a b ab hb => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 1 / 8 * ((1 - t) ^ 2)⁻¹) (fun t ht => ?_) (c3.intervalIntegrable _ _)]
    · have k : ∀ x : ℝ, 1 / 8 * x⁻¹ = 1 / (8 * x) := fun x => by rw [one_div, one_div, mul_inv]
      simp only [k]
    · rw [uIcc_of_le ab] at ht
      have n : (1 - t) ≠ 0 := by linarith [ht.2]
      have e : im t = (1 - t)⁻¹ := by unfold im mx; rw [max_eq_right (by linarith [ht.2])]
      rw [e]
      refine ((((hasDerivAt_id t).const_sub 1).pow 2).inv (pow_ne_zero 2 n)).const_mul (1 / 8) |>.congr_deriv ?_
      simp only [id, Pi.pow_apply]; field_simp; push_cast; ring
  have R0 : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → ∫ t in a..b, im t ^ 3 / 4 = 1 / (8 * a ^ 2) - 1 / (8 * b ^ 2) := fun a b ha ab => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(1 / 8) * (t ^ 2)⁻¹) (fun t ht => ?_) (c3.intervalIntegrable _ _)]
    · ring
    · rw [uIcc_of_le ab] at ht
      have n : t ≠ 0 := by linarith [ht.1]
      have e : im t = t⁻¹ := by unfold im mx; rw [max_eq_left (by linarith [ht.1])]
      rw [e]
      refine ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 n)).const_mul (-(1 / 8)) |>.congr_deriv ?_
      field_simp; push_cast; ring
  have half : ∫ t in (0:ℝ)..1, im t ^ 3 / 4 * (1 - t) = 3 / 8 := by
    have c4 : Continuous fun t => im t ^ 3 / 4 * (1 - t) := c3.mul (by fun_prop)
    have f1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t => im t ^ 3 / 4 * (1 - t)) 1
    have sy : ∀ t, im (1 - t) = im t := fun t => by unfold im mx; rw [sub_sub_cancel, max_comm]
    simp only [sy, sub_sub_cancel, sub_self, sub_zero] at f1
    have f2 : ∫ t in (0:ℝ)..1, im t ^ 3 / 4 * t = ∫ t in (0:ℝ)..1, im t ^ 3 / 4 - im t ^ 3 / 4 * (1 - t) := intervalIntegral.integral_congr fun t _ => by ring
    rw [intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _)] at f2
    have f3 := intervalIntegral.integral_add_adjacent_intervals (c3.intervalIntegrable (μ := volume) 0 (1 / 2)) (c3.intervalIntegrable (1 / 2) 1)
    rw [L0 0 (1 / 2) (by norm_num) le_rfl, R0 (1 / 2) 1 le_rfl (by norm_num)] at f3
    have f4 : ∫ t in (0:ℝ)..1, im t ^ 3 / 4 = 3 / 4 := by rw [← f3]; norm_num
    linarith
  have cutl : ∫ t in (0:ℝ)..1, (if t ≤ s then 1 else 0) * (im t ^ 3 / 4) = ∫ t in (0:ℝ)..s, im t ^ 3 / 4 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hs.1]
    have : ∀ t, (if t ≤ s then 1 else 0) * (im t ^ 3 / 4) = (Iic s).indicator (fun t => im t ^ 3 / 4) t := fun t => by simp only [indicator, mem_Iic]; split_ifs <;> simp
    simp only [this]; rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2]
  rw [half, cutl]
  rcases le_total s (1 / 2) with h | h
  · rw [L0 0 s hs.1 h, bestCurve_left h]; norm_num; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (c3.intervalIntegrable (μ := volume) 0 (1 / 2)) (c3.intervalIntegrable (1 / 2) s), L0 0 (1 / 2) (by norm_num) le_rfl, R0 (1 / 2) s le_rfl h, bestCurve_right h]; norm_num

lemma curve_energy : ∫ s in (0:ℝ)..1, bestCurve s ^ 2 = 7 / 96 := by
  have ic : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun s => bestCurve s ^ 2) volume a b := fun a b a0 ab b1 => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ab]; exact (bestCurve_cont.mono (Icc_subset_Icc a0 b1)).pow 2
  have l := left_exact (l := 0) (l' := 1 / 2) (by norm_num) le_rfl 0
  have r := right_exact (r := 1 / 2) (r' := 1) le_rfl (by norm_num) 0
  simp only [sub_zero] at l r
  rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 (1 / 2) le_rfl (by norm_num) (by norm_num)) (ic (1 / 2) 1 (by norm_num) (by norm_num) le_rfl), l, r]; norm_num

lemma win_full : lawWin fB.score fA.score fB.full = 2 * ((3 / 10) ^ 2 - 7 / 96) := by
  have := fB.full_prob fB_one
  have e1 : ∫ s in (0:ℝ)..1, mean fB.full s * bestCurve s = 7 / 96 := by
    rw [← curve_energy]; refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs; simp only [mean_full hs, sq]
  have e2 : ∫ s in (0:ℝ)..1, mean fB.full s ^ 2 = 7 / 96 := by
    rw [← curve_energy]; refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs; simp only [mean_full hs]
  rw [(win_eq fB.full).2, e1, e2]; ring

/-- The loss of a blend. The number `ρ` is the size of its part along the curve. -/
lemma loss_eq (v : Measure (Unit × I)) [IsProbabilityMeasure v] : ∃ ρ : ℝ, lawWin fB.score fA.score fB.full - lawWin fB.score fA.score v =
    2 * (287 / 20736 * (ρ - 1) ^ 2 + ∫ s in (0:ℝ)..1, (mean v s - ρ * bestCurve s) ^ 2) := by
  have b1 : ∀ s ∈ Ioc (0:ℝ) 1, |mean v s| ≤ 1 := fun s _ => mean_abs v s
  have ip : ∀ {φ χ : ℝ → ℝ}, Measurable φ → Measurable χ → (∀ s ∈ Ioc (0:ℝ) 1, |φ s| ≤ 1) → (∀ s ∈ Ioc (0:ℝ) 1, |χ s| ≤ 1) → IntervalIntegrable (fun s => φ s * χ s) volume 0 1 := fun {φ χ} mφ mχ bφ bχ => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.of_bound (C := 1) (mφ.mul mχ).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (bφ s hs) (bχ s hs) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have mm := mean_meas v
  have i1 := ip mm mm b1 b1
  have i2 := ip mm bestCurve_meas b1 bestCurve_bound
  have i3 := ip bestCurve_meas bestCurve_meas bestCurve_bound bestCurve_bound
  refine ⟨(∫ s in (0:ℝ)..1, mean v s * bestCurve s) / (7 / 96), ?_⟩
  set lam := ∫ s in (0:ℝ)..1, mean v s * bestCurve s with hl
  have en : ∫ s in (0:ℝ)..1, bestCurve s * bestCurve s = 7 / 96 := by simpa only [sq] using curve_energy
  have ex : ∀ ρ : ℝ, ∫ s in (0:ℝ)..1, (mean v s - ρ * bestCurve s) ^ 2 = (∫ s in (0:ℝ)..1, mean v s ^ 2) - 2 * ρ * lam + ρ ^ 2 * (7 / 96) := fun ρ => by
    have e : ∀ s, (mean v s - ρ * bestCurve s) ^ 2 = mean v s * mean v s - 2 * ρ * (mean v s * bestCurve s) + ρ ^ 2 * (bestCurve s * bestCurve s) := fun s => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (i1.sub (i2.const_mul _)) (i3.const_mul _), intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, en]
    simp only [sq, hl]
  rw [ex, win_full, (win_eq v).2, ← hl]; ring

/-- The full blend has the best win. -/
lemma full_best (v : Measure (Unit × I)) [IsProbabilityMeasure v] : lawWin fB.score fA.score v ≤ lawWin fB.score fA.score fB.full := by
  obtain ⟨ρ, h⟩ := loss_eq v
  have : 0 ≤ ∫ s in (0:ℝ)..1, (mean v s - ρ * bestCurve s) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have := sq_nonneg (ρ - 1); linarith

/-- **Every blend of few groups loses.** -/
theorem few_lose (k : ℕ) (v : Measure (Unit × I)) [IsProbabilityMeasure v] (C : Finset (Unit × I)) (hC : C.card ≤ k) (hv : v (C : Set (Unit × I))ᶜ = 0) :
    2 / (24 * ((k:ℝ) + 1) ^ 2 + 73) ≤ lawWin fB.score fA.score fB.full - lawWin fB.score fA.score v := by
  classical
  obtain ⟨ρ, h⟩ := loss_eq v
  let D : Finset ℝ := C.image fun g => (g.2 : ℝ)
  have dk : (D.card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans hC
  have far := steps_far_unit D (mean_meas v) (mean_abs v) (fun s _ t _ st hc => by
    unfold mean
    refine integral_congr_ae ?_
    have : ∀ᵐ g ∂v, g ∈ C := by rw [ae_iff]; exact hv
    filter_upwards [this] with g hg
    have n := hc g.2 (Finset.mem_image_of_mem (fun g : Unit × I => (g.2:ℝ)) hg)
    have : ((g.2:ℝ) ≤ s) = ((g.2:ℝ) ≤ t) := propext ⟨fun a => a.trans st.le, fun a => by by_contra b; exact n ⟨not_le.1 b, a⟩⟩
    simp only [beta, this]) ρ
  have step : ρ ^ 2 / (24 * ((k:ℝ) + 1) ^ 2) ≤ ρ ^ 2 / (24 * ((D.card:ℝ) + 1) ^ 2) := by gcongr
  rw [h]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨T, hT⟩ : ∃ T, T = 24 * ((k:ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  rw [← hT] at step ⊢
  have low : 1 / (T + 73) ≤ 287 / 20736 * (ρ - 1) ^ 2 + ρ ^ 2 / T := by
    have a : 1 / 73 * (ρ - 1) ^ 2 ≤ 287 / 20736 * (ρ - 1) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    refine le_trans ?_ (add_le_add_left a _)
    rw [div_le_iff₀ (by positivity)]
    have e : (1 / 73 * (ρ - 1) ^ 2 + ρ ^ 2 / T) * (T + 73) = 1 + (T * (ρ - 1) + 73 * ρ) ^ 2 / (73 * T) := by field_simp; ring
    rw [e]; have : 0 ≤ (T * (ρ - 1) + 73 * ρ) ^ 2 / (73 * T) := by positivity
    linarith
  calc _ = 2 * (1 / (T + 73)) := by ring
    _ ≤ _ := by linarith

end BestFamily

open BestFamily in
/-- **The limit `1 / 12` is attained.** There is a smooth family with one value per group and all outcome rates one half, and a score A, that satisfy the conditions of `smooth_families` and of `J_apart_half`. For large `k` every blend of at most
`k` groups loses at least `(1 / 12 - ε) / k ^ 2` against the best blend, and some blend of at most `k` groups loses at most `(1 / 12 + ε) / k ^ 2`. -/
theorem smooth_attained : ∃ (f : SmoothFamily Unit Unit ℝ) (A : Kernel (Unit × I) I), IsMarkovKernel A ∧ IsMarkovKernel f.score ∧ (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, 0 < f.w i t) ∧ (∑ i, ∫ t in (0:ℝ)..1, f.w i t = 1) ∧
    (∀ g, ∫ s, (s:ℝ) ∂f.score g = 1 / 2) ∧ (∀ g, ∫ s, (s:ℝ) ∂A g = 1 / 2) ∧ (∀ φ : I → ℝ, Continuous φ → ∀ i, Continuous fun t : I => ∫ s, φ s ∂A (i, t)) ∧
    (∀ a b : Unit × Unit, a ≠ b → volume (f.x a.1 a.2 '' Icc 0 1 ∩ f.x b.1 b.2 '' Icc 0 1) = 0) ∧
    (∀ v : Measure (Unit × I), IsProbabilityMeasure v → lawWin f.score A v ≤ lawWin f.score A f.full) ∧ f.J = 1 / 2 ∧
    ∀ ε > (0:ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∀ v : Measure (Unit × I), IsProbabilityMeasure v → (∃ C : Finset (Unit × I), C.card ≤ k ∧ v (C : Set (Unit × I))ᶜ = 0) → 1 / 12 - ε ≤ (k:ℝ) ^ 2 * (lawWin f.score A f.full - lawWin f.score A v)) ∧
      ∃ v : Measure (Unit × I), IsProbabilityMeasure v ∧ (∃ C : Finset (Unit × I), C.card ≤ k ∧ v (C : Set (Unit × I))ᶜ = 0) ∧ (k:ℝ) ^ 2 * (lawWin f.score A f.full - lawWin f.score A v) ≤ 1 / 12 + ε := by
  have mB := SmoothFamily.score_markov GB0 GB1
  have mA := SmoothFamily.score_markov GA0 GA1
  have mW := fB.full_prob fB_one
  have wpos : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, 0 < fB.w i t := fun _ t _ => by have := im_pos t; change 0 < im t ^ 2 / 2; positivity
  have apart : ∀ a b : Unit × Unit, a ≠ b → volume (fB.x a.1 a.2 '' Icc 0 1 ∩ fB.x b.1 b.2 '' Icc 0 1) = 0 := fun a b h => absurd (Subsingleton.elim _ _) h
  have cA : ∀ φ : I → ℝ, Continuous φ → ∀ i, Continuous fun t : I => ∫ s, φ s ∂fA.score (i, t) := fun φ hφ i => SmoothFamily.score_cont GA0 GA1 hφ i
  have p := (win_eq fB.full).1
  have Jh : fB.J ≤ 1 / 2 := fB.J_apart_half apart (SmoothFamily.far_of_half GB0 GB1 rateB)
  have lower : ∀ ε > (0:ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ v : Measure (Unit × I), IsProbabilityMeasure v → (∃ C : Finset (Unit × I), C.card ≤ k ∧ v (C : Set (Unit × I))ᶜ = 0) →
      1 / 12 - ε ≤ (k:ℝ) ^ 2 * (lawWin fB.score fA.score fB.full - lawWin fB.score fA.score v) := fun ε ε0 => by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨max n 1, fun k hk v hv ⟨C, cC, hC⟩ => ?_⟩
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    have kn : 1 / ε ≤ k := hn.le.trans (by exact_mod_cast (le_max_left _ _).trans hk)
    rw [div_le_iff₀ ε0] at kn
    have h := mul_le_mul_of_nonneg_left (few_lose k v C cC hC) (sq_nonneg (k:ℝ))
    refine le_trans ?_ h
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - 1) ε0.le]
  have upper : ∀ ε > (0:ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ v : Measure (Unit × I), IsProbabilityMeasure v ∧ (∃ C : Finset (Unit × I), C.card ≤ k ∧ v (C : Set (Unit × I))ᶜ = 0) ∧
      (k:ℝ) ^ 2 * (lawWin fB.score fA.score fB.full - lawWin fB.score fA.score v) ≤ fB.I ^ 3 / 6 + ε := fun ε ε0 => by
    obtain ⟨k₀, h⟩ := SmoothFamily.smooth_families fB GB0 GB1 wpos fB_one fA.score (fun g => by rw [rateA, rateB]) cA (by rw [p]; norm_num) (by rw [p]; norm_num) (fun v hv _ _ => full_best v) ε0
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨v, hv, C, -, -, l⟩ := h k hk
    refine ⟨v, hv, C, l.trans (le_of_eq ?_)⟩
    rw [p]; norm_num
  have IJ := fB.I_le_J fB_one
  refine ⟨fB, fA.score, mA, mB, wpos, fB_one, rateB, rateA, cA, apart, fun v hv => full_best v, le_antisymm Jh ?_, fun ε ε0 => ?_⟩
  · refine le_of_forall_pos_le_add fun ε ε0 => ?_
    obtain ⟨k₁, h1⟩ := lower (ε / 12) (by positivity)
    obtain ⟨k₂, h2⟩ := upper (ε / 12) (by positivity)
    obtain ⟨v, hv, hC, l⟩ := h2 (max k₁ k₂) (le_max_right _ _)
    have := h1 (max k₁ k₂) (le_max_left _ _) v hv hC
    linarith
  · obtain ⟨k₁, h1⟩ := lower ε ε0
    obtain ⟨k₂, h2⟩ := upper ε ε0
    refine ⟨max k₁ k₂, fun k hk => ⟨h1 k ((le_max_left _ _).trans hk), ?_⟩⟩
    obtain ⟨v, hv, hC, l⟩ := h2 k ((le_max_right _ _).trans hk)
    exact ⟨v, hv, hC, l.trans (by linarith)⟩

end BlendAudit
