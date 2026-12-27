import BlendAudit.ScoreLaws

/-!
# The loss of a blend for scores with any law

The groups form any measurable space `G`. A blend is a probability measure on `G`, and the law of a score in the blend is the mixture of its laws in the groups.
-/

open MeasureTheory Set ProbabilityTheory unitInterval

namespace BlendAudit

variable {G : Type*} [MeasurableSpace G]

/-- The win of the score B over the score A in a blend `v`. -/
noncomputable def lawWin (B A : Kernel G I) (v : Measure G) : ℝ := lawAuroc (B ∘ₘ v) - lawAuroc (A ∘ₘ v)

/-- The outcome rate of a blend. -/
noncomputable def lawPrev (B : Kernel G I) (v : Measure G) : ℝ := ∫ s, (s:ℝ) ∂(B ∘ₘ v)

lemma max_right (s : I) : Continuous fun s' : I => max (s:ℝ) s' := continuous_const.max continuous_subtype_val

section forms
variable (A B : Kernel G I) [IsMarkovKernel A] [IsMarkovKernel B]

/-- The kernel of the groups. -/
noncomputable def two (g h : G) : ℝ := big (A g) (A h)

lemma big01 (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ big μ ν ∧ big μ ν ≤ 1 := by
  have a : ∀ s : I, 0 ≤ ∫ s', max (s:ℝ) s' ∂ν ∧ ∫ s', max (s:ℝ) s' ∂ν ≤ 1 := fun s => ⟨integral_nonneg fun s' => le_max_of_le_left s.2.1, by
    calc _ ≤ ∫ _s' : I, (1:ℝ) ∂ν := integral_mono (int_cont ν (max_right s)) (integrable_const _) fun s' => max_le s.2.2 s'.2.2
      _ = 1 := by simp⟩
  refine ⟨integral_nonneg fun s => (a s).1, ?_⟩
  calc _ ≤ ∫ _s : I, (1:ℝ) ∂μ := integral_mono (int_cont μ (max_cont ν)) (integrable_const _) fun s => (a s).2
    _ = 1 := by simp

lemma two_abs (g h : G) : |two A g h| ≤ 1 := by unfold two; rw [abs_of_nonneg (big01 _ _).1]; exact (big01 _ _).2

lemma inner_meas : StronglyMeasurable fun z : I × G => ∫ s', max (z.1:ℝ) s' ∂A z.2 := by
  have mf : Measurable fun z : (I × G) × I => max (z.1.1:ℝ) z.2 := (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).max (measurable_subtype_coe.comp measurable_snd)
  exact mf.stronglyMeasurable.integral_kernel_prod_right' (κ := A.comap (Prod.snd : I × G → G) measurable_snd)

lemma two_meas : Measurable fun z : G × G => two A z.1 z.2 := by
  let f : (G × G) × I → ℝ := fun z => ∫ s', max (z.2:ℝ) s' ∂A z.1.2
  have mk : Measurable fun z : (G × G) × I => (z.2, z.1.2) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have mg : StronglyMeasurable f := StronglyMeasurable.comp_measurable (g := fun z : (G × G) × I => (z.2, z.1.2)) (inner_meas A) mk
  let K : Kernel (G × G) I := A.comap (Prod.fst : G × G → G) measurable_fst
  have h : StronglyMeasurable fun z : G × G => ∫ s, f (z, s) ∂K z := mg.integral_kernel_prod_right'
  have e : (fun z : G × G => two A z.1 z.2) = fun z : G × G => ∫ s, f (z, s) ∂K z := by
    funext z; simp only [K, Kernel.comap_apply]; rfl
  rw [e]; exact h.measurable

/-- An integral over a mixture. -/
lemma kernel_mix {f : I → ℝ} (hf : Continuous f) (v : Measure G) [IsProbabilityMeasure v] : ∫ s, f s ∂(A ∘ₘ v) = ∫ g, ∫ s, f s ∂A g ∂v := by
  have h := Kernel.integral_comp (η := A) (κ := Kernel.const Unit v) (a := ()) (f := f) (by rw [← Measure.comp_eq_comp_const_apply]; exact int_cont _ hf)
  rwa [← Measure.comp_eq_comp_const_apply] at h

lemma big_mix (v v' : Measure G) [IsProbabilityMeasure v] [IsProbabilityMeasure v'] : big (A ∘ₘ v) (A ∘ₘ v') = ∫ g, ∫ h, two A g h ∂v' ∂v := by
  unfold big; rw [kernel_mix A (max_cont _) v]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only
  have : ∀ s : I, ∫ s', max (s:ℝ) s' ∂(A ∘ₘ v') = ∫ h, ∫ s', max (s:ℝ) s' ∂A h ∂v' := fun s => kernel_mix A (max_right s) v'
  simp only [this]
  rw [integral_integral_swap ((integrable_const (1:ℝ)).mono' (inner_meas A).aestronglyMeasurable (.of_forall fun z => ?_))]
  · rfl
  · simp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s' => le_max_of_le_left z.1.2.1)]
    calc _ ≤ ∫ _s' : I, (1:ℝ) ∂A z.2 := integral_mono (int_cont _ (max_right z.1)) (integrable_const _) fun s' => max_le z.1.2.2 s'.2.2
      _ = 1 := by simp

variable (p : G → ℝ) (t : ℝ)

/-- The quadratic form of the win against the level `t`. -/
noncomputable def psi (g h : G) : ℝ := two B g h - two A g h - t * (p g + p h - 2 * p g * p h)

variable {A B p t}

lemma win_form (hA : ∀ g, ∫ s, (s:ℝ) ∂A g = p g) (hB : ∀ g, ∫ s, (s:ℝ) ∂B g = p g) (v v' : Measure G) [IsProbabilityMeasure v] [IsProbabilityMeasure v'] :
    ∫ g, ∫ h, psi A B p t g h ∂v' ∂v = big (B ∘ₘ v) (B ∘ₘ v') - big (A ∘ₘ v) (A ∘ₘ v') - t * (lawPrev B v + lawPrev B v' - 2 * lawPrev B v * lawPrev B v') := by
  have mp : Measurable p := by
    have := (StronglyMeasurable.integral_kernel (κ := B) (f := fun s : I => (s:ℝ)) (Measurable.stronglyMeasurable (by fun_prop))).measurable
    simpa only [hB] using this
  have p1 : ∀ g, |p g| ≤ 1 := fun g => by
    rw [← hB g, abs_of_nonneg (integral_nonneg fun s : I => s.2.1)]
    calc _ ≤ ∫ _s : I, (1:ℝ) ∂B g := integral_mono (int_cont _ (by fun_prop)) (integrable_const _) fun s => s.2.2
      _ = 1 := by simp
  have ip : ∀ (v : Measure G) [IsProbabilityMeasure v], Integrable p v := fun v _ => (integrable_const (1:ℝ)).mono' mp.aestronglyMeasurable (.of_forall p1)
  have pv : ∀ (v : Measure G) [IsProbabilityMeasure v], lawPrev B v = ∫ g, p g ∂v := fun v _ => by rw [lawPrev, kernel_mix B (by fun_prop) v]; simp only [hB]
  have it : ∀ (K : Kernel G I) [IsMarkovKernel K] g, Integrable (two K g) v' := fun K _ g => (integrable_const (1:ℝ)).mono' ((two_meas K).comp measurable_prodMk_left).aestronglyMeasurable (.of_forall (two_abs K g))
  have io : ∀ (K : Kernel G I) [IsMarkovKernel K], Integrable (fun g => ∫ h, two K g h ∂v') v := fun K _ => by
    refine (integrable_const (1:ℝ)).mono' ((two_meas K).stronglyMeasurable.integral_prod_right (ν := v')).aestronglyMeasurable (.of_forall fun g => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := v') (f := two K g) (C := 1) (.of_forall (two_abs K g))
  have inn : ∀ g, ∫ h, psi A B p t g h ∂v' = ∫ h, two B g h ∂v' - ∫ h, two A g h ∂v' - t * (lawPrev B v' + (1 - 2 * lawPrev B v') * p g) := fun g => by
    simp only [psi]
    have i1 := (it B g).sub (it A g); simp only [Pi.sub_def] at i1
    have i2 : Integrable (fun h => t * (p g + p h - 2 * p g * p h)) v' := (((integrable_const _).add (ip v')).sub ((ip v').const_mul _)).const_mul t
    have i3 : Integrable (fun h => p g + p h) v' := (integrable_const _).add (ip v')
    rw [integral_sub i1 i2, integral_sub (it B g) (it A g), integral_const_mul, integral_sub i3 ((ip v').const_mul _), integral_add (integrable_const _) (ip v'), integral_const_mul, pv v']
    simp; ring_nf; tauto
  simp only [inn]
  have i1 := (io B).sub (io A); simp only [Pi.sub_def] at i1
  have i3 : Integrable (fun g => lawPrev B v' + (1 - 2 * lawPrev B v') * p g) v := (integrable_const _).add ((ip v).const_mul _)
  rw [integral_sub i1 (i3.const_mul t), integral_sub (io B) (io A), integral_const_mul, integral_add (integrable_const _) ((ip v).const_mul _), integral_const_mul, ← pv v, big_mix, big_mix]
  simp; ring_nf; tauto

lemma prev_eq (hA : ∀ g, ∫ s, (s:ℝ) ∂A g = p g) (hB : ∀ g, ∫ s, (s:ℝ) ∂B g = p g) (v : Measure G) [IsProbabilityMeasure v] : ∫ s, (s:ℝ) ∂(A ∘ₘ v) = lawPrev B v := by
  rw [lawPrev, kernel_mix A (by fun_prop) v, kernel_mix B (by fun_prop) v]; simp only [hA, hB]

/-- The win against the level `t`. -/
lemma win_level (hA : ∀ g, ∫ s, (s:ℝ) ∂A g = p g) (hB : ∀ g, ∫ s, (s:ℝ) ∂B g = p g) (v : Measure G) [IsProbabilityMeasure v] (p0 : 0 < lawPrev B v) (p1 : lawPrev B v < 1) :
    ∫ g, ∫ h, psi A B p t g h ∂v ∂v = 2 * (lawPrev B v * (1 - lawPrev B v)) * (lawWin B A v - t) := by
  have : 0 < 1 - lawPrev B v := by linarith
  have e : lawWin B A v = (big (B ∘ₘ v) (B ∘ₘ v) - big (A ∘ₘ v) (A ∘ₘ v)) / (2 * (lawPrev B v * (1 - lawPrev B v))) := by
    rw [lawWin, lawAuroc_eq, lawAuroc_eq, prev_eq hA hB, show ∫ s, (s:ℝ) ∂(B ∘ₘ v) = lawPrev B v from rfl]; ring
  rw [win_form hA hB, e]; field_simp; ring

/-- No calibrated score loses more than one half. -/
lemma win_low (hA : ∀ g, ∫ s, (s:ℝ) ∂A g = p g) (hB : ∀ g, ∫ s, (s:ℝ) ∂B g = p g) (v : Measure G) [IsProbabilityMeasure v] (p0 : 0 < lawPrev B v) (p1 : lawPrev B v < 1) : -(1 / 2) ≤ lawWin B A v := by
  have q : 0 < 1 - lawPrev B v := by linarith
  set P := lawPrev B v with hP
  have e : lawWin B A v = (big (B ∘ₘ v) (B ∘ₘ v) - big (A ∘ₘ v) (A ∘ₘ v)) / (2 * (P * (1 - P))) := by
    rw [lawWin, lawAuroc_eq, lawAuroc_eq, prev_eq hA hB, show ∫ s, (s:ℝ) ∂(B ∘ₘ v) = lawPrev B v from rfl]; ring
  -- the larger one of two scores has at least the mean
  have lo : P ≤ big (B ∘ₘ v) (B ∘ₘ v) := by
    rw [hP, lawPrev, big]
    refine integral_mono (int_cont _ (by fun_prop)) (int_cont _ (max_cont _)) fun s => ?_
    calc (s:ℝ) = ∫ _s' : I, (s:ℝ) ∂(B ∘ₘ v) := by simp
      _ ≤ _ := integral_mono (integrable_const _) (int_cont _ (max_right s)) fun s' => le_max_left _ _
  -- compare with the point mass at one
  have hi : big (A ∘ₘ v) (A ∘ₘ v) ≤ 2 * P - P ^ 2 := by
    have g := mean_gap (A ∘ₘ v) (Measure.dirac (1 : I))
    have b1 : big (A ∘ₘ v) (Measure.dirac (1 : I)) = 1 := by
      unfold big; simp only [integral_dirac]
      have : ∀ s : I, max (s:ℝ) ((1 : I) : ℝ) = 1 := fun s => max_eq_right s.2.2
      simp only [this]; simp
    have b2 : big (Measure.dirac (1 : I)) (Measure.dirac (1 : I)) = 1 := by unfold big; simp
    rw [b1, b2, integral_dirac, prev_eq hA hB, ← hP] at g
    simp only [Icc.coe_one] at g; nlinarith
  rw [e, le_div_iff₀ (by positivity)]; nlinarith

/-- **The loss of a blend.** If the linear term vanishes on `v`, the loss at `v` is at most the squared distance of the laws of the winner. -/
theorem law_loss (hA : ∀ g, ∫ s, (s:ℝ) ∂A g = p g) (hB : ∀ g, ∫ s, (s:ℝ) ∂B g = p g) (w v : Measure G) [IsProbabilityMeasure w] [IsProbabilityMeasure v]
    (w0 : 0 < lawPrev B w) (w1 : lawPrev B w < 1) (v0 : 0 < lawPrev B v) (v1 : lawPrev B v < 1) (lin : ∫ g, ∫ h, psi A B p (lawWin B A w) g h ∂w ∂v = 0) :
    2 * (lawPrev B v * (1 - lawPrev B v)) * (lawWin B A w - lawWin B A v) ≤ 2 * big (B ∘ₘ v) (B ∘ₘ w) - big (B ∘ₘ v) (B ∘ₘ v) - big (B ∘ₘ w) (B ∘ₘ w) := by
  have lv := win_level (t := lawWin B A w) hA hB v v0 v1
  have lw := win_level (t := lawWin B A w) hA hB w w0 w1
  rw [sub_self, mul_zero] at lw
  rw [win_form hA hB] at lin lv lw
  have low := win_low hA hB w w0 w1
  have g := mean_gap (A ∘ₘ v) (A ∘ₘ w)
  rw [prev_eq hA hB, prev_eq hA hB] at g
  nlinarith [sq_nonneg (lawPrev B v - lawPrev B w)]

/-- At the best blend the linear term is nowhere positive. -/
theorem linear_nonpos (hA : ∀ g, ∫ s, (s:ℝ) ∂A g = p g) (hB : ∀ g, ∫ s, (s:ℝ) ∂B g = p g) (w : Measure G) [IsProbabilityMeasure w] (w0 : 0 < lawPrev B w) (w1 : lawPrev B w < 1)
    (best : ∀ v : Measure G, IsProbabilityMeasure v → 0 < lawPrev B v → lawPrev B v < 1 → lawWin B A v ≤ lawWin B A w) (v : Measure G) [IsProbabilityMeasure v] :
    ∫ g, ∫ h, psi A B p (lawWin B A w) g h ∂w ∂v ≤ 0 := by
  set t := lawWin B A w with ht
  set ℓ := ∫ g, ∫ h, psi A B p t g h ∂w ∂v with hℓ
  set c := ∫ g, ∫ h, psi A B p t g h ∂v ∂v with hc
  have key : ∀ x : ℝ, 0 < x → x < 1 → 2 * (1 - x) * ℓ + x * c ≤ 0 := fun x x0 x1 => by
    let u : Measure G := ENNReal.ofReal (1 - x) • w + ENNReal.ofReal x • v
    have uP : IsProbabilityMeasure u := ⟨by simp only [u, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]; rw [← ENNReal.ofReal_add (by linarith) x0.le]; simp⟩
    have mixu : ∀ f : I → ℝ, Continuous f → ∫ s, f s ∂(B ∘ₘ u) = (1 - x) * ∫ s, f s ∂(B ∘ₘ w) + x * ∫ s, f s ∂(B ∘ₘ v) ∧ ∫ s, f s ∂(A ∘ₘ u) = (1 - x) * ∫ s, f s ∂(A ∘ₘ w) + x * ∫ s, f s ∂(A ∘ₘ v) := fun f hf => by
      have gen : ∀ (K : Kernel G I) [IsMarkovKernel K], ∫ s, f s ∂(K ∘ₘ u) = (1 - x) * ∫ s, f s ∂(K ∘ₘ w) + x * ∫ s, f s ∂(K ∘ₘ v) := fun K _ => by
        have e : K ∘ₘ u = ENNReal.ofReal (1 - x) • (K ∘ₘ w) + ENNReal.ofReal x • (K ∘ₘ v) := by simp only [u]; rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul]
        rw [e, integral_add_measure ((int_cont _ hf).smul_measure ENNReal.ofReal_ne_top) ((int_cont _ hf).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal x0.le]; rfl
      exact ⟨gen B, gen A⟩
    have bigu : big (B ∘ₘ u) (B ∘ₘ u) = (1 - x) ^ 2 * big (B ∘ₘ w) (B ∘ₘ w) + 2 * x * (1 - x) * big (B ∘ₘ v) (B ∘ₘ w) + x ^ 2 * big (B ∘ₘ v) (B ∘ₘ v) ∧
        big (A ∘ₘ u) (A ∘ₘ u) = (1 - x) ^ 2 * big (A ∘ₘ w) (A ∘ₘ w) + 2 * x * (1 - x) * big (A ∘ₘ v) (A ∘ₘ w) + x ^ 2 * big (A ∘ₘ v) (A ∘ₘ v) := by
      have l1 : ∀ μ : Measure I, IsProbabilityMeasure μ → big (B ∘ₘ u) μ = (1 - x) * big (B ∘ₘ w) μ + x * big (B ∘ₘ v) μ ∧ big (A ∘ₘ u) μ = (1 - x) * big (A ∘ₘ w) μ + x * big (A ∘ₘ v) μ := fun μ _ => mixu _ (max_cont μ)
      constructor
      · rw [(l1 _ inferInstance).1, big_comm (B ∘ₘ w), big_comm (B ∘ₘ v), (l1 _ inferInstance).1, (l1 _ inferInstance).1, big_comm (B ∘ₘ w) (B ∘ₘ v)]; ring
      · rw [(l1 _ inferInstance).2, big_comm (A ∘ₘ w), big_comm (A ∘ₘ v), (l1 _ inferInstance).2, (l1 _ inferInstance).2, big_comm (A ∘ₘ w) (A ∘ₘ v)]; ring
    have pu : lawPrev B u = (1 - x) * lawPrev B w + x * lawPrev B v := (mixu _ (by fun_prop)).1
    have pv0 : 0 ≤ lawPrev B v := integral_nonneg fun s : I => s.2.1
    have pv1 : lawPrev B v ≤ 1 := by
      calc _ ≤ ∫ _s : I, (1:ℝ) ∂(B ∘ₘ v) := integral_mono (int_cont _ (by fun_prop)) (integrable_const _) fun s => s.2.2
        _ = 1 := by simp
    have u0 : 0 < lawPrev B u := by rw [pu]; have := mul_pos (by linarith : 0 < 1 - x) w0; have := mul_nonneg x0.le pv0; linarith
    have u1 : lawPrev B u < 1 := by rw [pu]; nlinarith
    have lu := win_level (t := t) hA hB u u0 u1
    have lw := win_level (t := t) hA hB w w0 w1
    rw [ht, sub_self, mul_zero, ← ht] at lw
    have neg : ∫ g, ∫ h, psi A B p t g h ∂u ∂u ≤ 0 := by
      rw [lu]; exact mul_nonpos_of_nonneg_of_nonpos (by have : 0 < 1 - lawPrev B u := by linarith
                                                        positivity) (sub_nonpos.2 (best u uP u0 u1))
    rw [win_form hA hB] at neg lw
    rw [hℓ, hc, win_form hA hB, win_form hA hB]
    rw [bigu.1, bigu.2, pu] at neg
    have : x * (2 * (1 - x) * (big (B ∘ₘ v) (B ∘ₘ w) - big (A ∘ₘ v) (A ∘ₘ w) - t * (lawPrev B v + lawPrev B w - 2 * lawPrev B v * lawPrev B w)) + x * (big (B ∘ₘ v) (B ∘ₘ v) - big (A ∘ₘ v) (A ∘ₘ v) - t * (lawPrev B v + lawPrev B v - 2 * lawPrev B v * lawPrev B v))) ≤ 0 := by
      have z : (1 - x) ^ 2 * (big (B ∘ₘ w) (B ∘ₘ w) - big (A ∘ₘ w) (A ∘ₘ w) - t * (lawPrev B w + lawPrev B w - 2 * lawPrev B w * lawPrev B w)) = 0 := by rw [lw, mul_zero]
      refine le_trans (le_of_eq ?_) neg
      linear_combination -z
    exact nonpos_of_mul_nonpos_right this x0
  by_contra pos
  push Not at pos
  have c1 := key (1 / 2) (by norm_num) (by norm_num)
  have cn : c < 0 := by linarith
  have := key (ℓ / (2 * (ℓ - c))) (by apply div_pos pos; linarith) (by rw [div_lt_one (by linarith)]; linarith)
  have q : ℓ / (2 * (ℓ - c)) * (2 * (ℓ - c)) = ℓ := by field_simp [show ℓ - c ≠ 0 by linarith]
  nlinarith

end forms

end BlendAudit
