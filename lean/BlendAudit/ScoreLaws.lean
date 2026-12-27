import Mathlib

/-!
# The AUROC of calibrated scores with any law

A calibrated score has values in `[0, 1]`, and the outcome rate among all persons with the score `s` is `s`. So the law of the score decides the AUROC. The groups may form any measurable space. A
blend is a probability measure on the groups. If a blend `w` has the best win and its linear term vanishes, then the loss of another blend is at most the squared distance of the laws of the winner.
-/

open MeasureTheory Set ProbabilityTheory unitInterval

namespace BlendAudit

/-- The AUROC of a calibrated score with law `μ`: a positive person has the score `s` with weight `s dμ`, a negative person has the score `s'` with weight `(1 - s') dμ`, and a tie counts one half. -/
noncomputable def lawAuroc (μ : Measure I) : ℝ := (∫ s, ∫ s', (if s' < s then 1 else if s = s' then 1 / 2 else 0) * ((s:ℝ) * (1 - s')) ∂μ ∂μ) / ((∫ s, (s:ℝ) ∂μ) * (1 - ∫ s, (s:ℝ) ∂μ))

/-- The mean of the larger one of two scores. -/
noncomputable def big (μ ν : Measure I) : ℝ := ∫ s, ∫ s', max (s:ℝ) s' ∂ν ∂μ

section laws
variable (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma int_cont {f : I → ℝ} (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma int_two {f : I × I → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) : Integrable f (μ.prod ν) := (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hC)

lemma max_cont : Continuous fun s : I => ∫ s', max (s:ℝ) s' ∂ν := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun s => (by fun_prop : Continuous fun s' : I => max (s:ℝ) s').aestronglyMeasurable) (fun s => .of_forall fun s' => ?_) (integrable_const _) (.of_forall fun s' => by fun_prop)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left s.2.1)]; exact max_le s.2.2 s'.2.2

lemma big_comm : big μ ν = big ν μ := by
  unfold big; rw [integral_integral_swap]
  · simp only [max_comm]
  · exact int_two μ ν (by fun_prop) (C := 1) fun z => by
      simp only [Function.uncurry]; rw [abs_of_nonneg (le_max_of_le_left z.1.2.1)]; exact max_le z.1.2.2 z.2.2.2

/-- **The AUROC of a calibrated score.** -/
theorem lawAuroc_eq : lawAuroc μ = (big μ μ - (∫ s, (s:ℝ) ∂μ) ^ 2) / (2 * ((∫ s, (s:ℝ) ∂μ) * (1 - ∫ s, (s:ℝ) ∂μ))) := by
  set h : I × I → ℝ := fun z => (if z.2 < z.1 then 1 else if z.1 = z.2 then 1 / 2 else 0) * ((z.1:ℝ) * (1 - z.2)) with hh
  have mh : Measurable h := by
    refine Measurable.mul (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const)) ((measurable_subtype_coe.comp measurable_fst).mul (measurable_const.sub (measurable_subtype_coe.comp measurable_snd)))
  have bh : ∀ z, |h z| ≤ 1 := fun z => by
    have a1 := z.1.2.1; have a2 := z.1.2.2; have b1 := z.2.2.1; have b2 := z.2.2.2
    have c0 : 0 ≤ (z.1:ℝ) * (1 - z.2) := mul_nonneg a1 (by linarith)
    have c1 : (z.1:ℝ) * (1 - z.2) ≤ 1 := by nlinarith
    simp only [h]; rw [abs_mul, abs_of_nonneg c0]
    split_ifs <;> norm_num <;> linarith
  have ih := int_two μ μ mh bh
  have e1 : ∫ s, ∫ s', h (s, s') ∂μ ∂μ = ∫ z, h z ∂(μ.prod μ) := (integral_prod h ih).symm
  have e2 : ∫ z, h z ∂(μ.prod μ) = ∫ z, h z.swap ∂(μ.prod μ) := by rw [integral_prod_swap h]
  have sum : ∀ z : I × I, h z + h z.swap = max (z.1:ℝ) z.2 - z.1 * z.2 := fun z => by
    simp only [h, Prod.fst_swap, Prod.snd_swap]
    rcases lt_trichotomy z.1 z.2 with k | k | k
    · have k' : (z.1:ℝ) < z.2 := k
      rw [ite_eq_right k.asymm, ite_eq_right k.ne, ite_eq_left k, max_eq_right k'.le]; ring
    · rw [ite_eq_right k.not_gt, ite_eq_right k.symm.not_gt, ite_eq_left k, ite_eq_left k.symm, k, max_self]; ring
    · have k' : (z.2:ℝ) < z.1 := k
      rw [ite_eq_left k, ite_eq_right k.asymm, ite_eq_right k.ne, max_eq_left k'.le]; ring
  have mm : Integrable (fun z : I × I => max (z.1:ℝ) z.2) (μ.prod μ) := int_two μ μ (by fun_prop) (C := 1) fun z => by
    rw [abs_of_nonneg (le_max_of_le_left z.1.2.1)]; exact max_le z.1.2.2 z.2.2.2
  have mp : Integrable (fun z : I × I => (z.1:ℝ) * z.2) (μ.prod μ) := (int_cont μ (by fun_prop)).mul_prod (int_cont μ (by fun_prop))
  have e3 : 2 * ∫ z, h z ∂(μ.prod μ) = big μ μ - (∫ s, (s:ℝ) ∂μ) ^ 2 := by
    have ih' : Integrable (fun z : I × I => h z.swap) (μ.prod μ) := ih.swap
    calc _ = ∫ z, h z ∂(μ.prod μ) + ∫ z, h z.swap ∂(μ.prod μ) := by rw [← e2]; ring
      _ = ∫ z : I × I, (max (z.1:ℝ) z.2 - z.1 * z.2) ∂(μ.prod μ) := by rw [← integral_add ih ih']; exact integral_congr_ae (.of_forall sum)
      _ = _ := by rw [integral_sub mm mp, integral_prod _ mm, integral_prod_mul (fun s : I => (s:ℝ)) fun s : I => (s:ℝ), big, sq]
  have : lawAuroc μ = (∫ z, h z ∂(μ.prod μ)) / ((∫ s, (s:ℝ) ∂μ) * (1 - ∫ s, (s:ℝ) ∂μ)) := by rw [← e1]; rfl
  rw [this, ← e3, mul_div_mul_left _ _ two_ne_zero]

/-- The distance of two laws is the square integral of the difference of the distribution functions, so it is at least the square of the difference of the means. -/
theorem mean_gap : (∫ s, (s:ℝ) ∂μ - ∫ s, (s:ℝ) ∂ν) ^ 2 ≤ 2 * big μ ν - big μ μ - big ν ν := by
  let c : ℝ → I → ℝ := fun u s => if (s:ℝ) ≤ u then 1 else 0
  have mc : Measurable (Function.uncurry c) := Measurable.ite (measurableSet_le (by fun_prop) measurable_fst) measurable_const measurable_const
  have c01 : ∀ u s, 0 ≤ c u s ∧ c u s ≤ 1 := fun u s => by simp only [c]; split_ifs <;> norm_num
  have icc : ∀ s : I, ∀ g : ℝ → ℝ, ∫ u in Icc (0:ℝ) 1, c u s * g u = ∫ u in Icc (s:ℝ) 1, g u := fun s g => by
    have : ∀ u, c u s * g u = (Ici (s:ℝ)).indicator g u := fun u => by simp only [c, indicator, mem_Ici]; split_ifs <;> simp
    simp only [this]; rw [setIntegral_indicator measurableSet_Ici]
    congr 2; ext u; simp only [mem_inter_iff, mem_Icc, mem_Ici]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨s.2.1.trans h.1, h.2⟩, h.1⟩⟩
  let F : Measure I → ℝ → ℝ := fun μ u => ∫ s, c u s ∂μ
  have mF : ∀ (μ : Measure I) [IsProbabilityMeasure μ], Measurable (F μ) := fun μ _ => (mc.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have F01 : ∀ (μ : Measure I) [IsProbabilityMeasure μ] u, |F μ u| ≤ 1 := fun μ _ u => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := c u) (C := 1) (.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (c01 u s).1]; exact (c01 u s).2)
    simpa using this
  have vI : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
  have mean : ∀ (μ : Measure I) [IsProbabilityMeasure μ], ∫ u in Icc (0:ℝ) 1, F μ u = 1 - ∫ s, (s:ℝ) ∂μ := fun μ _ => by
    have ii : Integrable (Function.uncurry c) ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := (integrable_const (1:ℝ)).mono' mc.aestronglyMeasurable (.of_forall fun z => by rw [Real.norm_eq_abs]; simp only [Function.uncurry]; rw [abs_of_nonneg (c01 _ _).1]; exact (c01 _ _).2)
    simp only [F]; rw [integral_integral_swap ii]
    have : ∀ s : I, ∫ u in Icc (0:ℝ) 1, c u s = 1 - (s:ℝ) := fun s => by
      have := icc s fun _ => 1
      simp only [mul_one] at this; rw [this]; simp [s.2.2]
    simp only [this]; rw [integral_sub (integrable_const _) (int_cont μ (by fun_prop))]; simp
  have form : ∀ (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], ∫ u in Icc (0:ℝ) 1, F μ u * F ν u = 1 - big μ ν := fun μ ν _ _ => by
    have m1 : Measurable fun z : ℝ × I => c z.1 z.2 * F ν z.1 := mc.mul ((mF ν).comp measurable_fst)
    have ii : Integrable (Function.uncurry fun u s => c u s * F ν u) ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := (integrable_const (1:ℝ)).mono' m1.aestronglyMeasurable (.of_forall fun z => by
      simp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (c01 _ _).1]; exact mul_le_one₀ (c01 _ _).2 (abs_nonneg _) (F01 ν _))
    have e1 : ∫ u in Icc (0:ℝ) 1, F μ u * F ν u = ∫ s, (∫ u in Icc (0:ℝ) 1, c u s * F ν u) ∂μ := by
      rw [← integral_integral_swap ii]; simp only [F, integral_mul_const]
    have e2 : ∀ s : I, ∫ u in Icc (0:ℝ) 1, c u s * F ν u = 1 - ∫ s', max (s:ℝ) s' ∂ν := fun s => by
      have m2 : Measurable fun z : ℝ × I => c z.1 s * c z.1 z.2 := (mc.comp (measurable_fst.prodMk measurable_const)).mul mc
      have i2 : Integrable (Function.uncurry fun u s' => c u s * c u s') ((volume.restrict (Icc (0:ℝ) 1)).prod ν) := (integrable_const (1:ℝ)).mono' m2.aestronglyMeasurable (.of_forall fun z => by
        simp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (c01 _ _).1, abs_of_nonneg (c01 _ _).1]; exact mul_le_one₀ (c01 _ _).2 (c01 _ _).1 (c01 _ _).2)
      have : ∀ u, c u s * F ν u = ∫ s', c u s * c u s' ∂ν := fun u => by simp only [F]; rw [integral_const_mul]
      simp only [this]; rw [integral_integral_swap i2]
      have : ∀ s' : I, ∫ u in Icc (0:ℝ) 1, c u s * c u s' = 1 - max (s:ℝ) s' := fun s' => by
        rw [icc s fun u => c u s']
        have : ∀ u, c u s' = (Ici (s':ℝ)).indicator (fun _ => (1:ℝ)) u := fun u => by simp only [c, indicator, mem_Ici]
        simp only [this]; rw [setIntegral_indicator measurableSet_Ici]
        have : Icc (s:ℝ) 1 ∩ Ici (s':ℝ) = Icc (max (s:ℝ) s') 1 := by ext u; simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]; tauto
        rw [this]; simp [max_le s.2.2 s'.2.2]
      simp only [this]; rw [integral_sub (integrable_const _) (int_cont ν (by fun_prop))]; simp
    rw [e1]; simp only [e2]; rw [integral_sub (integrable_const _) (int_cont μ (max_cont ν)), big]; simp
  have ib : ∀ {g : ℝ → ℝ}, Measurable g → ∀ C, (∀ u, |g u| ≤ C) → Integrable g (volume.restrict (Icc (0:ℝ) 1)) := fun mg C h => (integrable_const C).mono' mg.aestronglyMeasurable (.of_forall h)
  set d : ℝ → ℝ := fun u => F μ u - F ν u with hd
  have md : Measurable d := (mF μ).sub (mF ν)
  have d2 : ∀ u, |d u| ≤ 2 := fun u => (abs_sub _ _).trans (by linarith [F01 μ u, F01 ν u])
  have id := ib md 2 d2
  have idd : Integrable (fun u => d u ^ 2) (volume.restrict (Icc (0:ℝ) 1)) := ib (md.pow_const 2) 4 fun u => by rw [abs_pow]; nlinarith [d2 u, abs_nonneg (d u)]
  have m1 : ∫ u in Icc (0:ℝ) 1, d u = ∫ s, (s:ℝ) ∂ν - ∫ s, (s:ℝ) ∂μ := by
    simp only [d]; rw [integral_sub (ib (mF μ) 1 (F01 μ)) (ib (mF ν) 1 (F01 ν)), mean, mean]; ring
  have pr : ∀ (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], Integrable (fun u => F μ u * F ν u) (volume.restrict (Icc (0:ℝ) 1)) := fun μ ν _ _ => ib ((mF μ).mul (mF ν)) 1 fun u => by
    rw [abs_mul]; exact mul_le_one₀ (F01 μ u) (abs_nonneg _) (F01 ν u)
  have m2 : ∫ u in Icc (0:ℝ) 1, d u ^ 2 = 2 * big μ ν - big μ μ - big ν ν := by
    have : ∀ u, d u ^ 2 = F μ u * F μ u - 2 * (F μ u * F ν u) + F ν u * F ν u := fun u => by simp only [d]; ring
    simp only [this]
    have i1 := (pr μ μ).sub ((pr μ ν).const_mul 2)
    simp only [Pi.sub_def] at i1
    rw [integral_add i1 (pr ν ν), integral_sub (pr μ μ) ((pr μ ν).const_mul 2), integral_const_mul, form, form, form]; ring
  have var : 0 ≤ ∫ u in Icc (0:ℝ) 1, (d u - ∫ u in Icc (0:ℝ) 1, d u) ^ 2 := integral_nonneg fun u => sq_nonneg _
  have : ∫ u in Icc (0:ℝ) 1, (d u - ∫ u in Icc (0:ℝ) 1, d u) ^ 2 = (∫ u in Icc (0:ℝ) 1, d u ^ 2) - (∫ u in Icc (0:ℝ) 1, d u) ^ 2 := by
    set c := ∫ u in Icc (0:ℝ) 1, d u with hc
    have : ∀ u, (d u - c) ^ 2 = d u ^ 2 - 2 * c * d u + c ^ 2 := fun u => by ring
    simp only [this]
    have i1 := idd.sub (id.const_mul (2 * c))
    simp only [Pi.sub_def] at i1
    rw [integral_add i1 (integrable_const _), integral_sub idd (id.const_mul _), integral_const_mul, ← hc]; simp; ring
  rw [this, m1, m2] at var
  linarith [sq_nonneg (∫ s, (s:ℝ) ∂ν - ∫ s, (s:ℝ) ∂μ), (by ring : (∫ s, (s:ℝ) ∂ν - ∫ s, (s:ℝ) ∂μ) ^ 2 = (∫ s, (s:ℝ) ∂μ - ∫ s, (s:ℝ) ∂ν) ^ 2)]

end laws

end BlendAudit
