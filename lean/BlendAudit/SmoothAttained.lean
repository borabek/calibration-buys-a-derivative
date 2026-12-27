import BlendAudit.SmoothShape
import BlendAudit.StepDistance

/-!
# A smooth family with the largest constant

In the group `t` the score B has the mass `1 / (2 M)` at the place `t`, where `M = max t (1 - t)`, and the rest at zero and one, so that the outcome rate is one half. The score A has the places zero, one half
and one. The blend with the density `1 / (2 M ^ 2)` has the best win of all blends, and every blend of at most `k` groups loses at least `2 / (24 (k + 1) ^ 2 + 73)` against it. So the limit of `k ^ 2` times the
loss is exactly `1 / 12`, the largest value that is possible if all outcome rates are one half and no place is passed twice.
-/

open MeasureTheory Set ProbabilityTheory unitInterval

namespace BlendAudit

namespace BestFamily

/-- The larger distance from the two ends. -/
noncomputable def mx (t : ℝ) : ℝ := max t (1 - t)

lemma mx_low (t : ℝ) : 1 / 2 ≤ mx t := by
  unfold mx; rcases le_total t (1 / 2) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left h

lemma mx_pos (t : ℝ) : 0 < mx t := lt_of_lt_of_le (by norm_num) (mx_low t)

lemma mx_high {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : mx t ≤ 1 := max_le h.2 (by linarith [h.1])

lemma mx_lip (s t : ℝ) : |mx s - mx t| ≤ |s - t| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le le_rfl ?_)
  rw [show 1 - s - (1 - t) = -(s - t) by ring, abs_neg]

/-- One over it. -/
noncomputable def im (t : ℝ) : ℝ := (mx t)⁻¹

lemma im_low {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : 1 ≤ im t := (one_le_inv₀ (mx_pos t)).2 (mx_high h)
lemma im_high (t : ℝ) : im t ≤ 2 := by
  have := inv_anti₀ (by norm_num) (mx_low t); unfold im; norm_num at this ⊢; exact this
lemma im_pos (t : ℝ) : 0 < im t := inv_pos.2 (mx_pos t)
lemma im_mx (t : ℝ) : im t * mx t = 1 := inv_mul_cancel₀ (mx_pos t).ne'

lemma im_lip (s t : ℝ) : |im s - im t| ≤ 4 * |s - t| := by
  have e : im s - im t = -(im s * im t) * (mx s - mx t) := by
    have a := im_mx s; have b := im_mx t; linear_combination -(im s) * b + im t * a
  rw [e, abs_mul, abs_neg, abs_of_pos (mul_pos (im_pos s) (im_pos t))]
  refine mul_le_mul ?_ (mx_lip s t) (abs_nonneg _) (by norm_num)
  nlinarith [im_pos s, im_pos t, im_high s, im_high t]

lemma sq_lip (s t : ℝ) : |im s ^ 2 - im t ^ 2| ≤ 16 * |s - t| := by
  have e : im s ^ 2 - im t ^ 2 = (im s + im t) * (im s - im t) := by ring
  rw [e, abs_mul, abs_of_pos (add_pos (im_pos s) (im_pos t))]
  have := mul_le_mul (add_le_add (im_high s) (im_high t)) (im_lip s t) (abs_nonneg _) (by norm_num)
  linarith

lemma im_meas : Measurable im := by unfold im mx; exact (measurable_id.max (measurable_const.sub measurable_id)).inv

/-- The projection of the group on the curve. -/
noncomputable def ell (t : ℝ) : ℝ := (im t - 1) * (4 - im t) / 16

lemma ell_mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : 0 ≤ ell t ∧ ell t ≤ 1 / 8 := by
  have a := im_low h; have b := im_high t; unfold ell; constructor
  · have := mul_nonneg (by linarith : 0 ≤ im t - 1) (by linarith : 0 ≤ 4 - im t); linarith
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - im t) (by linarith : 0 ≤ 3 - im t)]

lemma ell_lip (s t : ℝ) : |ell s - ell t| ≤ 3 * |s - t| := by
  have e : ell s - ell t = 5 / 16 * (im s - im t) - 1 / 16 * (im s ^ 2 - im t ^ 2) := by unfold ell; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5 / 16), abs_of_pos (by norm_num : (0:ℝ) < 1 / 16)]
  have := im_lip s t; have := sq_lip s t; have := abs_nonneg (s - t); linarith

/-- The strength of the score A. -/
noncomputable def aa (t : ℝ) : ℝ := 3 / 10 + 10 / 3 * (ell t - 7 / 96)

lemma aa_mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : 0 ≤ aa t ∧ aa t ≤ 1 / 2 := by
  have := ell_mem h; unfold aa; constructor <;> linarith

lemma aa_lip (s t : ℝ) : |aa s - aa t| ≤ 10 * |s - t| := by
  have e : aa s - aa t = 10 / 3 * (ell s - ell t) := by unfold aa; ring
  rw [e, abs_mul, abs_of_pos (by norm_num)]
  have := ell_lip s t; linarith

lemma ww_mem {t : ℝ} : 0 ≤ im t ^ 2 / 2 ∧ im t ^ 2 / 2 ≤ 100 := by
  have := im_pos t; have := im_high t; constructor
  · positivity
  · nlinarith

lemma ww_lip (s t : ℝ) : |im s ^ 2 / 2 - im t ^ 2 / 2| ≤ 100 * |s - t| := by
  rw [← sub_div, abs_div, abs_two]; have := sq_lip s t; have := abs_nonneg (s - t); linarith

/-- The family of the score B. -/
noncomputable def fB : SmoothFamily Unit Unit ℝ where
  w := fun _ t => im t ^ 2 / 2
  q := fun _ _ t => im t / 2
  x := fun _ _ t => t
  dx := fun _ _ _ => 1
  G := fun _ t => 1 / 2 - im t / 2 * (1 - t)
  Q := 100
  w0 := fun _ _ _ => ww_mem.1
  w1 := fun _ _ _ => ww_mem.2
  wlip := fun _ s _ t _ => ww_lip s t
  q0 := fun _ _ t _ => by have := im_pos t; positivity
  q1 := fun _ _ t _ => by have := im_high t; linarith
  qlip := fun _ _ s _ t _ => by rw [← sub_div, abs_div, abs_two]; have := im_lip s t; have := abs_nonneg (s - t); linarith
  mem := fun _ _ _ ht => ht
  mono := fun _ _ => .inl fun _ _ _ _ h => h
  der := fun _ _ t _ => hasDerivWithinAt_id t _
  dcont := fun _ _ => continuousOn_const
  dbd := fun _ _ _ _ => by norm_num
  Glip := fun _ s hs t ht => by
    have e : (1 / 2 - im s / 2 * (1 - s)) - (1 / 2 - im t / 2 * (1 - t)) = -((im s - im t) / 2 * (1 - s)) + im t / 2 * (s - t) := by ring
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s), abs_of_pos (by have := im_pos t; positivity : 0 < im t / 2)]
    have a := im_lip s t; have b := abs_nonneg (s - t); have c := im_high t
    have d : |im s - im t| / 2 * (1 - s) ≤ |im s - im t| / 2 * 1 := mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
    have f : im t / 2 * |s - t| ≤ 1 * |s - t| := mul_le_mul_of_nonneg_right (by linarith) b
    linarith
  meet := fun _ _ _ h => absurd (Subsingleton.elim _ _) h

/-- The family of the score A. -/
noncomputable def fA : SmoothFamily Unit Unit ℝ where
  w := fun _ t => im t ^ 2 / 2
  q := fun _ _ t => 2 * aa t
  x := fun _ _ _ => 1 / 2
  dx := fun _ _ _ => 0
  G := fun _ t => 1 / 2 - aa t
  Q := 100
  w0 := fun _ _ _ => ww_mem.1
  w1 := fun _ _ _ => ww_mem.2
  wlip := fun _ s _ t _ => ww_lip s t
  q0 := fun _ _ t ht => by have := aa_mem ht; linarith
  q1 := fun _ _ t ht => by have := aa_mem ht; linarith
  qlip := fun _ _ s _ t _ => by rw [← mul_sub, abs_mul, abs_two]; have := aa_lip s t; have := abs_nonneg (s - t); linarith
  mem := fun _ _ _ _ => by norm_num
  mono := fun _ _ => .inl fun _ _ _ _ _ => le_rfl
  der := fun _ _ t _ => hasDerivWithinAt_const t _ _
  dcont := fun _ _ => continuousOn_const
  dbd := fun _ _ _ _ => by norm_num
  Glip := fun _ s _ t _ => by
    rw [Real.norm_eq_abs, show 1 / 2 - aa s - (1 / 2 - aa t) = -(aa s - aa t) by ring, abs_neg]
    have := aa_lip s t; have := abs_nonneg (s - t); linarith
  meet := fun _ _ _ h => absurd (Subsingleton.elim _ _) h

lemma GB0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ fB.G i t := fun _ t ht => by
  have : im t * (1 - t) ≤ im t * mx t := mul_le_mul_of_nonneg_left (le_max_right _ _) (im_pos t).le
  rw [im_mx] at this; simp only [fB]; linarith
lemma GB1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, fB.q i j t + fB.G i t ≤ 1 := fun _ t ht => by
  have : im t * t ≤ im t * mx t := mul_le_mul_of_nonneg_left (le_max_left _ _) (im_pos t).le
  rw [im_mx] at this; simp only [fB, Finset.univ_unique, Finset.sum_singleton]; linarith
lemma GA0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ fA.G i t := fun _ t ht => by have := aa_mem ht; simp only [fA]; linarith
lemma GA1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, fA.q i j t + fA.G i t ≤ 1 := fun _ t ht => by
  have := aa_mem ht; simp only [fA, Finset.univ_unique, Finset.sum_singleton]; linarith

/-- The centred distribution function of the score B in a group. -/
noncomputable def beta (g : Unit × I) (s : ℝ) : ℝ := im g.2 / 2 * ((if (g.2:ℝ) ≤ s then 1 else 0) - (1 - g.2))

lemma beta_abs (g : Unit × I) (s : ℝ) : |beta g s| ≤ 1 := by
  have a := g.2.2.1; have b := g.2.2.2; have c := im_high g.2; have d := im_pos g.2
  have h : |(if (g.2:ℝ) ≤ s then (1:ℝ) else 0) - (1 - g.2)| ≤ 1 := by split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  unfold beta; rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 1 * 1 := mul_le_mul (by linarith) h (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma beta_meas : Measurable (Function.uncurry beta) := by
  have m : Measurable fun z : (Unit × I) × ℝ => (z.1.2 : ℝ) := measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  exact ((im_meas.comp m).div_const 2).mul ((Measurable.ite (measurableSet_le m measurable_snd) measurable_const measurable_const).sub (measurable_const.sub m))

/-- An integral from a place on. -/
lemma cut {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (g : ℝ → ℝ) : ∫ s in (0:ℝ)..1, (if t ≤ s then 1 else 0) * g s = ∫ s in t..1, g s := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le ht.2, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have : ∀ s, (if t ≤ s then 1 else 0) * g s = (Ici t).indicator g s := fun s => by simp only [indicator, mem_Ici]; split_ifs <;> simp
  simp only [this]; rw [setIntegral_indicator measurableSet_Ici]
  congr 2; ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]; constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨ht.1.trans h, h'⟩, h⟩

lemma beta_int (g : Unit × I) {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) : ∫ s in (0:ℝ)..1, beta g s * φ s = im g.2 / 2 * ((∫ s in (g.2:ℝ)..1, φ s) - (1 - g.2) * ∫ s in (0:ℝ)..1, φ s) := by
  have e : ∀ s, beta g s * φ s = im g.2 / 2 * ((if (g.2:ℝ) ≤ s then 1 else 0) * φ s - (1 - g.2) * φ s) := fun s => by unfold beta; ring
  have i1 : IntervalIntegrable (fun s => (if (g.2:ℝ) ≤ s then 1 else 0) * φ s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hφ ⊢
    refine Integrable.bdd_mul (c := 1) hφ (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable (.of_forall fun s => ?_)
    split_ifs <;> simp
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 (hφ.const_mul _), cut g.2.2, intervalIntegral.integral_const_mul]

lemma beta_two (g h : Unit × I) : ∫ s in (0:ℝ)..1, beta g s * beta h s = im g.2 / 2 * (im h.2 / 2) * (1 - max (g.2:ℝ) h.2 - (1 - g.2) * (1 - h.2)) := by
  have ib : ∀ h : Unit × I, ∀ a b : ℝ, IntervalIntegrable (beta h) volume a b := fun h a b =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (beta_meas.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun s => beta_abs h s)
  have one : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∫ s in t..1, beta h s = im h.2 / 2 * (1 - max t h.2 - (1 - h.2) * (1 - t)) := fun t t0 t1 => by
    unfold beta
    have ii : ∀ a b : ℝ, IntervalIntegrable (fun s => if (h.2:ℝ) ≤ s then (1:ℝ) else 0) volume a b := fun a b =>
      (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable (.of_forall fun s => by simp only; split_ifs <;> simp)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (ii _ _) intervalIntegrable_const]
    have a : ∫ s in t..1, (if (h.2:ℝ) ≤ s then (1:ℝ) else 0) = 1 - max t h.2 := by
      have c := cut ⟨t0, t1⟩ fun s => if (h.2:ℝ) ≤ s then (1:ℝ) else 0
      have e : ∀ s : ℝ, (if t ≤ s then (1:ℝ) else 0) * (if (h.2:ℝ) ≤ s then (1:ℝ) else 0) = (if max t h.2 ≤ s then 1 else 0) * 1 := fun s => by simp only [max_le_iff]; split_ifs <;> simp_all
      rw [← c]; simp only [e]
      rw [cut ⟨le_max_of_le_left t0, max_le t1 h.2.2.2⟩ fun _ => 1]; simp
    rw [a, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [beta_int g (ib h 0 1), one _ g.2.2.1 g.2.2.2, one 0 le_rfl zero_le_one, max_eq_right h.2.2.1]; ring

/-- The projection on the curve. -/
lemma beta_curve (g : Unit × I) : ∫ s in (0:ℝ)..1, beta g s * bestCurve s = ell g.2 := by
  have ic : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable bestCurve volume a b := fun a b a0 ab b1 => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ab]; exact bestCurve_cont.mono (Icc_subset_Icc a0 b1)
  have right : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → ∫ s in t..1, bestCurve s = (1 - t) * (1 / 2 - t⁻¹ / 8) := fun t t0 t1 => by
    have p : 0 < t := by linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s / 2 + 1 / 8 * s⁻¹) (fun s hs => ?_) (ic t 1 p.le t1 le_rfl)]
    · field_simp; ring
    · rw [uIcc_of_le t1] at hs
      have s0 : s ≠ 0 := (p.trans_le hs.1).ne'
      rw [bestCurve_right (t0.trans hs.1)]
      refine (((hasDerivAt_id s).div_const 2).add ((hasDerivAt_inv s0).const_mul _)).congr_deriv ?_
      field_simp; ring
  have flip : ∀ t : ℝ, ∫ s in (0:ℝ)..t, bestCurve s = -∫ s in (1 - t)..1, bestCurve s := fun t => by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) bestCurve 1
    rw [sub_zero] at this
    rw [← this, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => by simp only [bestCurve_flip, neg_neg]
  have zero : ∫ s in (0:ℝ)..1, bestCurve s = 0 := by have := flip 1; rw [sub_self] at this; linarith
  rw [beta_int g (ic 0 1 le_rfl zero_le_one le_rfl), zero, mul_zero, sub_zero]
  obtain ⟨t, ht⟩ := g.2
  change im t / 2 * ∫ s in t..1, bestCurve s = ell t
  have key : ∫ s in t..1, bestCurve s = (1 - mx t) * (1 / 2 - im t / 8) := by
    rcases le_total t (1 / 2) with h | h
    · have e : mx t = 1 - t := max_eq_right (by linarith)
      have := intervalIntegral.integral_add_adjacent_intervals (ic 0 t le_rfl ht.1 ht.2) (ic t 1 ht.1 ht.2 le_rfl)
      rw [zero, flip t, right (1 - t) (by linarith) (by linarith [ht.1])] at this
      unfold im; rw [e]; linarith
    · have e : mx t = t := max_eq_left (by linarith)
      rw [right t h ht.2]; unfold im; rw [e]
  rw [key]; unfold ell
  have := im_mx t
  linear_combination (-(1 / 4) + im t / 16) * this

/-! ### The kernels -/

lemma twoB (g h : Unit × I) : two fB.score g h = 3 / 4 - ∫ s in (0:ℝ)..1, beta g s * beta h s := by
  unfold two big
  rw [beta_two]; simp only [SmoothFamily.score_int GB0 GB1]
  simp only [fB, Finset.univ_unique, Finset.sum_singleton, Icc.coe_zero, Icc.coe_one, max_eq_left g.2.2.1, max_eq_right g.2.2.2, max_eq_right h.2.2.1, max_eq_right h.2.2.2, max_self, max_eq_right zero_le_one, max_eq_left zero_le_one, mul_zero, add_zero, mul_one]
  have : max (0:ℝ) h.2 = h.2 := max_eq_right h.2.2.1
  have : max (1:ℝ) h.2 = 1 := max_eq_left h.2.2.2
  simp only [*]; ring

lemma twoA (g h : Unit × I) : two fA.score g h = 3 / 4 - aa g.2 * aa h.2 := by
  unfold two big
  simp only [SmoothFamily.score_int GA0 GA1]
  simp only [fA, Finset.univ_unique, Finset.sum_singleton, Icc.coe_zero, Icc.coe_one]
  norm_num; ring

lemma rateB (g : Unit × I) : ∫ s, (s:ℝ) ∂fB.score g = 1 / 2 := by
  rw [SmoothFamily.score_int GB0 GB1]; simp only [fB, Finset.univ_unique, Finset.sum_singleton, Icc.coe_zero, Icc.coe_one]; ring

lemma rateA (g : Unit × I) : ∫ s, (s:ℝ) ∂fA.score g = 1 / 2 := by
  rw [SmoothFamily.score_int GA0 GA1]; simp only [fA, Finset.univ_unique, Finset.sum_singleton, Icc.coe_zero, Icc.coe_one]; ring

end BestFamily

end BlendAudit
