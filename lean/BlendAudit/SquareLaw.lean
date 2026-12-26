import BlendAudit.AuditNumber
import BlendAudit.Identity

/-!
# Calibration squares the power of a sparse audit

For two scores that are calibrated in every group, the win of `B` over `A` in AUROC on any blend `w`
exceeds its win on some blend of at most `k` groups by at most `1 / (8 p (1 - p) ⌊k/2⌋²)`,
where `p` is the outcome rate of `w`. Any number of groups, any finite sets of score values.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Step functions and bounded measurable functions on `[0,1]` -/

/-- Indicator of `a ≤ t`. -/
noncomputable def step (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

/-- Bounded and measurable. -/
def Nice (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ t, |f t| ≤ C

namespace Nice

lemma const (c : ℝ) : Nice fun _ => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma add {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : Nice fun t => f t + g t := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun t => (abs_add_le _ _).trans (add_le_add (hC t) (hD t))⟩

lemma mul {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : Nice fun t => f t * g t := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun t => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC t) (hD t) (abs_nonneg _) ((abs_nonneg _).trans (hC t))

lemma sub {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : Nice fun t => f t - g t := by
  have := hf.add ((const (-1)).mul hg)
  convert this using 2
  ring

lemma sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} (hf : ∀ i ∈ s, Nice (f i)) :
    Nice fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma step (a : ℝ) : Nice (step a) := by
  refine ⟨Measurable.ite measurableSet_Ici measurable_const measurable_const, 1, fun t => ?_⟩
  unfold BlendAudit.step
  split_ifs <;> simp

lemma integrable {f : ℝ → ℝ} (hf : Nice f) : IntervalIntegrable f volume 0 1 := by
  obtain ⟨hm, C, hC⟩ := hf
  exact (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (hC t).trans (le_abs_self C))

end Nice

lemma integral_step {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∫ t in (0:ℝ)..1, step a t = 1 - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    ((Nice.step a).integrable.mono_set (by
      rw [Set.uIcc_of_le h0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right h1))
    ((Nice.step a).integrable.mono_set (by
      rw [Set.uIcc_of_le h1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left h0))]
  have e1 : ∫ t in (0:ℝ)..a, step a t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
    · simp
    · have : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with t ht hmem
      rw [Set.uIoc_of_le h0] at hmem
      simp [step, not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have e2 : ∫ t in a..(1:ℝ), step a t = 1 - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le h1] at ht
      simp [step, ht.1]
  rw [e1, e2, zero_add]

lemma step_mul (a b t : ℝ) : step a t * step b t = step (max a b) t := by
  unfold step
  by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t <;> simp [h1, h2]

/-- `|a - b|` as an integral of step functions. -/
lemma integral_abs {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ t in (0:ℝ)..1, (step a t + step b t - 2 * (step a t * step b t)) = |a - b| := by
  simp only [step_mul]
  rw [intervalIntegral.integral_sub ((Nice.step a).add (Nice.step b)).integrable
      ((Nice.const 2).mul (Nice.step _)).integrable,
    intervalIntegral.integral_add (Nice.step a).integrable (Nice.step b).integrable,
    intervalIntegral.integral_const_mul, integral_step ha0 ha1, integral_step hb0 hb1,
    integral_step (le_max_of_le_left ha0) (max_le ha1 hb1)]
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-! ### Models -/

/-- A score with finitely many values, observed in groups `ι` and calibrated in every group.
`pos g s` and `neg g s` are the shares of group `g` with score `x s` and outcome one or zero. -/
structure Model (ι S : Type*) [Fintype S] where
  x : S → ℝ
  pos : ι → S → ℝ
  neg : ι → S → ℝ
  x_nonneg : ∀ s, 0 ≤ x s
  x_le_one : ∀ s, x s ≤ 1
  pos_nonneg : ∀ g s, 0 ≤ pos g s
  neg_nonneg : ∀ g s, 0 ≤ neg g s
  mass : ∀ g, ∑ s, (pos g s + neg g s) = 1
  calibrated : ∀ g s, pos g s = x s * (pos g s + neg g s)

/-- Credit for a positive with score `a` against a negative with score `b`. Ties count one half. -/
noncomputable def credit (a b : ℝ) : ℝ := if b < a then 1 else if a = b then 1 / 2 else 0

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

namespace Model

/-- Outcome rate of a blend. -/
def prev (M : Model ι S) (w : ι → ℝ) : ℝ := ∑ g, w g * ∑ s, M.pos g s

/-- AUROC of the score on a blend: the probability that a random positive outranks a random negative. -/
noncomputable def auroc (M : Model ι S) (w : ι → ℝ) : ℝ :=
  (∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t)) /
    (M.prev w * (1 - M.prev w))

/-- Mass of a group at a score. -/
def β (M : Model ι S) (g : ι) (s : S) : ℝ := M.pos g s + M.neg g s

/-- Mass of a blend at a score. -/
def βw (M : Model ι S) (w : ι → ℝ) (s : S) : ℝ := ∑ g, w g * M.β g s

/-- Distribution function of the score on a blend. -/
noncomputable def cdf (M : Model ι S) (w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ g, w g * ∑ s, M.β g s * step (M.x s) t

/-- Mass strictly below `t`. -/
noncomputable def below (M : Model ι S) (w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ g, w g * ∑ s, M.β g s * (if M.x s < t then 1 else 0)

lemma β_nonneg (M : Model ι S) (g : ι) (s : S) : 0 ≤ M.β g s :=
  add_nonneg (M.pos_nonneg g s) (M.neg_nonneg g s)

lemma cdf_eq (M : Model ι S) (w : ι → ℝ) (t : ℝ) :
    M.cdf w t = ∑ s, M.βw w s * step (M.x s) t := by
  simp only [cdf, βw, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun g _ => by ring

lemma sum_βw (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w) : ∑ s, M.βw w s = 1 := by
  simp only [βw]
  rw [sum_comm]
  simp only [← mul_sum]
  have : ∀ g, ∑ s, M.β g s = 1 := M.mass
  simp only [this, mul_one, hw.2]

lemma nice_cdf (M : Model ι S) (w : ι → ℝ) : Nice (M.cdf w) :=
  Nice.sum _ fun _ _ => (Nice.const _).mul (Nice.sum _ fun _ _ => (Nice.const _).mul (Nice.step _))

lemma group_mono (M : Model ι S) (g : ι) {f h : S → ℝ} (hfh : ∀ s, f s ≤ h s) :
    ∑ s, M.β g s * f s ≤ ∑ s, M.β g s * h s :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hfh s) (M.β_nonneg g s)

lemma cdf_mono (M : Model ι S) {w : ι → ℝ} (hw : ∀ g, 0 ≤ w g) {a b : ℝ} (h : a ≤ b) :
    M.cdf w a ≤ M.cdf w b :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (M.group_mono g fun s => by
    unfold step
    by_cases h1 : M.x s ≤ a
    · simp [h1, h1.trans h]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num) (hw g)

lemma cdf_le_below (M : Model ι S) {w : ι → ℝ} (hw : ∀ g, 0 ≤ w g) {a b : ℝ} (h : a < b) :
    M.cdf w a ≤ M.below w b :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (M.group_mono g fun s => by
    unfold step
    by_cases h1 : M.x s ≤ a
    · simp [h1, h1.trans_lt h]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num) (hw g)

lemma cdf_nonneg (M : Model ι S) {w : ι → ℝ} (hw : ∀ g, 0 ≤ w g) (t : ℝ) : 0 ≤ M.cdf w t :=
  sum_nonneg fun g _ => mul_nonneg (hw g) (sum_nonneg fun s _ =>
    mul_nonneg (M.β_nonneg g s) (by unfold step; split_ifs <;> norm_num))

lemma cdf_le_one (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w) (t : ℝ) : M.cdf w t ≤ 1 := by
  rw [← hw.2]
  refine sum_le_sum fun g _ => ?_
  have : ∑ s, M.β g s * step (M.x s) t ≤ ∑ s, M.β g s * 1 :=
    M.group_mono g fun s => by unfold step; split_ifs <;> norm_num
  have hm : ∑ s, M.β g s = 1 := M.mass g
  simp only [mul_one, hm] at this
  simpa using mul_le_mul_of_nonneg_left this (hw.1 g)

/-- Under calibration the AUROC of a blend is an integral of its distribution function. -/
theorem auroc_eq (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w)
    (h0 : 0 < M.prev w) (h1 : M.prev w < 1) :
    M.auroc w = 1 / 2 +
      (∫ t in (0:ℝ)..1, (M.cdf w t - M.cdf w t * M.cdf w t)) / (2 * (M.prev w * (1 - M.prev w))) := by
  set b := M.βw w with hb
  have hpos : ∀ s, ∑ g, w g * M.pos g s = M.x s * b s := fun s => by
    simp only [hb, βw, mul_sum]
    exact sum_congr rfl fun g _ => by rw [M.calibrated g s, β]; ring
  have hneg : ∀ s, ∑ g, w g * M.neg g s = (1 - M.x s) * b s := fun s => by
    have : ∑ g, w g * M.neg g s = b s - ∑ g, w g * M.pos g s := by
      simp only [hb, βw, β, ← sum_sub_distrib]
      exact sum_congr rfl fun g _ => by ring
    rw [this, hpos]; ring
  have hsum : ∑ s, b s = 1 := M.sum_βw hw
  have hp : M.prev w = ∑ s, M.x s * b s := by
    simp only [prev, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => by rw [← hpos s]
  have hq : ∑ t, (1 - M.x t) * b t = 1 - M.prev w := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hsum, ← hp]
  let φ : ℝ → ℝ := fun u => if 0 < u then 1 else if u < 0 then -1 else 0
  have hφ : ∀ u, φ (-u) = -φ u := fun u => by
    simp only [φ]
    rcases lt_trichotomy u 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  have hcr : ∀ c d : ℝ, credit c d = 1 / 2 + φ (c - d) / 2 := fun c d => by
    simp only [credit, φ, sub_pos, sub_neg]
    rcases lt_trichotomy c d with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]; norm_num
    · simp [h]
    · simp [h]; norm_num
  have habs : ∀ u, u * φ u = |u| := fun u => by
    simp only [φ]
    rcases lt_trichotomy u 0 with h | h | h
    · simp [h, not_lt.mpr h.le, abs_of_neg h]
    · simp [h]
    · simp [h, abs_of_pos h]
  have hid := calibration_identity M.x M.x b φ hφ
  simp only [sub_self, zero_mul, sum_const_zero, add_zero, habs] at hid
  have hint : ∑ s, ∑ t, |M.x s - M.x t| * b s * b t =
      2 * ∫ t in (0:ℝ)..1, (M.cdf w t - M.cdf w t * M.cdf w t) := by
    have hN : ∀ s t, Nice fun u => (step (M.x s) u + step (M.x t) u
        - 2 * (step (M.x s) u * step (M.x t) u)) * (b s * b t) := fun s t =>
      (((Nice.step _).add (Nice.step _)).sub
        ((Nice.const 2).mul ((Nice.step _).mul (Nice.step _)))).mul (Nice.const _)
    have e1 : ∑ s, ∑ t, |M.x s - M.x t| * b s * b t = ∫ u in (0:ℝ)..1, ∑ s, ∑ t,
        (step (M.x s) u + step (M.x t) u - 2 * (step (M.x s) u * step (M.x t) u)) * (b s * b t) := by
      rw [intervalIntegral.integral_finsetSum fun s _ => (Nice.sum _ fun t _ => hN s t).integrable]
      refine sum_congr rfl fun s _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t _ => (hN s t).integrable]
      refine sum_congr rfl fun t _ => ?_
      rw [intervalIntegral.integral_mul_const, integral_abs (M.x_nonneg s) (M.x_le_one s)
        (M.x_nonneg t) (M.x_le_one t)]
      ring
    rw [e1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    beta_reduce
    have hF := M.cdf_eq w u
    rw [← hb] at hF
    have a1 : ∑ s, ∑ t, step (M.x s) u * (b s * b t) = M.cdf w u := by
      rw [hF]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum, ← mul_sum, hsum]; ring
    have a2 : ∑ s, ∑ t, step (M.x t) u * (b s * b t) = M.cdf w u := by
      rw [sum_comm, ← a1]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    have a3 : ∑ s, ∑ t, (step (M.x s) u * step (M.x t) u) * (b s * b t) =
        M.cdf w u * M.cdf w u := by
      rw [hF, sum_mul_sum]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    have : ∑ s, ∑ t, (step (M.x s) u + step (M.x t) u
        - 2 * (step (M.x s) u * step (M.x t) u)) * (b s * b t) =
        ∑ s, ∑ t, step (M.x s) u * (b s * b t) + ∑ s, ∑ t, step (M.x t) u * (b s * b t)
          - 2 * ∑ s, ∑ t, (step (M.x s) u * step (M.x t) u) * (b s * b t) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    rw [this, a1, a2, a3]; ring
  have hnum : ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t) =
      M.prev w * (1 - M.prev w) / 2 +
        (∫ t in (0:ℝ)..1, (M.cdf w t - M.cdf w t * M.cdf w t)) / 2 := by
    have e2 : ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t) =
        (∑ s, ∑ t, (M.x s * b s) * ((1 - M.x t) * b t)) / 2 +
          (∑ s, ∑ t, (M.x s * b s) * ((1 - M.x t) * b t) * φ (M.x s - M.x t)) / 2 := by
      simp only [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hpos, hneg, hcr]; ring
    rw [e2, hid, hint, ← sum_mul_sum, hq, ← hp]
    ring
  have hne : M.prev w * (1 - M.prev w) ≠ 0 := (mul_pos h0 (by linarith)).ne'
  rw [auroc, hnum]
  field_simp

/-- A blend has quantiles. -/
lemma exists_quantile (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : ∃ τ, q ≤ M.cdf w τ ∧ M.below w τ ≤ q := by
  classical
  have hne : (univ : Finset S).Nonempty := by
    by_contra h
    have := M.sum_βw hw
    rw [not_nonempty_iff_eq_empty.mp h] at this
    simp at this
  have htop : q ≤ M.cdf w 1 := by
    rw [M.cdf_eq, sum_congr rfl (g := M.βw w) fun s _ => by simp [step, M.x_le_one s], M.sum_βw hw]
    exact hq1
  obtain ⟨s1, _, hs1⟩ := exists_max_image univ M.x hne
  have hs1' : q ≤ M.cdf w (M.x s1) := by
    refine htop.trans (le_of_eq ?_)
    rw [M.cdf_eq, M.cdf_eq]
    exact sum_congr rfl fun s _ => by simp [step, M.x_le_one s, hs1 s (mem_univ s)]
  obtain ⟨s, hs, hmin⟩ := exists_min_image (univ.filter fun s => q ≤ M.cdf w (M.x s)) M.x
    ⟨s1, by simp [hs1']⟩
  refine ⟨M.x s, by simpa using hs, ?_⟩
  by_cases hE : (univ.filter fun r => M.x r < M.x s).Nonempty
  · obtain ⟨r, hr, hmax⟩ := exists_max_image _ M.x hE
    have hr' : M.x r < M.x s := by simpa using hr
    have : M.below w (M.x s) = M.cdf w (M.x r) := by
      refine sum_congr rfl fun g _ => ?_
      congr 1
      refine sum_congr rfl fun u _ => ?_
      congr 1
      unfold step
      by_cases hu : M.x u < M.x s
      · simp [hu, hmax u (by simp [hu])]
      · simp [hu, not_le.mpr (hr'.trans_le (not_lt.mp hu))]
    rw [this]
    by_contra hcon
    have := hmin r (by simp [(not_le.mp hcon).le])
    linarith
  · have hz : ∀ u, ¬ M.x u < M.x s := fun u hu => hE ⟨u, by simp [hu]⟩
    have : M.below w (M.x s) = 0 := by simp [below, hz]
    rw [this]; exact hq0

end Model

/-- A set of `n` indices contains one that is at least `n - 1`. -/
lemma exists_large {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) : ∃ j ∈ s, s.card ≤ j.val + 1 := by
  refine ⟨s.max' hs, s.max'_mem hs, ?_⟩
  have : s.map Fin.valEmbedding ⊆ range ((s.max' hs).val + 1) := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    simpa [Nat.lt_succ_iff] using s.le_max' b hb
  simpa using card_le_card this

/-- A set of `c` indices below `n` contains one that is at most `n - c`. -/
lemma exists_small {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) : ∃ j ∈ s, j.val + s.card ≤ n := by
  refine ⟨s.min' hs, s.min'_mem hs, ?_⟩
  have : s.map Fin.valEmbedding ⊆ Ico (s.min' hs).val n := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    simpa using s.min'_le b hb
  have h := card_le_card this
  simp only [card_map, Nat.card_Ico] at h
  have := (s.min' hs).isLt
  omega

/-- A linear functional given by its values on the groups. -/
noncomputable def lin (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ g, a g • LinearMap.proj g

omit [Fintype S] in
@[simp] lemma lin_apply (a v : ι → ℝ) : lin a v = ∑ g, v g * a g := by
  simp [lin, mul_comm]

/-- **Calibration squares the power of a sparse audit.** -/
theorem square_law (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (k : ℕ) (hk : 2 ≤ k) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v +
        1 / (8 * (B.prev w * (1 - B.prev w)) * ((k / 2 : ℕ) : ℝ) ^ 2) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, k / 2 = n + 1 := ⟨k / 2 - 1, by omega⟩
  set m : ℝ := ((k / 2 : ℕ) : ℝ) with hm
  have hmn : m = (n : ℝ) + 1 := by rw [hm, hn]; push_cast; ring
  have hm0 : 0 < m := by rw [hmn]; positivity
  have hpA : ∀ v : ι → ℝ, A.prev v = B.prev v := fun v =>
    sum_congr rfl fun g _ => by rw [hAB g]
  -- quantiles of `B`
  have hq : ∀ j : Fin n, ∃ τ, ((j.val : ℝ) + 1) / m ≤ B.cdf w τ ∧
      B.below w τ ≤ ((j.val : ℝ) + 1) / m := fun j => by
    refine B.exists_quantile hw (by positivity) ((div_le_one hm0).mpr ?_)
    have : ((j.val : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    linarith
  choose τ hτ1 hτ2 using hq
  -- the functionals that a sparse blend must match
  let ℓ : Bool ⊕ (Fin n × Bool) → (ι → ℝ) →ₗ[ℝ] ℝ := fun i => match i with
    | .inl true => total
    | .inl false => lin fun g => ∑ s, B.pos g s
    | .inr (j, true) => lin fun g => ∑ s, B.β g s * step (B.x s) (τ j)
    | .inr (j, false) => lin fun g => ∑ s, B.β g s * (if B.x s < τ j then 1 else 0)
  -- the midpoint of the band in which every matching distribution function stays
  let c : ℝ → ℝ := fun t => (1 / 2 + ∑ j, step (τ j) t) / m
  have hc : Nice c := by
    have := ((Nice.const (1 / 2)).add (Nice.sum univ fun j _ => Nice.step (τ j))).mul
      (Nice.const m⁻¹)
    simpa [c, div_eq_mul_inv] using this
  have band : ∀ v, IsBlend v → (∀ i, ℓ i v = ℓ i w) → ∀ t,
      (B.cdf v t - c t) * (B.cdf v t - c t) ≤ 1 / (4 * m ^ 2) := by
    intro v hv hℓ t
    have e1 : ∀ j, B.cdf v (τ j) = B.cdf w (τ j) := fun j => by
      simpa [ℓ, Model.cdf] using hℓ (.inr (j, true))
    have e2 : ∀ j, B.below v (τ j) = B.below w (τ j) := fun j => by
      simpa [ℓ, Model.below] using hℓ (.inr (j, false))
    set s := univ.filter fun j => τ j ≤ t with hs
    have hsum : ∑ j, step (τ j) t = (s.card : ℝ) := by
      simp [step, hs, sum_boole]
    have lo : (s.card : ℝ) / m ≤ B.cdf v t := by
      by_cases hne : s.Nonempty
      · obtain ⟨j, hj, hcard⟩ := exists_large s hne
        have hjt : τ j ≤ t := by simpa [hs] using hj
        have : (s.card : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast hcard
        calc (s.card : ℝ) / m ≤ ((j.val : ℝ) + 1) / m := by gcongr
          _ ≤ B.cdf w (τ j) := hτ1 j
          _ = B.cdf v (τ j) := (e1 j).symm
          _ ≤ B.cdf v t := B.cdf_mono hv.1 hjt
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simpa using B.cdf_nonneg hv.1 t
    have hi : B.cdf v t ≤ ((s.card : ℝ) + 1) / m := by
      have hcc : s.card + sᶜ.card = n := by simpa using card_add_card_compl s
      by_cases hne : (sᶜ).Nonempty
      · obtain ⟨j, hj, hcard⟩ := exists_small sᶜ hne
        have hjt : t < τ j := by simpa [hs] using hj
        have : (j.val : ℝ) + 1 ≤ (s.card : ℝ) + 1 := by
          have : j.val ≤ s.card := by omega
          exact_mod_cast Nat.succ_le_succ this
        calc B.cdf v t ≤ B.below v (τ j) := B.cdf_le_below hv.1 hjt
          _ = B.below w (τ j) := e2 j
          _ ≤ ((j.val : ℝ) + 1) / m := hτ2 j
          _ ≤ ((s.card : ℝ) + 1) / m := by gcongr
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, add_zero] at hcc
        rw [hcc, ← hmn, div_self hm0.ne']
        exact B.cdf_le_one hv t
    have hct : c t = ((s.card : ℝ) + 1 / 2) / m := by simp only [c, hsum]; ring
    have a1 : -(1 / (2 * m)) ≤ B.cdf v t - c t := by
      have : c t - 1 / (2 * m) = (s.card : ℝ) / m := by rw [hct]; field_simp; ring
      linarith
    have a2 : B.cdf v t - c t ≤ 1 / (2 * m) := by
      have : c t + 1 / (2 * m) = ((s.card : ℝ) + 1) / m := by rw [hct]; field_simp; ring
      linarith
    have a3 : 1 / (4 * m ^ 2) = (1 / (2 * m)) * (1 / (2 * m)) := by field_simp; ring
    rw [a3]
    nlinarith [mul_nonneg (sub_nonneg.mpr a2) (neg_le_iff_add_nonneg.mp a1)]
  -- the scaled win, and a convex function that dominates it
  let D : (ι → ℝ) → ℝ := fun v => ∫ t in (0:ℝ)..1,
    ((B.cdf v t - B.cdf v t * B.cdf v t) - (A.cdf v t - A.cdf v t * A.cdf v t))
  let G : (ι → ℝ) → ℝ := fun v => ∫ t in (0:ℝ)..1,
    ((B.cdf v t - B.cdf v t * B.cdf v t) - (A.cdf v t - A.cdf v t * A.cdf v t)
      + (B.cdf v t - c t) * (B.cdf v t - c t))
  have nB := B.nice_cdf
  have nA := A.nice_cdf
  have nD : ∀ v, Nice fun t => (B.cdf v t - B.cdf v t * B.cdf v t)
      - (A.cdf v t - A.cdf v t * A.cdf v t) := fun v =>
    ((nB v).sub ((nB v).mul (nB v))).sub ((nA v).sub ((nA v).mul (nA v)))
  have nE : ∀ v, Nice fun t => (B.cdf v t - c t) * (B.cdf v t - c t) := fun v =>
    ((nB v).sub hc).mul ((nB v).sub hc)
  have hDG : ∀ v, D v ≤ G v := fun v =>
    intervalIntegral.integral_mono_on zero_le_one (nD v).integrable ((nD v).add (nE v)).integrable
      fun t _ => by linarith [mul_self_nonneg (B.cdf v t - c t)]
  have hGD : ∀ v, IsBlend v → (∀ i, ℓ i v = ℓ i w) → G v ≤ D v + 1 / (4 * m ^ 2) := by
    intro v hv hℓ
    have : D v + 1 / (4 * m ^ 2) = ∫ t in (0:ℝ)..1,
        ((B.cdf v t - B.cdf v t * B.cdf v t) - (A.cdf v t - A.cdf v t * A.cdf v t)
          + 1 / (4 * m ^ 2)) := by
      rw [intervalIntegral.integral_add (nD v).integrable (Nice.const _).integrable]
      simp [D]
    rw [this]
    exact intervalIntegral.integral_mono_on zero_le_one ((nD v).add (nE v)).integrable
      ((nD v).add (Nice.const _)).integrable fun t _ => by linarith [band v hv hℓ t]
  have hconv : ConvexOn ℝ {v | IsBlend v ∧ ∀ i, ℓ i v = ℓ i w} G := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
      · have := mul_nonneg ha (hx.1.1 i)
        have := mul_nonneg hb (hy.1.1 i)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          hx.1.2, hy.1.2]
        linarith
      · rw [map_add, map_smul, map_smul, hx.2 i, hy.2 i, ← add_smul, hab, one_smul]
    · intro x _ y _ a b ha hb hab
      have lB : ∀ t, B.cdf (a • x + b • y) t = a * B.cdf x t + b * B.cdf y t := fun t => by
        simp only [Model.cdf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
          mul_assoc, ← mul_sum]
      have lA : ∀ t, A.cdf (a • x + b • y) t = a * A.cdf x t + b * A.cdf y t := fun t => by
        simp only [Model.cdf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
          mul_assoc, ← mul_sum]
      have n1 := (nD x).add (nE x)
      have n2 := (nD y).add (nE y)
      have : a • G x + b • G y = ∫ t in (0:ℝ)..1,
          (a * ((B.cdf x t - B.cdf x t * B.cdf x t) - (A.cdf x t - A.cdf x t * A.cdf x t)
            + (B.cdf x t - c t) * (B.cdf x t - c t))
          + b * ((B.cdf y t - B.cdf y t * B.cdf y t) - (A.cdf y t - A.cdf y t * A.cdf y t)
            + (B.cdf y t - c t) * (B.cdf y t - c t))) := by
        rw [intervalIntegral.integral_add ((Nice.const a).mul n1).integrable
          ((Nice.const b).mul n2).integrable, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        simp only [G, smul_eq_mul]
      rw [this]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((nD _).add (nE _)).integrable
        (((Nice.const a).mul n1).add ((Nice.const b).mul n2)).integrable fun t _ => ?_
      rw [lB t, lA t]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_self_nonneg (A.cdf x t - A.cdf y t))]
  have hset : {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ i, ℓ i v = ℓ i w} =
      {v | IsBlend v ∧ ∀ i, ℓ i v = ℓ i w} := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have := h2 (.inl true)
      simp only [ℓ, total_apply, hw.2] at this
      exact ⟨⟨h1, this⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, h2⟩
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl true)
    (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1 (hset ▸ hconv)
  have hv : v ∈ {v | IsBlend v ∧ ∀ i, ℓ i v = ℓ i w} := hset ▸ ⟨v1, v2⟩
  have hcard : Fintype.card (Bool ⊕ (Fin n × Bool)) ≤ k := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
    omega
  have hpv : B.prev v = B.prev w := by simpa [ℓ, Model.prev] using v2 (.inl false)
  refine ⟨v, hv.1, v3.trans hcard, ?_⟩
  have key : D w ≤ D v + 1 / (4 * m ^ 2) := (hDG w).trans (v4.trans (hGD v hv.1 hv.2))
  have win : ∀ u, IsBlend u → B.prev u = B.prev w →
      B.auroc u - A.auroc u = D u / (2 * (B.prev w * (1 - B.prev w))) := by
    intro u hu hp
    rw [B.auroc_eq hu (by rw [hp]; exact h0) (by rw [hp]; exact h1),
      A.auroc_eq hu (by rw [hpA, hp]; exact h0) (by rw [hpA, hp]; exact h1), hpA, hp]
    have : D u = (∫ t in (0:ℝ)..1, (B.cdf u t - B.cdf u t * B.cdf u t))
        - ∫ t in (0:ℝ)..1, (A.cdf u t - A.cdf u t * A.cdf u t) :=
      intervalIntegral.integral_sub ((nB u).sub ((nB u).mul (nB u))).integrable
        ((nA u).sub ((nA u).mul (nA u))).integrable
    rw [this]; ring
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (by linarith)
  rw [win w hw rfl, win v hv.1 hpv]
  have : 1 / (8 * (B.prev w * (1 - B.prev w)) * m ^ 2) =
      (1 / (4 * m ^ 2)) / (2 * (B.prev w * (1 - B.prev w))) := by
    field_simp; ring
  rw [this, ← add_div]
  exact div_le_div_of_nonneg_right key (by positivity)

end BlendAudit
