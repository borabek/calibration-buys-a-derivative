import BlendAudit.SquareLaw

/-!
# The gain curve and average precision

The people of a blend are ordered by a calibrated score, highest first, with ties broken at
random. `gain u` is the mass of positives among the top fraction `u`. Average precision is the
mean precision `gain u / u` over the depths `u` of the positives. We show that it is an integral
of the squared precision.
-/

open Finset MeasureTheory

namespace BlendAudit

section curve
variable {n : ℕ} (x b : Fin n → ℝ)

/-- Mass of the `k` highest values. -/
noncomputable def cum (k : ℕ) : ℝ := ∑ t : Fin n, if t.val < k then b t else 0

/-- The part of value `t` that belongs to the top fraction `u`. -/
noncomputable def clip (t : Fin n) (u : ℝ) : ℝ := max 0 (min (u - cum b t) (b t))

/-- Positives among the top fraction `u`, when a value `x t` means outcome rate `x t`. -/
noncomputable def gain (u : ℝ) : ℝ := ∑ t, x t * clip b t u

/-- Outcome rate times average precision, ties broken at random. -/
noncomputable def apNum : ℝ := ∑ k : Fin n, ∫ u in (cum b k)..(cum b (k + 1)), x k * (gain x b u / u)

/-- Excess over a threshold. -/
noncomputable def excess (t : ℝ) : ℝ := ∑ s, b s * max (x s - t) 0

variable {x b}

@[simp] lemma cum_zero : cum b 0 = 0 := by simp [cum]

lemma cum_top : cum b n = ∑ t, b t := by simp [cum]

lemma cum_succ (k : Fin n) : cum b (k + 1) = cum b k + b k := by
  have hk : b k = ∑ t, if t = k then b t else 0 := by simp
  rw [cum, cum, hk, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Fin.ext_iff]
  rcases lt_trichotomy t.val k.val with h | h | h
  · simp [h, h.ne, Nat.lt_succ_of_lt h]
  · simp [h]
  · simp [h.ne', not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]

lemma cum_mono (hb : ∀ t, 0 ≤ b t) {i j : ℕ} (h : i ≤ j) : cum b i ≤ cum b j := by
  refine sum_le_sum fun t _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exact hb t
  · exact le_rfl

lemma cum_nonneg (hb : ∀ t, 0 ≤ b t) (i : ℕ) : 0 ≤ cum b i := by
  simpa using cum_mono hb (Nat.zero_le i)

/-- Every depth falls inside some value. -/
lemma exists_value (h1 : ∑ t, b t = 1) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1) :
    ∃ k : Fin n, cum b k ≤ u ∧ u ≤ cum b (k + 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h1
    · exact h
  have hex : ∃ k, k < n ∧ u ≤ cum b (k + 1) := ⟨n - 1, by omega, by
    rw [Nat.sub_add_cancel hn, cum_top, h1]; exact hu⟩
  classical
  obtain ⟨hk, hk1⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hk⟩, ?_, hk1⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · simp only [h, cum_zero]; exact h0
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    push Not at this
    have h2 := this (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h2
    exact h2.le

lemma clip_nonneg (t : Fin n) (u : ℝ) : 0 ≤ clip b t u := le_max_left _ _

lemma clip_le (hb : ∀ t, 0 ≤ b t) (t : Fin n) (u : ℝ) : clip b t u ≤ b t :=
  max_le (hb t) (min_le_right _ _)

lemma clip_eq (hb : ∀ t, 0 ≤ b t) (k t : Fin n) {u : ℝ} (h0 : cum b k ≤ u)
    (h1 : u ≤ cum b (k + 1)) :
    clip b t u = (if t.val < k.val then b t else 0) + if t = k then u - cum b k else 0 := by
  rcases lt_trichotomy t.val k.val with h | h | h
  · have h2 : cum b (t + 1) ≤ cum b k := cum_mono hb h
    rw [cum_succ] at h2
    have h3 : t ≠ k := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [clip, min_eq_right (by linarith), max_eq_right (hb t)]
    simp [h, h3]
  · have e : t = k := Fin.ext h
    subst e
    rw [cum_succ] at h1
    rw [clip, min_eq_left (by linarith), max_eq_right (by linarith)]
    simp
  · have h2 : cum b (k + 1) ≤ cum b t := cum_mono hb h
    have h3 : t ≠ k := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [clip, max_eq_left ((min_le_left _ _).trans (by linarith))]
    simp [h3, not_lt.mpr h.le]

lemma sum_clip (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1) :
    ∑ t, clip b t u = u := by
  obtain ⟨k, hk0, hk1⟩ := exists_value h1 h0 hu
  simp only [clip_eq hb k _ hk0 hk1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← cum]; ring

/-- Inside a value the gain curve is a straight line. -/
lemma gain_eq (hb : ∀ t, 0 ≤ b t) (k : Fin n) {u : ℝ} (h0 : cum b k ≤ u)
    (h1 : u ≤ cum b (k + 1)) :
    gain x b u = gain x b (cum b k) + x k * (u - cum b k) := by
  have hk : cum b k ≤ cum b (k + 1) := h0.trans h1
  simp only [gain, clip_eq hb k _ h0 h1, clip_eq hb k _ le_rfl hk, mul_add, sum_add_distrib,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, sub_self, add_zero]

lemma gain_nonneg (hx : ∀ t, 0 ≤ x t) (u : ℝ) : 0 ≤ gain x b u :=
  sum_nonneg fun t _ => mul_nonneg (hx t) (clip_nonneg t u)

lemma gain_le (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hx1 : ∀ t, x t ≤ 1) {u : ℝ}
    (h0 : 0 ≤ u) (hu : u ≤ 1) : gain x b u ≤ u := by
  calc gain x b u ≤ ∑ t, clip b t u :=
        sum_le_sum fun t _ => mul_le_of_le_one_left (clip_nonneg t u) (hx1 t)
    _ = u := sum_clip hb h1 h0 hu

lemma gain_top (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) : gain x b 1 = ∑ t, x t * b t := by
  refine sum_congr rfl fun t _ => ?_
  congr 1
  have h2 : cum b (t + 1) ≤ cum b n := cum_mono hb t.2
  rw [cum_top, h1, cum_succ] at h2
  rw [clip, min_eq_right (by linarith), max_eq_right (hb t)]

lemma continuous_gain : Continuous (gain x b) := by
  unfold gain clip; fun_prop

/-- **Variational bound**: the gain is at most `t u` plus the excess over any threshold `t`. -/
lemma gain_le_excess (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1)
    (t : ℝ) : gain x b u ≤ t * u + excess x b t := by
  have : t * u + excess x b t = ∑ s, (t * clip b s u + b s * max (x s - t) 0) := by
    rw [sum_add_distrib, ← mul_sum, sum_clip hb h1 h0 hu, excess]
  rw [this]
  refine sum_le_sum fun s _ => ?_
  have h2 := clip_nonneg (b := b) s u
  have h3 := clip_le hb s u
  rcases le_total (x s - t) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- It is attained at the value where the depth falls. -/
lemma gain_eq_excess (hx : StrictAnti x) (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (k : Fin n)
    {u : ℝ} (h0 : cum b k ≤ u) (hu : u ≤ cum b (k + 1)) :
    gain x b u = x k * u + excess x b (x k) := by
  have hu0 : 0 ≤ u := (cum_nonneg hb k).trans h0
  have hu1 : u ≤ 1 := hu.trans (by rw [← h1, ← cum_top]; exact cum_mono hb k.2)
  have : x k * u + excess x b (x k) =
      ∑ s, (x k * clip b s u + b s * max (x s - x k) 0) := by
    rw [sum_add_distrib, ← mul_sum, sum_clip hb h1 hu0 hu1, excess]
  rw [this]
  refine sum_congr rfl fun s _ => ?_
  rw [clip_eq hb k s h0 hu]
  rcases lt_trichotomy s k with h | h | h
  · have := hx h
    rw [max_eq_left (by linarith)]
    simp [Fin.lt_def.mp h, h.ne]; ring
  · subst h; simp
  · have := hx h
    rw [max_eq_right (by linarith)]
    simp [h.ne', not_lt.mpr (Fin.le_def.mp h.le)]

lemma sq_integrable (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hx : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    IntervalIntegrable (fun u => (gain x b u / u) ^ 2) volume c d := by
  have hm : Measurable fun u => (gain x b u / u) ^ 2 :=
    (continuous_gain.measurable.div measurable_id).pow_const 2
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
  rw [Set.uIoc_of_le hcd] at hu
  have hu0 : 0 < u := lt_of_le_of_lt hc hu.1
  have h2 : gain x b u / u ≤ 1 := by
    rw [div_le_one hu0]; exact gain_le hb h1 hx1 hu0.le (hu.2.trans hd)
  have h3 : 0 ≤ gain x b u / u := div_nonneg (gain_nonneg hx u) hu0.le
  show ‖(gain x b u / u) ^ 2‖ ≤ 1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ h3 h2

lemma mul_integrable (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hx : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (k : Fin n) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    IntervalIntegrable (fun u => x k * (gain x b u / u)) volume c d := by
  have hm : Measurable fun u => x k * (gain x b u / u) :=
    (continuous_gain.measurable.div measurable_id).const_mul _
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
  rw [Set.uIoc_of_le hcd] at hu
  have hu0 : 0 < u := lt_of_le_of_lt hc hu.1
  have h2 : gain x b u / u ≤ 1 := by
    rw [div_le_one hu0]; exact gain_le hb h1 hx1 hu0.le (hu.2.trans hd)
  have h3 : 0 ≤ gain x b u / u := div_nonneg (gain_nonneg hx u) hu0.le
  show ‖x k * (gain x b u / u)‖ ≤ 1
  rw [Real.norm_of_nonneg (mul_nonneg (hx k) h3)]
  nlinarith [hx1 k, hx k]

/-- An antiderivative of the difference of the two integrands. -/
noncomputable def anti (x b : Fin n → ℝ) (u : ℝ) : ℝ := gain x b u ^ 2 / (2 * u)

lemma anti_continuous (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hx : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (k : Fin n) :
    ContinuousOn (anti x b) (Set.Icc (cum b k) (cum b (k + 1))) := by
  rcases (cum_nonneg hb (k:ℕ)).eq_or_lt with h | h
  · have hg0 : gain x b (cum b k) = 0 := by
      rw [← h]
      exact le_antisymm (gain_le hb h1 hx1 le_rfl zero_le_one) (gain_nonneg hx 0)
    have : Set.EqOn (anti x b) (fun u => x k ^ 2 * u / 2) (Set.Icc (cum b k) (cum b (k + 1))) :=
      fun u hu => by
        show gain x b u ^ 2 / (2 * u) = x k ^ 2 * u / 2
        rw [gain_eq hb k hu.1 hu.2, hg0, ← h]
        by_cases hu0 : u = 0
        · simp [hu0]
        · field_simp; ring
    exact (by fun_prop : Continuous fun u : ℝ => x k ^ 2 * u / 2).continuousOn.congr this
  · show ContinuousOn (fun u => gain x b u ^ 2 / (2 * u)) _
    have c1 : ContinuousOn (fun u => gain x b u ^ 2) (Set.Icc (cum b k) (cum b (k + 1))) :=
      (continuous_gain.pow 2).continuousOn
    have c2 : ContinuousOn (fun u : ℝ => 2 * u) (Set.Icc (cum b k) (cum b (k + 1))) := by fun_prop
    refine c1.div c2 fun u hu => ?_
    have : 0 < u := h.trans_le hu.1
    exact (mul_pos two_pos this).ne'

lemma anti_deriv (hb : ∀ t, 0 ≤ b t) (k : Fin n) {u : ℝ}
    (hu : u ∈ Set.Ioo (cum b k) (cum b (k + 1))) :
    HasDerivAt (anti x b) (x k * (gain x b u / u) - (gain x b u / u) ^ 2 / 2) u := by
  have hu0 : 0 < u := lt_of_le_of_lt (cum_nonneg hb k) hu.1
  have hlin : HasDerivAt (fun u => gain x b (cum b k) + x k * (u - cum b k)) (x k) u := by
    simpa using ((((hasDerivAt_id u).sub_const (cum b k)).const_mul (x k)).const_add
      (gain x b (cum b k)))
  have hg : HasDerivAt (gain x b) (x k) u := hlin.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv =>
      gain_eq hb k hv.1.le hv.2.le)
  have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2:ℝ)
  have h3 := (hg.pow 2).div h2 (mul_pos two_pos hu0).ne'
  have e : x k * (gain x b u / u) - (gain x b u / u) ^ 2 / 2 =
      ((2:ℕ) * gain x b u ^ (2 - 1) * x k * (2 * u) - gain x b u ^ 2 * 2) / (2 * u) ^ 2 := by
    generalize gain x b u = g
    norm_num
    field_simp
  rw [e]
  exact h3

lemma piece (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hx : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (k : Fin n) (hc : cum b (k + 1) ≤ 1) :
    ∫ u in (cum b k)..(cum b (k + 1)), x k * (gain x b u / u) =
      anti x b (cum b (k + 1)) - anti x b (cum b k) +
        (∫ u in (cum b k)..(cum b (k + 1)), (gain x b u / u) ^ 2) / 2 := by
  have hle : cum b k ≤ cum b (k + 1) := cum_mono hb (Nat.le_succ _)
  have hk0 := cum_nonneg hb (k:ℕ)
  have hI := sq_integrable hb h1 hx hx1 hk0 hle hc
  have hI2 := mul_integrable hb h1 hx hx1 k hk0 hle hc
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (anti_continuous hb h1 hx hx1 k) (fun u hu => anti_deriv hb k hu) (hI2.sub (hI.div_const 2))
  rw [intervalIntegral.integral_sub hI2 (hI.div_const 2),
    intervalIntegral.integral_div] at hF
  linarith

/-- **Average precision is half the outcome rate plus a multiple of the mean squared
precision**: in the scale of `apNum`, `p² / 2 + (1/2) ∫ (gain u / u)² du`. -/
theorem apNum_eq (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hx : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) :
    apNum x b = (∑ t, x t * b t) ^ 2 / 2 + (∫ u in (0:ℝ)..1, (gain x b u / u) ^ 2) / 2 := by
  have hc1 : ∀ k : Fin n, cum b (k + 1) ≤ 1 := fun k => by
    rw [← h1, ← cum_top]; exact cum_mono hb k.2
  rw [apNum, sum_congr rfl fun k _ => piece hb h1 hx hx1 k (hc1 k), sum_add_distrib, ← sum_div]
  have e1 : ∑ k : Fin n, (anti x b (cum b (k + 1)) - anti x b (cum b k)) = anti x b 1 - anti x b 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => anti x b (cum b (k + 1)) - anti x b (cum b k)) n,
      sum_range_sub (fun k => anti x b (cum b k)), cum_top, h1, cum_zero]
  have e2 : ∑ k : Fin n, ∫ u in (cum b k)..(cum b (k + 1)), (gain x b u / u) ^ 2 =
      ∫ u in (0:ℝ)..1, (gain x b u / u) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => ∫ u in (cum b k)..(cum b (k + 1)), (gain x b u / u) ^ 2) n,
      intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
        sq_integrable hb h1 hx hx1 (cum_nonneg hb k) (cum_mono hb (Nat.le_succ k))
          (hc1 ⟨k, hk⟩), cum_top, h1, cum_zero]
  rw [e1, e2]
  simp only [anti, gain_top hb h1]
  simp

end curve

end BlendAudit
