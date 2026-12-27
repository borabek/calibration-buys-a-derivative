import Mathlib

/-!
# Midpoints of cells on a curve of steps

`e x` stands for the step at the place `x`. Only inner products of increments matter: they are the signed length of the overlap of the two intervals. A place `x t` moves monotonically with the
group `t`. The cells of a lattice of width `l` are replaced by their midpoints. The error on an interval of `n` cells has squared norm at most `X (n l) l ^ 2 / 12`, if `x` has Lipschitz constant `X`
and the weights are at most one.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace BlendAudit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Increments of `e` behave like indicators of intervals in `[0, 1]`. -/
def Steps (e : ℝ → E) : Prop := ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ a' ∈ Icc (0:ℝ) 1, ∀ b' ∈ Icc (0:ℝ) 1, ⟪e a - e b, e a' - e b'⟫ = max a b' + max b a' - max a a' - max b b'

lemma Steps.flip {e : ℝ → E} (h : Steps e) : Steps fun x => e (1 - x) := fun a ha b hb a' ha' b' hb' => by
  have f : ∀ x ∈ Icc (0:ℝ) 1, 1 - x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have m : ∀ x y : ℝ, max (1 - x) (1 - y) = 1 - (x + y - max x y) := fun x y => by
    rcases le_total x y with k | k
    · rw [max_eq_left (by linarith), max_eq_right k]; ring
    · rw [max_eq_right (by linarith), max_eq_left k]; ring
  simp only; rw [h _ (f a ha) _ (f b hb) _ (f a' ha') _ (f b' hb')]; simp only [m]; ring

lemma Steps.dist {e : ℝ → E} (h : Steps e) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : ‖e a - e b‖ ^ 2 = |a - b| := by
  rw [← real_inner_self_eq_norm_sq, h a ha b hb a ha b hb]
  rcases le_total a b with k | k
  · rw [abs_of_nonpos (by linarith), max_eq_right k, max_eq_left k, max_self, max_self]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left k, max_eq_right k, max_self, max_self]; ring

/-- Increments over ordered intervals are orthogonal. -/
lemma Steps.apart {e : ℝ → E} (h : Steps e) {a b a' b' : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (ha' : a' ∈ Icc (0:ℝ) 1) (hb' : b' ∈ Icc (0:ℝ) 1) (h1 : a ≤ a') (h2 : a ≤ b') (h3 : b ≤ a') (h4 : b ≤ b') :
    ⟪e a - e b, e a' - e b'⟫ = 0 := by
  rw [h a ha b hb a' ha' b' hb', max_eq_right h1, max_eq_right h2, max_eq_right h3, max_eq_right h4]; ring

/-- The midpoint of the cell of `t`, for cells of width `l` with corner `a + θ l`. -/
noncomputable def mids (a l θ t : ℝ) : ℝ := a + l * (⌊(t - a) / l - θ⌋ + θ + 1 / 2)

variable {a l θ : ℝ}

lemma mids_eq (l0 : 0 < l) (t : ℝ) : mids a l θ t = t + l * (1 / 2 - Int.fract ((t - a) / l - θ)) := by
  rw [mids, Int.fract]; field_simp; ring

lemma mids_near (l0 : 0 < l) (t : ℝ) : |mids a l θ t - t| ≤ l / 2 := by
  have h0 := Int.fract_nonneg ((t - a) / l - θ); have h1 := (Int.fract_lt_one ((t - a) / l - θ)).le
  rw [mids_eq l0, add_sub_cancel_left, abs_mul, abs_of_pos l0]
  have : |1 / 2 - Int.fract ((t - a) / l - θ)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  nlinarith

lemma mids_meas : Measurable (mids a l θ) := by unfold mids; fun_prop

/-- Different cells are ordered. -/
lemma mids_order (l0 : 0 < l) {t t' : ℝ} (h : mids a l θ t < mids a l θ t') : t ≤ mids a l θ t + l / 2 ∧ mids a l θ t + l / 2 ≤ mids a l θ t' - l / 2 ∧ mids a l θ t' - l / 2 ≤ t' := by
  have c1 := abs_le.1 (mids_near (a := a) (θ := θ) l0 t); have c2 := abs_le.1 (mids_near (a := a) (θ := θ) l0 t')
  refine ⟨by linarith, ?_, by linarith⟩
  have f : ⌊(t - a) / l - θ⌋ < ⌊(t' - a) / l - θ⌋ := by
    by_contra k; push Not at k
    have : (⌊(t' - a) / l - θ⌋ : ℝ) ≤ ⌊(t - a) / l - θ⌋ := by exact_mod_cast k
    have : mids a l θ t' ≤ mids a l θ t := by unfold mids; gcongr
    linarith
  have f' : (⌊(t - a) / l - θ⌋ : ℝ) + 1 ≤ ⌊(t' - a) / l - θ⌋ := by exact_mod_cast f
  unfold mids; nlinarith

/-- One half of a cell. -/
noncomputable def halfCell (l ρ t t' : ℝ) : ℝ := if t ≤ ρ then (Icc (ρ - l / 2) ρ).indicator (fun s => min (ρ - t) (ρ - s)) t' else (Icc ρ (ρ + l / 2)).indicator (fun s => min (t - ρ) (s - ρ)) t'

/-- **Orthogonal errors.** -/
lemma mids_inner {e : ℝ → E} (h : Steps e) {x : ℝ → ℝ} {X : ℝ} (mono : Monotone x) (hx : ∀ t, x t ∈ Icc (0:ℝ) 1) (lip : ∀ s t, s ≤ t → x t - x s ≤ X * (t - s)) (l0 : 0 < l) (t t' : ℝ) :
    0 ≤ ⟪e (x (mids a l θ t)) - e (x t), e (x (mids a l θ t')) - e (x t')⟫ ∧ ⟪e (x (mids a l θ t)) - e (x t), e (x (mids a l θ t')) - e (x t')⟫ ≤ X * halfCell l (mids a l θ t) t t' := by
  have X0 : 0 ≤ X := by have := lip 0 1 zero_le_one; have := mono (zero_le_one' ℝ); linarith
  set ρ := mids a l θ t with hρ
  set ρ' := mids a l θ t' with hρ'
  have n1 := abs_le.1 (mids_near (a := a) (θ := θ) l0 t); have n2 := abs_le.1 (mids_near (a := a) (θ := θ) l0 t')
  rw [← hρ] at n1; rw [← hρ'] at n2
  have H0 : 0 ≤ halfCell l ρ t t' := by
    unfold halfCell; split_ifs with c
    · exact indicator_nonneg (fun s hs => le_min (by linarith) (by linarith [hs.2])) _
    · exact indicator_nonneg (fun s hs => le_min (by push Not at c; linarith) (by linarith [hs.1])) _
  have zero : ⟪e (x ρ) - e (x t), e (x ρ') - e (x t')⟫ = 0 → 0 ≤ ⟪e (x ρ) - e (x t), e (x ρ') - e (x t')⟫ ∧ ⟪e (x ρ) - e (x t), e (x ρ') - e (x t')⟫ ≤ X * halfCell l ρ t t' := fun z => by
    rw [z]; exact ⟨le_rfl, by positivity⟩
  rcases lt_trichotomy ρ ρ' with c | c | c
  · obtain ⟨o1, o2, o3⟩ := mids_order l0 c
    exact zero (h.apart (hx _) (hx _) (hx _) (hx _) (mono (by linarith)) (mono (by linarith)) (mono (by linarith)) (mono (by linarith)))
  · rw [← c] at n2 zero ⊢
    rcases le_total t ρ with p | p <;> rcases le_total t' ρ with p' | p'
    · have v : ⟪e (x ρ) - e (x t), e (x ρ) - e (x t')⟫ = x ρ - x (max t t') := by
        rw [h _ (hx _) _ (hx _) _ (hx _) _ (hx _), max_eq_left (mono p'), max_eq_right (mono p), max_self, mono.map_max]; ring
      have m : max t t' ≤ ρ := max_le p p'
      rw [v]; refine ⟨by linarith [mono m], (lip _ _ m).trans_eq ?_⟩
      rw [halfCell, ite_eq_left p, indicator_of_mem (show t' ∈ Icc (ρ - l / 2) ρ from ⟨by linarith, p'⟩), min_sub_sub_left]
    · refine zero ?_
      rw [real_inner_comm, ← neg_sub (e (x t')), inner_neg_left, ← neg_sub (e (x t)), inner_neg_right, neg_neg, real_inner_comm]
      exact h.apart (hx _) (hx _) (hx _) (hx _) (mono (p.trans p')) (mono p) (mono p') le_rfl
    · refine zero ?_
      rw [real_inner_comm]
      exact h.apart (hx _) (hx _) (hx _) (hx _) le_rfl (mono p) (mono p') (mono (p'.trans p))
    · have v : ⟪e (x ρ) - e (x t), e (x ρ) - e (x t')⟫ = x (min t t') - x ρ := by
        rw [h _ (hx _) _ (hx _) _ (hx _) _ (hx _), max_eq_right (mono p'), max_eq_left (mono p), max_self, mono.map_min]
        linarith [min_add_max (x t) (x t')]
      have m : ρ ≤ min t t' := le_min p p'
      rw [v]; refine ⟨by linarith [mono m], (lip _ _ m).trans_eq ?_⟩
      rcases eq_or_lt_of_le p with q | q
      · have : min t t' = ρ := le_antisymm ((min_le_left _ _).trans q.ge) m
        rw [this, halfCell, ite_eq_left q.ge]
        by_cases k : t' ∈ Icc (ρ - l / 2) ρ
        · rw [indicator_of_mem k, ← q, le_antisymm k.2 p']; simp
        · rw [indicator_of_notMem k]; simp
      · rw [halfCell, ite_eq_right (not_le.2 q), indicator_of_mem (show t' ∈ Icc ρ (ρ + l / 2) from ⟨p', by linarith⟩), min_sub_sub_right]
  · obtain ⟨o1, o2, o3⟩ := mids_order l0 c
    refine zero ?_
    rw [real_inner_comm]
    exact h.apart (hx _) (hx _) (hx _) (hx _) (mono (by linarith)) (mono (by linarith)) (mono (by linarith)) (mono (by linarith))

lemma min_integral {D m : ℝ} (d0 : 0 ≤ D) (dm : D ≤ m) : ∫ u in (0:ℝ)..m, min D u = D * m - D ^ 2 / 2 := by
  have c : Continuous fun u : ℝ => min D u := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 D) (c.intervalIntegrable D m)]
  have e1 : ∫ u in (0:ℝ)..D, min D u = ∫ u in (0:ℝ)..D, u := intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le d0] at hu; exact min_eq_right hu.2
  have e2 : ∫ u in D..m, min D u = ∫ _u in D..m, D := intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le dm] at hu; exact min_eq_left hu.1
  rw [e1, e2, integral_id, intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

/-- The integral over one half of a cell. -/
lemma halfCell_integral (l0 : 0 < l) {ρ t : ℝ} (near : |ρ - t| ≤ l / 2) : Integrable (halfCell l ρ t) ∧ ∫ s, halfCell l ρ t s = |ρ - t| * (l / 2) - |ρ - t| ^ 2 / 2 := by
  by_cases c : t ≤ ρ
  · have e : halfCell l ρ t = (Icc (ρ - l / 2) ρ).indicator fun s => min (ρ - t) (ρ - s) := by ext s; simp only [halfCell, ite_eq_left c]
    have k : Continuous fun s : ℝ => min (ρ - t) (ρ - s) := by fun_prop
    rw [abs_of_nonneg (by linarith)] at near ⊢
    refine ⟨by rw [e]; exact (k.integrableOn_Icc).integrable_indicator measurableSet_Icc, ?_⟩
    rw [e, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left (fun u => min (ρ - t) u) ρ, sub_self, sub_sub_cancel]
    exact min_integral (by linarith) near
  · have e : halfCell l ρ t = (Icc ρ (ρ + l / 2)).indicator fun s => min (t - ρ) (s - ρ) := by ext s; simp only [halfCell, ite_eq_right c]
    have k : Continuous fun s : ℝ => min (t - ρ) (s - ρ) := by fun_prop
    push Not at c
    rw [abs_of_neg (by linarith), neg_sub] at near ⊢
    refine ⟨by rw [e]; exact (k.integrableOn_Icc).integrable_indicator measurableSet_Icc, ?_⟩
    rw [e, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right (fun u => min (t - ρ) u) ρ, sub_self, add_sub_cancel_left]
    exact min_integral (by linarith) near

/-- One period of the sawStep. -/
lemma saw_period (l : ℝ) : ∫ y in (0:ℝ)..1, l ^ 2 * (|1 / 2 - Int.fract y| / 2 - (1 / 2 - Int.fract y) ^ 2 / 2) = l ^ 2 / 12 := by
  have c : ∫ y in (0:ℝ)..1, l ^ 2 * (|1 / 2 - Int.fract y| / 2 - (1 / 2 - Int.fract y) ^ 2 / 2) = ∫ y in (0:ℝ)..1, l ^ 2 * (|1 / 2 - y| / 2 - (1 / 2 - y) ^ 2 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun y hy => by simp only [Int.fract_eq_self.2 hy]
  have k : Continuous fun y : ℝ => l ^ 2 * (|1 / 2 - y| / 2 - (1 / 2 - y) ^ 2 / 2) := by fun_prop
  rw [c, ← intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable 0 (1 / 2)) (k.intervalIntegrable (1 / 2) 1)]
  have e1 : ∫ y in (0:ℝ)..(1 / 2), l ^ 2 * (|1 / 2 - y| / 2 - (1 / 2 - y) ^ 2 / 2) = ∫ y in (0:ℝ)..(1 / 2), l ^ 2 * (1 / 8 - y ^ 2 / 2) := intervalIntegral.integral_congr fun y hy => by
    rw [uIcc_of_le (by norm_num)] at hy; rw [abs_of_nonneg (by linarith [hy.2])]; ring
  have e2 : ∫ y in (1 / 2 : ℝ)..1, l ^ 2 * (|1 / 2 - y| / 2 - (1 / 2 - y) ^ 2 / 2) = ∫ y in (1 / 2 : ℝ)..1, l ^ 2 * (-3 / 8 + y - y ^ 2 / 2) := intervalIntegral.integral_congr fun y hy => by
    rw [uIcc_of_le (by norm_num)] at hy; rw [abs_of_nonpos (by linarith [hy.1])]; ring
  have p1 : ∫ y in (0:ℝ)..(1 / 2), (1 / 8 - y ^ 2 / 2) = 1 / 24 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => y / 8 - y ^ 3 / 6) (fun y _ => by
      exact (((hasDerivAt_id y).div_const 8).sub ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv (by norm_num; ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num
  have p2 : ∫ y in (1 / 2 : ℝ)..1, (-3 / 8 + y - y ^ 2 / 2) = 1 / 24 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => y * (-3 / 8) + y ^ 2 / 2 - y ^ 3 / 6) (fun y _ => by
      exact ((((hasDerivAt_id y).mul_const (-3 / 8)).add ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv (by norm_num; ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, p1, p2]; ring

lemma bounded_interval {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (s t : ℝ) : IntervalIntegrable f volume s t := by
  constructor <;> exact Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hf (Filter.Eventually.of_forall hM)

/-- The sawStep. -/
noncomputable def sawStep (y : ℝ) : ℝ := |1 / 2 - Int.fract y| / 2 - (1 / 2 - Int.fract y) ^ 2 / 2

lemma saw_per : Function.Periodic sawStep 1 := fun y => by simp only [sawStep, Int.fract_add_one]

lemma saw_int (s t : ℝ) : IntervalIntegrable sawStep volume s t := by
  refine bounded_interval (by unfold sawStep; fun_prop : Measurable sawStep).aestronglyMeasurable (M := 1) (fun y => ?_) s t
  have h0 := Int.fract_nonneg y; have h1 := (Int.fract_lt_one y).le
  have b : |1 / 2 - Int.fract y| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have b0 := abs_nonneg (1 / 2 - Int.fract y)
  rw [sawStep, ← sq_abs (1 / 2 - Int.fract y), Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

/-- The mean over the cells. -/
lemma saw_integral (l0 : 0 < l) (n : ℕ) : ∫ t in a..(a + n * l), (|mids a l θ t - t| * (l / 2) - |mids a l θ t - t| ^ 2 / 2) = n * l * l ^ 2 / 12 := by
  have e : ∀ t, |mids a l θ t - t| * (l / 2) - |mids a l θ t - t| ^ 2 / 2 = l ^ 2 * sawStep (t / l - (a / l + θ)) := fun t => by
    rw [mids_eq l0, add_sub_cancel_left, abs_mul, abs_of_pos l0, mul_pow, sq_abs, show t / l - (a / l + θ) = (t - a) / l - θ by ring, sawStep]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div_sub sawStep l0.ne', show (a + n * l) / l - (a / l + θ) = (a / l - (a / l + θ)) + (n:ℤ) • (1:ℝ) by simp; field_simp; ring,
    saw_per.intervalIntegral_add_zsmul_eq n _ saw_int, saw_per.intervalIntegral_add_eq (a / l - (a / l + θ)) 0, zero_add]
  have := saw_period 1
  simp only [one_pow, one_mul] at this
  change l ^ 2 * l • (n:ℤ) • ∫ y in (0:ℝ)..1, (|1 / 2 - Int.fract y| / 2 - (1 / 2 - Int.fract y) ^ 2 / 2) = _
  rw [this, zsmul_eq_mul, smul_eq_mul]; push_cast; ring

variable [CompleteSpace E]

/-- **The error of the midpoints** on `n` cells, for one monotone place. -/
theorem strand_error {e : ℝ → E} (h : Steps e) {x : ℝ → ℝ} {X : ℝ} (mono : Monotone x) (hx : ∀ t, x t ∈ Icc (0:ℝ) 1) (lip : ∀ s t, s ≤ t → x t - x s ≤ X * (t - s)) (l0 : 0 < l) (n : ℕ) {c : ℝ → ℝ} {B : ℝ}
    (mc : Measurable c) (hc : ∀ t, |c t| ≤ B) :
    ‖∫ t in a..(a + n * l), c t • (e (x (mids a l θ t)) - e (x t))‖ ^ 2 ≤ B ^ 2 * (X * (n * l * l ^ 2 / 12)) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hc 0)
  have X0 : 0 ≤ X := by have := lip 0 1 zero_le_one; have := mono (zero_le_one' ℝ); linarith
  have ab : a ≤ a + n * l := by have : 0 ≤ (n:ℝ) * l := by positivity
                                linarith
  have cx : Continuous x := by
    refine (LipschitzWith.of_dist_le_mul (K := X.toNNReal) fun s t => ?_).continuous
    rw [Real.coe_toNNReal X X0, Real.dist_eq, Real.dist_eq]
    rcases le_total s t with k | k
    · rw [abs_of_nonpos (by linarith [mono k]), abs_of_nonpos (by linarith)]; linarith [lip s t k]
    · rw [abs_of_nonneg (by linarith [mono k]), abs_of_nonneg (by linarith)]; linarith [lip t s k]
  have cγ : Continuous fun t => e (x t) := by
    rw [continuous_iff_continuousAt]; intro t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have : ∀ s, ‖e (x s) - e (x t)‖ = √|x s - x t| := fun s => by rw [← h.dist (hx s) (hx t), Real.sqrt_sq (norm_nonneg _)]
    simp only [this]
    have k : Continuous fun s => √|x s - x t| := by fun_prop
    simpa using k.tendsto t
  let g : ℝ → E := fun t => e (x (mids a l θ t)) - e (x t)
  have mg : ∀ μ : Measure ℝ, AEStronglyMeasurable g μ := fun μ => (cγ.comp_aestronglyMeasurable mids_meas.aestronglyMeasurable).sub cγ.aestronglyMeasurable
  have bg : ∀ t, ‖g t‖ ≤ 1 := fun t => by
    have := h.dist (hx (mids a l θ t)) (hx t)
    have b : |x (mids a l θ t) - x t| ≤ 1 := by have a1 := hx (mids a l θ t); have a2 := hx t; rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact le_of_sq_le_sq (by simp only [g]; rw [this]; linarith) zero_le_one
  have ig : IntegrableOn (fun t => c t • g t) (Ioc a (a + n * l)) := Measure.integrableOn_of_bounded (M := B) (measure_Ioc_lt_top).ne (mc.aestronglyMeasurable.smul (mg _)) (Filter.Eventually.of_forall fun t => by
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (hc t) (bg t) (norm_nonneg _) B0).trans_eq (mul_one _))
  rw [intervalIntegral.integral_of_le ab]
  set V := ∫ t in Ioc a (a + n * l), c t • g t with hV
  have part : ∀ t, |⟪g t, V⟫| ≤ B * (X * (|mids a l θ t - t| * (l / 2) - |mids a l θ t - t| ^ 2 / 2)) := fun t => by
    obtain ⟨i1, i2⟩ := halfCell_integral l0 (mids_near (a := a) (θ := θ) l0 t)
    rw [hV, ← integral_inner ig, ← i2, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((i1.const_mul X).const_mul B).integrableOn (Filter.Eventually.of_forall fun s => ?_)).trans ?_
    · obtain ⟨p1, p2⟩ := mids_inner (a := a) (θ := θ) h mono hx lip l0 t s
      rw [real_inner_smul_right, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg p1]
      exact mul_le_mul (hc s) p2 p1 B0
    · refine setIntegral_le_integral ((i1.const_mul X).const_mul B) (Filter.Eventually.of_forall fun s => ?_)
      have := mids_inner (a := a) (θ := θ) h mono hx lip l0 t s
      exact mul_nonneg B0 (this.1.trans this.2)
  have cont : IntervalIntegrable (fun t => |mids a l θ t - t| * (l / 2) - |mids a l θ t - t| ^ 2 / 2) volume a (a + n * l) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]
    have mm := mids_meas (a := a) (l := l) (θ := θ)
    refine Measure.integrableOn_of_bounded (M := l ^ 2) (measure_Ioc_lt_top).ne (by fun_prop : Measurable _).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have := mids_near (a := a) (θ := θ) l0 t; have := abs_nonneg (mids a l θ t - t)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  rw [← real_inner_self_eq_norm_sq, ← saw_integral (θ := θ) l0 n]
  nth_rw 1 [hV]
  rw [real_inner_comm, ← integral_inner ig, intervalIntegral.integral_of_le ab, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab] at cont
  refine integral_mono (ig.const_inner V) ((cont.const_mul X).const_mul (B ^ 2)) fun t => ?_
  · simp only
    rw [real_inner_smul_right, real_inner_comm]
    calc _ ≤ |c t| * |⟪g t, V⟫| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ B * (B * (X * (|mids a l θ t - t| * (l / 2) - |mids a l θ t - t| ^ 2 / 2))) := mul_le_mul (hc t) (part t) (abs_nonneg _) B0
      _ = _ := by ring

end BlendAudit
