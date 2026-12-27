import BlendAudit.StepCurve

/-!
# One block of a curve of laws

The law of the group `t` is a sum of steps with places `x j t` and heights `q j t`. In a block the groups of every cell are replaced by the midpoint of the cell. The size of the error comes from the
steps. A good shift of the cells makes the inner product with any given vector small, so the errors of many blocks add up like orthogonal vectors.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace BlendAudit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The mean over the shifts -/

lemma root_continuous {γ : ℝ → E} {C : ℝ} (h : ∀ s t, ‖γ s - γ t‖ ≤ C * √|s - t|) : Continuous γ := by
  rw [continuous_iff_continuousAt]; intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have k : Continuous fun s => C * √|s - t| := by fun_prop
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => h s t) (by simpa using k.tendsto t)

/-- Opposite shifts of a function nearly cancel. -/
lemma shift_pair {φ : ℝ → ℝ} {D : ℝ} (h : ∀ s t, ‖φ s - φ t‖ ≤ D * √|s - t|) (D0 : 0 ≤ D) {l u : ℝ} (hu : |u| ≤ l / 2) (a b : ℝ) :
    |(∫ t in a..b, (φ (t + u) - φ t)) + ∫ t in a..b, (φ (t - u) - φ t)| ≤ D * √l * l := by
  have cφ := root_continuous h
  have l0 : 0 ≤ l := by have := abs_nonneg u; linarith
  let ψ : ℝ → ℝ := fun t => φ (t + u) - φ t
  have cψ : Continuous ψ := by simp only [ψ]; fun_prop
  have i : ∀ s t, IntervalIntegrable ψ volume s t := fun s t => cψ.intervalIntegrable s t
  have bψ : ∀ t, ‖ψ t‖ ≤ D * √l := fun t => (h _ _).trans (by rw [add_sub_cancel_left]; gcongr; linarith)
  have e : ∫ t in a..b, (φ (t - u) - φ t) = -∫ t in (a - u)..(b - u), ψ t := by
    rw [← intervalIntegral.integral_comp_sub_right ψ u, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by simp only [ψ, sub_add_cancel]; ring
  have n1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b - u) (b := b) (f := ψ) fun t _ => bψ t
  have n2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a - u) (b := a) (f := ψ) fun t _ => bψ t
  rw [sub_sub_cancel] at n1 n2
  have s : (∫ t in a..b, ψ t) - ∫ t in (a - u)..(b - u), ψ t = (∫ t in (b - u)..b, ψ t) - ∫ t in (a - u)..a, ψ t := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (i (a - u) (b - u)) (i (b - u) b)
    have a2 := intervalIntegral.integral_add_adjacent_intervals (i (a - u) a) (i a b)
    linarith
  rw [e, ← sub_eq_add_neg]
  change |(∫ t in a..b, ψ t) - ∫ t in (a - u)..(b - u), ψ t| ≤ _
  rw [s]
  have p : 0 ≤ D * √l := by positivity
  calc _ ≤ D * √l * |u| + D * √l * |u| := (abs_sub _ _).trans (add_le_add n1 n2)
    _ ≤ _ := by nlinarith

/-- **A good shift** for a real function. -/
lemma good_shift_real {φ : ℝ → ℝ} {D : ℝ} (h : ∀ s t, ‖φ s - φ t‖ ≤ D * √|s - t|) (D0 : 0 ≤ D) {a b l : ℝ} (ab : a ≤ b) (l0 : 0 < l) :
    ∃ θ ∈ Icc (0:ℝ) 1, ∫ t in a..b, (φ (mids a l θ t) - φ t) ≤ D * √l * l := by
  have cφ := root_continuous h
  have mφ := cφ.measurable
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have near : ∀ θ t, ‖φ (mids a l θ t) - φ t‖ ≤ D * √l := fun θ t => (h _ _).trans (by gcongr; exact (mids_near l0 t).trans (by linarith))
  have jm : Measurable fun p : ℝ × ℝ => φ (mids a l p.1 p.2) - φ p.2 := by unfold mids; fun_prop
  have i1 : Integrable (Function.uncurry fun θ t => φ (mids a l θ t) - φ t) (μ.prod ν) := Integrable.of_bound jm.aestronglyMeasurable (D * √l) (Filter.Eventually.of_forall fun p => near _ _)
  let G : ℝ → ℝ → ℝ := fun t u => φ (t + l * (1 / 2 - u)) - φ t
  have jG : Measurable fun p : ℝ × ℝ => G p.1 p.2 := by simp only [G]; fun_prop
  have bG : ∀ t, ∀ u ∈ Ioc (0:ℝ) 1, ‖G t u‖ ≤ D * √l := fun t u hu => (h _ _).trans (by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos l0]; gcongr
    have : |1 / 2 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    nlinarith)
  have inr : ∀ t, ∫ θ in Ioc (0:ℝ) 1, (φ (mids a l θ t) - φ t) = ∫ u in Ioc (0:ℝ) 1, G t u := fun t => by
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have per : Function.Periodic (fun u => G t (Int.fract u)) 1 := fun u => by simp only [Int.fract_add_one]
    have e : ∀ θ, φ (mids a l θ t) - φ t = G t (Int.fract ((t - a) / l - θ)) := fun θ => by rw [mids_eq l0]
    simp only [e]
    rw [intervalIntegral.integral_comp_sub_left (fun u => G t (Int.fract u)) ((t - a) / l), sub_zero]
    have := per.intervalIntegral_add_eq ((t - a) / l - 1) 0
    rw [sub_add_cancel, zero_add] at this
    rw [this, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun u hu => by simp only [Int.fract_eq_self.2 hu]
  have i2 : Integrable (Function.uncurry G) (ν.prod μ) := by
    refine Integrable.of_bound jG.aestronglyMeasurable (D * √l) ?_
    have : ν.prod μ = ((volume : Measure ℝ).prod volume).restrict (Ioc a b ×ˢ Ioc 0 1) := Measure.prod_restrict _ _
    rw [this]; exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (Filter.Eventually.of_forall fun p hp => bG p.1 p.2 hp.2)
  let g : ℝ → ℝ := fun u => ∫ t in a..b, (φ (t + l * (1 / 2 - u)) - φ t)
  have ig : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have := i2.integral_prod_right
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [g]; rw [intervalIntegral.integral_of_le ab]; rfl
  have tot : ∫ θ in Ioc (0:ℝ) 1, ∫ t in Ioc a b, (φ (mids a l θ t) - φ t) = ∫ u in (0:ℝ)..1, g u := by
    rw [integral_integral_swap i1]
    rw [integral_congr_ae (Filter.Eventually.of_forall inr)]
    rw [integral_integral_swap i2, intervalIntegral.integral_of_le zero_le_one]
    simp only [g]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => by simp only; rw [intervalIntegral.integral_of_le ab])
  have twice : 2 * ∫ u in (0:ℝ)..1, g u = ∫ u in (0:ℝ)..1, (g u + g (1 - u)) := by
    have r : ∫ u in (0:ℝ)..1, g (1 - u) = ∫ u in (0:ℝ)..1, g u := by rw [intervalIntegral.integral_comp_sub_left g 1]; norm_num
    have ig' : IntervalIntegrable (fun u => g (1 - u)) volume 0 1 := by simpa using (ig.comp_sub_left 1).symm
    rw [intervalIntegral.integral_add ig ig', r]; ring
  have small : |2 * ∫ u in (0:ℝ)..1, g u| ≤ D * √l * l := by
    rw [twice]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun u => g u + g (1 - u)) (C := D * √l * l) fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have e : g (1 - u) = ∫ t in a..b, (φ (t - l * (1 / 2 - u)) - φ t) := by
        simp only [g]; exact intervalIntegral.integral_congr fun t _ => by congr 2; ring
      rw [e, Real.norm_eq_abs]
      refine shift_pair h D0 ?_ a b
      have : |1 / 2 - u| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      rw [abs_mul, abs_of_pos l0]; nlinarith
    simpa using this
  have If : IntegrableOn (fun θ => ∫ t in Ioc a b, (φ (mids a l θ t) - φ t)) (Ioc 0 1) := i1.integral_prod_left
  obtain ⟨θ, hθ, le⟩ := exists_le_setAverage (by simp) (by simp) If
  refine ⟨θ, ⟨hθ.1.le, hθ.2⟩, ?_⟩
  rw [intervalIntegral.integral_of_le ab]
  refine le.trans ?_
  rw [setAverage_eq, tot]; simp only [Real.volume_real_Ioc, sub_zero]; norm_num
  have := (abs_le.1 small).2
  have p : 0 ≤ D * √l * l := by positivity
  linarith

variable [CompleteSpace E]

/-- **A good shift** for a curve. -/
lemma good_shift {γ : ℝ → E} {C : ℝ} (h : ∀ s t, ‖γ s - γ t‖ ≤ C * √|s - t|) (C0 : 0 ≤ C) (V : E) {a b l : ℝ} (ab : a ≤ b) (l0 : 0 < l) :
    ∃ θ ∈ Icc (0:ℝ) 1, ⟪V, ∫ t in a..b, (γ (mids a l θ t) - γ t)⟫ ≤ ‖V‖ * (C * √l * l) := by
  have cγ := root_continuous h
  obtain ⟨θ, hθ, le⟩ := good_shift_real (φ := fun t => ⟪V, γ t⟫) (D := ‖V‖ * C) (fun s t => by
    rw [← inner_sub_right]; exact (norm_inner_le_norm _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h s t) (norm_nonneg _))) (by positivity) ab l0
  refine ⟨θ, hθ, ?_⟩
  have i : IntervalIntegrable (fun t => γ (mids a l θ t) - γ t) volume a b := bounded_interval ((cγ.comp_aestronglyMeasurable mids_meas.aestronglyMeasurable).sub cγ.aestronglyMeasurable) (M := C * √l) (fun t => (h _ _).trans (by
    gcongr; exact (mids_near l0 t).trans (by linarith))) a b
  rw [intervalIntegral.integral_of_le ab] at le ⊢
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab] at i
  rw [← integral_inner i]
  simp only [inner_sub_right]
  refine le.trans_eq (by ring)

/-! ### Many blocks -/

omit [CompleteSpace E] in
/-- **Shifts chosen one after the other.** -/
lemma greedy_sum {B T : Type*} [DecidableEq B] [Nonempty T] (F : B → T → E) (Z μ : B → ℝ) {M : ℝ} (hZ : ∀ β θ, ‖F β θ‖ ^ 2 ≤ Z β) (hμ : ∀ β, 0 ≤ μ β) (pick : ∀ β V, ∃ θ, ⟪V, F β θ⟫ ≤ ‖V‖ * μ β) (s : Finset B)
    (hM : ∑ β ∈ s, √(Z β) ≤ M) : ∃ θ : B → T, ‖∑ β ∈ s, F β (θ β)‖ ^ 2 ≤ ∑ β ∈ s, Z β + 2 * M * ∑ β ∈ s, μ β := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary T, by simp⟩
  | insert β s hβ ih =>
    rw [Finset.sum_insert hβ] at hM
    have r0 := Real.sqrt_nonneg (Z β)
    obtain ⟨θ, hθ⟩ := ih (by linarith)
    set V := ∑ β ∈ s, F β (θ β) with hV
    have VM : ‖V‖ ≤ M := by
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun b _ => ?_) (by linarith : ∑ β ∈ s, √(Z β) ≤ M))
      exact Real.le_sqrt_of_sq_le (hZ b _)
    obtain ⟨t, ht⟩ := pick β V
    refine ⟨Function.update θ β t, ?_⟩
    have e : ∑ b ∈ s, F b (Function.update θ β t b) = V := Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (fun e : b = β => hβ (by rwa [e] at hb))]
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, Finset.sum_insert hβ, Function.update_self, e, add_comm, @norm_add_sq_real]
    have := hZ β t
    have := mul_le_mul_of_nonneg_right VM (hμ β)
    linarith

/-! ### The curve of laws -/

variable {L : Type*} [Fintype L]

/-- The law of the group `t`: steps of height `q j t` at the places `x j t`, and a smooth part. -/
noncomputable def lawCurve (e : ℝ → E) (q x : L → ℝ → ℝ) (G : ℝ → E) (t : ℝ) : E := ∑ j, q j t • e (x j t) + G t

/-- Conditions on the parts of the curve. -/
structure IsCurve (e : ℝ → E) (q x : L → ℝ → ℝ) (G : ℝ → E) (X : L → ℝ) (K : ℝ) : Prop where
  steps : Steps e
  unit : ∀ a ∈ Icc (0:ℝ) 1, ‖e a‖ ≤ 1
  mono : ∀ j, Monotone (x j) ∨ Antitone (x j)
  mem : ∀ j t, x j t ∈ Icc (0:ℝ) 1
  lip : ∀ j s t, |x j s - x j t| ≤ X j * |s - t|
  q0 : ∀ j t, 0 ≤ q j t
  q1 : ∀ j t, q j t ≤ 1
  qlip : ∀ j s t, |q j s - q j t| ≤ K * |s - t|
  Glip : ∀ s t, ‖G s - G t‖ ≤ K * |s - t|

variable {e : ℝ → E} {q x : L → ℝ → ℝ} {G : ℝ → E} {X : L → ℝ} {K : ℝ}

omit [CompleteSpace E] in
lemma lip_cont {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {C : ℝ} (h : ∀ s t, ‖f s - f t‖ ≤ C * |s - t|) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have k : Continuous fun s => C * |s - t| := by fun_prop
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => h s t) (by simpa using k.tendsto t)

namespace IsCurve

omit [CompleteSpace E]

lemma K0 (h : IsCurve e q x G X K) : 0 ≤ K := by have := (norm_nonneg _).trans (h.Glip 1 0); simpa using this

lemma X0 (h : IsCurve e q x G X K) (j : L) : 0 ≤ X j := by have := (abs_nonneg _).trans (h.lip j 1 0); simpa using this

lemma step_root (h : IsCurve e q x G X K) (j : L) (s t : ℝ) : ‖e (x j s) - e (x j t)‖ ≤ √(X j) * √|s - t| := by
  rw [← Real.sqrt_mul (h.X0 j)]; refine Real.le_sqrt_of_sq_le ?_
  rw [h.steps.dist (h.mem j s) (h.mem j t)]; exact h.lip j s t

lemma cx (h : IsCurve e q x G X K) (j : L) : Continuous fun t => e (x j t) := root_continuous (h.step_root j)
lemma cq (h : IsCurve e q x G X K) (j : L) : Continuous (q j) := lip_cont (h.qlip j)
lemma cG (h : IsCurve e q x G X K) : Continuous G := lip_cont h.Glip

/-- The part of the error that is not from the places. -/
noncomputable def rest (e : ℝ → E) (q x : L → ℝ → ℝ) (G : ℝ → E) (s t : ℝ) : E := ∑ j, (q j s - q j t) • e (x j s) + (G s - G t)

lemma split (s t : ℝ) : lawCurve e q x G s - lawCurve e q x G t = ∑ j, q j t • (e (x j s) - e (x j t)) + rest e q x G s t := by
  simp only [lawCurve, rest, smul_sub, sub_smul, Finset.sum_sub_distrib]; abel

lemma rest_le (h : IsCurve e q x G X K) (s t : ℝ) : ‖rest e q x G s t‖ ≤ (Fintype.card L + 1) * K * |s - t| := by
  have : ∀ j, ‖(q j s - q j t) • e (x j s)‖ ≤ K * |s - t| := fun j => by
    rw [norm_smul]; exact (mul_le_mul (h.qlip j s t) (h.unit _ (h.mem j s)) (norm_nonneg _) (by have := h.K0; positivity)).trans_eq (mul_one _)
  calc _ ≤ ∑ _j : L, K * |s - t| + K * |s - t| := (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => this j)) (h.Glip s t))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The curve is Hölder continuous of order one half on short distances. -/
lemma root (h : IsCurve e q x G X K) {s t : ℝ} (st : |s - t| ≤ 1) : ‖lawCurve e q x G s - lawCurve e q x G t‖ ≤ (∑ j, √(X j) + (Fintype.card L + 1) * K) * √|s - t| := by
  rw [split]
  have a0 := abs_nonneg (s - t)
  have r : |s - t| ≤ √|s - t| := Real.le_sqrt_of_sq_le (by nlinarith)
  have one : ∀ j, ‖q j t • (e (x j s) - e (x j t))‖ ≤ √(X j) * √|s - t| := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (h.q0 j t)]
    exact (mul_le_mul (h.q1 j t) (h.step_root j s t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have k := h.K0
  calc _ ≤ ∑ j, √(X j) * √|s - t| + (Fintype.card L + 1) * K * √|s - t| := (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => one j)) ((h.rest_le s t).trans (by gcongr)))
    _ = _ := by rw [← Finset.sum_mul]; ring

end IsCurve

section size
variable {a l θ B : ℝ} {n : ℕ} {c : ℝ → ℝ}

/-- The error of one place with a weight. -/
noncomputable def strandPart (e : ℝ → E) (q x : L → ℝ → ℝ) (a l θ : ℝ) (n : ℕ) (c : ℝ → ℝ) (j : L) : E := ∫ t in a..(a + n * l), (c t * q j t) • (e (x j (mids a l θ t)) - e (x j t))

lemma strandPart_le (h : IsCurve e q x G X K) (l0 : 0 < l) (mc : Measurable c) (j : L) {b : ℝ} (hc : ∀ t, |c t * q j t| ≤ b) : ‖strandPart e q x a l θ n c j‖ ^ 2 ≤ b ^ 2 * (X j * (n * l * l ^ 2 / 12)) := by
  have mm : Measurable fun t => c t * q j t := mc.mul (h.cq j).measurable
  rcases h.mono j with m | m
  · refine strand_error h.steps m (h.mem j) (fun s t st => ?_) l0 n mm hc
    have := (le_abs_self _).trans (h.lip j t s); rwa [abs_of_nonneg (sub_nonneg.2 st)] at this
  · have f : ∀ t, 1 - x j t ∈ Icc (0:ℝ) 1 := fun t => ⟨by linarith [(h.mem j t).2], by linarith [(h.mem j t).1]⟩
    have := strand_error (a := a) (θ := θ) h.steps.flip (x := fun t => 1 - x j t) (X := X j) (fun s t st => by have := m st; simp only; linarith) f (fun s t st => ?_) l0 n mm hc
    · simp only [sub_sub_cancel] at this; exact this
    · have := (neg_abs_le _).trans' (neg_le_neg (h.lip j t s)); rw [abs_of_nonneg (sub_nonneg.2 st)] at this
      have := (abs_le.1 (h.lip j t s)).1; rw [abs_of_nonneg (sub_nonneg.2 st)] at this; linarith

lemma strand_meas (h : IsCurve e q x G X K) (mc : Measurable c) (j : L) : AEStronglyMeasurable (fun t => (c t * q j t) • (e (x j (mids a l θ t)) - e (x j t))) volume :=
  (mc.mul (h.cq j).measurable).aestronglyMeasurable.smul (((h.cx j).comp_aestronglyMeasurable mids_meas.aestronglyMeasurable).sub (h.cx j).aestronglyMeasurable)

lemma strand_bound (h : IsCurve e q x G X K) (hc : ∀ t, |c t| ≤ B) (j : L) (t : ℝ) : ‖(c t * q j t) • (e (x j (mids a l θ t)) - e (x j t))‖ ≤ B * 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.q0 j t)]
  have B0 := (abs_nonneg _).trans (hc t)
  refine mul_le_mul ((mul_le_mul (hc t) (h.q1 j t) (h.q0 j t) B0).trans_eq (mul_one _)) ?_ (norm_nonneg _) B0
  exact (norm_sub_le _ _).trans (by linarith [h.unit _ (h.mem j (mids a l θ t)), h.unit _ (h.mem j t)])

/-- The error of a block is the sum of the errors of the places and a small rest. -/
lemma block_split (h : IsCurve e q x G X K) (l0 : 0 < l) (mc : Measurable c) (hc : ∀ t, |c t| ≤ B) :
    ‖(∫ t in a..(a + n * l), c t • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t)) - ∑ j, strandPart e q x a l θ n c j‖ ≤ B * ((Fintype.card L + 1) * K) * l * (n * l) := by
  have B0 := (abs_nonneg _).trans (hc 0)
  have k := h.K0
  have i : ∀ j, IntervalIntegrable (fun t => (c t * q j t) • (e (x j (mids a l θ t)) - e (x j t))) volume a (a + n * l) := fun j => bounded_interval (strand_meas h mc j) (strand_bound h hc j) _ _
  have near : ∀ t, ‖c t • IsCurve.rest e q x G (mids a l θ t) t‖ ≤ B * ((Fintype.card L + 1) * K) * l := fun t => by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul (hc t) ((h.rest_le _ _).trans ?_) (norm_nonneg _) B0
    gcongr; exact (mids_near l0 t).trans (by linarith)
  have mr : AEStronglyMeasurable (fun t => c t • IsCurve.rest e q x G (mids a l θ t) t) volume := by
    refine mc.aestronglyMeasurable.smul (AEStronglyMeasurable.add ?_ ((h.cG.comp_aestronglyMeasurable mids_meas.aestronglyMeasurable).sub h.cG.aestronglyMeasurable))
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    exact (((h.cq j).measurable.comp mids_meas).sub (h.cq j).measurable).aestronglyMeasurable.smul ((h.cx j).comp_aestronglyMeasurable mids_meas.aestronglyMeasurable)
  have ir := bounded_interval mr near a (a + n * l)
  have e1 : ∫ t in a..(a + n * l), c t • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t) = ∑ j, strandPart e q x a l θ n c j + ∫ t in a..(a + n * l), c t • IsCurve.rest e q x G (mids a l θ t) t := by
    have is : IntervalIntegrable (fun t => ∑ j, (c t * q j t) • (e (x j (mids a l θ t)) - e (x j t))) volume a (a + n * l) := by
      have := IntervalIntegrable.sum Finset.univ fun j _ => i j
      refine this.congr fun t _ => ?_; simp only [Finset.sum_apply]
    have ea : (∫ t in a..(a + n * l), c t • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t)) = ∫ t in a..(a + n * l), (∑ j, (c t * q j t) • (e (x j (mids a l θ t)) - e (x j t)) + c t • IsCurve.rest e q x G (mids a l θ t) t) :=
      intervalIntegral.integral_congr fun t _ => by simp only [IsCurve.split, smul_add, Finset.smul_sum, smul_smul]
    rw [ea, intervalIntegral.integral_add is ir, intervalIntegral.integral_finsetSum fun j _ => i j]; rfl
  rw [e1, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => near t).trans_eq ?_
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- **The error of a block**, rough form. -/
lemma block_rough (h : IsCurve e q x G X K) (l0 : 0 < l) (mc : Measurable c) (hc : ∀ t, |c t| ≤ B) (short : n * l ≤ 1) :
    ‖∫ t in a..(a + n * l), c t • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t)‖ ≤ B * (∑ j, √(X j) + (Fintype.card L + 1) * K) * (√(n * l) * l) := by
  have B0 := (abs_nonneg _).trans (hc 0)
  have k := h.K0
  have δ0 : 0 ≤ n * l := by positivity
  have r : n * l ≤ √(n * l) := Real.le_sqrt_of_sq_le (by nlinarith)
  have one : ∀ j, ‖strandPart e q x a l θ n c j‖ ≤ B * √(X j) * (√(n * l) * l) := fun j => by
    refine le_of_sq_le_sq ((strandPart_le h l0 mc j (b := B) fun t => ?_).trans ?_) (by positivity)
    · rw [abs_mul, abs_of_nonneg (h.q0 j t)]; exact (mul_le_mul (hc t) (h.q1 j t) (h.q0 j t) B0).trans_eq (mul_one _)
    · have := h.X0 j
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt this, Real.sq_sqrt δ0]
      have : 0 ≤ B ^ 2 * X j * (n * l * l ^ 2) := by positivity
      linarith
  have s := block_split (a := a) (θ := θ) (n := n) h l0 mc hc
  have t := norm_add_le ((∫ t in a..(a + n * l), c t • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t)) - ∑ j, strandPart e q x a l θ n c j) (∑ j, strandPart e q x a l θ n c j)
  rw [sub_add_cancel] at t
  have u : ‖∑ j, strandPart e q x a l θ n c j‖ ≤ ∑ j, B * √(X j) * (√(n * l) * l) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => one j)
  have v : B * ((Fintype.card L + 1) * K) * l * (n * l) ≤ B * ((Fintype.card L + 1) * K) * l * √(n * l) := by gcongr
  refine (t.trans (add_le_add (s.trans v) u)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Places in ordered ranges have orthogonal errors. -/
lemma strands_apart (h : IsCurve e q x G X K) (l0 : 0 < l) (mc : Measurable c) (hc : ∀ t, |c t| ≤ B) {i j : L} (o : ∀ s t, x i s ≤ x j t) : ⟪strandPart e q x a l θ n c i, strandPart e q x a l θ n c j⟫ = 0 := by
  have ab : a ≤ a + n * l := by have : 0 ≤ (n:ℝ) * l := by positivity
                                linarith
  have I : ∀ j, IntegrableOn (fun t => (c t * q j t) • (e (x j (mids a l θ t)) - e (x j t))) (Ioc a (a + n * l)) := fun j => by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ab]; exact bounded_interval (strand_meas h mc j) (strand_bound h hc j) _ _
  simp only [strandPart]; rw [intervalIntegral.integral_of_le ab, intervalIntegral.integral_of_le ab, ← integral_inner (I j)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.zero_apply]
  rw [real_inner_comm, ← integral_inner (I i)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.zero_apply]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, h.steps.apart (h.mem _ _) (h.mem _ _) (h.mem _ _) (h.mem _ _) (o _ _) (o _ _) (o _ _) (o _ _)]; ring

/-- **The error of a block**, sharp form for a constant weight. -/
lemma block_sharp (h : IsCurve e q x G X K) (l0 : 0 < l) {w : ℝ} (w0 : 0 ≤ w) {qb : L → ℝ} (hq : ∀ j t, q j t ≤ qb j) {η : ℝ} (η0 : 0 < η) :
    ‖∫ t in a..(a + n * l), w • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t)‖ ^ 2 ≤
      (1 + η) * (Fintype.card L * (w ^ 2 * (∑ j, qb j ^ 2 * X j) * (n * l * l ^ 2 / 12))) + (1 + 1 / η) * (w * ((Fintype.card L + 1) * K) * l * (n * l)) ^ 2 ∧
    ((∀ i j, i ≠ j → (∀ s t, x i s ≤ x j t) ∨ ∀ s t, x j s ≤ x i t) → ‖∫ t in a..(a + n * l), w • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t)‖ ^ 2 ≤
      (1 + η) * (w ^ 2 * (∑ j, qb j ^ 2 * X j) * (n * l * l ^ 2 / 12)) + (1 + 1 / η) * (w * ((Fintype.card L + 1) * K) * l * (n * l)) ^ 2) := by
  classical
  let P := strandPart e q x a l θ n (fun _ => w)
  have hw : ∀ _t : ℝ, |w| ≤ w := fun _ => (abs_of_nonneg w0).le
  have s := block_split (a := a) (θ := θ) (n := n) (c := fun _ => w) h l0 measurable_const hw
  set T := ∫ t in a..(a + n * l), w • (lawCurve e q x G (mids a l θ t) - lawCurve e q x G t) with hT
  have one : ∀ j, ‖P j‖ ^ 2 ≤ w ^ 2 * (qb j ^ 2 * X j) * (n * l * l ^ 2 / 12) := fun j => by
    refine (strandPart_le h l0 measurable_const j (b := w * qb j) fun t => ?_).trans_eq (by ring)
    rw [abs_of_nonneg (mul_nonneg w0 (h.q0 j t))]; exact mul_le_mul_of_nonneg_left (hq j t) w0
  have sum : ∑ j, ‖P j‖ ^ 2 ≤ w ^ 2 * (∑ j, qb j ^ 2 * X j) * (n * l * l ^ 2 / 12) := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => one j
  have join : ∀ Y, ‖∑ j, P j‖ ^ 2 ≤ Y → ‖T‖ ^ 2 ≤ (1 + η) * Y + (1 + 1 / η) * (w * ((Fintype.card L + 1) * K) * l * (n * l)) ^ 2 := fun Y hY => by
    have t := norm_add_le (∑ j, P j) (T - ∑ j, P j)
    rw [add_sub_cancel] at t
    set u := ‖∑ j, P j‖ with hu
    set v := ‖T - ∑ j, P j‖ with hv
    have u0 : 0 ≤ u := norm_nonneg _
    have v0 : 0 ≤ v := norm_nonneg _
    have a1 : ‖T‖ ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    have a2 : (u + v) ^ 2 ≤ (1 + η) * u ^ 2 + (1 + 1 / η) * v ^ 2 := by
      have : (1 + η) * u ^ 2 + (1 + 1 / η) * v ^ 2 - (u + v) ^ 2 = (η * u - v) ^ 2 / η := by field_simp; ring
      have : 0 ≤ (η * u - v) ^ 2 / η := by positivity
      linarith
    have a3 : v ^ 2 ≤ (w * ((Fintype.card L + 1) * K) * l * (n * l)) ^ 2 := pow_le_pow_left₀ v0 s 2
    refine a1.trans (a2.trans ?_); gcongr
  refine ⟨join _ ?_, fun sep => join _ ?_⟩
  · calc ‖∑ j, P j‖ ^ 2 ≤ (∑ j, ‖P j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ Fintype.card L * ∑ j, ‖P j‖ ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L)) (f := fun j => ‖P j‖)
      _ ≤ _ := by gcongr
  · refine le_trans (le_of_eq ?_) sum
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
    · intro j _ ji
      rcases sep i j ji.symm with o | o
      · exact strands_apart h l0 measurable_const hw o
      · rw [real_inner_comm]; exact strands_apart h l0 measurable_const hw o
    · simp

end size

end BlendAudit
