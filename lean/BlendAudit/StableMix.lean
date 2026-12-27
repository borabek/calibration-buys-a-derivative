import BlendAudit.GaussWave

/-!
# The transform of `exp (-|z| ^ q)` falls with the distance

For `0 < q < 2` the function `exp (-|z| ^ q)` is a limit of mixtures of bell curves. The cosine transform of a bell curve is a bell curve, which is positive and falls with the distance from the origin. Both properties pass to
mixtures and to limits. So the transform of `exp (-|z| ^ q)` is nonnegative and falls with the distance.
-/

open Finset MeasureTheory Set Filter Topology
open scoped NNReal

namespace BlendAudit

variable {d : ℕ}

/-- The cosine transform. -/
noncomputable def cosWave (g : (Fin d → ℝ) → ℝ) (ξ : Fin d → ℝ) : ℝ := ∫ z, Real.cos (z ⬝ᵥ ξ) * g z

/-- The transform is nonnegative and falls with the distance. -/
def Falls (g : (Fin d → ℝ) → ℝ) : Prop := ∀ ξ η, euclid ξ ≤ euclid η → 0 ≤ cosWave g η ∧ cosWave g η ≤ cosWave g ξ

lemma Falls.lim {g : ℕ → (Fin d → ℝ) → ℝ} {f G : (Fin d → ℝ) → ℝ} (h : ∀ n, Falls (g n)) (m : ∀ n, Measurable (g n)) (hG : Integrable G) (le : ∀ n z, |g n z| ≤ G z) (lim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) : Falls f := by
  have L : ∀ ξ, Tendsto (fun n => cosWave (g n) ξ) atTop (𝓝 (cosWave f ξ)) := fun ξ => by
    refine tendsto_integral_of_dominated_convergence G (fun n => ?_) hG (fun n => .of_forall fun z => ?_) (.of_forall fun z => (lim z).const_mul _)
    · exact ((Real.continuous_cos.measurable.comp (measurable_dot ξ)).mul (m n)).aestronglyMeasurable
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (le n z)
  exact fun ξ η hle => ⟨ge_of_tendsto' (L η) fun n => (h n ξ η hle).1, le_of_tendsto_of_tendsto' (L η) (L ξ) fun n => (h n ξ η hle).2⟩

/-- A mixture of decaying exponentials. -/
def ExpMix (h : ℝ → ℝ) : Prop := ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ ∀ u, 0 ≤ u → h u = ∫ s, Real.exp (-(s:ℝ) * u) ∂μ

lemma exp_mix_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 ≤ u) : Integrable (fun s : ℝ≥0 => Real.exp (-(s:ℝ) * u)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.2 (by nlinarith [s.2, mul_nonneg s.2 hu])

lemma ExpMix.mul {h k : ℝ → ℝ} (hh : ExpMix h) (hk : ExpMix k) : ExpMix fun u => h u * k u := by
  obtain ⟨μ, i1, e1⟩ := hh; obtain ⟨ν, i2, e2⟩ := hk
  refine ⟨(μ.prod ν).map fun p => p.1 + p.2, inferInstance, fun u hu => ?_⟩
  show h u * k u = _
  rw [integral_map (by fun_prop) (by fun_prop), e1 u hu, e2 u hu, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [NNReal.coe_add]; rw [← Real.exp_add]; congr 1; ring

lemma ExpMix.scale {h : ℝ → ℝ} (hh : ExpMix h) {c : ℝ} (c0 : 0 ≤ c) : ExpMix fun u => c * h u := by
  obtain ⟨μ, i1, e1⟩ := hh
  refine ⟨c.toNNReal • μ, inferInstance, fun u hu => ?_⟩
  show c * h u = _
  rw [integral_smul_nnreal_measure, e1 u hu, NNReal.smul_def, Real.coe_toNNReal _ c0, smul_eq_mul]

lemma ExpMix.one_add {h : ℝ → ℝ} (hh : ExpMix h) : ExpMix fun u => 1 + h u := by
  obtain ⟨μ, i1, e1⟩ := hh
  refine ⟨Measure.dirac 0 + μ, inferInstance, fun u hu => ?_⟩
  show 1 + h u = _
  rw [integral_add_measure (exp_mix_int _ hu) (exp_mix_int _ hu), integral_dirac, e1 u hu]; simp

lemma ExpMix.pow {h : ℝ → ℝ} (hh : ExpMix h) (n : ℕ) : ExpMix fun u => h u ^ n := by
  induction n with
  | zero => exact ⟨Measure.dirac 0, inferInstance, fun u _ => by rw [integral_dirac]; simp⟩
  | succ n ih => simpa only [pow_succ] using ih.mul hh

lemma bell_falls {t : ℝ} (t0 : 0 < t) {ξ η : Fin d → ℝ} (h : euclid ξ ≤ euclid η) :
    0 ≤ (Real.pi / t) ^ ((d:ℝ) / 2) * Real.exp (-euclid η ^ 2 / (4 * t)) ∧ (Real.pi / t) ^ ((d:ℝ) / 2) * Real.exp (-euclid η ^ 2 / (4 * t)) ≤ (Real.pi / t) ^ ((d:ℝ) / 2) * Real.exp (-euclid ξ ^ 2 / (4 * t)) := by
  have pp := Real.pi_pos
  have s := pow_le_pow_left₀ (euclid_nonneg ξ) h 2
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)⟩
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Mixtures of bell curves have falling transforms. -/
lemma ExpMix.falls {h : ℝ → ℝ} (hh : ExpMix h) {b : ℝ} (b0 : 0 < b) : Falls fun z : Fin d → ℝ => Real.exp (-b * euclid z ^ 2) * h (euclid z ^ 2) := by
  obtain ⟨μ, i1, e1⟩ := hh
  have mE := euclid_measurable (d := d)
  have G : Integrable fun z : Fin d → ℝ => Real.exp (-b * euclid z ^ 2) := by
    have := (gauss_wave_all b0 (0 : Fin d → ℝ)).1; simpa using this
  have val : ∀ ξ : Fin d → ℝ, cosWave (fun z : Fin d → ℝ => Real.exp (-b * euclid z ^ 2) * h (euclid z ^ 2)) ξ = ∫ s : ℝ≥0, (Real.pi / (b + s)) ^ ((d:ℝ) / 2) * Real.exp (-euclid ξ ^ 2 / (4 * (b + s))) ∂μ := fun ξ => by
    have mD := measurable_dot ξ
    let F : (Fin d → ℝ) → ℝ≥0 → ℝ := fun z s => Real.cos (z ⬝ᵥ ξ) * Real.exp (-(b + s) * euclid z ^ 2)
    have mF : Measurable (Function.uncurry F) := by
      have a : Measurable fun p : (Fin d → ℝ) × ℝ≥0 => p.1 ⬝ᵥ ξ := mD.comp measurable_fst
      have b : Measurable fun p : (Fin d → ℝ) × ℝ≥0 => euclid p.1 := mE.comp measurable_fst
      unfold F; simp only [Function.uncurry_def]; fun_prop
    have int : Integrable (Function.uncurry F) (volume.prod μ) := by
      refine (G.mul_prod (integrable_const (1:ℝ))).mono' mF.aestronglyMeasurable (.of_forall fun ⟨z, s⟩ => ?_)
      simp only [Function.uncurry, F, mul_one]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans (Real.exp_le_exp.2 ?_)
      nlinarith [mul_nonneg s.2 (sq_nonneg (euclid z))]
    have sw := integral_integral_swap int
    have R : ∀ s : ℝ≥0, ∫ z, F z s = (Real.pi / (b + s)) ^ ((d:ℝ) / 2) * Real.exp (-euclid ξ ^ 2 / (4 * (b + s))) := fun s => (gauss_wave_all (by have := s.2; positivity) ξ).2
    simp only [R] at sw
    rw [← sw]; unfold cosWave
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [F]
    rw [e1 _ (sq_nonneg _), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only; rw [← Real.exp_add]; congr 2; ring
  have int : ∀ ξ : Fin d → ℝ, Integrable (fun s : ℝ≥0 => (Real.pi / (b + s)) ^ ((d:ℝ) / 2) * Real.exp (-euclid ξ ^ 2 / (4 * (b + s)))) μ := fun ξ => by
    refine (integrable_const ((Real.pi / b) ^ ((d:ℝ) / 2))).mono' (by fun_prop) (.of_forall fun s => ?_)
    have s0 := s.2
    have pp := Real.pi_pos
    have bs : 0 < b + s := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (Real.pi / b) ^ ((d:ℝ) / 2) * 1 := by
          gcongr
          · linarith
          · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (euclid ξ)]) (by positivity))
      _ = _ := mul_one _
  intro ξ η hle
  have B := fun s : ℝ≥0 => bell_falls (show 0 < b + (s:ℝ) by have := s.2; positivity) hle
  rw [val, val]
  exact ⟨integral_nonneg fun s => (B s).1, integral_mono (int η) (int ξ) fun s => (B s).2⟩

variable {a : ℝ}

/-- The integrand of the formula for `u ^ a`. -/
noncomputable def expJump (a u s : ℝ) : ℝ := (1 - Real.exp (-s * u)) * s ^ (-1 - a)

lemma expJump_nonneg {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) : 0 ≤ expJump a u s :=
  mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))) (Real.rpow_nonneg hs.le _)

lemma expJump_le {u s : ℝ} (hs : 0 < s) : expJump a u s ≤ u * s ^ (-a) := by
  have h : 1 - Real.exp (-s * u) ≤ s * u := by linarith [Real.add_one_le_exp (-s * u)]
  calc _ ≤ s * u * s ^ (-1 - a) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs.le _)
    _ = u * (s ^ (1:ℝ) * s ^ (-1 - a)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hs]; congr 2; ring

lemma low_pow (h1 : a < 1) (T : ℝ) : IntegrableOn (fun s : ℝ => s ^ (-a)) (Ioc 0 T) := by
  rcases le_total 0 T with h | h
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h]; exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · rw [Set.Ioc_eq_empty (not_lt.2 h)]; exact integrableOn_empty

lemma low_val (h1 : a < 1) {T : ℝ} (T0 : 0 < T) : ∫ s in Ioc (0:ℝ) T, s ^ (-a) = T ^ (1 - a) / (1 - a) := by
  rw [← intervalIntegral.integral_of_le T0.le, integral_rpow (.inl (by linarith)), show -a + 1 = 1 - a by ring, Real.zero_rpow (by linarith), sub_zero]

lemma expJump_meas (u : ℝ) : Measurable (expJump a u) := by unfold expJump; fun_prop

lemma expJump_low (h1 : a < 1) {u : ℝ} (hu : 0 ≤ u) (T : ℝ) : IntegrableOn (expJump a u) (Ioc 0 T) :=
  ((low_pow h1 T).const_mul u).mono' (expJump_meas u).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => by rw [Real.norm_of_nonneg (expJump_nonneg hu hs.1)]; exact expJump_le hs.1))

lemma far_pow (h0 : 0 < a) {T : ℝ} (T0 : 0 < T) : IntegrableOn (fun s : ℝ => s ^ (-1 - a)) (Ioi T) := integrableOn_Ioi_rpow_of_lt (by linarith) T0

lemma far_exp (h0 : 0 < a) {u : ℝ} (hu : 0 ≤ u) {T : ℝ} (T0 : 0 < T) : IntegrableOn (fun s : ℝ => Real.exp (-s * u) * s ^ (-1 - a)) (Ioi T) :=
  (far_pow h0 T0).mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s (hs : T < s) => by
    have s0 := T0.trans hs
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))))

lemma expJump_far (h0 : 0 < a) {u : ℝ} (hu : 0 ≤ u) {T : ℝ} (T0 : 0 < T) : IntegrableOn (expJump a u) (Ioi T) := by
  refine ((far_pow h0 T0).sub (far_exp h0 hu T0)).congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, expJump]; ring

lemma expJump_int (h0 : 0 < a) (h1 : a < 1) {u : ℝ} (hu : 0 ≤ u) : IntegrableOn (expJump a u) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]; exact (expJump_low h1 hu 1).union (expJump_far h0 hu one_pos)

/-- The constant of the formula. -/
noncomputable def expJumpMass (a : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), expJump a 1 s

lemma expJumpMass_pos (h0 : 0 < a) (h1 : a < 1) : 0 < expJumpMass a := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => expJump_nonneg zero_le_one hs)) (expJump_int h0 h1 zero_le_one)).2 ?_
  have : Ioi (0:ℝ) ⊆ Function.support (expJump a 1) ∩ Ioi 0 := fun s (hs : 0 < s) => ⟨by
    have : 0 < expJump a 1 s := mul_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) (Real.rpow_pos_of_pos hs _)
    exact this.ne', hs⟩
  exact lt_of_lt_of_le (by simp) (measure_mono this)

lemma expJump_total (h0 : 0 < a) {u : ℝ} (hu : 0 ≤ u) : ∫ s in Ioi (0:ℝ), expJump a u s = expJumpMass a * u ^ a := by
  rcases eq_or_lt_of_le hu with rfl | u0
  · simp [expJump, Real.zero_rpow h0.ne']
  have := integral_comp_mul_left_Ioi (expJump a 1) 0 u0
  rw [mul_zero, smul_eq_mul] at this
  have e : ∫ s in Ioi (0:ℝ), expJump a u s = u ^ (1 + a) * ∫ s in Ioi (0:ℝ), expJump a 1 (u * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    simp only [expJump, mul_one]
    rw [Real.mul_rpow u0.le hs.le, mul_left_comm, ← mul_assoc (u ^ (1 + a)), ← Real.rpow_add u0, show 1 + a + (-1 - a) = 0 by ring, Real.rpow_zero, one_mul, show -(u * s) = -s * u by ring]
  rw [e, this, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add u0, mul_comm, show 1 + a + -1 = a by ring]; rfl

/-- The part with `s > T` is a mixture. -/
lemma far_mix (h0 : 0 < a) {T : ℝ} (T0 : 0 < T) : ExpMix fun u => ∫ s in Ioi T, Real.exp (-s * u) * s ^ (-1 - a) := by
  have I := far_pow h0 T0
  have nn : ∀ s ∈ Ioi T, 0 ≤ s ^ (-1 - a) := fun s (hs : T < s) => Real.rpow_nonneg (T0.trans hs).le _
  let ν : Measure ℝ := (volume.restrict (Ioi T)).withDensity fun s => ENNReal.ofReal (s ^ (-1 - a))
  have fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal I.2
  refine ⟨ν.map Real.toNNReal, inferInstance, fun u _ => ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop), integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun s => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : T < s) => ?_
  rw [ENNReal.toReal_ofReal (nn s hs), Real.coe_toNNReal _ (T0.trans hs).le, smul_eq_mul, mul_comm]

/-- The approximation with the jumps below `T` replaced by a square. -/
noncomputable def cutPower (a T u : ℝ) : ℝ := (∫ s in Ioi T, expJump a u s) + u * (T ^ (1 - a) / (1 - a))

lemma cut_bounds (h0 : 0 < a) (h1 : a < 1) {T u : ℝ} (T0 : 0 < T) (hu : 0 ≤ u) : expJumpMass a * u ^ a ≤ cutPower a T u ∧ cutPower a T u ≤ expJumpMass a * u ^ a + u * (T ^ (1 - a) / (1 - a)) := by
  have sp : ∫ s in Ioi (0:ℝ), expJump a u s = (∫ s in Ioc 0 T, expJump a u s) + ∫ s in Ioi T, expJump a u s := by
    rw [← Ioc_union_Ioi_eq_Ioi T0.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (expJump_low h1 hu T) (expJump_far h0 hu T0)]
  rw [expJump_total h0 hu] at sp
  have lo : 0 ≤ ∫ s in Ioc 0 T, expJump a u s := setIntegral_nonneg measurableSet_Ioc fun s hs => expJump_nonneg hu hs.1
  have hi : ∫ s in Ioc 0 T, expJump a u s ≤ u * (T ^ (1 - a) / (1 - a)) := by
    rw [← low_val h1 T0, ← integral_const_mul]
    exact setIntegral_mono_on (expJump_low h1 hu T) ((low_pow h1 T).const_mul u) measurableSet_Ioc fun s hs => expJump_le hs.1
  unfold cutPower; constructor <;> linarith

lemma exp_neg_le {c x : ℝ} (n : ℕ) (hc : x ≤ c) (x0 : 0 ≤ x) : Real.exp (-c) ≤ Real.exp 1 * (Nat.factorial n) / (1 + x) ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := 1 + x) (by linarith) n
  have f : (0:ℝ) < Nat.factorial n := by positivity
  rw [le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ f] at h
  calc _ ≤ Real.exp (-x) * (Real.exp (1 + x) * Nat.factorial n) := mul_le_mul (Real.exp_le_exp.2 (by linarith)) h (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The function `exp (-|z| ^ q)`. -/
noncomputable def powBell (q : ℝ) (z : Fin d → ℝ) : ℝ := Real.exp (-euclid z ^ q)

lemma powBell_meas (q : ℝ) : Measurable (powBell q : (Fin d → ℝ) → ℝ) := by have := euclid_measurable (d := d); unfold powBell; fun_prop

lemma powBell_int {q : ℝ} (q0 : 0 < q) : Integrable (powBell q : (Fin d → ℝ) → ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((d:ℝ) / q)
  rw [div_lt_iff₀ q0] at hn
  have jap : Integrable (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(n * q))) := integrable_one_add_norm (by rw [Module.finrank_fin_fun]; exact hn)
  refine (jap.const_mul (Real.exp 1 * Nat.factorial n * (2 ^ (q + 1)) ^ n)).mono' (powBell_meas q).aestronglyMeasurable (.of_forall fun z => ?_)
  have n0 := norm_nonneg z
  have x0 : 0 ≤ ‖z‖ ^ q := by positivity
  have a := exp_neg_le n (Real.rpow_le_rpow n0 (sup_le_euclid z) q0.le) x0
  have b : (1 + ‖z‖) ^ q ≤ 2 ^ (q + 1) * (1 + ‖z‖ ^ q) := by
    have two : (2:ℝ) ^ (q + 1) = 2 * 2 ^ q := by rw [Real.rpow_add_one two_ne_zero]; ring
    have t0 : (0:ℝ) < 2 ^ q := by positivity
    rcases le_total ‖z‖ 1 with h | h
    · calc (1 + ‖z‖) ^ q ≤ 2 ^ q := Real.rpow_le_rpow (by positivity) (by linarith) q0.le
        _ ≤ _ := by rw [two]; nlinarith
    · calc (1 + ‖z‖) ^ q ≤ (2 * ‖z‖) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) q0.le
        _ = 2 ^ q * ‖z‖ ^ q := Real.mul_rpow two_pos.le n0
        _ ≤ _ := by rw [two]; nlinarith
  rw [Real.norm_of_nonneg (show 0 ≤ powBell q z from (Real.exp_pos _).le)]
  refine a.trans ?_
  have e : (1 + ‖z‖) ^ (-(n * q)) = 1 / ((1 + ‖z‖) ^ q) ^ n := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm q, one_div]
  rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := pow_le_pow_left₀ (by positivity) b n
  rw [mul_pow] at this
  calc _ ≤ Real.exp 1 * Nat.factorial n * ((2 ^ (q + 1)) ^ n * (1 + ‖z‖ ^ q) ^ n) := by gcongr
    _ = _ := by ring

/-- **The transform of `exp (-|z| ^ q)`** is nonnegative and falls with the distance, for `0 < q < 2`. -/
theorem powBell_falls {q : ℝ} (q0 : 0 < q) (q2 : q < 2) : Falls (powBell q : (Fin d → ℝ) → ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a, a = q / 2 := ⟨_, rfl⟩
  have h0 : 0 < a := by linarith
  have h1 : a < 1 := by linarith
  have c0 := expJumpMass_pos h0 h1
  set c := expJumpMass a with hc
  have mE := euclid_measurable (d := d)
  have pw : ∀ z : Fin d → ℝ, euclid z ^ q = (euclid z ^ 2) ^ a := fun z => by rw [← Real.rpow_natCast, ← Real.rpow_mul (euclid_nonneg z), ha]; congr 1; push_cast; ring
  -- one cut
  have cut : ∀ T : ℝ, 0 < T → Falls fun z : Fin d → ℝ => Real.exp (-(cutPower a T (euclid z ^ 2) / c)) := fun T T0 => by
    set b := T ^ (1 - a) / (1 - a) / c with hb
    have b0 : 0 < b := div_pos (div_pos (Real.rpow_pos_of_pos T0 _) (by linarith)) c0
    set Λ := ∫ s in Ioi T, s ^ (-1 - a) with hΛ
    let h : ℝ → ℝ := fun u => ∫ s in Ioi T, Real.exp (-s * u) * s ^ (-1 - a)
    have hm : ExpMix h := far_mix h0 T0
    have h_nn : ∀ u, 0 ≤ h u := fun u => setIntegral_nonneg measurableSet_Ioi fun s (hs : T < s) => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (T0.trans hs).le _)
    have hle : ∀ u, 0 ≤ u → h u ≤ Λ := fun u hu => setIntegral_mono_on (far_exp h0 hu T0) (far_pow h0 T0) measurableSet_Ioi fun s (hs : T < s) =>
      mul_le_of_le_one_left (Real.rpow_nonneg (T0.trans hs).le _) (Real.exp_le_one_iff.2 (by nlinarith [T0.trans hs]))
    have form : ∀ u, 0 ≤ u → Real.exp (-(cutPower a T u / c)) = Real.exp (-b * u) * (Real.exp (-(Λ / c)) * Real.exp (h u / c)) := fun u hu => by
      have : ∫ s in Ioi T, expJump a u s = Λ - h u := by
        rw [hΛ, ← integral_sub (far_pow h0 T0) (far_exp h0 hu T0)]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [expJump]; ring
      rw [← Real.exp_add, ← Real.exp_add, cutPower, this, hb]; congr 1; field_simp; ring
    have mix : ∀ n : ℕ, ExpMix fun u => Real.exp (-(Λ / c)) * (1 + h u / c / (n:ℝ)) ^ n := fun n => by
      refine ((ExpMix.one_add ?_).pow n).scale (Real.exp_pos _).le
      have := hm.scale (c := 1 / (c * n)) (by positivity)
      refine cast (congrArg ExpMix (funext fun u => ?_)) this
      rw [div_div, one_div, div_eq_inv_mul]
    have me : ∀ n : ℕ, Measurable fun z : Fin d → ℝ => Real.exp (-b * euclid z ^ 2) * (Real.exp (-(Λ / c)) * (1 + h (euclid z ^ 2) / c / (n:ℝ)) ^ n) := fun n => by
      have mh : Measurable h := by
        have m : Measurable (Function.uncurry fun u s : ℝ => Real.exp (-s * u) * s ^ (-1 - a)) := by simp only [Function.uncurry_def]; fun_prop
        exact (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi T)) m.stronglyMeasurable).measurable
      have := mh.comp (mE.pow_const 2)
      simp only [Function.comp_def] at this
      fun_prop
    refine Falls.lim (fun n => (mix n).falls b0) me (G := fun z => Real.exp (-b * euclid z ^ 2)) (by have := (gauss_wave_all b0 (0 : Fin d → ℝ)).1; simpa using this) (fun n z => ?_) fun z => ?_
    · have u0 := sq_nonneg (euclid z)
      have x0 : 0 ≤ h (euclid z ^ 2) / c := div_nonneg (h_nn _) c0.le
      have p : (1 + h (euclid z ^ 2) / c / (n:ℝ)) ^ n ≤ Real.exp (h (euclid z ^ 2) / c) := Real.one_add_div_pow_le_exp (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      calc _ ≤ Real.exp (-(Λ / c)) * Real.exp (h (euclid z ^ 2) / c) := by gcongr
        _ ≤ 1 := by
          rw [← Real.exp_add]; refine Real.exp_le_one_iff.2 ?_
          have := div_le_div_of_nonneg_right (hle _ u0) c0.le; linarith
    · rw [form _ (sq_nonneg _)]
      exact ((Real.tendsto_one_add_div_pow_exp _).const_mul _).const_mul _
  -- the limit
  let T : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have T0 : ∀ n, 0 < T n := fun n => by positivity
  have Tl : Tendsto T atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have mc : ∀ n, Measurable fun z : Fin d → ℝ => Real.exp (-(cutPower a (T n) (euclid z ^ 2) / c)) := fun n => by
    have m : Measurable (Function.uncurry fun u s : ℝ => expJump a u s) := by unfold expJump; simp only [Function.uncurry_def]; fun_prop
    have m2 : Measurable fun u => ∫ s in Ioi (T n), expJump a u s := (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (T n))) m.stronglyMeasurable).measurable
    have : Measurable (cutPower a (T n)) := by unfold cutPower; exact m2.add (measurable_id.mul_const _)
    have := this.comp (mE.pow_const 2)
    simp only [Function.comp_def] at this
    fun_prop
  refine Falls.lim (fun n => cut (T n) (T0 n)) mc (powBell_int q0) (fun n z => ?_) fun z => ?_
  · rw [abs_of_nonneg (Real.exp_pos _).le, powBell, pw]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ c0, mul_comm]; exact (cut_bounds h0 h1 (T0 n) (sq_nonneg _)).1
  · have l1 : Tendsto (fun n => c * (euclid z ^ 2) ^ a + euclid z ^ 2 * (T n ^ (1 - a) / (1 - a))) atTop (𝓝 (c * (euclid z ^ 2) ^ a)) := by
      have p : Tendsto (fun n => T n ^ (1 - a)) atTop (𝓝 0) := by
        have := Tl.rpow_const (p := 1 - a) (.inr (by linarith)); rwa [Real.zero_rpow (by linarith)] at this
      have := ((p.div_const (1 - a)).const_mul (euclid z ^ 2)).const_add (c * (euclid z ^ 2) ^ a)
      simpa using this
    have l2 : Tendsto (fun n => cutPower a (T n) (euclid z ^ 2)) atTop (𝓝 (c * (euclid z ^ 2) ^ a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l1 (fun n => (cut_bounds h0 h1 (T0 n) (sq_nonneg _)).1) fun n => (cut_bounds h0 h1 (T0 n) (sq_nonneg _)).2
    have l3 := (Real.continuous_exp.tendsto _).comp (l2.div_const c).neg
    rw [mul_div_cancel_left₀ _ c0.ne', ← pw] at l3
    exact l3

end BlendAudit
