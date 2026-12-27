import BlendAudit.StableMix
import BlendAudit.Matern

/-!
# The density of the kernel `1 - exp (-|z| ^ q)`

For `0 < q < 2` the kernel `1 - exp (-|z| ^ q)` has a density between `c₁ (1 + |ξ|) ^ (-(d + q))` and `c₂ |ξ| ^ (-(d + q))`. The proof uses only that the density falls with the distance (`StableMix`) and its total weight against bell
curves. With `exp_field` both laws with calibration error follow for `1 < q < 2`.
-/

open Finset MeasureTheory Set Filter Topology

namespace BlendAudit

variable {d : ℕ} {q : ℝ}

/-- The transform before the usual factor. -/
noncomputable abbrev rawWave (q : ℝ) (ξ : Fin d → ℝ) : ℝ := cosWave (powBell q) ξ

lemma rawWave_cont (q0 : 0 < q) : Continuous (rawWave q : (Fin d → ℝ) → ℝ) := by
  refine continuous_of_dominated (F := fun (ξ z : Fin d → ℝ) => Real.cos (z ⬝ᵥ ξ) * powBell q z) (bound := powBell q) (fun ξ => ((Real.continuous_cos.measurable.comp (measurable_dot ξ)).mul (powBell_meas q)).aestronglyMeasurable)
    (fun ξ => .of_forall fun z => ?_) (powBell_int q0) (.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ powBell q z from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · exact (Real.continuous_cos.comp (by unfold dotProduct; fun_prop)).mul continuous_const

lemma bell_int {t : ℝ} (t0 : 0 < t) : Integrable fun z : Fin d → ℝ => Real.exp (-t * euclid z ^ 2) := by
  have := (gauss_wave_all t0 (0 : Fin d → ℝ)).1; simpa using this

lemma powBell_neg (z : Fin d → ℝ) : powBell q (-z) = powBell q z := by unfold powBell; rw [euclid_neg]

lemma euclid_smul_pow (z : Fin d → ℝ) {s : ℝ} (s0 : 0 < s) : euclid (√s • z) ^ 2 = s * euclid z ^ 2 := by
  rw [euclid_smul, mul_pow, sq_abs, Real.sq_sqrt s0.le]

/-- The transform against a bell curve. -/
lemma bell_pairing (q0 : 0 < q) {s : ℝ} (s0 : 0 < s) (z : Fin d → ℝ) :
    ∫ ξ, rawWave q ξ * Real.cos (ξ ⬝ᵥ z) * Real.exp (-s * euclid ξ ^ 2) = Real.pi ^ ((d:ℝ) / 2) * ∫ v : Fin d → ℝ, powBell q (z + √s • v) * Real.exp (-(1 / 4) * euclid v ^ 2) := by
  have mE := euclid_measurable (d := d)
  have pp := Real.pi_pos
  have mB := powBell_meas (d := d) q
  let F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun ξ w => powBell q w * (Real.cos (w ⬝ᵥ ξ) * Real.cos (ξ ⬝ᵥ z) * Real.exp (-s * euclid ξ ^ 2))
  have mdot : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2 ⬝ᵥ p.1 := by unfold dotProduct; fun_prop
  have mF : Measurable (Function.uncurry F) := by
    have a : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => powBell q p.2 := mB.comp measurable_snd
    have b : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => euclid p.1 := mE.comp measurable_fst
    have c : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 ⬝ᵥ z := (measurable_dot z).comp measurable_fst
    unfold F; simp only [Function.uncurry_def]; fun_prop
  have int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((bell_int s0).mul_prod (powBell_int (d := d) q0)).mono' mF.aestronglyMeasurable (.of_forall fun ⟨ξ, w⟩ => ?_)
    simp only [Function.uncurry, F]
    have b0 : 0 ≤ powBell q w := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le ?_) b0
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have sw := integral_integral_swap int
  let G : (Fin d → ℝ) → ℝ := fun y => (Real.pi / s) ^ ((d:ℝ) / 2) * Real.exp (-euclid y ^ 2 / (4 * s))
  have R : ∀ w : Fin d → ℝ, ∫ ξ, F ξ w = powBell q w * (G (w + z) / 2 + G (w - z) / 2) := fun w => by
    obtain ⟨I1, V1⟩ := gauss_wave_all s0 (w + z)
    obtain ⟨I2, V2⟩ := gauss_wave_all s0 (w - z)
    simp only [F, G]
    rw [integral_const_mul, ← V1, ← V2, ← integral_div, ← integral_div, ← integral_add (I1.div_const 2) (I2.div_const 2)]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [dotProduct_add, dotProduct_sub, Real.cos_add, Real.cos_sub]
    rw [dotProduct_comm w ξ]; ring
  have L : ∀ ξ : Fin d → ℝ, ∫ w, F ξ w = rawWave q ξ * Real.cos (ξ ⬝ᵥ z) * Real.exp (-s * euclid ξ ^ 2) := fun ξ => by
    unfold rawWave cosWave
    rw [mul_assoc, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun w => by simp only [F]; ring)
  simp only [L, R] at sw
  rw [sw]
  have q4 : 0 < 1 / (4 * s) := by positivity
  have gi : ∀ y : Fin d → ℝ, Integrable fun w => powBell q w * (G (w + y) / 2) := fun y => by
    refine ((powBell_int (d := d) q0).mul_const ((Real.pi / s) ^ ((d:ℝ) / 2))).mono' (mB.mul (by
      have : Measurable G := by unfold G; fun_prop
      exact (this.comp (measurable_id.add_const y)).div_const 2)).aestronglyMeasurable (.of_forall fun w => ?_)
    have b0 : 0 ≤ powBell q w := (Real.exp_pos _).le
    have e1 : Real.exp (-euclid (w + y) ^ 2 / (4 * s)) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (euclid (w + y))]) (by positivity))
    have p0 : 0 ≤ (Real.pi / s) ^ ((d:ℝ) / 2) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ b0
    have : G (w + y) ≤ (Real.pi / s) ^ ((d:ℝ) / 2) := mul_le_of_le_one_right p0 e1
    linarith
  have A : ∫ w, powBell q w * (G (w + z) / 2 + G (w - z) / 2) = ∫ w, powBell q w * G (w - z) := by
    have h1 : ∫ w, powBell q w * (G (w + z) / 2) = ∫ w, powBell q w * (G (w - z) / 2) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [powBell_neg, G]; rw [show -w + z = -(w - z) by abel, euclid_neg]
    simp only [mul_add]
    have gm : Integrable fun w => powBell q w * (G (w - z) / 2) := by simpa only [sub_eq_add_neg] using gi (-z)
    rw [integral_add (gi z) gm, h1, ← integral_add gm gm]
    exact integral_congr_ae (.of_forall fun w => by ring)
  rw [A, ← integral_add_right_eq_self (fun w => powBell q w * G (w - z)) z]
  have r0 : 0 < √s := Real.sqrt_pos.2 s0
  have Cg := Measure.integral_comp_smul (volume : Measure (Fin d → ℝ)) (fun w => powBell q (w + z) * G (w + z - z)) (√s)
  rw [Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (by positivity)] at Cg
  have : ∫ w, powBell q (w + z) * G (w + z - z) = √s ^ d * ∫ v, powBell q (√s • v + z) * G (√s • v + z - z) := by
    rw [Cg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [this, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [G, add_sub_cancel_right]
  rw [euclid_smul_pow v s0, show -(s * euclid v ^ 2) / (4 * s) = -(1 / 4) * euclid v ^ 2 by field_simp, add_comm]
  have : √s ^ d * (Real.pi / s) ^ ((d:ℝ) / 2) = Real.pi ^ ((d:ℝ) / 2) := by
    rw [Real.div_rpow pp.le s0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul s0.le, show 1 / 2 * (d:ℝ) = d / 2 by ring]; field_simp
  rw [← this]; ring

/-- The total weight of the bell curve. -/
lemma bell_total : ∫ v : Fin d → ℝ, Real.exp (-(1 / 4) * euclid v ^ 2) = (4 * Real.pi) ^ ((d:ℝ) / 2) := by
  have := (gauss_wave_all (show (0:ℝ) < 1 / 4 by norm_num) (0 : Fin d → ℝ)).2
  simp only [dotProduct_zero, Real.cos_zero, one_mul] at this
  rw [this, euclid_zero_iff.2 rfl]; simp; congr 1; ring

/-- The usual factor. -/
noncomputable def waveMass (d : ℕ) : ℝ := Real.pi ^ ((d:ℝ) / 2) * (4 * Real.pi) ^ ((d:ℝ) / 2)

lemma waveMass_pos : 0 < waveMass d := by have := Real.pi_pos; unfold waveMass; positivity

lemma powBell_le (z : Fin d → ℝ) : powBell q z ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.rpow_nonneg (euclid_nonneg z) q; linarith)

lemma rawWave_nonneg (q0 : 0 < q) (q2 : q < 2) (ξ : Fin d → ℝ) : 0 ≤ rawWave q ξ := (powBell_falls q0 q2 ξ ξ le_rfl).1

lemma powBell_nonneg (z : Fin d → ℝ) : 0 ≤ powBell q z := (Real.exp_pos _).le

lemma shifted_int (z : Fin d → ℝ) (s : ℝ) : Integrable fun v : Fin d → ℝ => powBell q (z + √s • v) * Real.exp (-(1 / 4) * euclid v ^ 2) := by
  have mE := euclid_measurable (d := d)
  refine (bell_int (d := d) (show (0:ℝ) < 1 / 4 by norm_num)).mono' (((powBell_meas q).comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (powBell_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (powBell_le _)

lemma rawWave_int (q0 : 0 < q) (q2 : q < 2) : Integrable (rawWave q : (Fin d → ℝ) → ℝ) := by
  have co := rawWave_cont (d := d) q0
  have cE := euclid_measurable (d := d)
  have cov : AECover (volume : Measure (Fin d → ℝ)) atTop fun n : ℕ => Metric.closedBall (0 : Fin d → ℝ) (n + 1) := aecover_closedBall (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine cov.integrable_of_integral_norm_bounded (Real.exp (d ^ 2) * waveMass d) (fun n => co.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (.of_forall fun n => ?_)
  have n0 : (0:ℝ) < n + 1 := by positivity
  set s : ℝ := 1 / (n + 1) ^ 2 with hs
  have s0 : 0 < s := by positivity
  have bd : ∀ ξ : Fin d → ℝ, rawWave q ξ ≤ rawWave q 0 := fun ξ => (powBell_falls q0 q2 0 ξ (by rw [euclid_zero_iff.2 rfl]; exact euclid_nonneg ξ)).2
  have I : Integrable fun ξ : Fin d → ℝ => rawWave q ξ * Real.exp (-s * euclid ξ ^ 2) := by
    refine ((bell_int (d := d) s0).const_mul (rawWave q (0 : Fin d → ℝ))).mono' (co.measurable.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (rawWave_nonneg q0 q2 ξ) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (bd ξ) (Real.exp_pos _).le
  have P := bell_pairing (d := d) q0 s0 0
  simp only [dotProduct_zero, Real.cos_zero, mul_one] at P
  have top : ∫ ξ : Fin d → ℝ, rawWave q ξ * Real.exp (-s * euclid ξ ^ 2) ≤ waveMass d := by
    rw [P, waveMass, ← bell_total]
    refine mul_le_mul_of_nonneg_left (integral_mono (shifted_int 0 s) (bell_int (by norm_num)) fun v => ?_) (by have := Real.pi_pos; positivity)
    exact mul_le_of_le_one_left (Real.exp_pos _).le (powBell_le _)
  calc ∫ ξ in Metric.closedBall (0 : Fin d → ℝ) (n + 1), ‖rawWave q ξ‖ ≤ ∫ ξ in Metric.closedBall (0 : Fin d → ℝ) (n + 1), Real.exp (d ^ 2) * (rawWave q ξ * Real.exp (-s * euclid ξ ^ 2)) := by
        refine setIntegral_mono_on (co.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (I.const_mul _).integrableOn measurableSet_closedBall fun ξ hξ => ?_
        rw [mem_closedBall_zero_iff] at hξ
        have w0 := rawWave_nonneg q0 q2 ξ
        have e : euclid ξ ≤ d * (n + 1) := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · have : ξ = 0 := Subsingleton.elim _ _
            rw [this, euclid_zero_iff.2 rfl]; positivity
          · exact (euclid_le_sup hd ξ).trans (mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg d))
        have e2 : s * euclid ξ ^ 2 ≤ d ^ 2 := by
          have := pow_le_pow_left₀ (euclid_nonneg ξ) e 2
          rw [hs, one_div, inv_mul_le_iff₀ (by positivity)]; linarith [mul_pow (d:ℝ) (n + 1) 2]
        rw [Real.norm_of_nonneg w0]
        have : 1 ≤ Real.exp (d ^ 2) * Real.exp (-s * euclid ξ ^ 2) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        calc _ ≤ rawWave q ξ * (Real.exp (d ^ 2) * Real.exp (-s * euclid ξ ^ 2)) := le_mul_of_one_le_right w0 this
          _ = _ := by ring
    _ ≤ ∫ ξ : Fin d → ℝ, Real.exp (d ^ 2) * (rawWave q ξ * Real.exp (-s * euclid ξ ^ 2)) :=
        setIntegral_le_integral (I.const_mul _) (.of_forall fun ξ => by have := rawWave_nonneg q0 q2 ξ; positivity)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left top (Real.exp_pos _).le

/-- **Inversion.** -/
lemma rawWave_inv (q0 : 0 < q) (q2 : q < 2) (z : Fin d → ℝ) : ∫ ξ, rawWave q ξ * Real.cos (ξ ⬝ᵥ z) = waveMass d * powBell q z := by
  have mE := euclid_measurable (d := d)
  let T : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have T0 : ∀ n, 0 < T n := fun n => by positivity
  have Tl : Tendsto T atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have co := rawWave_cont (d := d) q0
  have L1 : Tendsto (fun n => ∫ ξ : Fin d → ℝ, rawWave q ξ * Real.cos (ξ ⬝ᵥ z) * Real.exp (-T n * euclid ξ ^ 2)) atTop (𝓝 (∫ ξ, rawWave q ξ * Real.cos (ξ ⬝ᵥ z))) := by
    refine tendsto_integral_of_dominated_convergence (rawWave q) (fun n => ((co.measurable.mul (Real.continuous_cos.measurable.comp (measurable_dot z))).mul (by fun_prop)).aestronglyMeasurable) (rawWave_int q0 q2) (fun n => .of_forall fun ξ => ?_) (.of_forall fun ξ => ?_)
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (rawWave_nonneg q0 q2 ξ), Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      refine mul_le_of_le_one_right (rawWave_nonneg q0 q2 ξ) (mul_le_one₀ (Real.abs_cos_le_one _) (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_))
      nlinarith [mul_nonneg (T0 n).le (sq_nonneg (euclid ξ))]
    · have : Tendsto (fun n => Real.exp (-T n * euclid ξ ^ 2)) atTop (𝓝 (Real.exp (-0 * euclid ξ ^ 2))) := (Real.continuous_exp.tendsto _).comp (Tl.neg.mul_const _)
      have := this.const_mul (rawWave q ξ * Real.cos (ξ ⬝ᵥ z))
      simpa using this
  have cB : 0 < q → Continuous (powBell q : (Fin d → ℝ) → ℝ) := fun h => by
    have : Continuous (euclid : (Fin d → ℝ) → ℝ) := by unfold euclid; fun_prop
    exact Real.continuous_exp.comp (this.rpow_const fun _ => .inr h.le).neg
  have L2 : Tendsto (fun n => Real.pi ^ ((d:ℝ) / 2) * ∫ v : Fin d → ℝ, powBell q (z + √(T n) • v) * Real.exp (-(1 / 4) * euclid v ^ 2)) atTop (𝓝 (Real.pi ^ ((d:ℝ) / 2) * ∫ v : Fin d → ℝ, powBell q z * Real.exp (-(1 / 4) * euclid v ^ 2))) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun v => Real.exp (-(1 / 4) * euclid v ^ 2)) (fun n => (shifted_int z (T n)).aestronglyMeasurable) (bell_int (by norm_num)) (fun n => .of_forall fun v => ?_) (.of_forall fun v => ?_))
    · rw [Real.norm_of_nonneg (mul_nonneg (powBell_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (powBell_le _)
    · refine Tendsto.mul_const _ ?_
      have a : Tendsto (fun n => z + √(T n) • v) atTop (𝓝 (z + √0 • v)) := (((Real.continuous_sqrt.tendsto 0).comp Tl).smul_const v).const_add z
      have := ((cB q0).tendsto _).comp a
      rw [Real.sqrt_zero, zero_smul, add_zero] at this
      exact this
  rw [integral_const_mul, bell_total] at L2
  have := tendsto_nhds_unique (L1.congr fun n => bell_pairing q0 (T0 n) z) L2
  rw [this, waveMass]; ring

/-- The density. -/
noncomputable def stableDensity (d : ℕ) (q : ℝ) (ξ : Fin d → ℝ) : ℝ := (waveMass d)⁻¹ * rawWave q ξ

lemma stable_kern (q0 : 0 < q) (q2 : q < 2) (z : Fin d → ℝ) : kern (stableDensity d q) z = 1 - Real.exp (-euclid z ^ q) := by
  have W := waveMass_pos (d := d)
  have a := rawWave_inv (d := d) q0 q2 z
  have b := rawWave_inv (d := d) q0 q2 0
  have z1 : powBell q (0 : Fin d → ℝ) = 1 := by simp [powBell, euclid_zero_iff.2 rfl, Real.zero_rpow q0.ne']
  simp only [dotProduct_zero, Real.cos_zero, mul_one, z1] at b
  have I := rawWave_int (d := d) q0 q2
  have J : Integrable fun ξ : Fin d → ℝ => rawWave q ξ * Real.cos (ξ ⬝ᵥ z) := by
    refine I.mono' ((rawWave_cont q0).measurable.mul (Real.continuous_cos.measurable.comp (measurable_dot z))).aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (rawWave_nonneg q0 q2 ξ)]; exact mul_le_of_le_one_right (rawWave_nonneg q0 q2 ξ) (Real.abs_cos_le_one _)
  have : kern (stableDensity d q) z = (waveMass d)⁻¹ * ((∫ ξ : Fin d → ℝ, rawWave q ξ) - ∫ ξ, rawWave q ξ * Real.cos (ξ ⬝ᵥ z)) := by
    rw [← integral_sub I J, ← integral_const_mul]; unfold kern stableDensity
    exact integral_congr_ae (.of_forall fun ξ => by ring)
  rw [this, a, b, show waveMass d - waveMass d * powBell q z = waveMass d * (1 - powBell q z) by ring, ← mul_assoc, inv_mul_cancel₀ W.ne', one_mul]; rfl

/-- The weight that a bell curve does not see. -/
noncomputable def lost (d : ℕ) (q s : ℝ) : ℝ := ∫ ξ : Fin d → ℝ, stableDensity d q ξ * (1 - Real.exp (-s * euclid ξ ^ 2))

lemma stable_facts (q0 : 0 < q) (q2 : q < 2) : Integrable (stableDensity d q) ∧ (∀ ξ, 0 ≤ stableDensity d q ξ) ∧ ∀ ξ η : Fin d → ℝ, euclid ξ ≤ euclid η → stableDensity d q η ≤ stableDensity d q ξ :=
  ⟨(rawWave_int q0 q2).const_mul _, fun ξ => mul_nonneg (inv_nonneg.2 waveMass_pos.le) (rawWave_nonneg q0 q2 ξ), fun ξ η h => mul_le_mul_of_nonneg_left (powBell_falls q0 q2 ξ η h).2 (inv_nonneg.2 waveMass_pos.le)⟩

lemma lost_int (q0 : 0 < q) (q2 : q < 2) {s : ℝ} (s0 : 0 < s) : Integrable fun ξ : Fin d → ℝ => stableDensity d q ξ * (1 - Real.exp (-s * euclid ξ ^ 2)) := by
  have mE := euclid_measurable (d := d)
  obtain ⟨I, p, -⟩ := stable_facts (d := d) q0 q2
  refine I.mono' (I.aestronglyMeasurable.mul (by fun_prop : Measurable _).aestronglyMeasurable) (.of_forall fun ξ => ?_)
  have e1 : Real.exp (-s * euclid ξ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg s0.le (sq_nonneg (euclid ξ))])
  rw [Real.norm_of_nonneg (mul_nonneg (p ξ) (by linarith))]
  exact mul_le_of_le_one_right (p ξ) (by linarith [Real.exp_pos (-s * euclid ξ ^ 2)])

lemma lost_eq (q0 : 0 < q) (q2 : q < 2) {s : ℝ} (s0 : 0 < s) :
    lost d q s = (waveMass d)⁻¹ * Real.pi ^ ((d:ℝ) / 2) * ∫ v : Fin d → ℝ, (1 - Real.exp (-(s ^ (q / 2) * euclid v ^ q))) * Real.exp (-(1 / 4) * euclid v ^ 2) := by
  have W := waveMass_pos (d := d)
  have mE := euclid_measurable (d := d)
  have b := rawWave_inv (d := d) q0 q2 0
  have z1 : powBell q (0 : Fin d → ℝ) = 1 := by simp [powBell, euclid_zero_iff.2 rfl, Real.zero_rpow q0.ne']
  simp only [dotProduct_zero, Real.cos_zero, mul_one, z1] at b
  have P := bell_pairing (d := d) q0 s0 0
  simp only [dotProduct_zero, Real.cos_zero, mul_one, zero_add] at P
  have sc : ∀ v : Fin d → ℝ, powBell q (√s • v) = Real.exp (-(s ^ (q / 2) * euclid v ^ q)) := fun v => by
    unfold powBell; rw [euclid_smul, abs_of_nonneg (Real.sqrt_nonneg s), Real.mul_rpow (Real.sqrt_nonneg s) (euclid_nonneg v), Real.sqrt_eq_rpow, ← Real.rpow_mul s0.le]; congr 4; ring
  have I := rawWave_int (d := d) q0 q2
  have J : Integrable fun ξ : Fin d → ℝ => rawWave q ξ * Real.exp (-s * euclid ξ ^ 2) := by
    refine I.mono' (I.aestronglyMeasurable.mul (by fun_prop : Measurable _).aestronglyMeasurable) (.of_forall fun ξ => ?_)
    have w0 := rawWave_nonneg q0 q2 ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right w0 (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg s0.le (sq_nonneg (euclid ξ))]))
  have h : lost d q s = (waveMass d)⁻¹ * ((∫ ξ : Fin d → ℝ, rawWave q ξ) - ∫ ξ : Fin d → ℝ, rawWave q ξ * Real.exp (-s * euclid ξ ^ 2)) := by
    rw [← integral_sub I J, ← integral_const_mul]; unfold lost stableDensity
    exact integral_congr_ae (.of_forall fun ξ => by ring)
  have S := shifted_int (d := d) (q := q) 0 s
  simp only [zero_add] at S
  rw [h, b, P, waveMass, ← bell_total, ← mul_sub, ← integral_sub (bell_int (by norm_num)) S, mul_assoc]
  congr 2
  exact integral_congr_ae (.of_forall fun v => by simp only [sc]; ring)

lemma lost_upper (q0 : 0 < q) (q2 : q < 2) : ∃ B, 0 < B ∧ ∀ s, 0 < s → lost d q s ≤ B * s ^ (q / 2) := by
  have mE := euclid_measurable (d := d)
  have W := waveMass_pos (d := d)
  have pp := Real.pi_pos
  have I : Integrable fun v : Fin d → ℝ => euclid v ^ q * Real.exp (-(1 / 4) * euclid v ^ 2) := by
    refine ((bell_int (d := d) (show (0:ℝ) < 1 / 8 by norm_num)).const_mul 9).mono' (by fun_prop) (.of_forall fun v => ?_)
    have e0 := euclid_nonneg v
    have p : euclid v ^ q ≤ 1 + euclid v ^ 2 := by
      rcases le_total (euclid v) 1 with h | h
      · exact (Real.rpow_le_one e0 h q0.le).trans (by linarith [sq_nonneg (euclid v)])
      · have := Real.rpow_le_rpow_of_exponent_le h q2.le; rw [Real.rpow_two] at this; linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have e : Real.exp (-(1 / 4) * euclid v ^ 2) = Real.exp (-(1 / 8) * euclid v ^ 2) * Real.exp (-(1 / 8 * euclid v ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    have x := Real.add_one_le_exp (1 / 8 * euclid v ^ 2)
    have y : (1 + euclid v ^ 2) * Real.exp (-(1 / 8 * euclid v ^ 2)) ≤ 9 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; nlinarith [sq_nonneg (euclid v)]
    calc _ ≤ (1 + euclid v ^ 2) * Real.exp (-(1 / 4) * euclid v ^ 2) := by gcongr
      _ = Real.exp (-(1 / 8) * euclid v ^ 2) * ((1 + euclid v ^ 2) * Real.exp (-(1 / 8 * euclid v ^ 2))) := by rw [e]; ring
      _ ≤ Real.exp (-(1 / 8) * euclid v ^ 2) * 9 := by gcongr
      _ = _ := mul_comm _ _
  have J0 : 0 ≤ ∫ v : Fin d → ℝ, euclid v ^ q * Real.exp (-(1 / 4) * euclid v ^ 2) := integral_nonneg fun v => by have := euclid_nonneg v; positivity
  refine ⟨(waveMass d)⁻¹ * Real.pi ^ ((d:ℝ) / 2) * (∫ v : Fin d → ℝ, euclid v ^ q * Real.exp (-(1 / 4) * euclid v ^ 2)) + 1, by positivity, fun s s0 => ?_⟩
  have sp : 0 < s ^ (q / 2) := by positivity
  rw [lost_eq q0 q2 s0]
  have : ∫ v : Fin d → ℝ, (1 - Real.exp (-(s ^ (q / 2) * euclid v ^ q))) * Real.exp (-(1 / 4) * euclid v ^ 2) ≤ ∫ v : Fin d → ℝ, s ^ (q / 2) * (euclid v ^ q * Real.exp (-(1 / 4) * euclid v ^ 2)) := by
    refine integral_mono_of_nonneg (.of_forall fun v => ?_) (I.const_mul _) (.of_forall fun v => ?_)
    · have e0 := euclid_nonneg v
      have t : 0 ≤ s ^ (q / 2) * euclid v ^ q := by positivity
      exact mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) (Real.exp_pos _).le
    · simp only; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(s ^ (q / 2) * euclid v ^ q))]) (Real.exp_pos _).le
  rw [integral_const_mul] at this
  calc _ ≤ (waveMass d)⁻¹ * Real.pi ^ ((d:ℝ) / 2) * (s ^ (q / 2) * ∫ v : Fin d → ℝ, euclid v ^ q * Real.exp (-(1 / 4) * euclid v ^ 2)) := by gcongr
    _ ≤ _ := by rw [add_mul]; linarith

lemma lost_lower (hd : 1 ≤ d) (q0 : 0 < q) (q2 : q < 2) : ∃ b, 0 < b ∧ ∀ s, 0 < s → s ≤ 1 → b * s ^ (q / 2) ≤ lost d q s := by
  have mE := euclid_measurable (d := d)
  have W := waveMass_pos (d := d)
  have pp := Real.pi_pos
  have nn : ∀ {θ : ℝ} (v : Fin d → ℝ), 0 ≤ θ → 0 ≤ 1 - Real.exp (-(θ * euclid v ^ q)) := fun v h => sub_nonneg.2 (Real.exp_le_one_iff.2 (by have := Real.rpow_nonneg (euclid_nonneg v) q; nlinarith [mul_nonneg h this]))
  have I : ∀ θ : ℝ, 0 ≤ θ → Integrable fun v : Fin d → ℝ => (1 - Real.exp (-(θ * euclid v ^ q))) * Real.exp (-(1 / 4) * euclid v ^ 2) := fun θ h => by
    refine (bell_int (d := d) (show (0:ℝ) < 1 / 4 by norm_num)).mono' (by fun_prop) (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (nn v h) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [Real.exp_pos (-(θ * euclid v ^ q))])
  have pos : 0 < ∫ v : Fin d → ℝ, (1 - Real.exp (-(1 * euclid v ^ q))) * Real.exp (-(1 / 4) * euclid v ^ 2) := by
    refine (integral_pos_iff_support_of_nonneg (fun v => mul_nonneg (nn v zero_le_one) (Real.exp_pos _).le) (I 1 zero_le_one)).2 ?_
    have : ({0}ᶜ : Set (Fin d → ℝ)) ⊆ Function.support fun v : Fin d → ℝ => (1 - Real.exp (-(1 * euclid v ^ q))) * Real.exp (-(1 / 4) * euclid v ^ 2) := fun v hv => by
      have : 0 < euclid v ^ q := Real.rpow_pos_of_pos (euclid_pos hv) _
      have : 0 < 1 - Real.exp (-(1 * euclid v ^ q)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      exact (mul_pos this (Real.exp_pos _)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono this)
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact (isOpen_compl_singleton).measure_pos _ ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩
  refine ⟨(waveMass d)⁻¹ * Real.pi ^ ((d:ℝ) / 2) * ∫ v : Fin d → ℝ, (1 - Real.exp (-(1 * euclid v ^ q))) * Real.exp (-(1 / 4) * euclid v ^ 2), by positivity, fun s s0 s1 => ?_⟩
  set θ := s ^ (q / 2) with hθ
  have t0 : 0 ≤ θ := by positivity
  have t1 : θ ≤ 1 := Real.rpow_le_one s0.le s1 (by linarith)
  rw [lost_eq q0 q2 s0, ← hθ, mul_assoc, mul_comm _ θ, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono ((I 1 zero_le_one).const_mul θ) (I θ t0) fun v => ?_) (by positivity)
  have c := convexOn_exp.2 (mem_univ (-(1 * euclid v ^ q))) (mem_univ (0:ℝ)) t0 (sub_nonneg.2 t1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at c
  rw [show θ * -(1 * euclid v ^ q) = -(θ * euclid v ^ q) by ring] at c
  simp only; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma half_lost {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 2 * (1 - Real.exp (-x)) := by
  have : Real.exp (-x) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp x]
  linarith

/-- The density is at most a constant times `|ξ| ^ (-(d + q))`. -/
lemma stable_high (hd : 1 ≤ d) (q0 : 0 < q) (q2 : q < 2) : ∃ C, 0 < C ∧ ∀ ξ : Fin d → ℝ, ξ ≠ 0 → stableDensity d q ξ ≤ C * euclid ξ ^ (-(d + q)) := by
  obtain ⟨B, B0, hB⟩ := lost_upper (d := d) q0 q2
  obtain ⟨I, p, mono⟩ := stable_facts (d := d) q0 q2
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have r0 : 0 < √(d:ℝ) := Real.sqrt_pos.2 d0
  refine ⟨2 * B * 2 ^ q * (2 * √d) ^ d, by positivity, fun ξ hξ => ?_⟩
  set ρ := euclid ξ with hρ
  have ρ0 : 0 < ρ := euclid_pos hξ
  set h := ρ / (2 * √d) with hh
  have h0 : 0 < h := by positivity
  let Q : Set (Fin d → ℝ) := Icc (fun _ => h) fun _ => 2 * h
  have vol : volume.real Q = h ^ d := by
    unfold Q Measure.real; rw [Real.volume_Icc_pi_toReal (fun _ => by linarith)]; simp; congr 1; ring
  have hq : h ^ 2 * d = ρ ^ 2 / 4 := by rw [hh, div_pow, mul_pow, Real.sq_sqrt d0.le]; field_simp; norm_num
  have inQ : ∀ η ∈ Q, euclid η ≤ ρ ∧ ρ ^ 2 / 4 ≤ euclid η ^ 2 := fun η hη => by
    have a : ∀ i, h ≤ η i := fun i => hη.1 i
    have b : ∀ i, η i ≤ 2 * h := fun i => hη.2 i
    constructor
    · refine le_of_sq_le_sq ?_ ρ0.le
      rw [euclid_sq]
      calc _ ≤ ∑ _i : Fin d, (2 * h) ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (h0.le.trans (a i)) (b i) 2
        _ = ρ ^ 2 := by simp; nlinarith
    · rw [euclid_sq η]
      calc _ = ∑ _i : Fin d, h ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
        _ ≤ _ := sum_le_sum fun i _ => pow_le_pow_left₀ h0.le (a i) 2
  have s0 : 0 < 4 / ρ ^ 2 := by positivity
  have mQ : MeasurableSet Q := measurableSet_Icc
  have key : stableDensity d q ξ * h ^ d ≤ 2 * lost d q (4 / ρ ^ 2) := by
    have L := lost_int (d := d) q0 q2 s0
    have ln : ∀ η : Fin d → ℝ, 0 ≤ stableDensity d q η * (1 - Real.exp (-(4 / ρ ^ 2) * euclid η ^ 2)) := fun η => mul_nonneg (p η) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg s0.le (sq_nonneg (euclid η))])))
    calc _ = ∫ _η in Q, stableDensity d q ξ := by rw [setIntegral_const, vol, smul_eq_mul, mul_comm]
      _ ≤ ∫ η in Q, 2 * (stableDensity d q η * (1 - Real.exp (-(4 / ρ ^ 2) * euclid η ^ 2))) := by
          refine setIntegral_mono_on (integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)) (L.const_mul 2).integrableOn mQ fun η hη => ?_
          obtain ⟨a, b⟩ := inQ η hη
          have x : 1 ≤ 4 / ρ ^ 2 * euclid η ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          have := half_lost x
          rw [← neg_mul] at this
          calc _ ≤ stableDensity d q η * 1 := by rw [mul_one]; exact mono η ξ a
            _ ≤ stableDensity d q η * (2 * (1 - Real.exp (-(4 / ρ ^ 2) * euclid η ^ 2))) := mul_le_mul_of_nonneg_left this (p η)
            _ = _ := by ring
      _ ≤ ∫ η : Fin d → ℝ, 2 * (stableDensity d q η * (1 - Real.exp (-(4 / ρ ^ 2) * euclid η ^ 2))) := setIntegral_le_integral (L.const_mul 2) (.of_forall fun η => mul_nonneg two_pos.le (ln η))
      _ = _ := integral_const_mul _ _
  have e1 : (4 / ρ ^ 2) ^ (q / 2) = 2 ^ q * ρ ^ (-q) := by
    rw [show 4 / ρ ^ 2 = (2 / ρ) ^ 2 by rw [div_pow]; norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2:ℕ):ℝ) * (q / 2) = q by push_cast; ring, Real.div_rpow two_pos.le ρ0.le, Real.rpow_neg ρ0.le]; rfl
  have e2 : ρ ^ (-(d + q)) = ρ ^ (-q) * (ρ ^ d)⁻¹ := by rw [← Real.rpow_natCast ρ d, ← Real.rpow_neg ρ0.le, ← Real.rpow_add ρ0]; congr 1; ring
  have := key.trans (mul_le_mul_of_nonneg_left (hB _ s0) two_pos.le)
  rw [← le_div_iff₀ (by positivity)] at this
  refine this.trans (le_of_eq ?_)
  rw [e1, e2, hh, div_pow]; field_simp

/-- The density is at least a constant times `(1 + |ξ|) ^ (-(d + q))`. -/
lemma stable_low (hd : 1 ≤ d) (q0 : 0 < q) (q2 : q < 2) : ∃ c, 0 < c ∧ ∀ ξ : Fin d → ℝ, c * (1 + ‖ξ‖) ^ (-(d + q)) ≤ stableDensity d q ξ := by
  obtain ⟨B, B0, hB⟩ := lost_upper (d := d) q0 q2
  obtain ⟨b, b0, hb⟩ := lost_lower (d := d) hd q0 q2
  obtain ⟨I, p, mono⟩ := stable_facts (d := d) q0 q2
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  -- the two radii
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * B * δ ^ (2 - q) ≤ b / 4 := by
    refine ⟨min 1 ((b / (8 * B)) ^ (1 / (2 - q))), by positivity, min_le_left _ _, ?_⟩
    have : min 1 ((b / (8 * B)) ^ (1 / (2 - q))) ^ (2 - q) ≤ b / (8 * B) := by
      calc _ ≤ ((b / (8 * B)) ^ (1 / (2 - q))) ^ (2 - q) := Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by linarith)
        _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    calc _ ≤ 2 * B * (b / (8 * B)) := by gcongr
      _ = _ := by field_simp; norm_num
  obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 < M ∧ 2 * B * M ^ (-q) ≤ b / 4 := by
    refine ⟨(b / (8 * B)) ^ (-(1 / q)), by positivity, ?_⟩
    rw [← Real.rpow_mul (by positivity), show -(1 / q) * -q = 1 by field_simp, Real.rpow_one]
    exact le_of_eq (by field_simp; norm_num)
  -- at the distance `δ r`
  have main : ∀ (r : ℝ) (ξ : Fin d → ℝ), 1 ≤ r → euclid ξ = δ * r → b / 2 * r ^ (-q) ≤ stableDensity d q ξ * (2 * M * r) ^ d := fun r ξ r1 hξ => by
    have r0 : 0 < r := by linarith
    have sq : ∀ t : ℝ, 0 < t → (1 / t ^ 2) ^ (q / 2) = t ^ (-q) := fun t t0 => by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul t0.le, show ((2:ℕ):ℝ) * (q / 2) = q by push_cast; ring, Real.rpow_neg t0.le]
    have dr : 0 < δ * r := by positivity
    have Mr : 0 < M * r := by positivity
    have l0 := hb (1 / r ^ 2) (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ r1)
    have l1 := hB (1 / (δ * r) ^ 2) (by positivity)
    have l2 := hB (1 / (M * r) ^ 2) (by positivity)
    rw [sq _ r0] at l0; rw [sq _ dr] at l1; rw [sq _ Mr] at l2
    let Q : Set (Fin d → ℝ) := Icc (fun _ => -(M * r)) fun _ => M * r
    have vol : volume.real Q = (2 * M * r) ^ d := by
      unfold Q Measure.real; rw [Real.volume_Icc_pi_toReal (fun _ => by linarith)]; simp; congr 1; ring
    have fQ : volume Q ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have L := fun (s : ℝ) (h : 0 < s) => lost_int (d := d) q0 q2 h
    have iQ : Integrable (Q.indicator fun _ => stableDensity d q ξ) := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const fQ)
    have en : ∀ (s : ℝ) (η : Fin d → ℝ), 0 < s → 0 ≤ 1 - Real.exp (-s * euclid η ^ 2) ∧ 1 - Real.exp (-s * euclid η ^ 2) ≤ 1 := fun s η h =>
      ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg h.le (sq_nonneg (euclid η))])), by linarith [Real.exp_pos (-s * euclid η ^ 2)]⟩
    have pt : ∀ η : Fin d → ℝ, stableDensity d q η * (1 - Real.exp (-(1 / r ^ 2) * euclid η ^ 2)) ≤
        2 * δ ^ 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (δ * r) ^ 2) * euclid η ^ 2))) + Q.indicator (fun _ => stableDensity d q ξ) η + 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (M * r) ^ 2) * euclid η ^ 2))) := fun η => by
      have a1 := en (1 / r ^ 2) η (by positivity)
      have a2 := en (1 / (δ * r) ^ 2) η (by positivity)
      have a3 := en (1 / (M * r) ^ 2) η (by positivity)
      have t1 : 0 ≤ 2 * δ ^ 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (δ * r) ^ 2) * euclid η ^ 2))) := mul_nonneg (by positivity) (mul_nonneg (p η) a2.1)
      have t2 : 0 ≤ Q.indicator (fun _ => stableDensity d q ξ) η := indicator_nonneg (fun _ _ => p ξ) η
      have t3 : 0 ≤ 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (M * r) ^ 2) * euclid η ^ 2))) := mul_nonneg two_pos.le (mul_nonneg (p η) a3.1)
      have full : stableDensity d q η * (1 - Real.exp (-(1 / r ^ 2) * euclid η ^ 2)) ≤ stableDensity d q η := mul_le_of_le_one_right (p η) a1.2
      rcases le_or_gt (euclid η) (δ * r) with h | h
      · set x := 1 / (δ * r) ^ 2 * euclid η ^ 2 with hx
        have x0 : 0 ≤ x := by positivity
        have x1 : x ≤ 1 := by rw [hx, one_div, inv_mul_le_iff₀ (by positivity), mul_one]; exact pow_le_pow_left₀ (euclid_nonneg η) h 2
        have e1 : 1 / r ^ 2 * euclid η ^ 2 = δ ^ 2 * x := by rw [hx]; field_simp
        have f1 : 1 - Real.exp (-(1 / r ^ 2) * euclid η ^ 2) ≤ δ ^ 2 * x := by rw [neg_mul, e1]; linarith [Real.add_one_le_exp (-(δ ^ 2 * x))]
        have f2 : x ≤ 2 * (1 - Real.exp (-(1 / (δ * r) ^ 2) * euclid η ^ 2)) := by
          rw [neg_mul, ← hx]
          have : Real.exp (-x) ≤ 1 / (1 + x) := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
          have h3 : 1 / (1 + x) ≤ 1 - x / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        have f3 : 1 - Real.exp (-(1 / r ^ 2) * euclid η ^ 2) ≤ δ ^ 2 * (2 * (1 - Real.exp (-(1 / (δ * r) ^ 2) * euclid η ^ 2))) := f1.trans (mul_le_mul_of_nonneg_left f2 (by positivity))
        have := mul_le_mul_of_nonneg_left f3 (p η)
        linarith
      · by_cases hQ : η ∈ Q
        · have : stableDensity d q η ≤ stableDensity d q ξ := mono ξ η (by rw [hξ]; exact h.le)
          rw [indicator_of_mem hQ] at t2 ⊢; linarith
        · have far : M * r ≤ euclid η := by
            by_contra hh; push Not at hh
            refine hQ (mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩) <;>
            · have := abs_le.1 (((norm_le_pi_norm η i).trans (sup_le_euclid η)).trans hh.le)
              first | exact this.1 | exact this.2
          have x : 1 ≤ 1 / (M * r) ^ 2 * euclid η ^ 2 := by rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]; exact pow_le_pow_left₀ Mr.le far 2
          have h2 := half_lost x
          rw [← neg_mul] at h2
          have := mul_le_mul_of_nonneg_left h2 (p η)
          linarith
    have P0 : 0 < 1 / r ^ 2 := by positivity
    have P1 : 0 < 1 / (δ * r) ^ 2 := by positivity
    have P2 : 0 < 1 / (M * r) ^ 2 := by positivity
    have T := integral_mono (L _ P0) ((((L _ P1).const_mul (2 * δ ^ 2)).add iQ).add ((L _ P2).const_mul 2)) pt
    have A2 : ∫ η : Fin d → ℝ, (2 * δ ^ 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (δ * r) ^ 2) * euclid η ^ 2))) + Q.indicator (fun _ => stableDensity d q ξ) η + 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (M * r) ^ 2) * euclid η ^ 2)))) =
        (∫ η : Fin d → ℝ, 2 * δ ^ 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (δ * r) ^ 2) * euclid η ^ 2)))) + (∫ η, Q.indicator (fun _ => stableDensity d q ξ) η) + ∫ η : Fin d → ℝ, 2 * (stableDensity d q η * (1 - Real.exp (-(1 / (M * r) ^ 2) * euclid η ^ 2))) := by
      rw [← integral_add ((L _ P1).const_mul (2 * δ ^ 2)) iQ]
      exact integral_add (((L _ P1).const_mul (2 * δ ^ 2)).add iQ) ((L _ P2).const_mul 2)
    replace T := T.trans (le_of_eq A2)
    rw [integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at T
    change lost d q (1 / r ^ 2) ≤ 2 * δ ^ 2 * lost d q (1 / (δ * r) ^ 2) + volume.real Q * stableDensity d q ξ + 2 * lost d q (1 / (M * r) ^ 2) at T
    rw [vol] at T
    have rq : 0 < r ^ (-q) := by positivity
    have u1 : 2 * δ ^ 2 * lost d q (1 / (δ * r) ^ 2) ≤ b / 4 * r ^ (-q) := by
      calc _ ≤ 2 * δ ^ 2 * (B * (δ * r) ^ (-q)) := by gcongr
        _ = 2 * B * δ ^ (2 - q) * r ^ (-q) := by
            rw [Real.mul_rpow δ0.le r0.le, sub_eq_add_neg, Real.rpow_add δ0, Real.rpow_two]; ring
        _ ≤ _ := by gcongr
    have u2 : 2 * lost d q (1 / (M * r) ^ 2) ≤ b / 4 * r ^ (-q) := by
      calc _ ≤ 2 * (B * (M * r) ^ (-q)) := by gcongr
        _ = 2 * B * M ^ (-q) * r ^ (-q) := by rw [Real.mul_rpow M0.le r0.le]; ring
        _ ≤ _ := by gcongr
    linarith
  have dd : 0 < (d:ℝ) / δ := by positivity
  refine ⟨b / 2 * ((2 * M) ^ d)⁻¹ * (d / δ) ^ (-(d + q)), by positivity, fun ξ => ?_⟩
  set r := max 1 (euclid ξ / δ) with hr
  have r1 : 1 ≤ r := le_max_left _ _
  have r0 : 0 < r := by linarith
  let η : Fin d → ℝ := Pi.single ⟨0, hd⟩ (δ * r)
  have eη : euclid η = δ * r := by
    refine (sq_eq_sq₀ (euclid_nonneg _) (by positivity)).1 ?_
    rw [euclid_sq]; simp [η, Pi.single_apply, ite_pow]
  have le : euclid ξ ≤ euclid η := by
    rw [eη, ← div_le_iff₀' δ0]; exact le_max_right _ _
  have m := main r η r1 eη
  have n0 := norm_nonneg ξ
  have rb : r ≤ d / δ * (1 + ‖ξ‖) := by
    refine max_le ?_ ?_
    · have : 1 ≤ d / δ := by rw [le_div_iff₀ δ0]; linarith
      nlinarith
    · rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((euclid_le_sup hd ξ).trans ?_) δ0.le
      nlinarith
  have e2 : r ^ (-(d + q)) = r ^ (-q) * (r ^ d)⁻¹ := by rw [← Real.rpow_natCast r d, ← Real.rpow_neg r0.le, ← Real.rpow_add r0]; congr 1; ring
  calc _ = b / 2 * ((2 * M) ^ d)⁻¹ * (d / δ * (1 + ‖ξ‖)) ^ (-(d + q)) := by rw [Real.mul_rpow dd.le (by positivity)]; ring
    _ ≤ b / 2 * ((2 * M) ^ d)⁻¹ * r ^ (-(d + q)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos r0 rb (by linarith)) (by positivity)
    _ ≤ stableDensity d q η := by
        rw [e2, ← div_le_div_iff_of_pos_right (c := ((2 * M * r) ^ d)⁻¹) (by positivity), div_inv_eq_mul, div_inv_eq_mul]
        refine le_trans (le_of_eq ?_) m
        rw [mul_pow (2 * M) r]; field_simp
    _ ≤ _ := mono ξ η le

/-- The density satisfies the condition on the spectrum. -/
theorem stable_spectrum (hd : 1 ≤ d) (q0 : 0 < q) (q2 : q < 2) : ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ Spectrum ((d + q) / 2) c₁ c₂ (stableDensity d q) := by
  obtain ⟨c, c0, low⟩ := stable_low (d := d) hd q0 q2
  obtain ⟨C, C0, high⟩ := stable_high (d := d) hd q0 q2
  obtain ⟨I, p, -⟩ := stable_facts (d := d) q0 q2
  have me : Measurable (stableDensity d q) := (rawWave_cont q0).measurable.const_mul _
  have e : -(2 * (((d:ℝ) + q) / 2)) = -(d + q) := by ring
  have le : ∀ ξ : Fin d → ℝ, min 1 (‖ξ‖ ^ 2) * stableDensity d q ξ ≤ stableDensity d q ξ := fun ξ => mul_le_of_le_one_left (p ξ) (min_le_left _ _)
  have J : Integrable fun ξ : Fin d → ℝ => min 1 (‖ξ‖ ^ 2) * stableDensity d q ξ :=
    I.mono' ((measurable_const.min (measurable_norm.pow_const 2)).mul me).aestronglyMeasurable (.of_forall fun ξ => by rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (p ξ))]; exact le ξ)
  have I0 : 0 ≤ ∫ ξ, stableDensity d q ξ := integral_nonneg p
  refine ⟨c, C + ∫ ξ, stableDensity d q ξ, c0, by positivity, me, fun ξ => by rw [e]; exact low ξ, fun ξ hξ => ?_, J, (integral_mono J I le).trans (by linarith)⟩
  rw [e]
  have n := norm_pos_iff.2 hξ
  calc _ ≤ C * euclid ξ ^ (-(d + q)) := high ξ hξ
    _ ≤ C * ‖ξ‖ ^ (-(d + q)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos n (sup_le_euclid ξ) (by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)) C0.le
    _ ≤ _ := by gcongr; linarith

/-- **The kernel `1 - exp (-|z| ^ q)`** satisfies both conditions of the kernel law with calibration error, for `1 < q < 2`. -/
theorem exp_conditions (hd : 1 ≤ d) (h1 : 1 < q) (h2 : q < 2) : (∀ z : Fin d → ℝ, fieldKer (expField q) z = 1 - Real.exp (-euclid z ^ q)) ∧ (∀ z, kern (stableDensity d q) z = 1 - Real.exp (-euclid z ^ q)) ∧
    (∃ (D : ℕ) (C : ℝ), 0 < C ∧ IsField (expField q : (Fin d → ℝ) → Fin d → ℝ) (q - 1) D C) ∧ ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ Spectrum ((d + q) / 2) c₁ c₂ (stableDensity d q) :=
  ⟨(exp_field hd h1).1, stable_kern (by linarith) h2, (exp_field hd h1).2, stable_spectrum hd (by linarith) h2⟩

end BlendAudit
