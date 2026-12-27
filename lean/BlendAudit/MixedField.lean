import BlendAudit.ExpKernel

/-!
# Fields that are mixtures of bell curves

Let `ρ ≥ 0` be bounded and at most `A λ ^ (-q / 2)`. The field `z ∫ exp (-λ |z| ^ 2) ρ λ dλ` over `λ > 0` satisfies the condition on cells with the order `q - 1`, for every `q > 1`. No power and no logarithm at the origin has to be singled
out: on a cell of side `l` the part with `λ ≤ l ^ (-2)` is close to a polynomial, and the rest is small.
-/

open Finset MeasureTheory Set

namespace BlendAudit

variable {d : ℕ} {q A : ℝ} {ρ : ℝ → ℝ}

/-- The mixture of bell curves with the weight `ρ`. -/
noncomputable def mixField (ρ : ℝ → ℝ) (z : Fin d → ℝ) : Fin d → ℝ := (∫ t in Ioi (0:ℝ), Real.exp (-t * euclid z ^ 2) * ρ t) • z

/-- The condition on the weight. -/
structure MixWeight (ρ : ℝ → ℝ) (q A : ℝ) : Prop where
  meas : Measurable ρ
  nonneg : ∀ t, 0 < t → 0 ≤ ρ t
  bdd : ∀ t, 0 < t → ρ t ≤ A
  tail : ∀ t, 0 < t → ρ t ≤ A * t ^ (-(q / 2))

lemma exp_taylor (x : ℝ) (n : ℕ) : |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ)| ≤ |x| ^ n * Real.exp |x| := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) n
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; exact this

lemma x_exp_le {x t : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) : x * Real.exp (-t * x ^ 2) ≤ t ^ (-(1 / 2 : ℝ)) := by
  have s0 : 0 < √t := Real.sqrt_pos.2 t0
  have e : t ^ (-(1 / 2 : ℝ)) = 1 / √t := by rw [Real.rpow_neg t0.le, ← Real.sqrt_eq_rpow, one_div]
  have h : (√t * x) * Real.exp (-t * x ^ 2) ≤ 1 := by
    have a := Real.add_one_le_exp (t * x ^ 2)
    have b : √t * x ≤ t * x ^ 2 + 1 := by nlinarith [Real.sq_sqrt t0.le, sq_nonneg (√t * x - 1 / 2)]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  rw [e, le_div_iff₀ s0]; linarith

variable (H : MixWeight ρ q A)
include H

lemma MixWeight.A0 : 0 ≤ A := (H.nonneg 1 one_pos).trans (H.bdd 1 one_pos)

lemma MixWeight.pow_int {u : ℝ} (u0 : 0 < u) (n : ℕ) : IntegrableOn (fun t => t ^ n * (Real.exp (-t * u) * ρ t)) (Ioi 0) := by
  have g : IntegrableOn (fun t : ℝ => A * (t ^ (n:ℝ) * Real.exp (-u * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := u) (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) one_pos u0
    simp only [Real.rpow_one] at this
    exact this.const_mul A
  refine g.mono' (by have := H.meas; fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
  have := H.nonneg t ht
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast]
  calc _ ≤ t ^ n * (Real.exp (-t * u) * A) := by gcongr; exact H.bdd t ht
    _ = _ := by rw [show -t * u = -u * t by ring]; ring

lemma MixWeight.low_int {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn (fun t => f t * ρ t) (Ioc 0 T) := by
  have fi : IntegrableOn f (Ioc 0 T) := (hf.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  refine (fi.norm.mul_const A).mono' (by have := H.meas; have := hf.measurable; fun_prop) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_))
  rw [norm_mul, Real.norm_of_nonneg (H.nonneg t ht.1)]
  exact mul_le_mul_of_nonneg_left (H.bdd t ht.1) (norm_nonneg _)

/-- The part with large `t`. -/
lemma MixWeight.high (h1 : 1 < q) {T x : ℝ} (T0 : 0 < T) (x0 : 0 < x) : x * ∫ t in Ioi T, Real.exp (-t * x ^ 2) * ρ t ≤ A * (2 / (q - 1)) * T ^ (-((q - 1) / 2)) := by
  have A0 := H.A0
  have I := ((H.pow_int (pow_pos x0 2) 0).mono_set (Ioi_subset_Ioi T0.le)).const_mul x
  simp only [pow_zero, one_mul] at I
  have G : IntegrableOn (fun t : ℝ => A * t ^ (-((q + 1) / 2))) (Ioi T) := (integrableOn_Ioi_rpow_of_lt (by linarith) T0).const_mul A
  rw [← integral_const_mul x]
  have le := setIntegral_mono_on I G measurableSet_Ioi fun t (ht : T < t) => show x * (Real.exp (-t * x ^ 2) * ρ t) ≤ A * t ^ (-((q + 1) / 2)) by
    have t0 : 0 < t := T0.trans ht
    have a := x_exp_le t0 x0.le
    calc x * (Real.exp (-t * x ^ 2) * ρ t) = (x * Real.exp (-t * x ^ 2)) * ρ t := by ring
      _ ≤ t ^ (-(1 / 2 : ℝ)) * (A * t ^ (-(q / 2))) := mul_le_mul a (H.tail t t0) (H.nonneg t t0) (by positivity)
      _ = A * t ^ (-((q + 1) / 2)) := by rw [mul_left_comm, ← Real.rpow_add t0]; congr 2; ring
  refine le.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) T0, show -((q + 1) / 2) + 1 = -((q - 1) / 2) by ring]
  have : q - 1 ≠ 0 := by linarith
  field_simp

lemma MixWeight.split {u T : ℝ} (u0 : 0 < u) (T0 : 0 < T) : ∫ t in Ioi (0:ℝ), Real.exp (-t * u) * ρ t = (∫ t in Ioc 0 T, Real.exp (-t * u) * ρ t) + ∫ t in Ioi T, Real.exp (-t * u) * ρ t := by
  have I := H.pow_int u0 0
  simp only [pow_zero, one_mul] at I
  rw [← Ioc_union_Ioi_eq_Ioi T0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (I.mono_set Ioc_subset_Ioi_self) (I.mono_set (Ioi_subset_Ioi T0.le))]

lemma MixWeight.high_nonneg {u T : ℝ} (T0 : 0 ≤ T) : 0 ≤ ∫ t in Ioi T, Real.exp (-t * u) * ρ t :=
  setIntegral_nonneg measurableSet_Ioi fun t (ht : T < t) => mul_nonneg (Real.exp_pos _).le (H.nonneg t (T0.trans_lt ht))

/-- The polynomial in `u` on a set of `t`, and its error. -/
lemma MixWeight.part {s : Set ℝ} (ms : MeasurableSet s) (pos : ∀ t ∈ s, 0 < t) {u u₀ : ℝ} (N : ℕ) (I : IntegrableOn (fun t => Real.exp (-t * u) * ρ t) s) (J : ∀ n, IntegrableOn (fun t => t ^ n * (Real.exp (-t * u₀) * ρ t)) s)
    {g : ℝ → ℝ} (hg : IntegrableOn g s) (le : ∀ t ∈ s, (t * |u - u₀|) ^ N * Real.exp (t * |u - u₀|) * (Real.exp (-t * u₀) * ρ t) ≤ g t) :
    |(∫ t in s, Real.exp (-t * u) * ρ t) - ∑ n ∈ Finset.range N, (u₀ - u) ^ n / (Nat.factorial n : ℝ) * ∫ t in s, t ^ n * (Real.exp (-t * u₀) * ρ t)| ≤ ∫ t in s, g t := by
  have e : ∑ n ∈ Finset.range N, (u₀ - u) ^ n / (Nat.factorial n : ℝ) * ∫ t in s, t ^ n * (Real.exp (-t * u₀) * ρ t) = ∫ t in s, ∑ n ∈ Finset.range N, (u₀ - u) ^ n / (Nat.factorial n : ℝ) * (t ^ n * (Real.exp (-t * u₀) * ρ t)) := by
    rw [integral_finsetSum _ fun n _ => (J n).const_mul _]
    exact Finset.sum_congr rfl fun n _ => (integral_const_mul ((u₀ - u) ^ n / (Nat.factorial n : ℝ)) fun t => t ^ n * (Real.exp (-t * u₀) * ρ t)).symm
  have F : IntegrableOn (fun t => ∑ n ∈ Finset.range N, (u₀ - u) ^ n / (Nat.factorial n : ℝ) * (t ^ n * (Real.exp (-t * u₀) * ρ t))) s := integrable_finsetSum _ fun n _ => (J n).const_mul _
  rw [e, ← integral_sub I F]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg ((ae_restrict_iff' ms).2 (.of_forall fun t ht => ?_))
  have t0 := pos t ht
  have r0 := H.nonneg t t0
  have E := exp_taylor (t * (u₀ - u)) N
  have a : |t * (u₀ - u)| = t * |u - u₀| := by rw [abs_mul, abs_of_pos t0, abs_sub_comm]
  rw [a] at E
  have f : Real.exp (-t * u) * ρ t - ∑ n ∈ Finset.range N, (u₀ - u) ^ n / (Nat.factorial n : ℝ) * (t ^ n * (Real.exp (-t * u₀) * ρ t)) =
      (Real.exp (t * (u₀ - u)) - ∑ m ∈ Finset.range N, (t * (u₀ - u)) ^ m / (Nat.factorial m : ℝ)) * (Real.exp (-t * u₀) * ρ t) := by
    have h1 : Real.exp (-t * u) = Real.exp (t * (u₀ - u)) * Real.exp (-t * u₀) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : ∑ n ∈ Finset.range N, (u₀ - u) ^ n / (Nat.factorial n : ℝ) * (t ^ n * (Real.exp (-t * u₀) * ρ t)) = ∑ m ∈ Finset.range N, (t * (u₀ - u)) ^ m / (Nat.factorial m : ℝ) * (Real.exp (-t * u₀) * ρ t) :=
      Finset.sum_congr rfl fun n _ => by rw [mul_pow]; ring
    rw [sub_mul, Finset.sum_mul, h2, h1, mul_assoc]
  rw [f, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right E (by positivity)).trans (le t ht)

set_option maxHeartbeats 1000000 in
/-- **Mixtures of bell curves give fields.** -/
theorem mix_field (hd : 1 ≤ d) (h1 : 1 < q) : ∃ (D : ℕ) (C : ℝ), 0 < C ∧ IsField (mixField ρ : (Fin d → ℝ) → Fin d → ℝ) (q - 1) D C := by
  have A0 := H.A0
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set w := 2 * d + 1 with hw
  obtain ⟨N, hN⟩ := exists_nat_ge (q + w)
  have w0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  set a : ℝ := N + 1 - q / 2 with ha
  have a0 : 0 < a := by linarith
  set K : ℝ := 13 * d ^ 2 with hK
  set C₁ := 2 * (3 * d) ^ N * A * Real.Gamma a * 2 ^ a * 2 ^ w with hC1
  set C₂ := (7 * d * K ^ N * Real.exp K * A + A * (2 / (q - 1))) * (1 + 6 * d) ^ w with hC2
  have G0 := Real.Gamma_pos_of_pos a0
  have q1 : 0 < 2 / (q - 1) := div_pos two_pos (by linarith)
  have p1 : 0 ≤ C₁ := by positivity
  have p2 : 0 ≤ C₂ := by positivity
  have p3 : 0 ≤ d * A + A * (2 / (q - 1)) := by positivity
  have co : ∀ (z : Fin d → ℝ) i, |z i| ≤ euclid z := fun z i => (norm_le_pi_norm z i).trans (sup_le_euclid z)
  refine ⟨2 * N + 1, C₁ + C₂ + (d * A + A * (2 / (q - 1))) + 1, by positivity, fun z => ?_, fun z hz i => ?_, fun i X c l hX hc l0 l1 => ?_⟩
  · simp only [mixField, euclid_neg, smul_neg]
  · simp only [mixField, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne z 0 with rfl | z0
    · simp; positivity
    have x0 := euclid_pos z0
    have hi := H.high h1 one_pos x0
    rw [Real.one_rpow, mul_one] at hi
    have hn := H.high_nonneg (u := euclid z ^ 2) zero_le_one
    have lo : ∫ t in Ioc (0:ℝ) 1, Real.exp (-t * euclid z ^ 2) * ρ t ≤ A := by
      have := setIntegral_mono_on (H.low_int (T := 1) (f := fun t => Real.exp (-t * euclid z ^ 2)) (by fun_prop)) (integrableOn_const (C := A) (by simp)) measurableSet_Ioc fun t ht => by
        have h1 : Real.exp (-t * euclid z ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1, sq_nonneg (euclid z)])
        exact (mul_le_of_le_one_left (H.nonneg t ht.1) h1).trans (H.bdd t ht.1)
      simpa using this
    have ln : 0 ≤ ∫ t in Ioc (0:ℝ) 1, Real.exp (-t * euclid z ^ 2) * ρ t := setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (Real.exp_pos _).le (H.nonneg t ht.1)
    rw [H.split (pow_pos x0 2) one_pos, abs_mul, abs_of_nonneg (by positivity)]
    have xd : euclid z ≤ d := (euclid_le_sup hd z).trans (mul_le_of_le_one_right (by linarith) hz)
    calc _ ≤ ((∫ t in Ioc (0:ℝ) 1, Real.exp (-t * euclid z ^ 2) * ρ t) + ∫ t in Ioi (1:ℝ), Real.exp (-t * euclid z ^ 2) * ρ t) * euclid z := mul_le_mul_of_nonneg_left (co z i) (by positivity)
      _ ≤ d * A + A * (2 / (q - 1)) := by nlinarith [mul_le_mul lo xd x0.le A0]
      _ ≤ _ := by linarith
  · set e := euclid (X - c) with he
    have e0 : 0 ≤ e := euclid_nonneg _
    have re : ‖X - c‖ ≤ e := sup_le_euclid _
    have v0 : 0 ≤ ‖X - c‖ / l := by positivity
    let U : MvPolynomial (Fin d) ℝ := ∑ j, (MvPolynomial.C (X j) - MvPolynomial.X j) ^ 2
    have lin : ∀ j, (MvPolynomial.C (X j) - MvPolynomial.X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := fun j => (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    have dU : (MvPolynomial.C (e ^ 2) - U).totalDegree ≤ 2 := (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_pow _ _).trans (by have := lin j; omega)))
    have eU : ∀ y, MvPolynomial.eval y U = euclid (X - y) ^ 2 := fun y => by rw [euclid_sq]; simp [U]
    let Q : Set ℝ → MvPolynomial (Fin d) ℝ := fun s => (MvPolynomial.C (X i) - MvPolynomial.X i) * ∑ n ∈ Finset.range N, MvPolynomial.C ((Nat.factorial n : ℝ)⁻¹ * ∫ t in s, t ^ n * (Real.exp (-t * e ^ 2) * ρ t)) * (MvPolynomial.C (e ^ 2) - U) ^ n
    have dQ : ∀ s, (Q s).totalDegree ≤ 2 * N + 1 := fun s => by
      have h : (∑ n ∈ Finset.range N, MvPolynomial.C ((Nat.factorial n : ℝ)⁻¹ * ∫ t in s, t ^ n * (Real.exp (-t * e ^ 2) * ρ t)) * (MvPolynomial.C (e ^ 2) - U) ^ n).totalDegree ≤ 2 * N :=
        MvPolynomial.totalDegree_finsetSum_le fun n hn => by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have := Finset.mem_range.1 hn; nlinarith
      exact (MvPolynomial.totalDegree_mul _ _).trans (by have := lin i; omega)
    have eQ : ∀ s y, MvPolynomial.eval y (Q s) = (X i - y i) * ∑ n ∈ Finset.range N, (e ^ 2 - euclid (X - y) ^ 2) ^ n / (Nat.factorial n : ℝ) * ∫ t in s, t ^ n * (Real.exp (-t * e ^ 2) * ρ t) := fun s y => by
      simp only [Q, map_mul, map_sub, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, eU]
      congr 1; exact Finset.sum_congr rfl fun n _ => by ring
    have step : ∀ y, ‖y - c‖ ≤ l → |euclid (X - y) - e| ≤ d * l := fun y hl => by
      have t := euclid_tri (X - y) (X - c)
      rw [show X - y - (X - c) = -(y - c) by abel, euclid_neg] at t
      exact t.trans ((euclid_le_sup hd (y - c)).trans (mul_le_mul_of_nonneg_left hl (by linarith)))
    have up : ∀ {B : ℝ}, B ≤ C₁ + C₂ → B * l ^ (q - 1) / (1 + ‖X - c‖ / l) ^ w ≤ (C₁ + C₂ + (d * A + A * (2 / (q - 1))) + 1) * l ^ (q - 1) / (1 + ‖X - c‖ / l) ^ w := fun {B} h => by
      have : B ≤ C₁ + C₂ + (d * A + A * (2 / (q - 1))) + 1 := by linarith
      gcongr
    rcases lt_or_ge e (6 * d * l) with near | far
    · refine ⟨Q (Ioc 0 (1 / l ^ 2)), dQ _, fun y hy hl => le_trans ?_ (up (B := C₂) (by linarith))⟩
      rw [eQ]
      set x := euclid (X - y) with hx
      have st := abs_le.1 (step y hl)
      have x7 : x ≤ 7 * d * l := by nlinarith
      rcases eq_or_lt_of_le (euclid_nonneg (X - y)) with x0 | x0
      · have : X i - y i = 0 := by have := co (X - y) i; rw [← x0] at this; exact abs_nonpos_iff.1 this
        rw [this, zero_mul, sub_zero]
        have : (mixField ρ (X - y)) i = 0 := by simp only [mixField, Pi.smul_apply, Pi.sub_apply, this, smul_zero]
        simp only [this, abs_zero]; positivity
      have T0 : 0 < 1 / l ^ 2 := by positivity
      have dl : |x ^ 2 - e ^ 2| ≤ K * l ^ 2 := by
        have : x ^ 2 - e ^ 2 = (x - e) * (x + e) := by ring
        rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x + e)]
        calc _ ≤ (d * l) * (13 * d * l) := mul_le_mul (step y hl) (by linarith) (by positivity) (by positivity)
          _ = _ := by rw [hK]; ring
      have P := H.part (s := Ioc 0 (1 / l ^ 2)) measurableSet_Ioc (fun t ht => ht.1) (u := x ^ 2) (u₀ := e ^ 2) N (H.low_int (f := fun t => Real.exp (-t * x ^ 2)) (by fun_prop))
        (fun n => by have := H.low_int (T := 1 / l ^ 2) (f := fun t => t ^ n * Real.exp (-t * e ^ 2)) (by fun_prop); simpa only [mul_assoc] using this)
        (g := fun _ => (K * l ^ 2) ^ N * Real.exp K * (A * (1 / l ^ 2) ^ ((N:ℝ) - q / 2))) (integrableOn_const (by simp)) fun t ht => by
          have t0 := ht.1
          have td : t * |x ^ 2 - e ^ 2| ≤ K := by
            calc _ ≤ 1 / l ^ 2 * (K * l ^ 2) := mul_le_mul ht.2 dl (abs_nonneg _) T0.le
              _ = K := by field_simp
          have h1 : Real.exp (-t * e ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg e])
          calc _ ≤ (t * (K * l ^ 2)) ^ N * Real.exp K * (1 * (A * t ^ (-(q / 2)))) := by
                have := H.nonneg t t0
                gcongr
                exact H.tail t t0
            _ = (K * l ^ 2) ^ N * Real.exp K * (A * t ^ ((N:ℝ) - q / 2)) := by rw [sub_eq_add_neg, Real.rpow_add t0, Real.rpow_natCast]; ring
            _ ≤ _ := by gcongr; exacts [by linarith, ht.2]
      have hi := H.high h1 T0 x0
      have hn := H.high_nonneg (u := x ^ 2) T0.le
      have powT : ∀ p : ℝ, (1 / l ^ 2) ^ p = l ^ (-(2 * p)) := fun p => by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul l0.le, ← Real.rpow_neg l0.le]; norm_num
      rw [powT, show -(2 * -((q - 1) / 2)) = q - 1 by ring] at hi
      have val : ∫ _t in Ioc (0:ℝ) (1 / l ^ 2), (K * l ^ 2) ^ N * Real.exp K * (A * (1 / l ^ 2) ^ ((N:ℝ) - q / 2)) = K ^ N * Real.exp K * A * l ^ (q - 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le T0.le, sub_zero, powT]
        have : l ^ (q - 2) = 1 / l ^ 2 * ((l ^ 2) ^ N * l ^ (-(2 * ((N:ℝ) - q / 2)))) := by
          have a1 : (l ^ 2) ^ N = l ^ ((2 * N : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
          have a2 : 1 / l ^ 2 = l ^ (-2 : ℝ) := by rw [Real.rpow_neg l0.le, one_div]; norm_num
          rw [a1, a2, ← Real.rpow_add l0, ← Real.rpow_add l0]; congr 1; push_cast; ring
        rw [this, mul_pow]; ring
      rw [val] at P
      simp only [mixField, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [← hx, H.split (pow_pos x0 2) T0]
      set I₁ := ∫ t in Ioc (0:ℝ) (1 / l ^ 2), Real.exp (-t * x ^ 2) * ρ t
      set I₂ := ∫ t in Ioi (1 / l ^ 2), Real.exp (-t * x ^ 2) * ρ t
      set S₀ := ∑ n ∈ Finset.range N, (e ^ 2 - x ^ 2) ^ n / (Nat.factorial n : ℝ) * ∫ t in Ioc 0 (1 / l ^ 2), t ^ n * (Real.exp (-t * e ^ 2) * ρ t)
      have zi : |X i - y i| ≤ x := co (X - y) i
      have key : |(I₁ + I₂) * (X i - y i) - (X i - y i) * S₀| ≤ (7 * d * K ^ N * Real.exp K * A + A * (2 / (q - 1))) * l ^ (q - 1) := by
        have : (I₁ + I₂) * (X i - y i) - (X i - y i) * S₀ = (X i - y i) * (I₁ - S₀) + (X i - y i) * I₂ := by ring
        rw [this]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hn, add_mul]
        refine add_le_add ?_ ((mul_le_mul_of_nonneg_right zi hn).trans hi)
        calc _ ≤ (7 * d * l) * (K ^ N * Real.exp K * A * l ^ (q - 2)) := mul_le_mul (zi.trans x7) P (abs_nonneg _) (by positivity)
          _ = 7 * d * K ^ N * Real.exp K * A * (l * l ^ (q - 2)) := by ring
          _ = _ := by rw [← Real.rpow_one_add' l0.le (by linarith)]; congr 2; ring
      refine key.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have b : 1 + ‖X - c‖ / l ≤ 1 + 6 * d := by
        have : ‖X - c‖ / l ≤ 6 * d := (div_le_iff₀ l0).2 (re.trans near.le)
        linarith
      calc _ ≤ (7 * d * K ^ N * Real.exp K * A + A * (2 / (q - 1))) * l ^ (q - 1) * (1 + 6 * d) ^ w := by gcongr
        _ = _ := by rw [hC2]; ring
    · refine ⟨Q (Ioi 0), dQ _, fun y hy hl => le_trans ?_ (up (B := C₁) (by linarith))⟩
      rw [eQ]
      set x := euclid (X - y) with hx
      have st := abs_le.1 (step y hl)
      have dl0 : 0 < d * l := by positivity
      have ep : 0 < e := by linarith
      have x0 : 0 < x := by linarith
      have x2 : x ≤ 2 * e := by linarith
      have dl : |x ^ 2 - e ^ 2| ≤ 3 * d * l * e := by
        have : x ^ 2 - e ^ 2 = (x - e) * (x + e) := by ring
        rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x + e)]
        calc _ ≤ (d * l) * (3 * e) := mul_le_mul (step y hl) (by linarith) (by positivity) (by positivity)
          _ = _ := by ring
      have half : 3 * d * l * e ≤ e ^ 2 / 2 := by nlinarith
      have r0 : 0 < e ^ 2 / 2 := by positivity
      have gi : IntegrableOn (fun t : ℝ => (3 * d * l * e) ^ N * A * (t ^ (a - 1) * Real.exp (-(e ^ 2 / 2 * t)))) (Ioi 0) := by
        have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := e ^ 2 / 2) (by linarith) one_pos r0
        simp only [Real.rpow_one, neg_mul] at this
        exact this.const_mul _
      have I := H.pow_int (pow_pos x0 2) 0
      simp only [pow_zero, one_mul] at I
      have P := H.part (s := Ioi 0) measurableSet_Ioi (fun t ht => ht) (u := x ^ 2) (u₀ := e ^ 2) N I (H.pow_int (pow_pos ep 2)) gi fun t (t0 : 0 < t) => by
          have r1 := H.nonneg t t0
          calc _ ≤ (t * (3 * d * l * e)) ^ N * Real.exp (t * (e ^ 2 / 2)) * (Real.exp (-t * e ^ 2) * (A * t ^ (-(q / 2)))) := by
                gcongr
                · exact dl.trans half
                · exact H.tail t t0
            _ = (3 * d * l * e) ^ N * A * ((t ^ N * t ^ (-(q / 2))) * (Real.exp (t * (e ^ 2 / 2)) * Real.exp (-t * e ^ 2))) := by ring
            _ = _ := by
                rw [← Real.exp_add, ← Real.rpow_natCast t N, ← Real.rpow_add t0]; congr 3
                · rw [ha]; ring
                · ring
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi a0 r0] at P
      simp only [mixField, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [← hx]
      set I₁ := ∫ t in Ioi (0:ℝ), Real.exp (-t * x ^ 2) * ρ t
      set S₀ := ∑ n ∈ Finset.range N, (e ^ 2 - x ^ 2) ^ n / (Nat.factorial n : ℝ) * ∫ t in Ioi 0, t ^ n * (Real.exp (-t * e ^ 2) * ρ t)
      have zi : |X i - y i| ≤ x := co (X - y) i
      have key : |I₁ * (X i - y i) - (X i - y i) * S₀| ≤ 2 * (3 * d) ^ N * A * Real.Gamma a * 2 ^ a * (l ^ (q - 1) * (l / e) ^ ((N:ℝ) + 1 - q)) := by
        rw [show I₁ * (X i - y i) - (X i - y i) * S₀ = (X i - y i) * (I₁ - S₀) by ring, abs_mul]
        refine (mul_le_mul (zi.trans x2) P (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        have a1 : (1 / (e ^ 2 / 2)) ^ a = 2 ^ a * e ^ (-(2 * a)) := by
          rw [show 1 / (e ^ 2 / 2) = 2 * (e ^ 2)⁻¹ by field_simp, Real.mul_rpow two_pos.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_natCast e 2, ← Real.rpow_mul ep.le, ← Real.rpow_neg ep.le]; norm_num
        have a2 : l ^ (q - 1) * (l / e) ^ ((N:ℝ) + 1 - q) = l ^ N * (e * (e ^ N * e ^ (-(2 * a)))) := by
          rw [Real.div_rpow l0.le ep.le, ← mul_div_assoc, ← Real.rpow_add l0, div_eq_mul_inv, ← Real.rpow_neg ep.le]
          have b1 : e * (e ^ N * e ^ (-(2 * a))) = e ^ (-((N:ℝ) + 1 - q)) := by
            rw [← Real.rpow_natCast e N, ← Real.rpow_add ep, ← Real.rpow_one_add' ep.le (by rw [ha]; intro h; linarith)]; congr 1; rw [ha]; ring
          rw [b1, ← Real.rpow_natCast l N]; congr 2; ring
        rw [a1, a2]; ring
      refine key.trans ?_
      have le1 : l / e ≤ 1 := (div_le_one ep).2 (by nlinarith)
      have q3 : (l / e) ^ ((N:ℝ) + 1 - q) ≤ 2 ^ w / (1 + ‖X - c‖ / l) ^ w := by
        have b1 : (l / e) ^ ((N:ℝ) + 1 - q) ≤ (l / e) ^ (w:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) le1 (by linarith)
        rw [Real.rpow_natCast] at b1
        refine b1.trans ?_
        rw [← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ w
        rw [div_le_div_iff₀ ep (by positivity)]
        have : l * (1 + ‖X - c‖ / l) = l + ‖X - c‖ := by field_simp
        rw [this]; nlinarith
      calc _ ≤ 2 * (3 * d) ^ N * A * Real.Gamma a * 2 ^ a * (l ^ (q - 1) * (2 ^ w / (1 + ‖X - c‖ / l) ^ w)) := by gcongr
        _ = _ := by rw [hC1]; ring

end BlendAudit
