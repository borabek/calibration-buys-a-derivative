import BlendAudit.CellMatch
import BlendAudit.DimensionLaw
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Binomial

/-!
# Powers of the length are smooth on cells

The functions `|z| ^ q` and `|z| ^ (q - 2) z i` are close to polynomials on small cubes away from the origin, with an error that decays as fast as needed. So they satisfy the condition of `CellMatch`.
-/

open Finset Asymptotics Topology

namespace BlendAudit

variable {d : ℕ}

/-- The power `(1 + u) ^ s` near `u = 0` is a polynomial up to any order. -/
lemma power_series (s : ℝ) (N : ℕ) : ∃ (c : ℕ → ℝ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ u : ℝ, |u| ≤ δ → |(1 + u) ^ s - ∑ n ∈ range N, c n * u ^ n| ≤ C * |u| ^ N := by
  obtain ⟨p, hp⟩ : ∃ p, HasFPowerSeriesAt (fun u : ℝ => (1 + u) ^ s) p 0 := ⟨_, Real.one_add_rpow_hasFPowerSeriesAt_zero⟩
  obtain ⟨C, C0, hC⟩ := (hp.isBigO_sub_partialSum_pow N).exists_pos
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 hC.bound
  refine ⟨p.coeff, C, min (δ / 2) (1 / 2), C0, by positivity, min_le_right _ _, fun u hu => ?_⟩
  have := hδ (y := u) (by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hu.trans (min_le_left _ _)) (by linarith))
  rw [zero_add, FormalMultilinearSeries.partialSum] at this
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_abs] at this
  simpa only [mul_comm] using this

/-- The factor beside the power: one, or a coordinate. -/
def axisPart (j : Option (Fin d)) (z : Fin d → ℝ) : ℝ := j.elim 1 z

/-- Its degree. -/
def sideDeg (j : Option (Fin d)) : ℕ := j.elim 0 fun _ => 1

lemma axis_le (j : Option (Fin d)) (z : Fin d → ℝ) : |axisPart j z| ≤ euclid z ^ sideDeg j := by
  cases j with
  | none => simp [axisPart, sideDeg]
  | some i => simpa [axisPart, sideDeg, Real.norm_eq_abs] using (norm_le_pi_norm z i).trans (sup_le_euclid z)

lemma radial_le {p : ℝ} (j : Option (Fin d)) (h : 0 < p + sideDeg j) (z : Fin d → ℝ) : |euclid z ^ p * axisPart j z| ≤ euclid z ^ (p + sideDeg j) := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (euclid_nonneg z) p)]
  by_cases hz : z = 0
  · have e : euclid z = 0 := euclid_zero_iff.2 hz
    have r : 0 ≤ euclid z ^ (p + sideDeg j) := Real.rpow_nonneg (euclid_nonneg z) _
    rw [e] at r ⊢
    by_cases hp : p = 0
    · cases j with
      | none => simp [sideDeg, hp] at h
      | some i => simpa [axisPart, hz] using r
    · rw [Real.zero_rpow hp, zero_mul]; exact r
  · have l := euclid_pos hz
    rw [Real.rpow_add l, Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left (axis_le j z) (by positivity)

lemma euclid_add_sq (z y : Fin d → ℝ) : euclid (z + y) ^ 2 = euclid z ^ 2 + ∑ i, (2 * z i * y i + y i ^ 2) := by
  rw [euclid_sq, euclid_sq, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

set_option maxHeartbeats 1000000 in
/-- **Powers of the length are smooth on cells.** -/
theorem radial_cellwise (hd : 1 ≤ d) (p : ℝ) (j : Option (Fin d)) (h : 0 < p + sideDeg j) (w : ℕ) : ∃ (D : ℕ) (C : ℝ), 0 < C ∧ Cellwise (fun z : Fin d → ℝ => euclid z ^ p * axisPart j z) (p + sideDeg j) w D C := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set a := p + sideDeg j with ha
  obtain ⟨N, hN⟩ := exists_nat_ge (a + w + 1)
  obtain ⟨co, B, δ, B0, δ0, δ1, ser⟩ := power_series (p / 2) N
  set L := (3 * d ^ 2) / δ + 1 with hL
  have L1 : 1 ≤ L := by have : 0 ≤ (3 * (d:ℝ) ^ 2) / δ := by positivity
                        linarith
  have Lδ : 3 * (d:ℝ) ^ 2 ≤ δ * L := by rw [hL]; field_simp; linarith
  set C₁ := (d * (L + 1)) ^ a * (1 + L) ^ w with hC₁
  set C₂ := (d:ℝ) ^ a * (2 ^ sideDeg j * B * (3 * d ^ 2) ^ N) * 2 ^ w with hC₂
  have p1 : 0 < C₁ := by positivity
  have p2 : 0 < C₂ := by positivity
  refine ⟨2 * N + 1, C₁ + C₂, by positivity, fun X c l hX hc l0 l1 => ?_⟩
  have up : ∀ y, ‖y - c‖ ≤ l → ‖X - y‖ ≤ ‖X - c‖ + l := fun y hy => by
    calc ‖X - y‖ = ‖(X - c) - (y - c)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have n0 := norm_nonneg (X - c)
  rcases le_or_gt (‖X - c‖) (L * l) with near | far
  · refine ⟨0, by simp, fun y _ hy => ?_⟩
    rw [map_zero, sub_zero]
    have e : euclid (X - y) ≤ d * (L + 1) * l := (euclid_le_sup hd _).trans (by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by linarith); have := up y hy; linarith)
    have q : ‖X - c‖ / l ≤ L := (div_le_iff₀ l0).2 near
    refine (radial_le j h _).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc euclid (X - y) ^ a * (1 + ‖X - c‖ / l) ^ w ≤ (d * (L + 1) * l) ^ a * (1 + L) ^ w := by
          have := euclid_nonneg (X - y); gcongr
      _ = C₁ * l ^ a := by rw [Real.mul_rpow (by positivity) l0.le]; ring
      _ ≤ _ := by gcongr; linarith
  · set z := X - c with hz
    have z0 : z ≠ 0 := fun e => by rw [e, norm_zero] at far; have : 0 < L * l := by positivity
                                   linarith
    set r := euclid z with hr
    have r0 : 0 < r := euclid_pos z0
    have nr : ‖z‖ ≤ r := sup_le_euclid z
    have rn : r ≤ d * ‖z‖ := euclid_le_sup hd z
    have np : 0 < ‖z‖ := norm_pos_iff.2 z0
    have lz : l ≤ ‖z‖ := by nlinarith
    let W : Fin d → MvPolynomial (Fin d) ℝ := fun i => MvPolynomial.C (c i) - MvPolynomial.X i
    have dW : ∀ i, (W i).totalDegree ≤ 1 := fun i => (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    let U : MvPolynomial (Fin d) ℝ := MvPolynomial.C ((r ^ 2)⁻¹) * ∑ i, (MvPolynomial.C (2 * z i) * W i + W i ^ 2)
    have dU : U.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (dW i).trans (by norm_num)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by have := dW i; omega)
    let Z : MvPolynomial (Fin d) ℝ := j.elim 1 fun i => MvPolynomial.C (z i) + W i
    have dZ : Z.totalDegree ≤ 1 := by
      cases j with
      | none => simp [Z]
      | some i => exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (dW i))
    let Q : MvPolynomial (Fin d) ℝ := ∑ n ∈ range N, MvPolynomial.C (co n) * U ^ n
    have dQ : Q.totalDegree ≤ 2 * N := MvPolynomial.totalDegree_finsetSum_le fun n hn => by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have := mem_range.1 hn; nlinarith
    refine ⟨MvPolynomial.C (r ^ p) * (Q * Z), ?_, fun y _ hy => ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    set u := MvPolynomial.eval y U with hu
    have sp : X - y = z + (c - y) := by rw [hz]; abel
    have hh : ‖c - y‖ ≤ l := by rw [norm_sub_rev]; exact hy
    have eu : euclid (X - y) ^ 2 = r ^ 2 * (1 + u) := by
      rw [sp, euclid_add_sq]
      simp only [hu, U, W, map_mul, map_sum, map_add, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.sub_apply]
      rw [← hr]; field_simp
    have eZ : MvPolynomial.eval y Z = axisPart j (X - y) := by
      cases j with
      | none => simp [Z, axisPart]
      | some i => simp [Z, axisPart, W, hz]
    have eQ : MvPolynomial.eval y Q = ∑ n ∈ range N, co n * u ^ n := by simp only [Q, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hu]
    have ub : |u| ≤ 3 * d ^ 2 * (l / ‖z‖) := by
      have co1 : ∀ i, |z i| ≤ ‖z‖ := fun i => norm_le_pi_norm z i
      have co2 : ∀ i, |(c - y) i| ≤ l := fun i => (norm_le_pi_norm (c - y) i).trans hh
      have : r ^ 2 * u = ∑ i, (2 * z i * (c - y) i + (c - y) i ^ 2) := by
        have := euclid_add_sq z (c - y); rw [← sp, eu] at this; linarith
      have b : |r ^ 2 * u| ≤ d * (3 * ‖z‖ * l) := by
        rw [this]
        calc _ ≤ ∑ _i : Fin d, 3 * ‖z‖ * l := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
              have a1 := co1 i; have a2 := co2 i
              have := abs_nonneg (z i); have := abs_nonneg ((c - y) i)
              calc _ ≤ 2 * (|z i| * |(c - y) i|) + |(c - y) i| ^ 2 := by
                    refine (abs_add_le _ _).trans_eq ?_
                    rw [abs_mul, abs_mul, abs_two, abs_pow]; ring
                _ ≤ 2 * (‖z‖ * l) + l * ‖z‖ := by gcongr; nlinarith
                _ = _ := by ring)
          _ = _ := by simp
      rw [abs_mul, abs_of_pos (by positivity)] at b
      have : ‖z‖ ^ 2 * |u| ≤ d * (3 * ‖z‖ * l) := le_trans (by gcongr) b
      have : |u| ≤ 3 * d * (l / ‖z‖) := by
        rw [mul_div_assoc', le_div_iff₀ np]
        refine le_of_mul_le_mul_left ?_ np; nlinarith
      refine this.trans ?_
      gcongr; nlinarith
    have lL : l / ‖z‖ ≤ 1 / L := by rw [div_le_div_iff₀ np (by linarith)]; linarith
    have uδ : |u| ≤ δ := ub.trans (by
      calc 3 * (d:ℝ) ^ 2 * (l / ‖z‖) ≤ 3 * d ^ 2 * (1 / L) := by gcongr
        _ ≤ δ := by rw [mul_one_div, div_le_iff₀ (by linarith)]; exact Lδ)
    have one : 0 < 1 + u := by have := (abs_le.1 uδ).1; linarith
    have pow : euclid (X - y) ^ p = r ^ p * (1 + u) ^ (p / 2) := by
      have : euclid (X - y) = (r ^ 2 * (1 + u)) ^ ((1:ℝ) / 2) := by rw [← eu, ← Real.sqrt_eq_rpow, Real.sqrt_sq (euclid_nonneg _)]
      rw [this, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) one.le, ← Real.rpow_natCast, ← Real.rpow_mul r0.le]
      congr 2 <;> push_cast <;> ring
    have sd : |axisPart j (X - y)| ≤ 2 ^ sideDeg j * r ^ sideDeg j := by
      refine (axis_le j _).trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (euclid_nonneg _) (le_of_sq_le_sq ?_ (by positivity)) _
      rw [eu]; have := (abs_le.1 uδ).2; nlinarith [sq_nonneg r]
    have t0 : 0 < l / ‖z‖ := by positivity
    have t1 : l / ‖z‖ ≤ 1 := (div_le_one np).2 lz
    have mainN : (l / ‖z‖) ^ N ≤ (l / ‖z‖) ^ a * (l / ‖z‖) ^ w := by
      rw [← Real.rpow_natCast _ N, ← Real.rpow_natCast _ w, ← Real.rpow_add t0]
      exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (by push_cast; linarith)
    have tail : (l / ‖z‖) ^ w ≤ 2 ^ w / (1 + ‖z‖ / l) ^ w := by
      rw [← div_pow]
      refine pow_le_pow_left₀ t0.le ?_ _
      rw [le_div_iff₀ (by positivity), mul_add, mul_one, div_mul_div_comm, mul_comm l, div_self (by positivity)]; linarith
    have ra : r ^ a * (l / ‖z‖) ^ a ≤ d ^ a * l ^ a := by
      rw [← Real.mul_rpow r0.le t0.le, ← Real.mul_rpow (by linarith) l0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ h.le
      rw [mul_div_assoc', div_le_iff₀ np]; nlinarith
    calc _ = |r ^ p * ((1 + u) ^ (p / 2) - ∑ n ∈ range N, co n * u ^ n) * axisPart j (X - y)| := by
          congr 1; simp only [pow, map_mul, MvPolynomial.eval_C, eQ, eZ]; ring
      _ ≤ r ^ p * (B * |u| ^ N) * (2 ^ sideDeg j * r ^ sideDeg j) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos r0 p)]
          have := ser u uδ; gcongr
      _ ≤ r ^ p * (B * (3 * d ^ 2 * (l / ‖z‖)) ^ N) * (2 ^ sideDeg j * r ^ sideDeg j) := by gcongr
      _ = 2 ^ sideDeg j * B * (3 * d ^ 2) ^ N * (r ^ a * (l / ‖z‖) ^ N) := by rw [ha, Real.rpow_add r0, Real.rpow_natCast, mul_pow _ (l / ‖z‖)]; ring
      _ ≤ 2 ^ sideDeg j * B * (3 * d ^ 2) ^ N * (r ^ a * ((l / ‖z‖) ^ a * (l / ‖z‖) ^ w)) := by gcongr
      _ = 2 ^ sideDeg j * B * (3 * d ^ 2) ^ N * ((r ^ a * (l / ‖z‖) ^ a) * (l / ‖z‖) ^ w) := by ring
      _ ≤ 2 ^ sideDeg j * B * (3 * d ^ 2) ^ N * ((d ^ a * l ^ a) * (2 ^ w / (1 + ‖z‖ / l) ^ w)) := by gcongr
      _ = C₂ * l ^ a / (1 + ‖z‖ / l) ^ w := by rw [hC₂]; ring
      _ ≤ _ := by gcongr; linarith

end BlendAudit
