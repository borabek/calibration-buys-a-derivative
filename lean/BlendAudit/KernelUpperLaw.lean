import BlendAudit.KernelWaves

/-!
# The upper bound for all kernels, with the sharp power

Cut the cube into `m ^ d` cells. On the frequencies `‖ξ‖ ≤ m / d` a wave is replaced by its Taylor polynomial around the centre of the cell, on the others by zero.
So all waves are within `C m ^ (-(2σ - d))` of a space of dimension `B m ^ d`. Halving gives the loss `C k ^ (-2σ/d)`.
-/

open Finset MeasureTheory
open scoped InnerProductSpace

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

/-- Centre of a cell. -/
noncomputable def centre (m : ℕ) (q : Fin d → Fin m) : Fin d → ℝ := fun i => ((q i : ℕ) + 1 / 2) / m

/-- The cell of a point. -/
noncomputable def cellOf (m : ℕ) (hm : 1 ≤ m) (x : Fin d → ℝ) : Fin d → Fin m := fun i => ⟨min ⌊x i * m⌋₊ (m - 1), by omega⟩

lemma cell_near {m : ℕ} (hm : 1 ≤ m) {x : Fin d → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) : ‖x - centre m (cellOf m hm x)‖ ≤ 1 / m := by
  have k0 : (0:ℝ) < m := by exact_mod_cast hm
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have fl := Nat.floor_le (mul_nonneg (h0 i) k0.le)
  have lt := Nat.lt_floor_add_one (x i * m)
  have key : |x i * m - ((cellOf m hm x i : ℕ) + 1 / 2)| ≤ 1 := by
    by_cases h : ⌊x i * m⌋₊ ≤ m - 1
    · have e : (cellOf m hm x i : ℕ) = ⌊x i * m⌋₊ := min_eq_left h
      rw [e, abs_le]; constructor <;> linarith
    · have e : (cellOf m hm x i : ℕ) = m - 1 := min_eq_right (not_le.1 h).le
      have e' : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [Nat.cast_sub hm]; ring
      have top : x i * m ≤ m := by nlinarith [h1 i]
      have low : (m:ℝ) ≤ x i * m := le_trans (by exact_mod_cast (by omega : m ≤ ⌊x i * m⌋₊)) fl
      rw [e, e', abs_le]; constructor <;> linarith
  have e : (x - centre m (cellOf m hm x)) i = (x i * m - ((cellOf m hm x i : ℕ) + 1 / 2)) / m := by simp only [Pi.sub_apply, centre]; field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos k0]; gcongr

/-- The functions of the frequency that replace the waves. -/
noncomputable def plane (κ : (Fin d → ℝ) → ℝ) (m s : ℕ) (j : (Fin d → Fin m) × (Σ n : Fin (s + 1), Fin n → Fin d)) (ξ : Fin d → ℝ) : ℂ :=
  if d * ‖ξ‖ ≤ m then
    if (j.2.1 : ℕ) = 0 then wave κ (centre m j.1) ξ
    else (√(κ ξ) : ℂ) * Complex.exp ((ξ ⬝ᵥ centre m j.1 : ℝ) * Complex.I) * (Complex.I ^ (j.2.1 : ℕ) / (j.2.1 : ℕ).factorial * ∏ i, (ξ (j.2.2 i) : ℂ))
  else 0

/-- Their coefficients. -/
noncomputable def coeff (m : ℕ) (hm : 1 ≤ m) (s : ℕ) (j : (Fin d → Fin m) × (Σ n : Fin (s + 1), Fin n → Fin d)) (x : Fin d → ℝ) : ℝ :=
  if j.1 = cellOf m hm x then ∏ i, (x - centre m (cellOf m hm x)) (j.2.2 i) else 0

lemma sum_plane {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (x ξ : Fin d → ℝ) (low : d * ‖ξ‖ ≤ m) :
    ∑ j, (coeff m hm s j x : ℂ) * plane κ m s j ξ = (√(κ ξ) : ℂ) * (Complex.exp ((ξ ⬝ᵥ centre m (cellOf m hm x) : ℝ) * Complex.I) *
      ∑ n ∈ range (s + 1), (((ξ ⬝ᵥ (x - centre m (cellOf m hm x)) : ℝ) : ℂ) * Complex.I) ^ n / n.factorial - 1) := by
  classical
  set c := centre m (cellOf m hm x)
  set θ := ξ ⬝ᵥ (x - c)
  set E := Complex.exp ((ξ ⬝ᵥ c : ℝ) * Complex.I)
  have part : ∀ n : Fin (s + 1), ∑ f : Fin n → Fin d, ((∏ i, (x - c) (f i) : ℝ) : ℂ) * plane κ m s (cellOf m hm x, ⟨n, f⟩) ξ =
      (√(κ ξ) : ℂ) * (E * ((θ : ℂ) * Complex.I) ^ (n : ℕ) / (n : ℕ).factorial - if (n : ℕ) = 0 then 1 else 0) := fun n => by
    by_cases h : (n : ℕ) = 0
    · have hn : n = 0 := Fin.ext h
      subst hn
      haveI : IsEmpty (Fin ((0 : Fin (s + 1)) : ℕ)) := inferInstanceAs (IsEmpty (Fin 0))
      rw [Fintype.sum_unique, prod_of_isEmpty]
      simp [plane, low, wave, E, c]
    · have pw : ((θ : ℂ)) ^ (n : ℕ) = ∑ f : Fin n → Fin d, ∏ i, ((ξ (f i) : ℂ) * ((x - c) (f i) : ℂ)) := by
        have : (θ : ℂ) = ∑ i, (ξ i : ℂ) * ((x - c) i : ℂ) := by simp only [θ, dotProduct, Pi.sub_apply]; push_cast; rfl
        rw [this, ← Fin.prod_const, Finset.prod_univ_sum]; simp
      simp only [plane, low, h, ite_true, ite_false]
      rw [mul_pow, pw, sub_zero]
      simp only [sum_mul, mul_sum, sum_div]
      refine sum_congr rfl fun f _ => ?_
      rw [prod_mul_distrib]; push_cast; simp only [E, c]; ring
  rw [Fintype.sum_prod_type, sum_eq_single (cellOf m hm x) (fun q _ hq => sum_eq_zero fun j _ => by simp [coeff, hq]) (by simp)]
  rw [Fintype.sum_sigma]
  have : ∀ n : Fin (s + 1), ∑ f : Fin n → Fin d, (coeff m hm s (cellOf m hm x, ⟨n, f⟩) x : ℂ) * plane κ m s (cellOf m hm x, ⟨n, f⟩) ξ =
      (√(κ ξ) : ℂ) * (E * ((θ : ℂ) * Complex.I) ^ (n : ℕ) / (n : ℕ).factorial - if (n : ℕ) = 0 then 1 else 0) := fun n => by
    rw [← part n]; simp [coeff, c]
  simp only [this]
  rw [← mul_sum, sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun n => E * ((θ : ℂ) * Complex.I) ^ n / n.factorial) (s + 1),
    Fin.sum_univ_eq_sum_range (fun n => if n = 0 then (1:ℂ) else 0) (s + 1), sum_ite_eq' (range (s + 1)) 0 fun _ => (1:ℂ)]
  simp [mul_sum, mul_div_assoc]

/-- The error of the replacement at one frequency. -/
lemma plane_error {m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (s : ℕ) {x : Fin d → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (ξ : Fin d → ℝ) (k0 : 0 ≤ κ ξ) :
    ‖wave κ x ξ - ∑ j, (coeff m hm s j x : ℂ) * plane κ m s j ξ‖ ^ 2 ≤ 4 * (κ ξ * min 1 ((d / m * ‖ξ‖) ^ (2 * (s + 1)))) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have rt : ‖(√(κ ξ) : ℂ)‖ ^ 2 = κ ξ := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt k0]
  have t0 : 0 ≤ d / m * ‖ξ‖ := by positivity
  by_cases low : d * ‖ξ‖ ≤ m
  · have t1 : d / m * ‖ξ‖ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one m0]; exact low
    rw [sum_plane hm s x ξ low, min_eq_right (pow_le_one₀ t0 t1)]
    set c := centre m (cellOf m hm x)
    set θ := ξ ⬝ᵥ (x - c) with hθ
    have θ1 : |θ| ≤ d / m * ‖ξ‖ := (dot_le ξ _).trans (by
      calc (d:ℝ) * (‖ξ‖ * ‖x - c‖) ≤ d * (‖ξ‖ * (1 / m)) := by gcongr; exact cell_near hm h0 h1
        _ = _ := by ring)
    have nz : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp
    have e : wave κ x ξ - (√(κ ξ) : ℂ) * (Complex.exp ((ξ ⬝ᵥ c : ℝ) * Complex.I) * ∑ n ∈ range (s + 1), ((θ : ℂ) * Complex.I) ^ n / n.factorial - 1) =
        (√(κ ξ) : ℂ) * (Complex.exp ((ξ ⬝ᵥ c : ℝ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) - ∑ n ∈ range (s + 1), ((θ : ℂ) * Complex.I) ^ n / n.factorial)) := by
      have : Complex.exp ((ξ ⬝ᵥ x : ℝ) * Complex.I) = Complex.exp ((ξ ⬝ᵥ c : ℝ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← add_mul]; congr 2; rw [hθ, dotProduct_sub]; push_cast; ring
      rw [wave, this]; ring
    rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_pow, rt]
    have b := Complex.exp_bound (x := (θ : ℂ) * Complex.I) (by rw [nz]; exact θ1.trans t1) (Nat.succ_pos s)
    rw [nz] at b
    have fac : ((s + 1).succ : ℝ) * (((s + 1).factorial * (s + 1) : ℕ) : ℝ)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : (s + 1).succ ≤ 2 * ((s + 1).factorial * (s + 1)) := by nlinarith [Nat.factorial_pos (s + 1)]
      exact_mod_cast this
    have b2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - ∑ n ∈ range (s + 1), ((θ : ℂ) * Complex.I) ^ n / n.factorial‖ ≤ (d / m * ‖ξ‖) ^ (s + 1) * 2 := by
      refine b.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) θ1 _) ?_ (by positivity) (by positivity))
      push_cast at fac ⊢; exact fac
    have b3 := pow_le_pow_left₀ (norm_nonneg _) b2 2
    calc _ ≤ κ ξ * ((d / m * ‖ξ‖) ^ (s + 1) * 2) ^ 2 := mul_le_mul_of_nonneg_left b3 k0
      _ = _ := by rw [mul_pow, ← pow_mul]; ring_nf
  · have t1 : 1 ≤ d / m * ‖ξ‖ := by rw [div_mul_eq_mul_div, one_le_div m0]; exact (not_le.1 low).le
    have z : ∑ j, (coeff m hm s j x : ℂ) * plane κ m s j ξ = 0 := sum_eq_zero fun j _ => by simp [plane, low]
    rw [z, sub_zero, min_eq_left (one_le_pow₀ t1), mul_one]
    have e := wave_sub (κ := κ) x 0 ξ k0
    rw [wave_zero, sub_zero, sub_zero] at e
    rw [e]; nlinarith [Real.neg_one_le_cos (ξ ⬝ᵥ x)]

end BlendAudit
