import Mathlib

/-!
# Orders that no weights can balance

`p` groups, `p` a prime, are seen in the orders `r ↦ j * r mod p` for `j = 1, …, J`. For weights with sum zero the partial sums along these orders
cannot all be small: the sum of their squares is at least `(J + 1) ^ 2 / (4 * π ^ 2)` times the sum of the squares of the weights.
A partial sum in order `j` divides the frequency `u` by `exp (2 π i j u / p) - 1`, and by Dirichlet's approximation theorem some `j ≤ J` brings `j * u / p` within `1 / (J + 1)` of an integer.
-/

open Finset Complex

namespace BlendAudit

variable {p : ℕ} [Fact p.Prime]

/-- The Fourier coefficient at `u`. -/
noncomputable def coef (f : ZMod p → ℝ) (u : ZMod p) : ℂ := ZMod.dft (fun x => (f x : ℂ)) u

lemma coef_def (f : ZMod p → ℝ) (u : ZMod p) : coef f u = ∑ x, ZMod.stdAddChar (-(x * u)) * (f x : ℂ) := by
  simp [coef, ZMod.dft_apply]

/-- Parseval's identity. -/
lemma parseval (f : ZMod p → ℝ) : ∑ u, normSq (coef f u) = p * ∑ x, f x ^ 2 := by
  have e : ∀ u, ((normSq (coef f u) : ℝ) : ℂ) = ∑ x, coef f u * (ZMod.stdAddChar (x * u) * (f x : ℂ)) := fun u => by
    have c : (starRingEnd ℂ) (coef f u) = ∑ x, ZMod.stdAddChar (x * u) * (f x : ℂ) := by
      rw [coef_def, map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [map_mul, conj_ofReal, AddChar.map_neg_eq_conj, Complex.conj_conj]
    rw [← mul_conj, c, Finset.mul_sum]
  have i : ∀ x, ∑ u, coef f u * ZMod.stdAddChar (x * u) = (p:ℂ) * f x := fun x => by
    have g : ZMod.dft (coef f) (-x) = ∑ u, coef f u * ZMod.stdAddChar (x * u) := by
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun u _ => ?_
      rw [smul_eq_mul, mul_comm, mul_neg, neg_neg, mul_comm u x]
    have d : ZMod.dft (coef f) = fun j => (p:ℂ) • ((f (-j) : ℝ) : ℂ) := ZMod.dft_dft (fun x : ZMod p => ((f x : ℝ) : ℂ))
    rw [← g, d]
    simp only [neg_neg, smul_eq_mul]
  have : ((∑ u, normSq (coef f u) : ℝ) : ℂ) = ((p * ∑ x, f x ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [e]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have : ∀ u, coef f u * (ZMod.stdAddChar (x * u) * (f x : ℂ)) = coef f u * ZMod.stdAddChar (x * u) * (f x : ℂ) := fun u => (mul_assoc _ _ _).symm
    rw [sum_congr rfl fun u _ => this u, ← sum_mul, i, sq, mul_assoc]
  exact_mod_cast this

/-- A shift turns into a factor. -/
lemma coef_shift (f : ZMod p → ℝ) (a u : ZMod p) : coef (fun x => f (x + a) - f x) u = (ZMod.stdAddChar (a * u) - 1) * coef f u := by
  have h : ∑ x, ZMod.stdAddChar (-(x * u)) * (f (x + a) : ℂ) = ZMod.stdAddChar (a * u) * ∑ x, ZMod.stdAddChar (-(x * u)) * (f x : ℂ) := by
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => ZMod.stdAddChar (-(x * u)) * (f x : ℂ)), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2
    simp only [Equiv.coe_addRight]; ring
  rw [coef_def, coef_def, sub_mul, one_mul, ← h, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by push_cast; ring

/-- The factor is small if `t` is close to an integer. -/
lemma char_close (a : ℤ) (q : ℤ) : normSq ((ZMod.stdAddChar ((a : ZMod p)) : ℂ) - 1) ≤ (2 * Real.pi * |(a:ℝ) / p - q|) ^ 2 := by
  have p0 : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (ZMod.stdAddChar ((a : ZMod p)) : ℂ) = exp (((2 * Real.pi * ((a:ℝ) / p - q) : ℝ) : ℂ) * I) := by
    rw [ZMod.stdAddChar_coe]
    have : (2 * Real.pi * I * a / p : ℂ) = ((2 * Real.pi * ((a:ℝ) / p - q) : ℝ) : ℂ) * I + q * (2 * Real.pi * I) := by push_cast; field_simp; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [e, normSq_eq_norm_sq]
  have b := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * ((a:ℝ) / p - q))
  rw [mul_comm I] at b
  have : ‖2 * Real.pi * ((a:ℝ) / p - q)‖ = 2 * Real.pi * |(a:ℝ) / p - q| := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  rw [this] at b
  exact pow_le_pow_left₀ (norm_nonneg _) b 2

/-- Dirichlet: for every `u` some step `j ≤ J` moves little. -/
lemma some_step (u : ZMod p) {J : ℕ} (hJ : 1 ≤ J) : ∃ j ∈ Icc 1 J, normSq ((ZMod.stdAddChar ((j : ZMod p) * u) : ℂ) - 1) ≤ (2 * Real.pi / (J + 1)) ^ 2 := by
  obtain ⟨q, j, j0, j1, h⟩ := Real.exists_int_int_abs_mul_sub_le ((u.val : ℝ) / p) (n := J) (by omega)
  refine ⟨j.toNat, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  have e : ((j.toNat : ℕ) : ZMod p) * u = ((j * u.val : ℤ) : ZMod p) := by
    have : ((j.toNat : ℕ) : ZMod p) = ((j : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg j0.le]
    rw [this]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [e]
  refine (char_close _ q).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have : ((j * u.val : ℤ) : ℝ) / p - q = j * ((u.val:ℝ) / p) - q := by push_cast; ring
  rw [this, div_eq_mul_one_div (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Explicit orders.** If `f j` has the increments `z` along steps of length `j`, for `j = 1, …, J`, then the squares of the `f j` add up to a multiple of `J ^ 2` times the squares of `z`. -/
theorem steps_large (z : ZMod p → ℝ) {J : ℕ} (hJ : 1 ≤ J) (f : ℕ → ZMod p → ℝ) (hf : ∀ j ∈ Icc 1 J, ∀ x, f j (x + j) - f j x = z x) :
    ((J:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) * ∑ x, z x ^ 2 ≤ ∑ j ∈ Icc 1 J, ∑ x, f j x ^ 2 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pt : ∀ u, ((J:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) * normSq (coef z u) ≤ ∑ j ∈ Icc 1 J, normSq (coef (f j) u) := fun u => by
    obtain ⟨j, hj, hs⟩ := some_step u hJ
    have e : coef z u = (ZMod.stdAddChar ((j : ZMod p) * u) - 1) * coef (f j) u := by rw [← coef_shift]; congr 1; funext x; rw [hf j hj]
    have s := single_le_sum (f := fun j => normSq (coef (f j) u)) (fun _ _ => normSq_nonneg _) hj
    refine le_trans ?_ s
    rw [e, normSq_mul]
    have := mul_le_mul_of_nonneg_right hs (normSq_nonneg (coef (f j) u))
    have c : (0:ℝ) < ((J:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) := by positivity
    calc _ ≤ ((J:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) * ((2 * Real.pi / (J + 1)) ^ 2 * normSq (coef (f j) u)) := mul_le_mul_of_nonneg_left this c.le
      _ = normSq (coef (f j) u) := by field_simp; ring
  have s := sum_le_sum fun u (_ : u ∈ univ) => pt u
  rw [← mul_sum, sum_comm, parseval] at s
  simp only [parseval, ← mul_sum] at s
  have : (p:ℝ) * (((J:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) * ∑ x, z x ^ 2) ≤ p * ∑ j ∈ Icc 1 J, ∑ x, f j x ^ 2 := by linarith
  exact le_of_mul_le_mul_left this p0

end BlendAudit
