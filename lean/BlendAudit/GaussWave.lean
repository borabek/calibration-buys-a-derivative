import BlendAudit.ExpKernel

/-!
# Waves against the bell curve

The integral of `cos ⟨ξ, z⟩ exp (-t |ξ| ^ 2)`, and the kernel of a bell curve.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {d : ℕ}

lemma gauss_wave_all {t : ℝ} (t0 : 0 < t) (z : Fin d → ℝ) : Integrable (fun ξ : Fin d → ℝ => Real.cos (ξ ⬝ᵥ z) * Real.exp (-t * euclid ξ ^ 2)) ∧
    ∫ ξ : Fin d → ℝ, Real.cos (ξ ⬝ᵥ z) * Real.exp (-t * euclid ξ ^ 2) = (Real.pi / t) ^ ((d:ℝ) / 2) * Real.exp (-euclid z ^ 2 / (4 * t)) := by
  have tc : 0 < (t:ℂ).re := by simpa using t0
  have I := GaussianFourier.integrable_cexp_neg_mul_sum_add tc fun i : Fin d => (z i : ℂ) * Complex.I
  have V := GaussianFourier.integral_cexp_neg_mul_sum_add tc fun i : Fin d => (z i : ℂ) * Complex.I
  have e : ∀ ξ : Fin d → ℝ, (Complex.exp (-(t:ℂ) * ∑ i, (ξ i : ℂ) ^ 2 + ∑ i, (z i : ℂ) * Complex.I * ξ i)).re = Real.cos (ξ ⬝ᵥ z) * Real.exp (-t * euclid ξ ^ 2) := fun ξ => by
    have : (-(t:ℂ) * ∑ i, (ξ i : ℂ) ^ 2 + ∑ i, (z i : ℂ) * Complex.I * ξ i) = ((-t * euclid ξ ^ 2 : ℝ) : ℂ) + ((ξ ⬝ᵥ z : ℝ) : ℂ) * Complex.I := by
      rw [euclid_sq, dotProduct]; push_cast; rw [Finset.sum_mul]; congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [this, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add, mul_comm]
  have J := I.re
  have e' : (fun ξ : Fin d → ℝ => RCLike.re (Complex.exp (-(t:ℂ) * ∑ i, (ξ i : ℂ) ^ 2 + ∑ i, (z i : ℂ) * Complex.I * ξ i))) = fun ξ => Real.cos (ξ ⬝ᵥ z) * Real.exp (-t * euclid ξ ^ 2) := funext e
  rw [e'] at J
  refine ⟨J, ?_⟩
  have R := integral_re I
  rw [V] at R
  rw [← e', R]
  have s : (∑ i, ((z i : ℂ) * Complex.I) ^ 2) / (4 * t) = ((-euclid z ^ 2 / (4 * t) : ℝ) : ℂ) := by
    rw [euclid_sq]; push_cast; congr 1; rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_pow, Complex.I_sq]; ring
  have p : ((Real.pi : ℂ) / t) ^ ((Fintype.card (Fin d) : ℂ) / 2) = (((Real.pi / t) ^ ((d:ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; simp
  rw [s, p, ← Complex.ofReal_exp, ← Complex.ofReal_mul]; exact Complex.ofReal_re _

end BlendAudit
