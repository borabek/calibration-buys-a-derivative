import BlendAudit.KernelLawLower
import BlendAudit.KernelLawUpper
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The power kernels

For `0 ≤ γ < 1` the kernel `|s - t| ^ (1 + γ)` on the line comes from the density `|ξ| ^ (-(2 + γ))`. So the energy of a signed measure of mass zero is never positive.
-/

open Finset MeasureTheory
open scoped Real

namespace BlendAudit

/-- The density `|ξ| ^ (-(2 + γ))`, with some value at the origin. -/
noncomputable def powerDensity (γ : ℝ) (ξ : Fin 1 → ℝ) : ℝ := if ξ = 0 then 1 else ‖ξ‖ ^ (-(2 + γ))

lemma powerDensity_meas (γ : ℝ) : Measurable (powerDensity γ) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_norm.pow_const _)

lemma power_int {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : Integrable fun ξ : Fin 1 → ℝ => min 1 (‖ξ‖ ^ 2) * powerDensity γ ξ := by
  let f : ℝ → ℝ := fun y => min 1 (y ^ 2) * y ^ (-(2 + γ))
  have e : (fun ξ : Fin 1 → ℝ => min 1 (‖ξ‖ ^ 2) * powerDensity γ ξ) = fun ξ => f ‖ξ‖ := by
    funext ξ; by_cases h : ξ = 0
    · simp [h, f]
    · simp [powerDensity, h, f]
  rw [e, integrable_fun_norm_addHaar volume (f := f)]
  have d : Module.finrank ℝ (Fin 1 → ℝ) - 1 = 0 := by simp
  simp only [d, pow_zero, one_smul]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have : IntegrableOn (fun y : ℝ => y ^ (-γ)) (Set.Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ioc
    have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    simp only [f, min_eq_right this]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]; congr 1; push_cast; ring
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 + γ) < -1) one_pos).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have : 1 ≤ y ^ 2 := by have : 1 < y := hy; nlinarith
    simp only [f, min_eq_left this, one_mul]

/-- The density satisfies the conditions of the kernel law with `2 σ = 2 + γ`. -/
lemma power_spectrum {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c₂, 0 < c₂ ∧ Spectrum ((2 + γ) / 2) 1 c₂ (powerDensity γ) := by
  have e : 2 * ((2 + γ) / 2) = 2 + γ := by ring
  have I0 : 0 ≤ ∫ ξ, min 1 (‖ξ‖ ^ 2) * powerDensity γ ξ := integral_nonneg fun ξ => by unfold powerDensity; split_ifs <;> positivity
  refine ⟨1 + ∫ ξ, min 1 (‖ξ‖ ^ 2) * powerDensity γ ξ, by linarith, powerDensity_meas γ, fun ξ => ?_, fun ξ hξ => ?_, power_int h0 h1, by linarith⟩
  · rw [e, one_mul]; unfold powerDensity
    split_ifs with h
    · simp [h]
    · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h) (by linarith) (by linarith)
  · have : powerDensity γ ξ = ‖ξ‖ ^ (-(2 + γ)) := ite_eq_right hξ
    rw [e, this]
    exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- The kernel is a power. -/
lemma power_kern {γ : ℝ} (h0 : 0 ≤ γ) (z : ℝ) : kern (powerDensity γ) (fun _ => z) = |z| ^ (1 + γ) * kern (powerDensity γ) fun _ => 1 := by
  by_cases hz : z = 0
  · subst hz
    have : (fun _ : Fin 1 => (0:ℝ)) = 0 := rfl
    rw [this, kern_zero, abs_zero, Real.zero_rpow (by linarith), zero_mul]
  have z0 : 0 < |z| := abs_pos.2 hz
  let f : (Fin 1 → ℝ) → ℝ := fun ξ => (1 - Real.cos (ξ ⬝ᵥ fun _ => 1)) * powerDensity γ ξ
  have e : ∀ ξ : Fin 1 → ℝ, (1 - Real.cos (ξ ⬝ᵥ fun _ => z)) * powerDensity γ ξ = |z| ^ (2 + γ) * f (z • ξ) := fun ξ => by
    have c : (z • ξ) ⬝ᵥ (fun _ => (1:ℝ)) = ξ ⬝ᵥ fun _ => z := by simp [dotProduct]; ring
    simp only [f, c]
    by_cases h : ξ = 0
    · simp [h]
    · have h' : z • ξ ≠ 0 := smul_ne_zero hz h
      unfold powerDensity
      rw [ite_eq_right h, ite_eq_right h', norm_smul, Real.norm_eq_abs, Real.mul_rpow z0.le (norm_nonneg _), Real.rpow_neg z0.le]
      field_simp
  unfold kern
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul volume f z]
  have : |(z ^ Module.finrank ℝ (Fin 1 → ℝ))⁻¹| = |z|⁻¹ := by simp [abs_inv]
  rw [this, smul_eq_mul, ← mul_assoc]; congr 1
  rw [show (2 + γ : ℝ) = (1 + γ) + 1 by ring, Real.rpow_add z0, Real.rpow_one]; field_simp

lemma power_kern_pos {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : 0 < kern (powerDensity γ) fun _ => 1 := by
  obtain ⟨c₂, -, h⟩ := power_spectrum h0 h1
  obtain ⟨g, g0, hg⟩ := kern_corner (d := 1) (σ := (2 + γ) / 2) (c₁ := 1) le_rfl (by push_cast; linarith) one_pos
  exact g0.trans_le (hg _ _ h)

end BlendAudit
