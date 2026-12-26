import BlendAudit.HilbertHalving
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Kernels with a power spectrum

`K z = ∫ (1 - cos ⟨ξ, z⟩) κ ξ` on `ℝ ^ d`, where the density `κ` lies between `c₁ (1 + ‖ξ‖) ^ (-2σ)` and `c₂ ‖ξ‖ ^ (-2σ)` and `min (1, ‖ξ‖²) κ` has integral at most `c₂`.
The norm is the largest coordinate; another norm changes only the constants.
`2 K (x - y)` is the squared distance of two vectors in `L²`, so the energy of a law is an average minus a squared norm.
-/

open Finset MeasureTheory
open scoped InnerProductSpace

namespace BlendAudit

variable {d : ℕ}

/-- The conditions on the density. -/
structure Spectrum (σ c₁ c₂ : ℝ) (κ : (Fin d → ℝ) → ℝ) : Prop where
  meas : Measurable κ
  low : ∀ ξ, c₁ * (1 + ‖ξ‖) ^ (-(2 * σ)) ≤ κ ξ
  high : ∀ ξ, ξ ≠ 0 → κ ξ ≤ c₂ * ‖ξ‖ ^ (-(2 * σ))
  int : Integrable fun ξ => min 1 (‖ξ‖ ^ 2) * κ ξ
  int_le : ∫ ξ, min 1 (‖ξ‖ ^ 2) * κ ξ ≤ c₂

/-- The kernel. -/
noncomputable def kern (κ : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ := ∫ ξ, (1 - Real.cos (ξ ⬝ᵥ z)) * κ ξ

/-- `E K(X - Y)` for two independent draws from the blend `v` of the laws `β g`, with values `x s`. -/
noncomputable def energyOf {ι S : Type*} [Fintype ι] [Fintype S] (κ : (Fin d → ℝ) → ℝ) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ s, ∑ t, (∑ g, v g * β g s) * (∑ g, v g * β g t) * kern κ (x s - x t)

/-- A plane wave, weighted by the root of the density. -/
noncomputable def wave (κ : (Fin d → ℝ) → ℝ) (z ξ : Fin d → ℝ) : ℂ := (√(κ ξ) : ℂ) * (Complex.exp ((ξ ⬝ᵥ z : ℝ) * Complex.I) - 1)

variable {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

lemma Spectrum.nonneg (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (ξ : Fin d → ℝ) : 0 ≤ κ ξ := le_trans (by positivity) (h.low ξ)

lemma dot_le (ξ z : Fin d → ℝ) : |ξ ⬝ᵥ z| ≤ d * (‖ξ‖ * ‖z‖) := by
  calc |∑ i, ξ i * z i| ≤ ∑ i, |ξ i * z i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖ξ‖ * ‖z‖ := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm ξ i) (norm_le_pi_norm z i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp

lemma measurable_dot (z : Fin d → ℝ) : Measurable fun ξ : Fin d → ℝ => ξ ⬝ᵥ z :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _

lemma wave_sub (x y ξ : Fin d → ℝ) (h : 0 ≤ κ ξ) : ‖wave κ x ξ - wave κ y ξ‖ ^ 2 = 2 * ((1 - Real.cos (ξ ⬝ᵥ (x - y))) * κ ξ) := by
  have e : wave κ x ξ - wave κ y ξ = (√(κ ξ) : ℂ) * (Complex.exp ((ξ ⬝ᵥ x : ℝ) * Complex.I) - Complex.exp ((ξ ⬝ᵥ y : ℝ) * Complex.I)) := by unfold wave; ring
  rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h, dotProduct_sub, Real.cos_sub,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.sub_re, Complex.sub_im]
  nlinarith [Real.sin_sq_add_cos_sq (ξ ⬝ᵥ x), Real.sin_sq_add_cos_sq (ξ ⬝ᵥ y)]

lemma wave_zero (ξ : Fin d → ℝ) : wave κ 0 ξ = 0 := by simp [wave]

lemma one_sub_cos_le (hd : 1 ≤ d) (ξ z : Fin d → ℝ) {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) : 1 - Real.cos (ξ ⬝ᵥ z) ≤ 2 * (d * R) ^ 2 * min 1 (‖ξ‖ ^ 2) := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have a : 1 ≤ (d * R) ^ 2 := one_le_pow₀ (by nlinarith)
  rcases le_total 1 (‖ξ‖ ^ 2) with h | h
  · rw [min_eq_left h]; linarith [Real.neg_one_le_cos (ξ ⬝ᵥ z)]
  · rw [min_eq_right h]
    have b := Real.one_sub_sq_div_two_le_cos (x := ξ ⬝ᵥ z)
    have c : (ξ ⬝ᵥ z) ^ 2 ≤ (d * R) ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((dot_le ξ z).trans ?_) 2
      calc (d:ℝ) * (‖ξ‖ * ‖z‖) ≤ d * (‖ξ‖ * R) := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg ((d:ℝ) * R), sq_nonneg ‖ξ‖, mul_nonneg (sq_nonneg ((d:ℝ) * R)) (sq_nonneg ‖ξ‖)]

lemma Spectrum.kern_int (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (z : Fin d → ℝ) : Integrable fun ξ => (1 - Real.cos (ξ ⬝ᵥ z)) * κ ξ := by
  refine (h.int.const_mul (2 * (d * max 1 ‖z‖) ^ 2)).mono' ((measurable_const.sub (Real.measurable_cos.comp (measurable_dot z))).mul h.meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have k := h.nonneg c0 ξ
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith [Real.cos_le_one (ξ ⬝ᵥ z)]) k), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_sub_cos_le hd ξ z (le_max_left _ _) (le_max_right _ _)) k

lemma Spectrum.kern_nonneg (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (z : Fin d → ℝ) : 0 ≤ kern κ z :=
  integral_nonneg fun ξ => mul_nonneg (by linarith [Real.cos_le_one (ξ ⬝ᵥ z)]) (h.nonneg c0 ξ)

lemma Spectrum.kern_le (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) {z : Fin d → ℝ} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) : kern κ z ≤ 2 * (d * R) ^ 2 * c₂ := by
  calc kern κ z ≤ ∫ ξ, 2 * (d * R) ^ 2 * (min 1 (‖ξ‖ ^ 2) * κ ξ) := integral_mono (h.kern_int c0 hd z) (h.int.const_mul _) fun ξ => by
        show _ ≤ 2 * (d * R) ^ 2 * (min 1 (‖ξ‖ ^ 2) * κ ξ)
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (one_sub_cos_le hd ξ z hR hz) (h.nonneg c0 ξ)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.int_le (by positivity)

lemma Spectrum.memLp (h : Spectrum σ c₁ c₂ κ) {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ ξ, ‖f ξ‖ ^ 2 ≤ M * (min 1 (‖ξ‖ ^ 2) * κ ξ)) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact (h.int.const_mul M).mono' (hf.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hM ξ)

lemma Spectrum.wave_meas (h : Spectrum σ c₁ c₂ κ) (z : Fin d → ℝ) : Measurable (wave κ z) := by
  refine (Complex.measurable_ofReal.comp h.meas.sqrt).mul ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_dot z)).mul_const _)).sub_const _)

lemma Spectrum.wave_mem (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (z : Fin d → ℝ) : MemLp (wave κ z) 2 volume := by
  refine h.memLp (h.wave_meas z) (M := 4 * (d * max 1 ‖z‖) ^ 2) fun ξ => ?_
  have k := h.nonneg c0 ξ
  have e := wave_sub (κ := κ) z 0 ξ k
  rw [wave_zero, sub_zero, sub_zero] at e
  rw [e]
  have := mul_le_mul_of_nonneg_right (one_sub_cos_le hd ξ z (le_max_left _ _) (le_max_right _ _)) k
  linarith

/-- The wave as a vector. -/
noncomputable def Spectrum.vec (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (z : Fin d → ℝ) : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) := (h.wave_mem c0 hd z).toLp

lemma norm_sq_toLp {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 volume) : ‖hf.toLp‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun ξ hξ => by simp only [hξ]; exact real_inner_self_eq_norm_sq _)

lemma Spectrum.dist_vec (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (x y : Fin d → ℝ) : ‖h.vec c0 hd x - h.vec c0 hd y‖ ^ 2 = 2 * kern κ (x - y) := by
  rw [vec, vec, ← MemLp.toLp_sub, norm_sq_toLp, kern, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => wave_sub x y ξ (h.nonneg c0 ξ))

lemma Spectrum.vec_zero (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) : h.vec c0 hd 0 = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, vec, norm_sq_toLp]; simp [wave_zero]

/-- The energy is an average minus a squared norm. -/
lemma Spectrum.energy_eq {ι S : Type*} [Fintype ι] [Fintype S] (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (mass : ∀ g, ∑ s, β g s = 1)
    {v : ι → ℝ} (hv : ∑ g, v g = 1) :
    energyOf κ x β v = ∑ g, v g * ∑ s, β g s * ‖h.vec c0 hd (x s)‖ ^ 2 - ‖blendVec (fun g => ∑ s, β g s • h.vec c0 hd (x s)) v‖ ^ 2 := by
  let φ := fun s => h.vec c0 hd (x s)
  let b := fun s => ∑ g, v g * β g s
  have one : ∑ s, b s = 1 := by
    simp only [b]; rw [sum_comm, ← hv]; exact sum_congr rfl fun g _ => by rw [← mul_sum, mass, mul_one]
  have vecs : blendVec (fun g => ∑ s, β g s • φ s) v = ∑ s, b s • φ s := by
    simp only [blendVec, b, smul_sum, sum_smul, smul_smul]; exact sum_comm
  have lin : ∑ g, v g * ∑ s, β g s * ‖φ s‖ ^ 2 = ∑ s, b s * ‖φ s‖ ^ 2 := by
    simp only [b, mul_sum, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun g _ => by ring
  have kk : ∀ s t, kern κ (x s - x t) = (‖φ s‖ ^ 2 + ‖φ t‖ ^ 2) / 2 - ⟪φ s, φ t⟫_ℝ := fun s t => by
    have a := h.dist_vec c0 hd (x s) (x t)
    have b : ‖φ s - φ t‖ ^ 2 = ‖φ s‖ ^ 2 - 2 * ⟪φ s, φ t⟫_ℝ + ‖φ t‖ ^ 2 := norm_sub_sq_real _ _
    have : ‖φ s - φ t‖ ^ 2 = 2 * kern κ (x s - x t) := a
    linarith
  change energyOf κ x β v = ∑ g, v g * ∑ s, β g s * ‖φ s‖ ^ 2 - ‖blendVec (fun g => ∑ s, β g s • φ s) v‖ ^ 2
  rw [vecs, lin, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [energyOf, kk, inner_sum, real_inner_smul_left, real_inner_smul_right]
  have p1 : ∑ s, ∑ t, b s * b t * ‖φ s‖ ^ 2 = ∑ s, b s * ‖φ s‖ ^ 2 := sum_congr rfl fun s _ => by
    rw [← mul_one (b s * ‖φ s‖ ^ 2), ← one, mul_sum]; exact sum_congr rfl fun t _ => by ring
  have p2 : ∑ s, ∑ t, b s * b t * ‖φ t‖ ^ 2 = ∑ s, b s * ‖φ s‖ ^ 2 := by rw [sum_comm, ← p1]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have p3 : ∑ s, ∑ t, b s * b t * ((‖φ s‖ ^ 2 + ‖φ t‖ ^ 2) / 2 - ⟪φ s, φ t⟫_ℝ) =
      (∑ s, ∑ t, b s * b t * ‖φ s‖ ^ 2 + ∑ s, ∑ t, b s * b t * ‖φ t‖ ^ 2) / 2 - ∑ s, ∑ t, b s * (b t * ⟪φ s, φ t⟫_ℝ) := by
    simp only [← sum_add_distrib, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  change ∑ s, ∑ t, b s * b t * _ = _
  rw [p3, p1, p2, add_self_div_two]; congr 1
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

end BlendAudit
