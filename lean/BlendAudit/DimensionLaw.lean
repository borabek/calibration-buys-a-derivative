import BlendAudit.KernelLawLower
import BlendAudit.KernelLawUpper
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The dimension law

For `0 < q < 2` the kernel `|z| ^ q` on `ℝ ^ d`, with the usual length `|z|`, comes from the density `|ξ| ^ (-(d + q))`. This follows from two symmetries: the integral does not change
under reflections, and it scales. So the kernel law applies with `2 σ = d + q`, and for calibrated forecasts of `d` outcomes the hidden win is of order `k ^ (-(1 + q / d))`.
-/

open Finset MeasureTheory
open scoped Real RealInnerProductSpace

namespace BlendAudit

variable {d : ℕ} {q : ℝ}

/-- The usual length of a vector. -/
noncomputable def euclid (z : Fin d → ℝ) : ℝ := ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖

lemma euclid_nonneg (z : Fin d → ℝ) : 0 ≤ euclid z := norm_nonneg _

lemma euclid_zero_iff {z : Fin d → ℝ} : euclid z = 0 ↔ z = 0 := by unfold euclid; rw [norm_eq_zero, WithLp.toLp_eq_zero]

lemma euclid_pos {z : Fin d → ℝ} (h : z ≠ 0) : 0 < euclid z := lt_of_le_of_ne (euclid_nonneg z) fun e => h (euclid_zero_iff.1 e.symm)

lemma euclid_smul (a : ℝ) (z : Fin d → ℝ) : euclid (a • z) = |a| * euclid z := by unfold euclid; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma euclid_sq (z : Fin d → ℝ) : euclid z ^ 2 = ∑ i, z i ^ 2 := by unfold euclid; rw [EuclideanSpace.norm_sq_eq]; simp

lemma sup_le_euclid (z : Fin d → ℝ) : ‖z‖ ≤ euclid z := (pi_norm_le_iff_of_nonneg (euclid_nonneg z)).2 fun i => by
  rw [Real.norm_eq_abs]; refine abs_le_of_sq_le_sq ?_ (euclid_nonneg z)
  rw [euclid_sq]; exact single_le_sum (f := fun i => z i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

lemma euclid_le_sup (hd : 1 ≤ d) (z : Fin d → ℝ) : euclid z ≤ d * ‖z‖ := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [euclid_sq]
  calc ∑ i, z i ^ 2 ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2
    _ = d * ‖z‖ ^ 2 := by simp
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma euclid_measurable : Measurable (euclid : (Fin d → ℝ) → ℝ) := (WithLp.measurable_toLp 2 _).norm

/-- The density `|ξ| ^ (-(d + q))`, with some value at the origin. -/
noncomputable def roundDensity (d : ℕ) (q : ℝ) (ξ : Fin d → ℝ) : ℝ := if ξ = 0 then 1 else euclid ξ ^ (-(d + q))

lemma roundDensity_meas : Measurable (roundDensity d q) := Measurable.ite (measurableSet_singleton 0) measurable_const (euclid_measurable.pow_const _)

lemma roundDensity_nonneg (ξ : Fin d → ℝ) : 0 ≤ roundDensity d q ξ := by unfold roundDensity; split_ifs; exacts [zero_le_one, Real.rpow_nonneg (euclid_nonneg _) _]

lemma roundDensity_high (hq : 0 < q) {ξ : Fin d → ℝ} (h : ξ ≠ 0) : roundDensity d q ξ ≤ ‖ξ‖ ^ (-(d + q)) := by
  unfold roundDensity; rw [if_neg h]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h) (sup_le_euclid ξ) (by linarith [Nat.cast_nonneg (α := ℝ) d])

lemma round_int (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : Integrable fun ξ : Fin d → ℝ => min 1 (‖ξ‖ ^ 2) * roundDensity d q ξ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let f : ℝ → ℝ := fun y => min 1 (y ^ 2) * y ^ (-(d + q))
  have hf : Integrable fun ξ : Fin d → ℝ => f ‖ξ‖ := by
    rw [integrable_fun_norm_addHaar volume (f := f)]
    have dim : Module.finrank ℝ (Fin d → ℝ) - 1 = d - 1 := by simp
    simp only [dim]
    have pw : ∀ y : ℝ, 0 < y → y ^ (d - 1) = y ^ ((d:ℝ) - 1) := fun y hy => by rw [← Real.rpow_natCast]; congr 1; push_cast [Nat.cast_sub hd]; ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    constructor
    · have : IntegrableOn (fun y : ℝ => y ^ (1 - q)) (Set.Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine this.congr_fun (fun y hy => ?_) measurableSet_Ioc
      have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      simp only [f, min_eq_right this, smul_eq_mul]
      rw [pw y hy.1, ← Real.rpow_natCast y 2, ← Real.rpow_add hy.1, ← Real.rpow_add hy.1]; congr 1; push_cast; ring
    · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + q) < -1) one_pos).congr_fun (fun y hy => ?_) measurableSet_Ioi
      have y1 : 1 < y := hy
      have : 1 ≤ y ^ 2 := by nlinarith
      simp only [f, min_eq_left this, one_mul, smul_eq_mul]
      rw [pw y (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
  refine hf.mono' (((measurable_const.min (measurable_norm.pow_const 2)).mul roundDensity_meas).aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (roundDensity_nonneg _))]
  by_cases h : ξ = 0
  · simp [h, f]
  · exact mul_le_mul_of_nonneg_left (roundDensity_high h0 h) (by positivity)

/-- The density satisfies the conditions of the kernel law with `2 σ = d + q`. -/
lemma round_spectrum (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ Spectrum ((d + q) / 2) c₁ c₂ (roundDensity d q) := by
  have e : 2 * (((d:ℝ) + q) / 2) = d + q := by ring
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have I0 : 0 ≤ ∫ ξ, min 1 (‖ξ‖ ^ 2) * roundDensity d q ξ := integral_nonneg fun ξ => mul_nonneg (by positivity) (roundDensity_nonneg _)
  refine ⟨(d:ℝ) ^ (-((d:ℝ) + q)), 1 + ∫ ξ, min 1 (‖ξ‖ ^ 2) * roundDensity d q ξ, by positivity, by linarith, roundDensity_meas, fun ξ => ?_, fun ξ hξ => ?_, round_int hd h0 h2, by linarith⟩
  · rw [e, ← Real.mul_rpow (by linarith) (by positivity)]
    unfold roundDensity
    split_ifs with h
    · refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
      have := norm_nonneg ξ; nlinarith
    · refine Real.rpow_le_rpow_of_nonpos (euclid_pos h) ((euclid_le_sup hd ξ).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  · rw [e]; exact (roundDensity_high h0 hξ).trans (le_mul_of_one_le_left (by positivity) (by linarith))

/-- The kernel is the same at all vectors of one length. -/
lemma round_turn {x y : Fin d → ℝ} (h : euclid x = euclid y) : kern (roundDensity d q) x = kern (roundDensity d q) y := by
  let E := EuclideanSpace ℝ (Fin d)
  let X : E := WithLp.toLp 2 x
  let Y : E := WithLp.toLp 2 y
  let F : (Fin d → ℝ) → E → ℝ := fun z ζ => (1 - Real.cos (WithLp.ofLp ζ ⬝ᵥ z)) * roundDensity d q (WithLp.ofLp ζ)
  have move : ∀ z, kern (roundDensity d q) z = ∫ ζ : E, F z ζ := fun z =>
    ((PiLp.volume_preserving_ofLp (Fin d)).integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding fun ξ => (1 - Real.cos (ξ ⬝ᵥ z)) * roundDensity d q ξ).symm
  let Rf := ((ℝ ∙ (X - Y))ᗮ).reflection
  have hR : Rf X = Y := Submodule.reflection_sub h
  have dot : ∀ (ζ : E) (z : Fin d → ℝ), WithLp.ofLp ζ ⬝ᵥ z = ⟪ζ, WithLp.toLp 2 z⟫ := fun ζ z => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have den : ∀ ζ : E, roundDensity d q (WithLp.ofLp (Rf ζ)) = roundDensity d q (WithLp.ofLp ζ) := fun ζ => by
    have l : euclid (WithLp.ofLp (Rf ζ)) = euclid (WithLp.ofLp ζ) := Rf.norm_map ζ
    have z : WithLp.ofLp (Rf ζ) = 0 ↔ WithLp.ofLp ζ = 0 := by rw [← euclid_zero_iff, l, euclid_zero_iff]
    unfold roundDensity; simp only [z, l]
  rw [move, move, ← (Rf.measurePreserving).integral_comp Rf.toHomeomorph.measurableEmbedding (F y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [F, den]
  rw [dot, dot]
  have : (⟪Rf ζ, WithLp.toLp 2 y⟫ : ℝ) = ⟪ζ, WithLp.toLp 2 x⟫ := by
    have : (WithLp.toLp 2 y : E) = Rf X := hR.symm
    rw [this, Rf.inner_map_map]
  rw [this]

lemma round_scale {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) : kern (roundDensity d q) (t • z) = t ^ q * kern (roundDensity d q) z := by
  let f : (Fin d → ℝ) → ℝ := fun ξ => (1 - Real.cos (ξ ⬝ᵥ z)) * roundDensity d q ξ
  have e : ∀ ξ : Fin d → ℝ, (1 - Real.cos (ξ ⬝ᵥ (t • z))) * roundDensity d q ξ = t ^ ((d:ℝ) + q) * f (t • ξ) := fun ξ => by
    have c : (t • ξ) ⬝ᵥ z = ξ ⬝ᵥ (t • z) := by rw [smul_dotProduct, dotProduct_smul]
    simp only [f, c]
    by_cases h : ξ = 0
    · simp [h]
    · have h' : t • ξ ≠ 0 := smul_ne_zero ht.ne' h
      unfold roundDensity
      rw [if_neg h, if_neg h', euclid_smul, abs_of_pos ht, Real.mul_rpow ht.le (euclid_nonneg _), Real.rpow_neg ht.le]
      field_simp
  unfold kern
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul volume f t]
  have : |(t ^ Module.finrank ℝ (Fin d → ℝ))⁻¹| = (t ^ (d:ℝ))⁻¹ := by rw [Module.finrank_fin_fun, abs_of_pos (by positivity), Real.rpow_natCast]
  rw [this, smul_eq_mul, ← mul_assoc]; congr 1
  rw [Real.rpow_add ht]; field_simp

/-- **The kernel is a power of the length.** -/
theorem round_kern (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ c, 0 < c ∧ ∀ z : Fin d → ℝ, kern (roundDensity d q) z = c * euclid z ^ q := by
  obtain ⟨c₁, c₂, p1, p2, h⟩ := round_spectrum hd h0 h2
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨g, g0, hg⟩ := kern_corner (d := d) (σ := (d + q) / 2) (c₁ := c₁) hd (by linarith) p1
  have ne : (fun _ : Fin d => (1:ℝ)) ≠ 0 := fun e => by have := congrFun e ⟨0, hd⟩; simp at this
  have l0 := euclid_pos ne
  have K0 : 0 < kern (roundDensity d q) fun _ => 1 := g0.trans_le (hg _ _ h)
  refine ⟨kern (roundDensity d q) (fun _ => 1) / euclid (fun _ : Fin d => (1:ℝ)) ^ q, by positivity, fun z => ?_⟩
  by_cases hz : z = 0
  · have : euclid (0 : Fin d → ℝ) = 0 := euclid_zero_iff.2 rfl
    rw [hz, kern_zero, this, Real.zero_rpow h0.ne', mul_zero]
  · have zl := euclid_pos hz
    have : euclid z = euclid ((euclid z / euclid fun _ : Fin d => (1:ℝ)) • fun _ : Fin d => (1:ℝ)) := by rw [euclid_smul, abs_of_pos (by positivity)]; field_simp
    rw [round_turn this, round_scale (by positivity), Real.div_rpow zl.le l0.le]; ring

/-! ### The law -/

section law
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- `E |X - Y| ^ q` for two independent draws from the blend `v` of the laws `β g`, with values `x s`. -/
noncomputable def spreadOf (q : ℝ) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) : ℝ := ∑ s, ∑ t, (∑ g, v g * β g s) * (∑ g, v g * β g t) * euclid (x s - x t) ^ q

/-- The concordance of forecasts `x` with outcomes: the mean of `⟨Y - Y', |X - X'| ^ (q - 2) (X - X')⟩` over two people of the blend, where the people of group `g` with forecast `x s` have
mean outcome `y g s`. -/
noncomputable def vecConc (q : ℝ) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (y : ι → S → Fin d → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ g, ∑ h, v g * β g s * (v h * β h t) * ((y g s - y h t) ⬝ᵥ (euclid (x s - x t) ^ (q - 2) • (x s - x t)))

/-- If every group is calibrated, the concordance is the mean power of the distance of two forecasts. -/
theorem vecConc_calibrated (h0 : 0 < q) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) : vecConc q x β (fun _ s => x s) v = spreadOf q x β v := by
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have e : (x s - x t) ⬝ᵥ (euclid (x s - x t) ^ (q - 2) • (x s - x t)) = euclid (x s - x t) ^ q := by
    by_cases h : x s - x t = 0
    · have : euclid (0 : Fin d → ℝ) = 0 := euclid_zero_iff.2 rfl
      rw [h, this, Real.zero_rpow h0.ne']; simp
    · have l := euclid_pos h
      have sq : (x s - x t) ⬝ᵥ (x s - x t) = euclid (x s - x t) ^ (2:ℝ) := by rw [Real.rpow_two, euclid_sq]; simp [dotProduct, sq]
      rw [dotProduct_smul, sq, smul_eq_mul, ← Real.rpow_add l]; congr 1; ring
  simp only [e, ← sum_mul, ← mul_sum]

lemma energy_spread {c : ℝ} (hc : ∀ z : Fin d → ℝ, kern (roundDensity d q) z = c * euclid z ^ q) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) :
    energyOf (roundDensity d q) x β v = c * spreadOf q x β v := by
  unfold energyOf spreadOf
  simp only [hc, mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

end law

/-- **The dimension law, upper bound.** No condition on the means is used. -/
theorem dimension_law_upper (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ C, 0 < C ∧
    ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (x : S → Fin d → ℝ) (y : T → Fin d → ℝ), (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) →
    ∀ (β : ι → S → ℝ) (α : ι → T → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g, ∑ s, β g s = 1) → (∀ g, ∑ t, α g t = 1) →
    ∀ (k : ℕ) (D : ℝ), 1 ≤ k → (∀ v, IsBlend v → (supp v).card ≤ k → spreadOf q x β v - spreadOf q y α v ≤ D) →
    ∀ w, IsBlend w → spreadOf q x β w - spreadOf q y α w ≤ D + C * (k:ℝ) ^ (-(1 + q / d)) := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, c0, hc⟩ := round_kern hd h0 h2
  obtain ⟨c₁, c₂, p1, p2, h⟩ := round_spectrum hd h0 h2
  obtain ⟨C, C0, H⟩ := kernel_law_upper (d := d) (σ := (d + q) / 2) (c₂ := c₂) hd (by linarith) p2
  refine ⟨C / c, by positivity, fun ι S T _ _ _ x y cube β α hβ mβ mα k D hk hD w hw => ?_⟩
  have pw : -(2 * (((d:ℝ) + q) / 2) / d) = -(1 + q / d) := by field_simp
  have := H _ c₁ p1 h ι S T x y cube β α hβ mβ mα k (c * D) hk (fun v hv v1 => by
    rw [energy_spread hc, energy_spread hc, ← mul_sub]; exact mul_le_mul_of_nonneg_left (hD v hv v1) c0.le) w hw
  rw [energy_spread hc, energy_spread hc, ← mul_sub, pw] at this
  have e : c * (D + C / c * (k:ℝ) ^ (-(1 + q / d))) = c * D + C * (k:ℝ) ^ (-(1 + q / d)) := by field_simp
  exact le_of_mul_le_mul_left (this.trans_eq e.symm) c0

/-- **The dimension law, lower bound.** All means are the centre of the cube, so both forecasts are calibrated for the same people, and `B` wins on no blend of at most `k` groups. -/
theorem dimension_law_lower (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ), (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * x s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → spreadOf q x β v - spreadOf q x α v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * (k:ℝ) ^ (-(1 + q / d)) ≤ spreadOf q x β w - spreadOf q x α w := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, c0, hc⟩ := round_kern hd h0 h2
  obtain ⟨c₁, c₂, p1, p2, h⟩ := round_spectrum hd h0 h2
  obtain ⟨C, C0, H⟩ := kernel_law_lower (d := d) (σ := (d + q) / 2) (c₁ := c₁) (c₂ := c₂) hd (by linarith) p1 p2
  have pw : -(2 * (((d:ℝ) + q) / 2) / d) = -(1 + q / d) := by field_simp
  refine ⟨C / c, by positivity, fun k hk => ?_⟩
  obtain ⟨ι, S, i1, i2, x, β, α, cube, nn, mass, mean, low, w, hw, win⟩ := H _ h k hk
  refine ⟨ι, S, i1, i2, x, β, α, cube, nn, mass, mean, fun v hv v1 => ?_, w, hw, ?_⟩
  · have := low v hv v1
    rw [energy_spread hc, energy_spread hc, ← mul_sub] at this
    exact nonpos_of_mul_nonpos_right this c0
  · rw [energy_spread hc, energy_spread hc, ← mul_sub, pw] at win
    have e : c * (C / c * (k:ℝ) ^ (-(1 + q / d))) = C * (k:ℝ) ^ (-(1 + q / d)) := by field_simp
    exact le_of_mul_le_mul_left (e.trans_le win) c0

/-! ### One vector of outcomes for both forecasts -/

lemma spread_shrink {S ι : Type*} [Fintype ι] [Fintype S] (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) :
    spreadOf q (fun s i => 1 / 4 + x s i / 2) β v = (1 / 2) ^ q * spreadOf q x β v := by
  have e : ∀ s t, euclid ((fun i => 1 / 4 + x s i / 2) - fun i => 1 / 4 + x t i / 2) ^ q = (1 / 2) ^ q * euclid (x s - x t) ^ q := fun s t => by
    have : ((fun i => 1 / 4 + x s i / 2) - fun i => 1 / 4 + x t i / 2) = (1 / 2 : ℝ) • (x s - x t) := by ext i; simp; ring
    rw [this, euclid_smul, abs_of_pos (by norm_num), Real.mul_rpow (by norm_num) (euclid_nonneg _)]
  unfold spreadOf
  simp only [e, mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- **A reversal with outcomes.** A person of group `g` has the pair `(s, t)` with chance `β g s * α g t`, the forecasts `x s` of `B` and `x t` of `A`, and an outcome `y s t` in the cube. Both
forecasts are calibrated in every group for this one outcome. `B` wins on no blend of at most `k` groups, and by `c k ^ (-(1 + q / d))` on some blend. -/
theorem dimension_law_people (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ) (y : S → S → Fin d → ℝ), (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) ∧ (∀ s t i, 0 ≤ y s t i ∧ y s t i ≤ 1) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g s i, ∑ t, α g t * y s t i = x s i) ∧ (∀ g t i, ∑ s, β g s * y s t i = x t i) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → spreadOf q x β v - spreadOf q x α v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * (k:ℝ) ^ (-(1 + q / d)) ≤ spreadOf q x β w - spreadOf q x α w := by
  obtain ⟨c, c0, H⟩ := dimension_law_lower hd h0 h2
  have h : (0:ℝ) < (1 / 2) ^ q := by positivity
  refine ⟨(1 / 2) ^ q * c, by positivity, fun k hk => ?_⟩
  obtain ⟨ι, S, i1, i2, x, β, α, cube, nn, mass, mean, low, w, hw, win⟩ := H k hk
  refine ⟨ι, S, i1, i2, fun s i => 1 / 4 + x s i / 2, β, α, fun s t i => (x s i + x t i) / 2, fun s i => ?_, fun s t i => ?_, nn, mass, fun g s i => ?_, fun g t i => ?_, fun v hv v1 => ?_, w, hw, ?_⟩
  · have := cube s i; constructor <;> linarith
  · have := cube s i; have := cube t i; constructor <;> linarith
  · have : ∀ t, α g t * ((x s i + x t i) / 2) = α g t * (x s i / 2) + α g t * x t i / 2 := fun t => by ring
    simp only [this, sum_add_distrib, ← sum_mul, ← sum_div, (mass g).2, (mean g i).2]; ring
  · have : ∀ s, β g s * ((x s i + x t i) / 2) = β g s * (x t i / 2) + β g s * x s i / 2 := fun s => by ring
    simp only [this, sum_add_distrib, ← sum_mul, ← sum_div, (mass g).1, (mean g i).1]; ring
  · rw [spread_shrink, spread_shrink, ← mul_sub]; exact mul_nonpos_of_nonneg_of_nonpos h.le (low v hv v1)
  · rw [spread_shrink, spread_shrink, ← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left win h.le

end BlendAudit
