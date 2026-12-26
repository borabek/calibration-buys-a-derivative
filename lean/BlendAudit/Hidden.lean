import BlendAudit.Coarse
import BlendAudit.Informative

/-!
# Lower bounds: groups whose verdict no smaller blend can show

If a quadratic form is negative definite on a space of dimension `r` and vanishes at an interior
point, there are `r` groups around that point such that the form is negative on every blend of
fewer groups and positive on a blend of all.
-/

open Finset Module

namespace BlendAudit

/-- `r` vectors with sum zero whose only relation is that sum. -/
lemma exists_simplex {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (m : ℕ)
    (h : m ≤ finrank ℝ K) :
    ∃ d : Fin (m + 1) → K, ∑ g, d g = 0 ∧
      ∀ u : Fin (m + 1) → ℝ, ∑ g, u g • d g = 0 → ∀ g, u g = u 0 := by
  obtain ⟨e, he⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨Fin.cons (-∑ i, e i) e, by simp [Fin.sum_univ_succ], fun u hu g => ?_⟩
  have h1 : ∑ i, (u i.succ - u 0) • e i = 0 := by
    rw [← hu, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sub_smul, sum_sub_distrib, smul_neg, smul_sum]
    abel
  have h2 := Fintype.linearIndependent_iff.mp he _ h1
  refine Fin.cases rfl (fun i => ?_) g
  linarith [h2 i]

lemma exists_zero_of_card {r : ℕ} (w : Fin r → ℝ) (h : (supp w).card < r) : ∃ g, w g = 0 := by
  by_contra hc
  push Not at hc
  have : supp w = univ := by ext g; simp [supp, hc g]
  rw [this] at h
  simp at h

variable {X V E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] [Fintype E]

/-- **Hidden from every smaller blend.** `F` lists the quantities that must stay positive. -/
theorem hidden_from_fewer (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (F : E → X →ₗ[ℝ] ℝ) (x₀ y : X)
    (h0 : B x₀ x₀ = 0) (hy : 0 < B x₀ y + B y x₀) (hF : ∀ e, 0 < F e x₀)
    (T : V →ₗ[ℝ] X) (hT : ∀ v, v ≠ 0 → B (T v) (T v) < 0) (m : ℕ) (hV : m + 1 ≤ finrank ℝ V) :
    ∃ x : Fin (m + 1) → X, (∀ g, ∃ v, ∃ c : ℝ, x g = x₀ + T v + c • y) ∧ (∀ g e, 0 < F e (x g)) ∧
      (∀ w, IsBlend w → (∃ g, w g = 0) → B (∑ g, w g • x g) (∑ g, w g • x g) < 0) ∧
      ∃ w, IsBlend w ∧ (∀ g, 0 < w g) ∧ 0 < B (∑ g, w g • x g) (∑ g, w g • x g) := by
  -- directions of the negative space that are orthogonal to the base point
  let φ : V →ₗ[ℝ] ℝ := (B x₀).comp T + (B.flip x₀).comp T
  have hK : m ≤ finrank ℝ (LinearMap.ker φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank ℝ (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    omega
  obtain ⟨d', hd0', hd'⟩ := exists_simplex m hK
  let d : Fin (m + 1) → X := fun g => T (d' g)
  have hsumd : ∀ w : Fin (m + 1) → ℝ, ∑ g, w g • d g = T (∑ g, w g • (d' g : V)) := fun w => by
    simp [d]
  have horth : ∀ w : Fin (m + 1) → ℝ,
      B x₀ (∑ g, w g • d g) + B (∑ g, w g • d g) x₀ = 0 := fun w => by
    have : (∑ g, w g • (d' g : V)) ∈ LinearMap.ker φ :=
      Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (d' g).2
    rw [hsumd]
    exact LinearMap.mem_ker.mp this
  let q : (Fin (m + 1) → ℝ) → ℝ := fun w => ∑ g, ∑ h, w g * w h * B (d g) (d h)
  have hq : ∀ w, B (∑ g, w g • d g) (∑ g, w g • d g) = q w := fun w => by
    simp only [q, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  have hqneg : ∀ w, IsBlend w → (∃ g, w g = 0) → q w < 0 := fun w hw ⟨g, hg⟩ => by
    rw [← hq, hsumd]
    refine hT _ fun h => ?_
    have h1 : ∑ g, w g • d' g = 0 := Subtype.ext (by simpa using h)
    have h2 := hd' w h1
    have h3 : ∀ i, w i = 0 := fun i => by rw [h2 i, ← h2 g, hg]
    have := hw.2
    simp [h3] at this
  -- a uniform gap
  obtain ⟨c, hc, hgap⟩ : ∃ c > 0, ∀ w, IsBlend w → (∃ g, w g = 0) → q w ≤ -c := by
    let Z : Set (Fin (m + 1) → ℝ) := stdSimplex ℝ (Fin (m + 1)) ∩ ⋃ g, {w | w g = 0}
    have hZ : IsCompact Z := (isCompact_stdSimplex ℝ _).inter_right
      (isClosed_iUnion_of_finite fun g => isClosed_eq (continuous_apply g) continuous_const)
    have hqc : Continuous q := by fun_prop
    have mem : ∀ w, IsBlend w → (∃ g, w g = 0) → w ∈ Z := fun w hw hg =>
      ⟨⟨hw.1, hw.2⟩, by simpa using hg⟩
    by_cases hne : Z.Nonempty
    · obtain ⟨z, hz, hmax⟩ := hZ.exists_isMaxOn hne hqc.continuousOn
      refine ⟨-q z, ?_, fun w hw hg => by simpa using hmax (mem w hw hg)⟩
      have := hqneg z ⟨hz.1.1, hz.1.2⟩ (by simpa using hz.2)
      linarith
    · exact ⟨1, one_pos, fun w hw hg => absurd ⟨w, mem w hw hg⟩ hne⟩
  -- a small step keeps every quantity positive
  obtain ⟨η, hη, hη1⟩ : ∃ η > 0, ∀ g e, 0 < F e x₀ + η * F e (d g) := by
    have : ∀ᶠ η in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ g e, 0 < F e x₀ + η * F e (d g) := by
      refine nhdsWithin_le_nhds (Filter.eventually_all.mpr fun g => Filter.eventually_all.mpr
        fun e => ?_)
      have hc : Continuous fun η : ℝ => F e x₀ + η * F e (d g) := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hF e))
    obtain ⟨η, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  -- a small shift makes the full blend positive
  set b := B x₀ y + B y x₀ with hb
  let M : ℝ := ∑ g, |B (d g) y + B y (d g)|
  have hM : ∀ w, IsBlend w → B (∑ g, w g • d g) y + B y (∑ g, w g • d g) ≤ M := fun w hw => by
    have : B (∑ g, w g • d g) y + B y (∑ g, w g • d g) =
        ∑ g, w g * (B (d g) y + B y (d g)) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_add, sum_add_distrib]
    rw [this]
    refine sum_le_sum fun g _ => ?_
    have h1 : w g ≤ 1 := hw.2 ▸ single_le_sum (fun i _ => hw.1 i) (mem_univ g)
    calc w g * (B (d g) y + B y (d g)) ≤ w g * |B (d g) y + B y (d g)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hw.1 g)
      _ ≤ 1 * |B (d g) y + B y (d g)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  obtain ⟨s, hs, hs1, hs2, hs3⟩ : ∃ s > 0, (∀ g e, 0 < F e x₀ + η * F e (d g) + s * F e y) ∧
      -(η ^ 2 * c) + s * b + s * (η * M) + s * s * B y y < 0 ∧ 0 < b + s * B y y := by
    have e1 : ∀ᶠ s in nhds (0:ℝ), ∀ g e, 0 < F e x₀ + η * F e (d g) + s * F e y := by
      refine Filter.eventually_all.mpr fun g => Filter.eventually_all.mpr fun e => ?_
      have hc : Continuous fun s : ℝ => F e x₀ + η * F e (d g) + s * F e y := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hη1 g e))
    have e2 : ∀ᶠ s in nhds (0:ℝ),
        -(η ^ 2 * c) + s * b + s * (η * M) + s * s * B y y < 0 := by
      have hc' : Continuous fun s : ℝ =>
        -(η ^ 2 * c) + s * b + s * (η * M) + s * s * B y y := by fun_prop
      exact hc'.continuousAt.eventually (gt_mem_nhds (by simpa using by positivity))
    have e3 : ∀ᶠ s in nhds (0:ℝ), 0 < b + s * B y y := by
      have hc' : Continuous fun s : ℝ => b + s * B y y := by fun_prop
      exact hc'.continuousAt.eventually (lt_mem_nhds (by simpa using hy))
    obtain ⟨s, h1, h2⟩ := (((e1.and (e2.and e3)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1.1, h1.2.1, h1.2.2⟩
  let x : Fin (m + 1) → X := fun g => x₀ + η • d g + s • y
  have hx : ∀ w, IsBlend w → ∑ g, w g • x g = x₀ + η • (∑ g, w g • d g) + s • y := fun w hw => by
    simp only [x, smul_add, sum_add_distrib, ← sum_smul, hw.2, one_smul, smul_sum]
    congr 2
    exact sum_congr rfl fun g _ => smul_comm _ _ _
  have hval : ∀ w, IsBlend w → B (∑ g, w g • x g) (∑ g, w g • x g) =
      η ^ 2 * q w + s * b + s * (η * (B (∑ g, w g • d g) y + B y (∑ g, w g • d g)))
        + s * s * B y y := fun w hw => by
    rw [hx w hw, ← hq]
    have h1 := horth w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0, hb]
    linear_combination η * h1
  refine ⟨x, fun g => ⟨η • (d' g : V), s, by simp [x, d]⟩, fun g e => ?_, fun w hw hg => ?_, ?_⟩
  · simpa [x] using hs1 g e
  · rw [hval w hw]
    have h1 := hgap w hw hg
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM w hw) hη.le) hs.le
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
    linarith
  · have hr : (0:ℝ) < m + 1 := by positivity
    let w : Fin (m + 1) → ℝ := fun _ => 1 / (m + 1)
    have hw : IsBlend w := ⟨fun _ => by positivity, by simp [w]; field_simp⟩
    refine ⟨w, hw, fun _ => by positivity, ?_⟩
    have hz : ∑ g, w g • d g = 0 := by
      rw [hsumd]
      have : ∑ g, w g • (d' g : V) = (1 / ((m:ℝ) + 1)) • ((∑ g, d' g : LinearMap.ker φ) : V) := by
        simp [w, smul_sum]
      rw [this, hd0']; simp
    rw [hval w hw, ← hq, hz]
    simp only [map_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add]
    nlinarith [mul_pos hs hs3]

/-- The same with every group rescaled so that `W` is one, inside a subspace `C`. -/
theorem hidden_normalised (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (F : E → X →ₗ[ℝ] ℝ) (x₀ y : X)
    (h0 : B x₀ x₀ = 0) (hy : 0 < B x₀ y + B y x₀) (hF : ∀ e, 0 < F e x₀)
    (T : V →ₗ[ℝ] X) (hT : ∀ v, v ≠ 0 → B (T v) (T v) < 0) (m : ℕ) (hV : m + 1 ≤ finrank ℝ V)
    (W : X →ₗ[ℝ] ℝ) (hW : ∀ x, (∀ e, 0 < F e x) → 0 < W x)
    (C : Submodule ℝ X) (hx₀ : x₀ ∈ C) (hyC : y ∈ C) (hTC : ∀ v, T v ∈ C) :
    ∃ z : Fin (m + 1) → X, (∀ g, z g ∈ C) ∧ (∀ g e, 0 < F e (z g)) ∧ (∀ g, W (z g) = 1) ∧
      (∀ w, IsBlend w → (supp w).card ≤ m → B (∑ g, w g • z g) (∑ g, w g • z g) < 0) ∧
      ∃ w, IsBlend w ∧ 0 < B (∑ g, w g • z g) (∑ g, w g • z g) := by
  obtain ⟨x, hx, hpos, hneg, w₀, hw₀, hw₀p, hwin⟩ :=
    hidden_from_fewer B F x₀ y h0 hy hF T hT m hV
  have hWx : ∀ g, 0 < W (x g) := fun g => hW _ (hpos g)
  refine ⟨fun g => (W (x g))⁻¹ • x g, fun g => ?_, fun g e => ?_, fun g => ?_,
    fun w hw hk => ?_, ?_⟩
  · obtain ⟨v, c, h⟩ := hx g
    show (W (x g))⁻¹ • x g ∈ C
    rw [h]
    exact C.smul_mem _ (C.add_mem (C.add_mem hx₀ (hTC v)) (C.smul_mem c hyC))
  · show 0 < F e ((W (x g))⁻¹ • x g)
    rw [map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hWx g)) (hpos g e)
  · show W ((W (x g))⁻¹ • x g) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hWx g).ne']
  · obtain ⟨g₀, hg₀⟩ := exists_zero_of_card w (by omega)
    let a : Fin (m + 1) → ℝ := fun g => w g * (W (x g))⁻¹
    have ha : ∀ g, 0 ≤ a g := fun g => mul_nonneg (hw.1 g) (inv_pos.mpr (hWx g)).le
    have ha0 : a ≠ 0 := fun h => by
      have : ∀ g, w g = 0 := fun g => by
        have := congrFun h g
        exact (mul_eq_zero.mp this).resolve_right (inv_pos.mpr (hWx g)).ne'
      have h1 := hw.2
      simp [this] at h1
    have hS := sum_pos_of_ne_zero a ha ha0
    set c := ∑ g, a g with hc
    have h1 : ∑ g, w g • (W (x g))⁻¹ • x g = c • ∑ g, (c⁻¹ * a g) • x g := by
      rw [smul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
    have h2 := hneg (fun g => c⁻¹ * a g) ⟨fun g => mul_nonneg (inv_pos.mpr hS).le (ha g), by
      rw [← mul_sum, ← hc, inv_mul_cancel₀ hS.ne']⟩ ⟨g₀, by simp [a, hg₀]⟩
    rw [h1]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2 ⊢
    exact mul_neg_of_pos_of_neg hS (mul_neg_of_pos_of_neg hS h2)
  · set c := ∑ g, w₀ g * W (x g) with hc
    have hS : 0 < c := sum_pos (fun g _ => mul_pos (hw₀p g) (hWx g)) univ_nonempty
    refine ⟨fun g => c⁻¹ * (w₀ g * W (x g)), ⟨fun g => mul_nonneg (inv_pos.mpr hS).le
      (mul_pos (hw₀p g) (hWx g)).le, by rw [← mul_sum, ← hc, inv_mul_cancel₀ hS.ne']⟩, ?_⟩
    have h1 : ∑ g, (c⁻¹ * (w₀ g * W (x g))) • (W (x g))⁻¹ • x g = c⁻¹ • ∑ g, w₀ g • x g := by
      rw [smul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      field_simp [(hWx g).ne']
    rw [h1]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hS) (mul_pos (inv_pos.mpr hS) hwin)

end BlendAudit
