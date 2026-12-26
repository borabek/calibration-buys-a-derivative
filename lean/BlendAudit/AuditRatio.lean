import BlendAudit.AuditNumber

/-!
# Sums of ratios with denominators that may vanish

The general form of the second part of the theorem on audit numbers: denominators are nonnegative on every group and may vanish on some.
-/

open Finset

namespace BlendAudit

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- A linear functional through its values on the groups. -/
lemma by_groups (f : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) : f v = ∑ i, v i * f (Pi.single i 1) := by
  conv_lhs => rw [show v = ∑ i, v i • (Pi.single i (1:ℝ) : ι → ℝ) by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum]

/-- **Audit numbers of sums of ratios.** Let the denominators be nonnegative on every group, and let every numerator vanish on a group on which all denominators vanish.
A blend with positive denominators is matched or beaten by a blend of at most `|J|` groups with positive denominators. -/
theorem audit_number_ratio_general (N D : J → (ι → ℝ) →ₗ[ℝ] ℝ) (hD : ∀ j i, 0 ≤ D j (Pi.single i 1))
    (hN : ∀ i, (∀ j, D j (Pi.single i 1) = 0) → ∀ j, N j (Pi.single i 1) = 0) [Nonempty J] (w : ι → ℝ) (hw : IsBlend w) (pos : ∀ j, 0 < D j w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J ∧ (∀ j, 0 < D j v) ∧ ∑ j, N j w / D j w ≤ ∑ j, N j v / D j v := by
  classical
  let live : ι → Prop := fun i => ∃ j, D j (Pi.single i 1) ≠ 0
  let e : ({i // live i} → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => if h : live i then x ⟨i, h⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : live i <;> simp [h]
      map_smul' := by intro c x; ext i; by_cases h : live i <;> simp [h] }
  have e0 : ∀ x i, ¬ live i → e x i = 0 := fun x i h => by simp [e, h]
  have e1 : ∀ x (i : {i // live i}), e x i = x i := fun x i => by simp [e, i.2]
  let w' : {i // live i} → ℝ := fun i => w i
  have same : ∀ f : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ i, ¬ live i → f (Pi.single i 1) = 0) → f (e w') = f w := fun f hf => by
    rw [by_groups f, by_groups f w]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : live i
    · rw [e1 w' ⟨i, h⟩]
    · rw [hf i h, mul_zero, mul_zero]
  have dead : ∀ i, ¬ live i → ∀ j, D j (Pi.single i 1) = 0 := fun i h j => by
    by_contra hc
    exact h ⟨j, hc⟩
  have sD : ∀ j, D j (e w') = D j w := fun j => same _ fun i h => dead i h j
  have sN : ∀ j, N j (e w') = N j w := fun j => same _ fun i h => hN i (dead i h) j
  let G : ({i // live i} → ℝ) →ₗ[ℝ] ℝ := (∑ j, (D j w)⁻¹ • N j).comp e
  have hG : ∀ x, G x = ∑ j, N j (e x) / D j w := fun x => by simp [G, div_eq_inv_mul]
  have enn : ∀ x : {i // live i} → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ e x i := fun x hx i => by
    by_cases h : live i
    · rw [e1 x ⟨i, h⟩]; exact hx _
    · rw [e0 x i h]
  have ker : ∀ d : {i // live i} → ℝ, (∀ i, 0 ≤ d i) → (∀ j, (D j).comp e d = 0) → d = 0 := fun d hd h => by
    ext ⟨i, j, hj⟩
    have z := h j
    rw [LinearMap.comp_apply, by_groups] at z
    have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (enn d hd i) (hD j i)).1 z i (mem_univ i)
    rw [e1 d ⟨i, j, hj⟩] at this
    simpa [hj] using this
  have hconv : Convex ℝ {v : {i // live i} → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, (D j).comp e v = (D j).comp e w'} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i)
      have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨x, h1, h2, h3, h4⟩ := sparse_of_convexOn' (fun j => (D j).comp e) ker G w' (fun i => hw.1 i) (G.convexOn hconv)
  have hx : ∀ j, D j (e x) = D j w := fun j => (h2 j).trans (sD j)
  have hu := enn x h1
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hu0 : e x ≠ 0 := fun h => by
    have := pos j₀
    rw [← hx j₀, h, map_zero] at this
    exact lt_irrefl _ this
  have hS := sum_pos_of_ne_zero (e x) hu hu0
  set S := ∑ i, e x i with hSdef
  refine ⟨S⁻¹ • e x, ⟨fun i => mul_nonneg (inv_pos.mpr hS).le (hu i), ?_⟩, ?_, fun j => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · refine le_trans ?_ h3
    refine le_trans (card_le_card (t := (supp x).map (Function.Embedding.subtype _)) fun i hi => ?_) (by rw [card_map])
    simp only [supp, mem_filter, mem_univ, true_and, Pi.smul_apply, smul_eq_mul] at hi
    have ne := right_ne_zero_of_mul hi
    have hl : live i := by
      by_contra h
      exact ne (e0 x i h)
    refine mem_map.2 ⟨⟨i, hl⟩, ?_, rfl⟩
    simp only [supp, mem_filter, mem_univ, true_and]
    rwa [← e1 x ⟨i, hl⟩]
  · rw [map_smul, smul_eq_mul, hx j]
    exact mul_pos (inv_pos.mpr hS) (pos j)
  · have a : ∑ j, N j (S⁻¹ • e x) / D j (S⁻¹ • e x) = G x := by
      rw [hG]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx j, mul_div_mul_left _ _ (inv_ne_zero hS.ne')]
    have b : G w' = ∑ j, N j w / D j w := by
      rw [hG]
      exact sum_congr rfl fun j _ => by rw [sN]
    rw [a, ← b]
    exact h4

end BlendAudit
