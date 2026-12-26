import Mathlib

/-!
# Audit numbers

If a comparison `F` of blends is convex once `|J|` linear functionals of the blend are fixed,
then blends of at most `|J|` groups hide nothing.
-/

open Finset

namespace BlendAudit

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The groups that a blend uses. -/
noncomputable def supp (v : ι → ℝ) : Finset ι := univ.filter fun i => v i ≠ 0

/-- `w` is a blend: nonnegative weights with sum one. -/
def IsBlend (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Move along `d` until a weight reaches zero. -/
lemma exists_step (u d : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hd : ∀ i, u i = 0 → d i = 0)
    (hneg : ∃ i, d i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ u i + t * d i) ∧ ∃ i, u i ≠ 0 ∧ u i + t * d i = 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hneg
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun i => d i < 0)
    (fun i => u i / (-d i)) ⟨i0, by simp [hi0]⟩
  have hdi : d i < 0 := by simpa using hi
  have hui : u i ≠ 0 := fun h => by simp [hd i h] at hdi
  have hupos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hui)
  have hne : d i ≠ 0 := ne_of_lt hdi
  refine ⟨u i / (-d i), div_pos hupos (by linarith), fun j => ?_, i, hui, ?_⟩
  · by_cases hj : d j < 0
    · have h := hmin j (by simp [hj])
      have hj' : 0 < -d j := by linarith
      have h2 : u i / (-d i) * (-d j) ≤ u j := (le_div_iff₀ hj').mp h
      nlinarith
    · have h1 : 0 ≤ u i / (-d i) := (div_pos hupos (by linarith)).le
      have h2 : 0 ≤ d j := not_lt.mp hj
      have := mul_nonneg h1 h2
      linarith [hu j]
  · field_simp
    ring

/-- More groups than functionals: some direction inside the support changes no functional. -/
lemma exists_direction (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → ℝ)
    (h : Fintype.card J < (supp u).card) :
    ∃ d : ι → ℝ, d ≠ 0 ∧ (∀ i, u i = 0 → d i = 0) ∧ ∀ j, ℓ j d = 0 := by
  classical
  let e : ((supp u) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => if h : i ∈ supp u then x ⟨i, h⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : i ∈ supp u <;> simp [h]
      map_smul' := by intro c x; ext i; by_cases h : i ∈ supp u <;> simp [h] }
  have hk : LinearMap.ker ((LinearMap.pi ℓ).comp e) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨e x, fun h0 => hx0 ?_, fun i hi => ?_, fun j => ?_⟩
  · ext ⟨i, hi⟩
    have := congrFun h0 i
    simpa [e, hi] using this
  · have hn : i ∉ supp u := by simp [supp, hi]
    simp [e, hn]
  · have := congrFun (LinearMap.mem_ker.mp hx) j
    simpa using this

lemma supp_card_lt (u d : ι → ℝ) (t : ℝ) (hd : ∀ i, u i = 0 → d i = 0)
    (h : ∃ i, u i ≠ 0 ∧ u i + t * d i = 0) :
    (supp fun i => u i + t * d i).card < (supp u).card := by
  classical
  obtain ⟨i, hi, hz⟩ := h
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun he => ?_⟩)
  · simp only [supp, mem_filter, mem_univ, true_and] at hj ⊢
    exact fun h0 => hj (by simp [h0, hd j h0])
  · have : i ∈ supp u := by simp [supp, hi]
    rw [← he] at this
    simp [supp, hz] at this

/-- Core reduction on the cone of nonnegative weights. The functionals see every nonnegative
direction, which keeps the slice bounded. -/
theorem sparse_of_convexOn' (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hker0 : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → (∀ j, ℓ j d = 0) → d = 0)
    (F : (ι → ℝ) → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hF : ConvexOn ℝ {v | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} F) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ j, ℓ j v = ℓ j w) ∧
      (supp v).card ≤ Fintype.card J ∧ F w ≤ F v := by
  classical
  suffices H : ∀ n, ∀ u : ι → ℝ, (supp u).card = n → (∀ i, 0 ≤ u i) → (∀ j, ℓ j u = ℓ j w) →
      F w ≤ F u → ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ j, ℓ j v = ℓ j w) ∧
        (supp v).card ≤ Fintype.card J ∧ F w ≤ F v from
    H _ w rfl hw (fun _ => rfl) le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu hℓ hle
    by_cases hc : (supp u).card ≤ Fintype.card J
    · exact ⟨u, hu, hℓ, hc, hle⟩
    obtain ⟨d, hd0, hd, hker⟩ := exists_direction ℓ u (not_le.mp hc)
    have hneg : ∃ i, d i < 0 := by
      by_contra h
      push Not at h
      exact hd0 (hker0 d h hker)
    have hneg' : ∃ i, (-d) i < 0 := by
      by_contra h
      push Not at h
      exact neg_ne_zero.mpr hd0 (hker0 (-d) h fun j => by rw [map_neg, hker j, neg_zero])
    have hd' : ∀ i, u i = 0 → (-d) i = 0 := fun i hi => by simp [hd i hi]
    obtain ⟨t, ht, hta, htz⟩ := exists_step u d hu hd hneg
    obtain ⟨s, hs, hsa, hsz⟩ := exists_step u (-d) hu hd' hneg'
    have hx : ∀ j, ℓ j (fun i => u i + t * d i) = ℓ j w := fun j => by
      have : (fun i => u i + t * d i) = u + t • d := by ext i; simp
      rw [this, map_add, map_smul, hker j, hℓ j]; simp
    have hy : ∀ j, ℓ j (fun i => u i + s * (-d) i) = ℓ j w := fun j => by
      have : (fun i => u i + s * (-d) i) = u + s • (-d) := by ext i; simp
      rw [this, map_add, map_smul, map_neg, hker j, hℓ j]; simp
    have hseg : u ∈ segment ℝ (fun i => u i + t * d i) (fun i => u i + s * (-d) i) := by
      have hst : 0 < s + t := by linarith
      refine ⟨s / (s + t), t / (s + t), by positivity, by positivity, by field_simp, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      field_simp
      ring
    have hmax := hF.le_max_of_mem_segment ⟨hta, hx⟩ ⟨hsa, hy⟩ hseg
    rcases le_max_iff.mp hmax with h | h
    · exact ih _ (hn ▸ supp_card_lt u d t hd htz) _ rfl hta hx (hle.trans h)
    · exact ih _ (hn ▸ supp_card_lt u (-d) s hd' hsz) _ rfl hsa hy (hle.trans h)

/-- The same when one functional is positive on nonzero nonnegative weights. -/
theorem sparse_of_convexOn (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ) (j₀ : J)
    (hpos : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → d ≠ 0 → 0 < ℓ j₀ d)
    (F : (ι → ℝ) → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hF : ConvexOn ℝ {v | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} F) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ j, ℓ j v = ℓ j w) ∧
      (supp v).card ≤ Fintype.card J ∧ F w ≤ F v :=
  sparse_of_convexOn' ℓ (fun d hd h => by
    by_contra h0
    exact absurd (h j₀) (ne_of_gt (hpos d hd h0))) F w hw hF

/-- When the comparison is affine on the slice, no convexity is needed. -/
theorem sparse_of_affine (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hker0 : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → (∀ j, ℓ j d = 0) → d = 0)
    (F : (ι → ℝ) → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (G : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hG : ∀ v, (∀ j, ℓ j v = ℓ j w) → F v = G v + c) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (w ≠ 0 → v ≠ 0) ∧ (supp v).card ≤ Fintype.card J ∧
      F w ≤ F v := by
  have hconv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i)
      have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨v, h1, h2, h3, h4⟩ := sparse_of_convexOn' ℓ hker0 G w hw (G.convexOn hconv)
  refine ⟨v, h1, fun hw0 h0 => hw0 (hker0 w hw fun j => ?_), h3, ?_⟩
  · rw [← h2 j, h0, map_zero]
  rw [hG w fun _ => rfl, hG v h2]
  linarith

/-- The total weight as a linear functional. -/
noncomputable def total : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

@[simp] lemma total_apply (v : ι → ℝ) : total v = ∑ i, v i := by simp [total]

lemma sum_pos_of_ne_zero (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (h0 : d ≠ 0) : 0 < ∑ i, d i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
  exact sum_pos' (fun i _ => hd i) ⟨i, mem_univ i, lt_of_le_of_ne (hd i) (Ne.symm hi)⟩

/-- **Audit numbers, part (a).** If `Δ` is convex on every set of blends on which the functionals `ℓ`
are constant, and the total weight is one of them, then every blend is matched or beaten by a blend
of at most `|J|` groups. -/
theorem audit_number (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ) (j₀ : J) (h₀ : ℓ j₀ = total)
    (Δ : (ι → ℝ) → ℝ)
    (hΔ : ∀ w, IsBlend w → ConvexOn ℝ {v | IsBlend v ∧ ∀ j, ℓ j v = ℓ j w} Δ)
    (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J ∧ Δ w ≤ Δ v := by
  have hset : {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} =
      {v | IsBlend v ∧ ∀ j, ℓ j v = ℓ j w} := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have := h2 j₀
      rw [h₀, total_apply, total_apply, hw.2] at this
      exact ⟨⟨h1, this⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, h2⟩
  obtain ⟨v, h1, h2, h3, h4⟩ := sparse_of_convexOn ℓ j₀
    (fun d hd h0 => by rw [h₀, total_apply]; exact sum_pos_of_ne_zero d hd h0)
    Δ w hw.1 (hset ▸ hΔ w hw)
  have hv : v ∈ {v | IsBlend v ∧ ∀ j, ℓ j v = ℓ j w} := hset ▸ ⟨h1, h2⟩
  exact ⟨v, hv.1, h3, h4⟩

/-- **Audit numbers, part (b).** A sum of `|J|` ratios of linear functionals with positive
denominators is maximised by blends of at most `|J|` groups. -/
theorem audit_number_ratio [Nonempty J] (N D : J → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hD : ∀ j, ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → d ≠ 0 → 0 < D j d)
    (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J ∧
      ∑ j, N j w / D j w ≤ ∑ j, N j v / D j v := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let G : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, (D j w)⁻¹ • N j
  have hG : ∀ v, G v = ∑ j, N j v / D j w := fun v => by
    simp [G, div_eq_inv_mul]
  have hconv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, D j v = D j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i)
      have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨u, h1, h2, h3, h4⟩ := sparse_of_convexOn D j₀ (hD j₀) G w hw.1 (G.convexOn hconv)
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  have hu0 : u ≠ 0 := fun h => by
    have := hD j₀ w hw.1 hw0
    rw [← h2 j₀, h, map_zero] at this
    exact lt_irrefl _ this
  have hS := sum_pos_of_ne_zero u h1 hu0
  set S := ∑ i, u i with hSdef
  refine ⟨S⁻¹ • u, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · exact mul_nonneg (inv_pos.mpr hS).le (h1 i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · refine le_trans (card_le_card fun i hi => ?_) h3
    simp only [supp, mem_filter, mem_univ, true_and, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact right_ne_zero_of_mul hi
  · have e : ∑ j, N j (S⁻¹ • u) / D j (S⁻¹ • u) = G u := by
      rw [hG]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, h2 j,
        mul_div_mul_left _ _ (inv_ne_zero hS.ne')]
    rw [e, ← hG]
    exact h4

end BlendAudit
