import BlendAudit.PairPrice

/-!
# Blends of few groups in the random model

The win of a blend is a quadratic form. A blend of all groups is replaced by `k` draws, at the price of the largest diagonal entry of the second matrix divided by `k`.
-/

open Matrix Set

namespace BlendAudit

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- One draw after the other. -/
lemma draws (C : Matrix γ γ ℝ) {v : γ → ℝ} (hv : v ∈ stdSimplex ℝ γ) (j : ℕ) : ∀ c : γ → ℝ, ∃ s : Fin j → γ,
    (c + (j:ℝ) • v) ⬝ᵥ C *ᵥ (c + (j:ℝ) • v) + j * (∑ g, v g * C g g - v ⬝ᵥ C *ᵥ v) ≤ (c + ∑ i, Pi.single (s i) 1) ⬝ᵥ C *ᵥ (c + ∑ i, Pi.single (s i) 1) := by
  induction j with
  | zero => intro c; exact ⟨Fin.elim0, by simp⟩
  | succ j ih =>
    intro c
    set u := c + (j:ℝ) • v with hu
    have one : ∀ g, (u + Pi.single g 1) ⬝ᵥ C *ᵥ (u + Pi.single g 1) = u ⬝ᵥ C *ᵥ u + (u ᵥ* C) g + (C *ᵥ u) g + C g g := fun g => by
      simp only [mulVec_add, add_dotProduct, dotProduct_add]
      rw [dotProduct_mulVec u C (Pi.single g 1), dotProduct_single, single_dotProduct, single_dotProduct, mulVec_single]; simp; ring
    have av : ∑ g, v g * ((u + Pi.single g 1) ⬝ᵥ C *ᵥ (u + Pi.single g 1)) = (u + v) ⬝ᵥ C *ᵥ (u + v) + (∑ g, v g * C g g - v ⬝ᵥ C *ᵥ v) := by
      simp only [one, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hv.2, one_mul]
      have e1 : ∑ g, v g * (u ᵥ* C) g = u ⬝ᵥ C *ᵥ v := by rw [dotProduct_mulVec, dotProduct_comm]; rfl
      have e2 : ∑ g, v g * (C *ᵥ u) g = v ⬝ᵥ C *ᵥ u := rfl
      rw [e1, e2]; simp only [mulVec_add, add_dotProduct, dotProduct_add]; ring
    obtain ⟨g, hg⟩ : ∃ g, (u + v) ⬝ᵥ C *ᵥ (u + v) + (∑ g, v g * C g g - v ⬝ᵥ C *ᵥ v) ≤ (u + Pi.single g 1) ⬝ᵥ C *ᵥ (u + Pi.single g 1) := by
      by_contra h; push Not at h
      have : ∑ g, v g * ((u + Pi.single g 1) ⬝ᵥ C *ᵥ (u + Pi.single g 1)) < ∑ g, v g * ((u + v) ⬝ᵥ C *ᵥ (u + v) + (∑ g, v g * C g g - v ⬝ᵥ C *ᵥ v)) := by
        obtain ⟨g₀, h₀⟩ : ∃ g, 0 < v g := by
          by_contra n; push Not at n
          have := Finset.sum_nonpos fun g (_ : g ∈ Finset.univ) => n g
          rw [hv.2] at this; linarith
        exact Finset.sum_lt_sum (fun g _ => mul_le_mul_of_nonneg_left (h g).le (hv.1 g)) ⟨g₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h g₀) h₀⟩
      rw [av, ← Finset.sum_mul, hv.2, one_mul] at this; exact lt_irrefl _ this
    obtain ⟨s, hs⟩ := ih (c + Pi.single g 1)
    refine ⟨Fin.cons g s, ?_⟩
    have a1 : c + ((j + 1 : ℕ):ℝ) • v = u + v := by rw [hu]; push_cast; rw [add_smul, one_smul, add_assoc]
    have a2 : c + Pi.single g 1 + (j:ℝ) • v = u + Pi.single g 1 := by rw [hu]; abel
    have a3 : c + ∑ i, Pi.single ((Fin.cons g s : Fin (j + 1) → γ) i) (1:ℝ) = c + Pi.single g 1 + ∑ i, Pi.single (s i) 1 := by rw [Fin.sum_univ_succ]; simp [add_assoc]
    rw [a1, a3]; rw [a2] at hs; push_cast; linarith

/-- The blends of at most `k` groups. -/
def fewBlends (γ : Type*) [Fintype γ] (k : ℕ) : Set (γ → ℝ) := {v | v ∈ stdSimplex ℝ γ ∧ v.support.ncard ≤ k}

omit [DecidableEq γ] in
lemma few_mono {k k' : ℕ} (h : k ≤ k') : fewBlends γ k ⊆ fewBlends γ k' := fun _ hv => ⟨hv.1, hv.2.trans h⟩

/-- The square of a mean is at most the mean of the squares. -/
lemma mean_square {A : Matrix γ γ ℝ} (hA : A.PosSemidef) {v : γ → ℝ} (hv : v ∈ stdSimplex ℝ γ) : v ⬝ᵥ A *ᵥ v ≤ ∑ g, v g * A g g := by
  have : ∑ g, ∑ h, v g * v h * (2 * A g h) ≤ ∑ g, ∑ h, v g * v h * (A g g + A h h) := Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by have := semi_entry hA g h; linarith [le_abs_self (A g h)]) (mul_nonneg (hv.1 g) (hv.1 h))
  have l : ∑ g, ∑ h, v g * v h * (2 * A g h) = 2 * (v ⬝ᵥ A *ᵥ v) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  have r : ∑ g, ∑ h, v g * v h * (A g g + A h h) = 2 * ∑ g, v g * A g g := by
    have r1 : ∑ g, ∑ h, v g * v h * A g g = ∑ g, v g * A g g := Finset.sum_congr rfl fun g _ => by
      calc _ = ∑ h, v h * (v g * A g g) := Finset.sum_congr rfl fun h _ => by ring
        _ = _ := by rw [← Finset.sum_mul, hv.2, one_mul]
    have r2 : ∑ g, ∑ h, v g * v h * A h h = ∑ g, v g * A g g := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => by
        calc _ = ∑ g, v g * (v h * A h h) := Finset.sum_congr rfl fun g _ => by ring
          _ = _ := by rw [← Finset.sum_mul, hv.2, one_mul]
    simp only [mul_add, Finset.sum_add_distrib]; rw [r1, r2]; ring
  rw [l, r] at this; linarith

/-- **Few groups are enough** for the win up to a loss of order `1/k`. -/
theorem few_enough (A B : Matrix γ γ ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) {v : γ → ℝ} (hv : v ∈ stdSimplex ℝ γ) {k : ℕ} (k0 : 0 < k) {b : ℝ} (hb : ∀ g, B g g ≤ b) :
    ∃ u ∈ fewBlends γ k, v ⬝ᵥ (A - B) *ᵥ v ≤ u ⬝ᵥ (A - B) *ᵥ u + b / k := by
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  obtain ⟨s, hs⟩ := draws (A - B) hv k 0
  let u : γ → ℝ := (k:ℝ)⁻¹ • ∑ i, Pi.single (s i) 1
  have ug : ∀ g, u g = (k:ℝ)⁻¹ * ∑ i, if g = s i then 1 else 0 := fun g => by simp [u, Finset.sum_apply, Pi.single_apply]
  refine ⟨u, ⟨⟨fun g => by rw [ug]; positivity, ?_⟩, ?_⟩, ?_⟩
  · simp only [ug]; rw [← Finset.mul_sum, Finset.sum_comm]; simp; field_simp
  · have sub : u.support ⊆ range s := fun g hg => by
      by_contra h
      refine hg ?_
      rw [ug, Finset.sum_eq_zero fun i _ => if_neg fun e => h ⟨i, e.symm⟩, mul_zero]
    refine (ncard_le_ncard sub (finite_range s)).trans ?_
    rw [← image_univ]; refine (ncard_image_le finite_univ).trans ?_; simp
  · have qu : u ⬝ᵥ (A - B) *ᵥ u = (k:ℝ)⁻¹ * ((k:ℝ)⁻¹ * ((∑ i, Pi.single (s i) 1) ⬝ᵥ (A - B) *ᵥ ∑ i, Pi.single (s i) 1)) := by
      simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp only [zero_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hs
    have jen := mean_square hA hv
    have dB : ∑ g, v g * B g g ≤ b := by
      calc _ ≤ ∑ g, v g * b := Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hb g) (hv.1 g)
        _ = b := by rw [← Finset.sum_mul, hv.2, one_mul]
    have d : ∑ g, v g * (A - B) g g = ∑ g, v g * A g g - ∑ g, v g * B g g := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by rw [Matrix.sub_apply]; ring
    have pB := hB.dotProduct_mulVec_nonneg v; rw [star_trivial] at pB
    have q : v ⬝ᵥ (A - B) *ᵥ v = v ⬝ᵥ A *ᵥ v - v ⬝ᵥ B *ᵥ v := by rw [sub_mulVec, dotProduct_sub]
    rw [qu]
    have key : (k:ℝ) * (k * (v ⬝ᵥ (A - B) *ᵥ v)) - k * b ≤ (∑ i, Pi.single (s i) 1) ⬝ᵥ (A - B) *ᵥ ∑ i, Pi.single (s i) 1 := by
      refine le_trans ?_ hs
      have : -b ≤ ∑ g, v g * (A - B) g g - v ⬝ᵥ (A - B) *ᵥ v := by rw [d, q]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this kr.le]
    have e : v ⬝ᵥ (A - B) *ᵥ v = (k:ℝ)⁻¹ * ((k:ℝ)⁻¹ * ((k:ℝ) * (k * (v ⬝ᵥ (A - B) *ᵥ v)) - k * b)) + b / k := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (inv_nonneg.2 kr.le)) (inv_nonneg.2 kr.le)
    linarith

/-! ### Blends of few groups are blends on a tuple -/

lemma quad_tuple {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → γ) (C : Matrix γ γ ℝ) (t : κ → ℝ) :
    (fun g => ∑ i, if a i = g then t i else 0) ⬝ᵥ C *ᵥ (fun g => ∑ i, if a i = g then t i else 0) = t ⬝ᵥ C.submatrix a a *ᵥ t := quad_pull a C t

lemma tuple_blend {k : ℕ} (a : Fin k → γ) {t : Fin k → ℝ} (ht : t ∈ stdSimplex ℝ (Fin k)) : (fun g => ∑ i, if a i = g then t i else 0) ∈ fewBlends γ k := by
  refine ⟨⟨fun g => Finset.sum_nonneg fun i _ => by split_ifs; exacts [ht.1 i, le_rfl], ?_⟩, ?_⟩
  · rw [Finset.sum_comm]; simp [ht.2]
  · have sub : (fun g => ∑ i, if a i = g then t i else 0).support ⊆ range a := fun g hg => by
      by_contra h; exact hg (Finset.sum_eq_zero fun i _ => if_neg fun e => h ⟨i, e⟩)
    refine (ncard_le_ncard sub (finite_range a)).trans ?_
    rw [← image_univ]; refine (ncard_image_le finite_univ).trans ?_; simp

lemma blend_tuple {k : ℕ} (hk : k ≤ Fintype.card γ) {v : γ → ℝ} (hv : v ∈ fewBlends γ k) : ∃ a : Fin k → γ, Function.Injective a ∧ ∃ t ∈ stdSimplex ℝ (Fin k), v = fun g => ∑ i, if a i = g then t i else 0 := by
  classical
  let s : Finset γ := Finset.univ.filter fun g => v g ≠ 0
  have cs : s.card ≤ k := by
    have : (s : Set γ) = v.support := by ext g; simp [s]
    rw [← ncard_coe_finset, this]; exact hv.2
  obtain ⟨t, st, tk⟩ := Finset.exists_superset_card_eq cs hk
  let e : Fin k ≃ t := (t.equivFinOfCardEq tk).symm
  have ai : Function.Injective fun i => (e i : γ) := Subtype.val_injective.comp e.injective
  have back : v = fun g => ∑ i, if (e i : γ) = g then v (e i) else 0 := by
    funext g
    by_cases h : g ∈ t
    · rw [Finset.sum_eq_single (e.symm ⟨g, h⟩)]
      · simp
      · intro i _ hi; rw [if_neg fun h' => hi (by rw [Equiv.eq_symm_apply]; exact Subtype.ext h')]
      · simp
    · have : v g = 0 := by by_contra n; exact h (st (by simp [s, n]))
      rw [this, Finset.sum_eq_zero fun i _ => if_neg fun h' : (e i : γ) = g => h (h' ▸ (e i).2)]
  refine ⟨fun i => e i, ai, fun i => v (e i), ⟨fun i => hv.1.1 _, ?_⟩, back⟩
  have := hv.1.2; rw [back, Finset.sum_comm] at this
  simpa using this

end BlendAudit
