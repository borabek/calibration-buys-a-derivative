import BlendAudit.TameDesign

/-!
# Units that are drawn together

A sample may be drawn in bunches: one random start picks a whole run of units, or one small area is drawn with all its units. Inside a bunch
the units can depend on each other in any way. If the bunches form a tame sample and have at most `D` units, the mean of `∏ φ (x i)` is at most
`exp ((∑ v, M v * (φ v ^ D - 1)) / D)`. For `D = 1` this is the definition of a tame law. Every exponential bound survives, with its exponent
divided by `D`.
-/

open Finset

namespace BlendAudit

variable {V : Type*} [Fintype V] {D : ℕ}

/-- A law for units in bunches of at most `D`, with `M v` the expected number of draws of `v`. -/
structure LooseLaw {A : Type*} [Fintype A] [DecidableEq A] (D : ℕ) (Q : (A → V) → ℝ) (M : V → ℝ) : Prop where
  law : IsBlend Q
  pos : ∀ v, 0 ≤ M v
  loose : ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) → ∑ x, Q x * ∏ i, φ (x i) ≤ Real.exp ((∑ v, M v * (φ v ^ D - 1)) / D)

section laws
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem TameLaw.loose {Q : (A → V) → ℝ} {M : V → ℝ} (h : TameLaw Q M) : LooseLaw 1 Q M :=
  ⟨h.law, h.pos, fun φ h0 => by simpa using h.tame φ h0⟩

/-- The bound with the squares. -/
lemma LooseLaw.exp_le (hD : 0 < D) {Q : (A → V) → ℝ} {M : V → ℝ} (h : LooseLaw D Q M) {a : V → ℝ} (h0 : ∀ v, 0 ≤ a v) (h1 : ∀ v, a v < 1)
    {ξ : V → ℝ} (hξ : ∀ v, |ξ v| ≤ a v) :
    ∑ x, Q x * Real.exp ((∑ i, (ξ (x i) - curb (a (x i)) * ξ (x i) ^ 2)) / D) ≤ Real.exp ((∑ v, M v * ξ v) / D) := by
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  simp only [sum_div, Real.exp_sum]
  refine (h.loose (fun v => Real.exp ((ξ v - curb (a v) * ξ v ^ 2) / D)) fun v => (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum, ← sum_div]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (h.pos v)) D0.le)
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ D0.ne']
  linarith [exp_curb (h0 v) (h1 v) (abs_le.mp (hξ v)).1]

/-- **Strata.** Independent parts can be joined. -/
theorem loose_strata {T : Type*} [Fintype T] [DecidableEq T] {A : T → Type*} [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
    {Q : ∀ t, (A t → V) → ℝ} {M : T → V → ℝ} (h : ∀ t, LooseLaw D (Q t) (M t)) : LooseLaw D (joined Q) fun v => ∑ t, M t v := by
  refine ⟨joined_blend fun t => (h t).law, fun v => sum_nonneg fun t _ => (h t).pos v, fun φ h0 => ?_⟩
  have e := joined_sum Q fun Y => ∏ t, ∏ i, φ (Y t i)
  simp only [← prod_mul_distrib] at e
  have e' : ∑ x, joined Q x * ∏ i, φ (x i) = ∏ t, ∑ y, Q t y * ∏ i, φ (y i) := by
    have f := prod_univ_sum (fun t => (univ : Finset (A t → V))) fun t y => Q t y * ∏ i, φ (y i)
    rw [Fintype.piFinset_univ] at f
    rw [f, ← e]
    exact sum_congr rfl fun x _ => by rw [Fintype.prod_sigma]
  have r : (∑ v, (∑ t, M t v) * (φ v ^ D - 1)) / D = ∑ t, (∑ v, M t v * (φ v ^ D - 1)) / D := by
    rw [← sum_div]; congr 1
    simp only [sum_mul]; exact sum_comm
  rw [e', r, Real.exp_sum]
  gcongr with t
  · exact fun t _ => sum_nonneg fun y _ => mul_nonneg ((h t).law.1 y) (prod_nonneg fun i _ => h0 _)
  · exact (h t).loose φ h0

/-- The names of the places in the sample do not matter. -/
theorem loose_relabel {A' : Type*} [Fintype A'] [DecidableEq A'] (e : A ≃ A') {Q : (A → V) → ℝ} {M : V → ℝ}
    (h : LooseLaw D Q M) : LooseLaw D (fun x : A' → V => Q fun i => x (e i)) M := by
  have move : ∀ f : (A → V) → ℝ, ∑ x : A' → V, f (fun i => x (e i)) = ∑ x, f x := fun f =>
    (Equiv.arrowCongr e (Equiv.refl V)).symm.sum_comp f
  refine ⟨⟨fun x => h.law.1 _, (move Q).trans h.law.2⟩, h.pos, fun φ h0 => ?_⟩
  refine le_trans (le_of_eq ?_) (h.loose φ h0)
  rw [← move fun x => Q x * ∏ i, φ (x i)]
  exact sum_congr rfl fun x _ => by rw [e.prod_comp fun j => φ (x j)]

end laws

/-! ### Bunches -/

section bunch
variable {C U : Type*} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq V]

/-- The sample of units, when the sample of bunches has the law `Q` and the bunch `a` holds the units `u a 0, …, u a (D - 1)`. -/
def unfolded (Q : (C → U) → ℝ) (u : U → Fin D → V) (x : C × Fin D → V) : ℝ :=
  ∑ y, if x = fun p => u (y p.1) p.2 then Q y else 0

lemma unfolded_sum (Q : (C → U) → ℝ) (u : U → Fin D → V) (f : (C × Fin D → V) → ℝ) :
    ∑ x, unfolded Q u x * f x = ∑ y, Q y * f fun p => u (y p.1) p.2 := by
  simp only [unfolded, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- A product is at most the mean of the powers. -/
lemma prod_le_powers (hD : 0 < D) {z : Fin D → ℝ} (h0 : ∀ j, 0 ≤ z j) : ∏ j, z j ≤ (∑ j, z j ^ D) / D := by
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  have := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin D => ((D:ℝ))⁻¹) (fun j => z j ^ D) (fun _ _ => by positivity)
    (by simp [D0.ne']) fun j _ => pow_nonneg (h0 j) D
  refine le_trans (le_of_eq (prod_congr rfl fun j _ => ?_)) (this.trans (le_of_eq ?_))
  · exact (Real.pow_rpow_inv_natCast (h0 j) hD.ne').symm
  · rw [← mul_sum]; ring

/-- **Bunches.** A tame sample of bunches of `D` units, with any dependence inside a bunch. Shorter bunches are filled up with an empty unit. -/
theorem loose_bunches (hD : 0 < D) {Q : (C → U) → ℝ} {M : U → ℝ} (h : TameLaw Q M) (u : U → Fin D → V) :
    LooseLaw D (unfolded Q u) fun v => ∑ a, M a * #{j | u a j = v} := by
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨⟨fun x => sum_nonneg fun y _ => by split_ifs <;> simp [h.law.1 y], ?_⟩,
    fun v => sum_nonneg fun a _ => mul_nonneg (h.pos a) (Nat.cast_nonneg _), fun φ h0 => ?_⟩
  · have := unfolded_sum Q u fun _ => 1
    simp only [mul_one] at this
    rw [this]; exact h.law.2
  · rw [unfolded_sum Q u fun x => ∏ i, φ (x i)]
    simp only [Fintype.prod_prod_type]
    refine (h.tame (fun a => ∏ j, φ (u a j)) fun a => prod_nonneg fun j _ => h0 _).trans (Real.exp_le_exp.mpr ?_)
    have e : ∀ a, ∑ v, (#{j | u a j = v} : ℝ) * (φ v ^ D - 1) = ∑ j, (φ (u a j) ^ D - 1) := fun a => by
      rw [← sum_fiberwise univ (u a) fun j => φ (u a j) ^ D - 1]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2], sum_const, nsmul_eq_mul]
    have r : (∑ v, (∑ a, M a * #{j | u a j = v}) * (φ v ^ D - 1)) / D = ∑ a, M a * ((∑ j, (φ (u a j) ^ D - 1)) / D) := by
      simp only [← e, sum_mul, sum_div, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by ring
    rw [r]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (h.pos a)
    have := prod_le_powers hD fun j => h0 (u a j)
    rw [sum_sub_distrib, sub_div]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self D0.ne']
    linarith

end bunch

/-! ### Systematic samples -/

section systematic
variable {T : Type*} [Fintype T] [DecidableEq T] [DecidableEq V] {s : T → ℕ}

/-- In the segment `t` a start `r` is chosen with equal chances, and it selects the units `h t r 0, …, h t r (D - 1)`. In a list with interval `s t`
these are the units at the places `r, r + s t, r + 2 s t, …`. The starts of different segments are independent. -/
noncomputable def systematic (h : ∀ t, Fin (s t) → Fin D → V) : (T × Fin D → V) → ℝ :=
  unfolded (fun y : T → Fin D → V => ∏ t, (#{r | h t r = y t} : ℝ) / s t) id

/-- **Systematic samples** with a random start for every segment of at most `D` selected units. The order of the lists may be any. -/
theorem loose_systematic (hD : 0 < D) (hs : ∀ t, 0 < s t) (h : ∀ t, Fin (s t) → Fin D → V) :
    LooseLaw D (systematic h) fun v => ∑ t, (∑ r, (#{j | h t r j = v} : ℝ)) / s t := by
  have p1 : ∀ t, IsBlend fun a : Fin D → V => (#{r | h t r = a} : ℝ) / s t := fun t => by
    have s0 : (0:ℝ) < s t := by exact_mod_cast hs t
    refine ⟨fun a => by positivity, ?_⟩
    rw [← sum_div, div_eq_one_iff_eq s0.ne']
    have := card_eq_sum_card_fiberwise (f := h t) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have := loose_bunches hD (tame_independent p1) (id : (Fin D → V) → Fin D → V)
  have e : (fun v => ∑ a : Fin D → V, (∑ t, (#{r | h t r = a} : ℝ) / s t) * #{j | (id a : Fin D → V) j = v}) =
      fun v => ∑ t, (∑ r, (#{j | h t r j = v} : ℝ)) / s t := by
    funext v
    simp only [sum_mul, id]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_fiberwise univ (h t) fun r => (#{j | h t r j = v} : ℝ), sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2], sum_const, nsmul_eq_mul]
    ring
  rw [e] at this
  exact this

end systematic
end BlendAudit
