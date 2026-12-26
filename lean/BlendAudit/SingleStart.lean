import BlendAudit.TameDesign

/-!
# One random start proves nothing

A list of `N` units is given, each with an unknown kind. A systematic sample takes one of `s` starts with equal chances and shows the kinds of the units of that
start. A rule returns a number from what is shown, and it is valid when for every list the number is at least the value of the list with probability at least `1 - δ`.
If `δ < 1 / s`, no start can be spared: the number is, for every start, at least the value of every list that agrees with the shown units. With `T` independent starts
the same holds for lists that differ in at most `j` of them, as long as `δ < s ^ (-j)`.
-/

open Finset

namespace BlendAudit

variable {T V : Type*} [Fintype T] [DecidableEq T] {s : ℕ} {P : T → Fin s → Type*}

/-- A list: the kind of every unit, by segment, start and place. -/
abbrev WholeList (P : T → Fin s → Type*) (V : Type*) := ∀ t r, P t r → V

/-- What the starts `r` show. -/
def shown (h : WholeList P V) (r : T → Fin s) : ∀ t, P t (r t) → V := fun t => h t (r t)

/-- The rule `U` is valid with error `δ` for the quantity `θ`: whatever the list is, at most the share `δ` of the choices of starts gives a number below the truth. -/
def SafeRule (θ : WholeList P V → ℝ) (U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ) (δ : ℝ) : Prop :=
  ∀ h, (#{r | U r (shown h r) < θ h} : ℝ) ≤ δ * (s:ℝ) ^ Fintype.card T

/-- The number of choices of starts that agree with given starts on a set of segments. -/
lemma count_agree (r₀ : T → Fin s) (J : Finset T) :
    #{r : T → Fin s | ∀ t ∈ J, r t = r₀ t} = s ^ (Fintype.card T - #J) := by
  classical
  have e : ({r : T → Fin s | ∀ t ∈ J, r t = r₀ t} : Finset _) = Fintype.piFinset fun t => if t ∈ J then {r₀ t} else univ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun t => ?_
    by_cases h : t ∈ J <;> simp [h]
  rw [e, Fintype.card_piFinset]
  have : ∀ t, #(if t ∈ J then {r₀ t} else (univ : Finset (Fin s))) = if t ∈ J then 1 else s := fun t => by
    split_ifs <;> simp
  simp only [this, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ]

/-- **A few starts prove nothing.** A valid rule returns, for a sample with the starts `r₀`, at least the value of every list `h` that shows the same units, if the sample could
have come from `h`, and the event that the starts in the set `J` are those of `r₀` has a probability above `δ`; for this it is enough that the rule looks only at `J`. -/
theorem starts_bound {θ : WholeList P V → ℝ} {U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ} {δ : ℝ} (hU : SafeRule θ U δ) (hs : 0 < s)
    (J : Finset T) (r₀ : T → Fin s) (h : WholeList P V) (hJ : ∀ r, (∀ t ∈ J, r t = r₀ t) → U r (shown h r) = U r₀ (shown h r₀))
    (hδ : δ * (s:ℝ) ^ #J < 1) : θ h ≤ U r₀ (shown h r₀) := by
  by_contra hlt
  push Not at hlt
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have sub : ({r : T → Fin s | ∀ t ∈ J, r t = r₀ t} : Finset _) ⊆ ({r | U r (shown h r) < θ h} : Finset _) := fun r hr => by
    rw [mem_filter] at hr ⊢
    exact ⟨mem_univ _, by rw [hJ r hr.2]; exact hlt⟩
  have c := card_le_card sub
  rw [count_agree] at c
  have c' : ((s:ℝ)) ^ (Fintype.card T - #J) ≤ δ * (s:ℝ) ^ Fintype.card T := le_trans (by exact_mod_cast c) (hU h)
  have e : (s:ℝ) ^ Fintype.card T = (s:ℝ) ^ #J * (s:ℝ) ^ (Fintype.card T - #J) := by
    rw [← pow_add, Nat.add_sub_cancel' (card_le_univ J)]
  rw [e, ← mul_assoc] at c'
  have p := pow_pos s0 (Fintype.card T - #J)
  nlinarith

/-- **One random start.** With one start out of `s` and an error below `1 / s`, a valid rule returns at least the value of every list that agrees with the units shown. -/
theorem single_start [Unique T] {θ : WholeList P V → ℝ} {U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ} {δ : ℝ} (hU : SafeRule θ U δ) (hs : 0 < s)
    (hδ : δ * s < 1) (h h' : WholeList P V) (r : T → Fin s) (e : shown h' r = shown h r) : θ h' ≤ U r (shown h r) := by
  rw [← e]
  refine starts_bound hU hs univ r h' (fun r' hr' => ?_) (by simpa using hδ)
  have : r' = r := funext fun t => hr' t (mem_univ t)
  rw [this]

/-- **The price of `T` starts.** Take a list `h` and starts `r`. If `h'` agrees with `h` in every segment outside `J` and on the shown units of `J`, then among the choices of starts that
agree with `r` on `J`, at most the share `δ * s ^ #J` gives a number below the value of `h'`. -/
theorem few_starts {θ : WholeList P V → ℝ} {U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ} {δ : ℝ} (hU : SafeRule θ U δ)
    (J : Finset T) (r₀ : T → Fin s) (h h' : WholeList P V) (out : ∀ t, t ∉ J → h' t = h t) (same : ∀ t ∈ J, h' t (r₀ t) = h t (r₀ t)) :
    (#{r | (∀ t ∈ J, r t = r₀ t) ∧ U r (shown h r) < θ h'} : ℝ) ≤ δ * (s:ℝ) ^ #J * #{r : T → Fin s | ∀ t ∈ J, r t = r₀ t} := by
  have sub : ({r | (∀ t ∈ J, r t = r₀ t) ∧ U r (shown h r) < θ h'} : Finset _) ⊆ ({r | U r (shown h' r) < θ h'} : Finset _) := fun r hr => by
    rw [mem_filter] at hr ⊢
    refine ⟨mem_univ _, ?_⟩
    have : shown h' r = shown h r := funext fun t => by
      by_cases ht : t ∈ J
      · simp only [shown]; rw [hr.2.1 t ht]; exact same t ht
      · simp only [shown]; rw [out t ht]
    rw [this]; exact hr.2.2
  have c : (#{r | (∀ t ∈ J, r t = r₀ t) ∧ U r (shown h r) < θ h'} : ℝ) ≤ δ * (s:ℝ) ^ Fintype.card T :=
    le_trans (by exact_mod_cast card_le_card sub) (hU h')
  rw [count_agree]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (card_le_univ J)]
  exact c

end BlendAudit
