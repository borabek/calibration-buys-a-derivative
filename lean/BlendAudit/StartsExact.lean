import BlendAudit.SingleStart

/-!
# What random starts can prove, exactly

A number `c` can be beaten by a valid rule on more than the allowed share of the starts if and only if some set of starts, one larger than allowed, already forces the
quantity below `c`.
-/

open Finset

namespace BlendAudit

variable {T V : Type*} [Fintype T] [DecidableEq T] {s : ℕ} {P : T → Fin s → Type*}

/-- The number of choices of starts on which a valid rule may fail. -/
noncomputable def spare (T : Type*) [Fintype T] (s : ℕ) (δ : ℝ) : ℕ := ⌊δ * (s:ℝ) ^ Fintype.card T⌋₊

/-- **Lists that hide.** Suppose that for every set of `spare + 1` choices of starts some list shows the same units as `h` on all of them and has a value of at least `c`.
Then every valid rule returns at least `c` on the list `h`, up to the share `δ` of the choices. -/
theorem starts_hide {θ : WholeList P V → ℝ} {U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ} {δ c : ℝ} (hU : SafeRule θ U δ) (hδ : 0 ≤ δ) (h : WholeList P V)
    (H : ∀ J : Finset (T → Fin s), #J = spare T s δ + 1 → ∃ h', (∀ r ∈ J, shown h' r = shown h r) ∧ c ≤ θ h') :
    (#{r | U r (shown h r) < c} : ℝ) ≤ δ * (s:ℝ) ^ Fintype.card T := by
  have n0 : 0 ≤ δ * (s:ℝ) ^ Fintype.card T := by positivity
  by_contra hlt
  push Not at hlt
  have m : spare T s δ + 1 ≤ #{r | U r (shown h r) < c} := (Nat.floor_lt n0).2 hlt
  obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq m
  obtain ⟨h', same, big⟩ := H J cJ
  have sub : J ⊆ ({r | U r (shown h' r) < θ h'} : Finset _) := fun r hr => by
    have := (mem_filter.1 (hJ hr)).2
    rw [mem_filter, same r hr]
    exact ⟨mem_univ _, this.trans_le big⟩
  have k := Nat.le_floor (hU h')
  have := card_le_card sub
  rw [cJ] at this
  exact absurd (this.trans k) (by simp [spare])

/-- **The condition is exact.** For finitely many lists, if it fails for one set of `spare + 1` choices of starts, some valid rule returns less than `c` on all of them. -/
theorem starts_exact [Finite (WholeList P V)] (θ : WholeList P V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (h : WholeList P V) (c : ℝ) :
    (∀ U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ, SafeRule θ U δ → (#{r | U r (shown h r) < c} : ℝ) ≤ δ * (s:ℝ) ^ Fintype.card T) ↔
      ∀ J : Finset (T → Fin s), #J = spare T s δ + 1 → ∃ h', (∀ r ∈ J, shown h' r = shown h r) ∧ c ≤ θ h' := by
  classical
  have n0 : 0 ≤ δ * (s:ℝ) ^ Fintype.card T := by positivity
  refine ⟨fun H J cJ => ?_, fun H U hU => starts_hide hU hδ h H⟩
  by_contra hno
  push Not at hno
  haveI := Fintype.ofFinite (WholeList P V)
  obtain ⟨top, -, htop⟩ := exists_max_image (univ : Finset (WholeList P V)) θ ⟨h, mem_univ h⟩
  obtain ⟨best, hb, hbest⟩ := exists_max_image ({h' | ∀ r ∈ J, shown h' r = shown h r} : Finset (WholeList P V)) θ ⟨h, by simp⟩
  have low : θ best < c := hno best (by simpa using hb)
  let U : ∀ r : T → Fin s, (∀ t, P t (r t) → V) → ℝ := fun r d => if r ∈ J ∧ d = shown h r then θ best else θ top
  have valid : SafeRule θ U δ := fun g => by
    by_cases hg : ∀ r ∈ J, shown g r = shown h r
    · have : ({r | U r (shown g r) < θ g} : Finset _) = ∅ := by
        refine filter_eq_empty_iff.2 fun r _ => not_lt.2 ?_
        simp only [U]
        split_ifs
        · exact hbest g (by simpa using hg)
        · exact htop g (mem_univ g)
      rw [this]; simpa using n0
    · push Not at hg
      obtain ⟨r₀, h₀, ne⟩ := hg
      have sub : ({r | U r (shown g r) < θ g} : Finset _) ⊆ J.erase r₀ := fun r hr => by
        have lt := (mem_filter.1 hr).2
        have both : r ∈ J ∧ shown g r = shown h r := by
          by_contra hc
          simp only [U, if_neg hc] at lt
          exact absurd (htop g (mem_univ g)) (not_le.2 lt)
        exact mem_erase.2 ⟨fun e => ne (e ▸ both.2), both.1⟩
      have k := card_le_card sub
      rw [card_erase_of_mem h₀, cJ, Nat.add_sub_cancel] at k
      exact (Nat.cast_le.2 k).trans (Nat.floor_le n0)
  have k := Nat.le_floor (H U valid)
  have sub : J ⊆ ({r | U r (shown h r) < c} : Finset _) := fun r hr => by
    rw [mem_filter]
    exact ⟨mem_univ _, by simpa [U, hr] using low⟩
  have := (card_le_card sub).trans k
  rw [cJ] at this
  exact absurd this (by simp [spare])

end BlendAudit
