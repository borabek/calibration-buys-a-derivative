import BlendAudit.VarianceCertificate
import BlendAudit.HouseholdBound

/-!
# A certificate for the populations from a sample of households

The draws are households, and every member counts. A household of `j` people gives each of them the
weight `ω j`. With `ω = 1` the populations are all people, and with `ω j` proportional to `1 / j`
they are what one gets by drawing a household and then one of its members. Members of one household
may depend on each other in any way. The mean size of a household is not known and is not needed,
because scaling a group does not change the sign condition on blends.
-/

open Finset

namespace BlendAudit

variable {K : ℕ} {Z : Type*}

/-! ### Households -/

/-- Size of a household, with weights. -/
def bulk {V : Type*} (ω : ℕ → ℕ) (x : List V) : ℕ := ω x.length * x.length

/-- Sum of a pair function over the members of `x`, against one person. -/
noncomputable def toward (k : Z × Bool → Z × Bool → ℝ) (ω : ℕ → ℕ) (v : Z × Bool) (x : List (Z × Bool)) : ℝ :=
  ω x.length * (x.map fun u => k u v).sum

/-- Sum of a pair function over the members of two households. -/
noncomputable def joint (k : Z × Bool → Z × Bool → ℝ) (ω : ℕ → ℕ) (x y : List (Z × Bool)) : ℝ :=
  ω y.length * (y.map fun v => toward k ω v x).sum

lemma abs_list_sum {V : Type*} (f : V → ℝ) {c : ℝ} (h : ∀ v, |f v| ≤ c) (l : List V) :
    |(l.map f).sum| ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (abs_add_le _ _).trans ?_
    linarith [h v]

lemma toward_abs {k : Z × Bool → Z × Bool → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) (ω : ℕ → ℕ) (v : Z × Bool)
    (x : List (Z × Bool)) : |toward k ω v x| ≤ b * bulk ω x := by
  rw [toward, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), bulk]
  have := mul_le_mul_of_nonneg_left (abs_list_sum (fun u => k u v) (fun u => hk u v) x)
    (Nat.cast_nonneg (α := ℝ) (ω x.length))
  push_cast; linarith

lemma joint_abs {k : Z × Bool → Z × Bool → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) (ω : ℕ → ℕ)
    (x y : List (Z × Bool)) : |joint k ω x y| ≤ b * (bulk ω x * bulk ω y) := by
  rw [joint, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have := mul_le_mul_of_nonneg_left (abs_list_sum _ (fun v => toward_abs hk ω v x) y)
    (Nat.cast_nonneg (α := ℝ) (ω y.length))
  refine this.trans (le_of_eq ?_)
  rw [bulk, bulk]; push_cast; ring

variable [Fintype Z] [DecidableEq Z]

lemma list_sum_count (f : Z × Bool → ℝ) (l : List (Z × Bool)) :
    (l.map f).sum = ∑ v, (l.count v : ℝ) * f v := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, Nat.cast_add, add_mul, sum_add_distrib]
    rw [add_comm]; congr 1
    simp

/-- The law of the people in group `g` when its households have the law `p g`. -/
def Peoples {Ω : Type*} [Fintype Ω] (A : Score (Fin K) Z) (ω : ℕ → ℕ) (kin : Ω → List (Z × Bool))
    (p : Fin K → Ω → ℝ) (S : Fin K → ℝ) : Prop :=
  ∀ g v, A.law g v * S g = ∑ x, p g x * (ω (kin x).length * (kin x).count v)

section means
variable {Ω : Type*} [Fintype Ω] {A : Score (Fin K) Z} {ω : ℕ → ℕ} {kin : Ω → List (Z × Bool)}
  {p : Fin K → Ω → ℝ} {S : Fin K → ℝ}

lemma toward_mean (hS : Peoples A ω kin p S) (k : Z × Bool → Z × Bool → ℝ) (g : Fin K) (v : Z × Bool) :
    ∑ x, p g x * toward k ω v (kin x) = S g * ∑ u, A.law g u * k u v := by
  simp only [toward, list_sum_count, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have := congrArg (· * k u v) (hS g u)
  simp only [sum_mul] at this
  calc _ = ∑ x, p g x * (ω (kin x).length * (kin x).count u) * k u v := sum_congr rfl fun x _ => by ring
    _ = _ := by rw [← this]; ring

omit [Fintype Ω] in
lemma joint_count (k : Z × Bool → Z × Bool → ℝ) (x y : List (Z × Bool)) :
    joint k ω x y = ∑ v, ω y.length * (y.count v : ℝ) * toward k ω v x := by
  rw [joint, list_sum_count, mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma joint_left {k : Z × Bool → Z × Bool → ℝ} {g : Fin K} {m : ℝ}
    (hm : ∀ v, |∑ x, p g x * toward k ω v (kin x)| ≤ m) (y : List (Z × Bool)) :
    |∑ x, p g x * joint k ω (kin x) y| ≤ m * bulk ω y := by
  have e : ∑ x, p g x * joint k ω (kin x) y =
      ω y.length * (y.map fun v => ∑ x, p g x * toward k ω v (kin x)).sum := by
    rw [list_sum_count, mul_sum]
    simp only [joint_count, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
  rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), bulk]
  have := mul_le_mul_of_nonneg_left (abs_list_sum _ hm y) (Nat.cast_nonneg (α := ℝ) (ω y.length))
  push_cast; linarith

lemma joint_mean (hS : Peoples A ω kin p S) (k : Z × Bool → Z × Bool → ℝ) (g h : Fin K) :
    ∑ x, p g x * ∑ y, p h y * joint k ω (kin x) (kin y) = S g * S h * A.cross k g h := by
  have e : ∀ x, ∑ y, p h y * joint k ω (kin x) (kin y) =
      ∑ v, A.law h v * S h * toward k ω v (kin x) := fun x => by
    simp only [joint_count, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [hS h v, sum_mul]; exact sum_congr rfl fun y _ => by ring
  simp only [e, mul_sum]
  rw [sum_comm]
  have f : ∀ v, ∑ x, p g x * (A.law h v * S h * toward k ω v (kin x)) =
      A.law h v * S h * (S g * ∑ u, A.law g u * k u v) := fun v => by
    rw [← toward_mean hS k g v, mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [f, Score.cross, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

end means

/-! ### Parts of the sample -/

/-- The households in a part of the sample from one group. -/
abbrev Crew (n : Fin K → Bool → ℕ) (g : Fin K) : Part → Type
  | .whole => Σ c : Bool, Fin (n g c)
  | .yes => Fin (n g true)
  | .no => Fin (n g false)

instance (n : Fin K → Bool → ℕ) (g : Fin K) : (c : Part) → Fintype (Crew n g c)
  | .whole => inferInstanceAs (Fintype (Σ c : Bool, Fin (n g c)))
  | .yes => inferInstanceAs (Fintype (Fin (n g true)))
  | .no => inferInstanceAs (Fintype (Fin (n g false)))

instance (n : Fin K → Bool → ℕ) (g : Fin K) : (c : Part) → DecidableEq (Crew n g c)
  | .whole => inferInstanceAs (DecidableEq (Σ c : Bool, Fin (n g c)))
  | .yes => inferInstanceAs (DecidableEq (Fin (n g true)))
  | .no => inferInstanceAs (DecidableEq (Fin (n g false)))

/-- Position in the whole sample. -/
def seat (n : Fin K → Bool → ℕ) (g : Fin K) : (c : Part) → Crew n g c → People n
  | .whole => fun i => ⟨g, i⟩
  | .yes => fun i => ⟨g, true, i⟩
  | .no => fun i => ⟨g, false, i⟩

lemma seat_group (n : Fin K → Bool → ℕ) (g : Fin K) (c : Part) (i : Crew n g c) : (seat n g c i).1 = g := by
  cases c <;> rfl

lemma crew_card (n : Fin K → Bool → ℕ) (g : Fin K) (c : Part) : Fintype.card (Crew n g c) = partSize n g c := by
  cases c
  · change Fintype.card (Σ c : Bool, Fin (n g c)) = _
    rw [Fintype.card_sigma, Fintype.sum_bool]; simp [partSize]
  · exact Fintype.card_fin _
  · exact Fintype.card_fin _

lemma seat_inj (n : Fin K → Bool → ℕ) (g : Fin K) (c : Part) : Function.Injective (seat n g c) := by
  cases c <;> intro i j hij <;> simpa [seat] using hij

lemma seats_inj (n : Fin K → Bool → ℕ) (g h : Fin K) :
    Function.Injective (Sum.elim (seat n g (sideA g h)) (seat n h (sideB g h))) := by
  refine (seat_inj n g _).sumElim (seat_inj n h _) fun i j hij => ?_
  by_cases hgh : g = h
  · subst hgh
    revert i j
    rw [show sideA g g = .yes by simp [sideA], show sideB g g = .no by simp [sideB]]
    intro i j hij; simp [seat] at hij
  · have := congrArg Sigma.fst hij
    rw [seat_group, seat_group] at this
    exact hgh this

/-! ### Plan, observations and theorem -/

/-- Constants for one pair of groups. -/
structure Knob where
  θ : ℚ
  ζ : ℚ
  a₁ : ℚ
  a₂ : ℚ
  κ : ℚ
  s : ℚ
  Λ : ℚ
  l : ℕ

/-- Constants for the test of the bound `m` in one group. -/
structure Gate where
  m : ℚ
  θ : ℚ
  a : ℚ
  l : ℕ

/-- The plan fits the numbers of households and spends at most `δ`. -/
def Suits (n : Fin K → Bool → ℕ) (top : ℚ) (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob)
    (G : Bool → Fin K → Gate) (δ : ℚ) : Prop :=
  (∀ e g h, g ≤ h → 0 < partSize n g (sideA g h) ∧ 0 < partSize n h (sideB g h) ∧
    Fitted (G e g).m top (partSize n g (sideA g h) : ℚ) (partSize n h (sideB g h))
      (P e g h).θ (P e g h).ζ (P e g h).a₁ (P e g h).a₂ (P e g h).κ (P e g h).s (P e g h).Λ) ∧
  (∀ e g, 0 ≤ (G e g).m ∧ 0 < (G e g).θ ∧ 0 ≤ (G e g).a ∧ (G e g).a * top < 1 ∧
    (G e g).θ * (1 + |t e|) ≤ (G e g).a * partSize n g .whole ∧ 0 < partSize n g .whole) ∧
  ∑ e, ∑ g, ∑ h, (if g ≤ h then (3678794412 / 10000000000 : ℚ) ^ (P e g h).l else 0) +
    ∑ e, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (G e g).l ≤ δ

section observe
variable {Ω : Type*} (A B : Score (Fin K) Z) (kin : Ω → List (Z × Bool)) (ω : ℕ → ℕ) {n : Fin K → Bool → ℕ}
  (X : People n → Ω)

/-- The test of `m` in group `g`. -/
def Opens (top t : ℝ) (c : Gate) (g : Fin K) : Prop :=
  ∀ v, |(∑ i, toward (margin A B t) ω v (kin (X (seat n g .whole i)))) / partSize n g .whole| +
    (c.l + curb (c.a * top) * (c.θ:ℝ) ^ 2 / partSize n g .whole *
      ((∑ i, toward (margin A B t) ω v (kin (X (seat n g .whole i))) ^ 2) / partSize n g .whole)) / c.θ ≤ c.m

/-- Weights for the second household. -/
noncomputable def tug (c : Knob) (g h : Fin K) (x : Ω) : ℝ :=
  pull (partSize n h (sideB g h) : ℝ) c.θ c.a₂ c.κ (bulk ω (kin x))

/-- The sample stays inside the ranges of the plan. -/
def Settled (t : ℝ) (m : ℚ) (c : Knob) (g h : Fin K) : Prop :=
  Calm (fun x y => -joint (margin A B t) ω (kin x) (kin y)) (tug (n := n) kin ω c g h) (fun x => bulk ω (kin x))
    (1 + |t|) m c.θ c.Λ (fun j => X (seat n h (sideB g h) j)) ∧
  pairSized (tug (n := n) kin ω c g h) (fun x y => -joint (margin A B t) ω (kin x) (kin y))
    (fun i => X (seat n g (sideA g h) i)) (fun j => X (seat n h (sideB g h) j)) ≤ c.s

/-- Upper confidence bound for a pair of groups. -/
noncomputable def roof (t : ℝ) (c : Knob) (g h : Fin K) : ℝ :=
  (c.l - sizedGauge c.θ (fun x => push (partSize n g (sideA g h) : ℝ) c.θ c.ζ c.a₁ (bulk ω (kin x)))
    (tug (n := n) kin ω c g h) (fun x y => -joint (margin A B t) ω (kin x) (kin y))
    (fun i => X (seat n g (sideA g h) i)) (fun j => X (seat n h (sideB g h) j))) / c.θ

/-- The check of the sample, for the bound `(1 - r) t₀ + r t₁`. -/
def Approves (top : ℝ) (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (r : ℚ)
    (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Prop :=
  (0 ≤ r ∧ r ≤ 1) ∧ (∀ i, 0 ≤ d i) ∧ (∀ e g, Opens A B kin ω X top (t e) (G e g) g) ∧
  (∀ e g h, g ≤ h → Settled A B kin ω X (t e) (G e g).m (P e g h) g h) ∧
  ∀ g h, g ≤ h → (1 - r) * roof A B kin ω X (t false) (P false g h) g h +
    r * roof A B kin ω X (t true) (P true g h) g h ≤ -∑ i, (d i : ℝ) * L g i * L h i

end observe

lemma Fitted.cast {m top N M θ ζ a₁ a₂ κ s Λ : ℚ} (h : Fitted m top N M θ ζ a₁ a₂ κ s Λ) :
    Fitted (m:ℝ) top N M θ ζ a₁ a₂ κ s Λ where
  θ_pos := by exact_mod_cast h.θ_pos
  ζ_pos := by exact_mod_cast h.ζ_pos
  a₁_nonneg := by exact_mod_cast h.a₁_nonneg
  a₁_lt := by exact_mod_cast h.a₁_lt
  a₂_nonneg := by exact_mod_cast h.a₂_nonneg
  a₂_lt := by exact_mod_cast h.a₂_lt
  κ_lt := by exact_mod_cast h.κ_lt
  first := by exact_mod_cast h.first
  second := by exact_mod_cast h.second
  cross := by
    have := (Rat.cast_le (K := ℝ)).mpr h.cross
    push_cast [curb_cast] at this ⊢; exact this

section theorems
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A B : Score (Fin K) Z} {kin : Ω → List (Z × Bool)}
  {ω : ℕ → ℕ} {p : Fin K → Ω → ℝ} {S : Fin K → ℝ} {top : ℚ} {n : Fin K → Bool → ℕ}

/-- The true averages against one person are at most `m`. -/
def Tame (A B : Score (Fin K) Z) (kin : Ω → List (Z × Bool)) (ω : ℕ → ℕ) (p : Fin K → Ω → ℝ) (t : ℝ) (m : ℚ)
    (g : Fin K) : Prop := ∀ v, |∑ x, p g x * toward (margin A B t) ω v (kin x)| ≤ m

lemma pair_loss (hp : ∀ g, IsBlend (p g)) (hS : Peoples A ω kin p S)
    (ht : ∀ x, (bulk ω (kin x) : ℚ) ≤ top) (t m : ℚ) (c : Knob) (g h : Fin K) (hm : 0 ≤ m)
    (hN : 0 < partSize n g (sideA g h)) (hM : 0 < partSize n h (sideB g h))
    (hT : Fitted m top (partSize n g (sideA g h) : ℚ) (partSize n h (sideB g h)) c.θ c.ζ c.a₁ c.a₂ c.κ c.s c.Λ)
    (hq : Tame A B kin ω p t m g) :
    prob (fun i : People n => p i.1) (fun X => Settled A B kin ω X t m c g h ∧
      roof A B kin ω X t c g h ≤ S g * S h * A.cross (margin A B t) g h) ≤ Real.exp (-(c.l : ℝ)) := by
  have hp' : ∀ i : People n, IsBlend (p i.1) := fun i => hp i.1
  have : Nonempty (Crew n g (sideA g h)) := Fintype.card_pos_iff.mp (by rw [crew_card]; exact hN)
  have : Nonempty (Crew n h (sideB g h)) := Fintype.card_pos_iff.mp (by rw [crew_card]; exact hM)
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast hT.θ_pos
  have hT' := hT.cast
  push_cast at hT'
  rw [← crew_card n g, ← crew_card n h] at hT'
  have := sized_tail (p := fun i : People n => p i.1) hp' (seats_inj n g h) (μ := p g) (ν := p h)
    (fun i => by simp only [Sum.elim_inl]; rw [seat_group]) (fun j => by simp only [Sum.elim_inr]; rw [seat_group])
    (k := fun x y => -joint (margin A B t) ω (kin x) (kin y)) (σ := fun x => (bulk ω (kin x) : ℝ))
    (b := 1 + |(t:ℝ)|) (m := m) (top := top) (by exact_mod_cast hm) (fun _ => Nat.cast_nonneg _)
    (fun x => by have := ht x; exact_mod_cast this)
    (fun x y => by rw [abs_neg]; exact joint_abs (margin_abs A B t) ω _ _)
    (fun y => by
      simp only [mul_neg, sum_neg_distrib, abs_neg]
      exact joint_left hq (kin y))
    hT' (η := tug (n := n) kin ω c g h) (fun x => by rw [tug, crew_card]) c.l
  refine (prob_mono hp' fun X hX => ?_).trans this
  refine ⟨hX.1, ?_⟩
  have e : ∑ x, p g x * ∑ y, p h y * -joint (margin A B t) ω (kin x) (kin y) =
      -(S g * S h * A.cross (margin A B t) g h) := by
    rw [← joint_mean hS]; simp only [mul_neg, sum_neg_distrib]
  rw [e]
  have h2 := hX.2
  rw [roof, div_le_iff₀ hθ] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, crew_card]
  linarith

omit [DecidableEq Z] in
lemma gate_loss (hp : ∀ g, IsBlend (p g)) (ht : ∀ x, (bulk ω (kin x) : ℚ) ≤ top) (t : ℚ) (c : Gate) (g : Fin K)
    (h1 : 0 < c.θ) (h2 : 0 ≤ c.a) (h3 : c.a * top < 1) (h4 : c.θ * (1 + |t|) ≤ c.a * partSize n g .whole)
    (h5 : 0 < partSize n g .whole) (hq : ¬ Tame A B kin ω p t c.m g) :
    prob (fun i : People n => p i.1) (fun X => Opens A B kin ω X top t c g) ≤ Real.exp (-(c.l : ℝ)) := by
  have hp' : ∀ i : People n, IsBlend (p i.1) := fun i => hp i.1
  have : Nonempty (Crew n g .whole) := Fintype.card_pos_iff.mp (by rw [crew_card]; exact h5)
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast h1
  rw [Tame] at hq
  push Not at hq
  obtain ⟨v, hv⟩ := hq
  -- one of the two signs
  have go : ∀ ε : ℝ, |ε| = 1 → (c.m:ℝ) < ε * ∑ x, p g x * toward (margin A B t) ω v (kin x) →
      prob (fun i : People n => p i.1) (fun X => Opens A B kin ω X top t c g) ≤ Real.exp (-(c.l : ℝ)) :=
    fun ε hε hlt => by
      have := single_tail (p := fun i : People n => p i.1) hp' (seat_inj n g .whole) (μ := p g)
        (fun i => by rw [seat_group]) (k := fun x => -ε * toward (margin A B t) ω v (kin x))
        (σ := fun x => (bulk ω (kin x) : ℝ)) (b := 1 + |(t:ℝ)|) (top := top) (θ := c.θ) (a := c.a) hθ
        (by exact_mod_cast h2) (fun _ => Nat.cast_nonneg _) (fun x => by have := ht x; exact_mod_cast this)
        (by exact_mod_cast h3)
        (fun x => by rw [abs_mul, abs_neg, hε, one_mul]; exact toward_abs (margin_abs A B t) ω v _)
        (by rw [crew_card]; exact_mod_cast h4) c.l
      refine (prob_mono hp' fun X hX => ?_).trans this
      have o := hX v
      rw [crew_card]
      have ε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
      have s1 : ∀ x, (-ε * toward (margin A B t) ω v (kin x)) ^ 2 = toward (margin A B t) ω v (kin x) ^ 2 :=
        fun x => by rw [mul_pow, neg_sq, ε2, one_mul]
      have s2 : ∑ x, p g x * (-ε * toward (margin A B t) ω v (kin x)) =
          -(ε * ∑ x, p g x * toward (margin A B t) ω v (kin x)) := by
        rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun x _ => by ring
      simp only [s1]
      rw [s2, ← mul_sum, mul_div_assoc]
      set T := (∑ i, toward (margin A B t) ω v (kin (X (seat n g .whole i)))) / (partSize n g .whole : ℝ)
      set Q := curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 / partSize n g .whole *
        ((∑ i, toward (margin A B t) ω v (kin (X (seat n g .whole i))) ^ 2) / partSize n g .whole)
      have l1 : ε * T ≤ |T| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hε, one_mul]
      have l2 : (c.l + Q) / c.θ ≤ ε * ∑ x, p g x * toward (margin A B t) ω v (kin x) - ε * T := by linarith
      rw [div_le_iff₀ hθ] at l2
      linarith
  rcases lt_abs.mp hv with h | h
  · exact go 1 (by simp) (by rw [one_mul]; exact h)
  · exact go (-1) (by simp) (by rw [neg_one_mul]; exact h)

/-- **A certificate for the populations from a sample of households.** -/
theorem household_certificate (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) (hp : ∀ g, IsBlend (p g))
    (hS : Peoples A ω kin p S) (S0 : ∀ g, 0 < S g) (ht : ∀ x, (bulk ω (kin x) : ℚ) ≤ top)
    (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) {δ : ℚ}
    (hP : Suits n top t P G δ) :
    1 - (δ : ℝ) ≤ prob (fun i : People n => p i.1) fun X =>
      ∀ r L d, Approves A B kin ω X top t P G r L d → ∀ w, IsBlend w → 0 < A.prev w → A.prev w < 1 →
        B.auroc w - A.auroc w ≤ (1 - r) * t false + r * t true := by
  classical
  have hp' : ∀ i : People n, IsBlend (p i.1) := fun i => hp i.1
  obtain ⟨hT, hG, hδ⟩ := hP
  let Bad₁ : Bool × Fin K × Fin K → (People n → Ω) → Prop := fun j X => j.2.1 ≤ j.2.2 ∧
    Tame A B kin ω p (t j.1) (G j.1 j.2.1).m j.2.1 ∧
    Settled A B kin ω X (t j.1) (G j.1 j.2.1).m (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ∧
    roof A B kin ω X (t j.1) (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ≤
      S j.2.1 * S j.2.2 * A.cross (margin A B (t j.1)) j.2.1 j.2.2
  let Bad₂ : Bool × Fin K → (People n → Ω) → Prop := fun j X =>
    ¬ Tame A B kin ω p (t j.1) (G j.1 j.2).m j.2 ∧ Opens A B kin ω X top (t j.1) (G j.1 j.2) j.2
  have e1 : ∀ l : ℕ, Real.exp (-(l:ℝ)) ≤ (3678794412 / 10000000000 : ℝ) ^ l := fun l => by
    have : Real.exp (-(l:ℝ)) = Real.exp (-1) ^ l := by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) l
  have zero : ∀ E : (People n → Ω) → Prop, (∀ X, ¬ E X) → prob (fun i : People n => p i.1) E = 0 := fun E hE => by
    simp [prob, hE, mean_const hp']
  have one : ∀ j, prob (fun i : People n => p i.1) (Bad₁ j) ≤
      if j.2.1 ≤ j.2.2 then (3678794412 / 10000000000 : ℝ) ^ (P j.1 j.2.1 j.2.2).l else 0 := by
    rintro ⟨e, g, h⟩
    by_cases hgh : g ≤ h
    · rw [ite_eq_left hgh]
      by_cases hq : Tame A B kin ω p (t e) (G e g).m g
      · obtain ⟨n1, n2, n3⟩ := hT e g h hgh
        exact (prob_mono hp' fun X hX => hX.2.2).trans
          ((pair_loss hp hS ht (t e) _ (P e g h) g h (hG e g).1 n1 n2 n3 hq).trans (e1 _))
      · rw [zero _ fun X hX => hq hX.2.1]; positivity
    · rw [ite_eq_right hgh, zero _ fun X hX => hgh hX.1]
  have two : ∀ j, prob (fun i : People n => p i.1) (Bad₂ j) ≤
      (3678794412 / 10000000000 : ℝ) ^ (G j.1 j.2).l := by
    rintro ⟨e, g⟩
    by_cases hq : Tame A B kin ω p (t e) (G e g).m g
    · rw [zero _ fun X hX => hX.1 hq]; positivity
    · obtain ⟨_, g2, g3, g4, g5, g6⟩ := hG e g
      exact (prob_mono hp' fun X hX => hX.2).trans ((gate_loss hp ht (t e) (G e g) g g2 g3 g4 g5 g6 hq).trans (e1 _))
  have total : prob (fun i : People n => p i.1) (fun X => (∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ≤ δ := by
    refine (prob_or hp' _ _).trans ((add_le_add ((prob_exists hp' Bad₁).trans (sum_le_sum fun j _ => one j))
      ((prob_exists hp' Bad₂).trans (sum_le_sum fun j _ => two j))).trans ?_)
    simp only [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) ((Rat.cast_le (K := ℝ)).mpr hδ)
    simp only [Rat.cast_add, Rat.cast_sum]
    congr 1
    · refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
      split_ifs <;> push_cast <;> rfl
    · exact sum_congr rfl fun e _ => sum_congr rfl fun g _ => by push_cast; rfl
  have good := prob_not hp' fun X => (∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X
  refine le_trans (by rw [good]; linarith)
    (prob_mono hp' (E := fun X => ¬ ((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X)) fun X hX r L d hC w hw p0 p1 => ?_)
  obtain ⟨⟨r0, r1⟩, hd, ho, hs, hc⟩ := hC
  rw [not_or] at hX
  have tame : ∀ e g, Tame A B kin ω p (t e) (G e g).m g := fun e g => by
    by_contra h
    exact hX.2 ⟨(e, g), h, ho e g⟩
  have base : ∀ e g h, g ≤ h → S g * S h * A.cross (margin A B (t e)) g h ≤
      roof A B kin ω X (t e) (P e g h) g h := fun e g h hgh => by
    by_contra h'
    exact hX.1 ⟨(e, g, h), hgh, tame e g, hs e g h hgh, (not_le.mp h').le⟩
  let D : Fin K → Fin K → ℝ := fun g h => ∑ i, (d i : ℝ) * L g i * L h i
  have half1 : ∀ g h, g ≤ h → A.cross (margin A B ((1 - r) * t false + r * t true)) g h ≤
      -(D g h / (S g * S h)) := fun g h hgh => by
    rw [margin_chord, cross_linear]
    have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
    have r1' : (0:ℝ) ≤ 1 - r := by
      have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
      linarith
    have b0 := mul_le_mul_of_nonneg_left (base false g h hgh) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true g h hgh) r0'
    have c := hc g h hgh
    have s : 0 < S g * S h := mul_pos (S0 g) (S0 h)
    rw [← neg_div, le_div_iff₀ s]
    change _ ≤ -D g h at c
    linarith
  refine verdict_of (G := fun g h => D g h / (S g * S h)) A B hpos hneg hw ?_ p0 p1 fun g h => ?_
  · have := gram_nonneg (L := L) hd fun g => w g / S g
    refine this.trans (le_of_eq ?_)
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    simp only [D]; have := (S0 g).ne'; have := (S0 h).ne'; field_simp
  · rcases le_total g h with hgh | hgh
    · exact half1 g h hgh
    · have h1 := half1 h g hgh
      rw [← cross_swap] at h1
      have sw : (fun u v => margin A B ((1 - (r:ℝ)) * t false + r * t true) v u) =
          margin A B ((1 - (r:ℝ)) * t false + r * t true) := by
        funext u v; exact margin_swap A B _ _ _
      rw [sw] at h1
      refine h1.trans (le_of_eq ?_)
      have : D h g = D g h := sum_congr rfl fun i _ => by ring
      rw [this, mul_comm (S h)]

end theorems
end BlendAudit
