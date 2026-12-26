import BlendAudit.PopulationCertificate
import BlendAudit.VarianceBound

/-!
# A certificate for the populations that uses the variance

As in `PopulationCertificate`, but the sampling error of a pair of groups comes from the observed mean
squares. All constants of the plan are fixed before the data are seen, and the error probability may be
split unevenly over the pairs. Each group is cut into two halves. A pair of different groups uses all
people, and a group paired with itself uses one half against the other.
-/

open Finset

namespace BlendAudit

variable {K q : ℕ} {Z : Type*} [Fintype Z]

/-! ### Quantities computed from counts -/

/-- Credit of `B` minus credit of `A` for a positive of kind `z` and a negative of kind `z'`. -/
def lead (a b : Z → Fin q) (z z' : Z) : ℚ := half (b z) (b z') - half (a z) (a z')

/-- Sum of `lead` over the partners with the other outcome. -/
def flow (κ : Z → Z → ℚ) (v : Z → Bool → ℚ) (z : Z) (o : Bool) : ℚ :=
  ∑ z', v z' (!o) * if o then κ z z' else κ z' z

/-- Number of people with outcome `o`. -/
def heads (v : Z → Bool → ℚ) (o : Bool) : ℚ := ∑ z, v z o

/-- Summary of a set of people: counts, sums of `lead`, sums of its square, totals. -/
structure Digest (Z : Type*) where
  count : Z → Bool → ℚ
  first : Z → Bool → ℚ
  second : Z → Bool → ℚ
  total : Bool → ℚ

/-- The true summary of a table of counts. -/
def digest (κ : Z → Z → ℚ) (v : Z → Bool → ℚ) : Digest Z :=
  ⟨v, flow κ v, flow (fun z z' => κ z z' ^ 2) v, heads v⟩

/-- Constants for one pair of groups. -/
structure Dial where
  θ : ℚ
  ζ : ℚ
  a₁ : ℚ
  a₂ : ℚ
  α : ℚ
  β : ℚ
  κ : ℚ
  s : ℚ
  l : ℕ

/-- Mean square over all pairs. -/
def square (t : ℚ) (u v : Digest Z) (N M : ℚ) : ℚ :=
  (∑ z, ∑ o, u.count z o * (v.second z o - 2 * t * v.first z o + t ^ 2 * v.total (!o))) / M / N

/-- Upper confidence bound for one pair of groups. -/
def upper (t : ℚ) (c : Dial) (u v : Digest Z) (N M : ℚ) : ℚ :=
  (∑ z, ∑ o, u.count z o * (v.first z o - t * v.total (!o))) / M / N +
    (c.α * ((∑ z, ∑ o, u.count z o * (v.first z o - t * v.total (!o)) ^ 2) / M ^ 2 / N) +
      c.β * ((∑ z, ∑ o, v.count z o * (u.first z o - t * u.total (!o)) ^ 2) / N ^ 2 / M) + c.l) / c.θ

/-! ### Counts of a sample -/

section link
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq Z]

/-- How often each kind was drawn. -/
def tally (x : A → V) (v : V) : ℚ := ∑ i, if x i = v then 1 else 0

lemma sum_tally (x : A → V) (F : V → ℝ) : ∑ i, F (x i) = ∑ v, (tally x v : ℝ) * F v := by
  have e : ∀ v, ((tally x v : ℚ) : ℝ) = ∑ i, if x i = v then (1:ℝ) else 0 := fun v => by
    rw [tally, Rat.cast_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [e, sum_mul]
  rw [sum_comm]; simp

variable (A₁ B₁ : Score (Fin K) Z) {a b : Z → Fin q}

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq Z] in
lemma margin_lead (ha : ∀ u v, credit (A₁.x u) (A₁.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B₁.x u) (B₁.x v) = (half (b u) (b v) : ℝ)) (t : ℝ) (z z' : Z) (o o' : Bool) :
    margin A₁ B₁ t (z, o) (z', o') =
      if o' = !o then ((if o then lead a b z z' else lead a b z' z : ℚ) : ℝ) - t else 0 := by
  cases o <;> cases o' <;> simp [margin, ker, mark, lead, ha, hb]

lemma sum_first (ha : ∀ u v, credit (A₁.x u) (A₁.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B₁.x u) (B₁.x v) = (half (b u) (b v) : ℝ)) (t : ℚ) (y : A → Z × Bool)
    (z : Z) (o : Bool) : ∑ j, margin A₁ B₁ t (z, o) (y j) =
      ((flow (lead a b) (fun z o => tally y (z, o)) z o - t * heads (fun z o => tally y (z, o)) (!o) : ℚ) : ℝ) := by
  rw [sum_tally y fun v => margin A₁ B₁ t (z, o) v, Fintype.sum_prod_type, flow, heads]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z' _ => ?_
  simp only [margin_lead A₁ B₁ ha hb]
  cases o <;> simp <;> ring

lemma sum_second (ha : ∀ u v, credit (A₁.x u) (A₁.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B₁.x u) (B₁.x v) = (half (b u) (b v) : ℝ)) (t : ℚ) (y : A → Z × Bool)
    (z : Z) (o : Bool) : ∑ j, margin A₁ B₁ t (z, o) (y j) ^ 2 =
      ((flow (fun z z' => lead a b z z' ^ 2) (fun z o => tally y (z, o)) z o -
        2 * t * flow (lead a b) (fun z o => tally y (z, o)) z o +
          t ^ 2 * heads (fun z o => tally y (z, o)) (!o) : ℚ) : ℝ) := by
  rw [sum_tally y fun v => margin A₁ B₁ t (z, o) v ^ 2, Fintype.sum_prod_type, flow, flow, heads]
  push_cast
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z' _ => ?_
  simp only [margin_lead A₁ B₁ ha hb]
  cases o <;> simp <;> ring

variable {B : Type*} [Fintype B]

/-- Summary of the people drawn. -/
def digestOf (a b : Z → Fin q) (x : A → Z × Bool) : Digest Z :=
  digest (lead a b) fun z o => tally x (z, o)

lemma sum_left (ha : ∀ u v, credit (A₁.x u) (A₁.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B₁.x u) (B₁.x v) = (half (b u) (b v) : ℝ)) (t : ℚ) (x : A → Z × Bool)
    (y : B → Z × Bool) (m : ℕ) : ∑ i, (∑ j, margin A₁ B₁ t (x i) (y j)) ^ m =
      ((∑ z, ∑ o, (digestOf a b x).count z o * ((digestOf a b y).first z o -
        t * (digestOf a b y).total (!o)) ^ m : ℚ) : ℝ) := by
  rw [sum_tally x fun v => (∑ j, margin A₁ B₁ t v (y j)) ^ m, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun z _ => sum_congr rfl fun o _ => ?_
  rw [sum_first A₁ B₁ ha hb]
  simp only [digestOf, digest]; push_cast; rfl

lemma square_link (ha : ∀ u v, credit (A₁.x u) (A₁.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B₁.x u) (B₁.x v) = (half (b u) (b v) : ℝ)) (t : ℚ) (x : A → Z × Bool)
    (y : B → Z × Bool) : pairSquare (fun u v => -margin A₁ B₁ t u v) x y =
      ((square t (digestOf a b x) (digestOf a b y) (Fintype.card A) (Fintype.card B) : ℚ) : ℝ) := by
  rw [pairSquare, square, ← sum_div]
  simp only [neg_sq]
  rw [sum_tally x fun v => ∑ j, margin A₁ B₁ t v (y j) ^ 2, Fintype.sum_prod_type]
  simp only [sum_second A₁ B₁ ha hb, digestOf, digest]
  push_cast
  rfl

lemma gauge_link (ha : ∀ u v, credit (A₁.x u) (A₁.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B₁.x u) (B₁.x v) = (half (b u) (b v) : ℝ)) (t : ℚ) (x : A → Z × Bool)
    (y : B → Z × Bool) (c : Dial) (hθ : 0 < c.θ) :
    (c.θ : ℝ) * ((upper t c (digestOf a b x) (digestOf a b y) (Fintype.card A) (Fintype.card B) : ℚ) : ℝ) =
      c.l - gauge c.θ c.α c.β (fun u v => -margin A₁ B₁ t u v) x y := by
  have hθ' : (c.θ : ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
  have l1 := sum_left A₁ B₁ ha hb t x y 1
  have l2 := sum_left A₁ B₁ ha hb t x y 2
  have r2 := sum_left A₁ B₁ ha hb t y x 2
  simp only [pow_one] at l1
  have sw : ∀ j, ∑ i, margin A₁ B₁ t (x i) (y j) = ∑ i, margin A₁ B₁ t (y j) (x i) := fun j =>
    sum_congr rfl fun i _ => margin_swap A₁ B₁ _ _ _
  have m1 : pairMean (fun u v => -margin A₁ B₁ t u v) x y =
      -((∑ i, ∑ j, margin A₁ B₁ t (x i) (y j)) / Fintype.card B / Fintype.card A) := by
    rw [pairMean, ← sum_div]; simp only [sum_neg_distrib, neg_div]
  have m2 : leftSquare (fun u v => -margin A₁ B₁ t u v) x y =
      (∑ i, (∑ j, margin A₁ B₁ t (x i) (y j)) ^ 2) / (Fintype.card B : ℝ) ^ 2 / Fintype.card A := by
    rw [leftSquare]; simp only [sum_neg_distrib, neg_div, neg_sq, div_pow]; rw [← sum_div]
  have m3 : rightSquare (fun u v => -margin A₁ B₁ t u v) x y =
      (∑ j, (∑ i, margin A₁ B₁ t (y j) (x i)) ^ 2) / (Fintype.card A : ℝ) ^ 2 / Fintype.card B := by
    rw [rightSquare]; simp only [sum_neg_distrib, neg_div, neg_sq, div_pow, sw]; rw [← sum_div]
  rw [gauge, m1, m2, m3, l1, l2, r2, upper]
  push_cast
  rw [mul_add, mul_div_cancel₀ _ hθ']
  ring

end link

/-! ### The check -/

/-- Everybody in group `g`, or one of its halves. -/
inductive Part | whole | yes | no
  deriving DecidableEq

/-- Counts of a part from the counts of the halves. -/
def crowd (T : Fin K → Bool → Z → Bool → ℚ) (g : Fin K) : Part → Z → Bool → ℚ
  | .whole => fun z o => T g true z o + T g false z o
  | .yes => T g true
  | .no => T g false

/-- Size of a part. -/
def partSize (n : Fin K → Bool → ℕ) (g : Fin K) : Part → ℕ
  | .whole => n g true + n g false
  | .yes => n g true
  | .no => n g false

/-- First and second part of a pair of groups. -/
def sideA (g h : Fin K) : Part := if g = h then .yes else .whole
def sideB (g h : Fin K) : Part := if g = h then .no else .whole

/-- The plan fits the group sizes and spends at most `δ`. It does not look at the sample. -/
def Fits (n : Fin K → Bool → ℕ) (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Dial) (δ : ℚ) : Prop :=
  (∀ e g h, g ≤ h → Tuned (1 + |t e|) (partSize n g (sideA g h) : ℚ) (partSize n h (sideB g h))
    (P e g h).θ (P e g h).ζ (P e g h).a₁ (P e g h).a₂ (P e g h).α (P e g h).β (P e g h).κ (P e g h).s) ∧
  ∑ e, ∑ g, ∑ h, (if g ≤ h then (3678794412 / 10000000000 : ℚ) ^ (P e g h).l else 0) ≤ δ

/-- Upper bound for a pair in either order. -/
def ceiling (D : Fin K → Part → Digest Z) (n : Fin K → Bool → ℕ) (t : Bool → ℚ)
    (P : Bool → Fin K → Fin K → Dial) (e : Bool) (g h : Fin K) : ℚ :=
  upper (t e) (P e g h) (D g (sideA g h)) (D h (sideB g h)) (partSize n g (sideA g h))
    (partSize n h (sideB g h))

/-- The check of the sample, for the bound `(1 - r) t₀ + r t₁`. -/
def Passes (D : Fin K → Part → Digest Z) (n : Fin K → Bool → ℕ) (t : Bool → ℚ)
    (P : Bool → Fin K → Fin K → Dial) (r : ℚ) (L N : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Prop :=
  (0 ≤ r ∧ r ≤ 1) ∧ (∀ i, 0 ≤ d i) ∧ (∀ g h, 0 ≤ N g h) ∧
  (∀ e g h, g ≤ h → square (t e) (D g (sideA g h)) (D h (sideB g h)) (partSize n g (sideA g h))
    (partSize n h (sideB g h)) ≤ (P e g h).s) ∧
  ∀ g h, g ≤ h → -((1 - r) * ceiling D n t P false g h + r * ceiling D n t P true g h) =
    ∑ i, d i * L g i * L h i + N g h

/-- All people, by group and half. -/
abbrev People (n : Fin K → Bool → ℕ) := Σ g : Fin K, Σ c : Bool, Fin (n g c)

/-- Counts by group and half. -/
def halves {n : Fin K → Bool → ℕ} [DecidableEq Z] (X : People n → Z × Bool) (g : Fin K) (c : Bool)
    (z : Z) (o : Bool) : ℚ := tally (fun i => X ⟨g, c, i⟩) (z, o)

/-- The true summaries. -/
def digests [DecidableEq Z] (a b : Z → Fin q) {n : Fin K → Bool → ℕ} (X : People n → Z × Bool) (g : Fin K)
    (c : Part) : Digest Z := digest (lead a b) (crowd (halves X) g c)

section theorems
variable [DecidableEq Z]

omit [Fintype Z] in
lemma whole_tally {n : Fin K → Bool → ℕ} (X : People n → Z × Bool) (g : Fin K) :
    crowd (halves X) g .whole = fun z o => tally (fun i : Σ c, Fin (n g c) => X ⟨g, i⟩) (z, o) := by
  funext z o
  simp only [crowd, halves, tally]
  rw [Fintype.sum_sigma, Fintype.sum_bool]

omit [DecidableEq Z] in
lemma margin_abs (A B : Score (Fin K) Z) (t : ℝ) (u v : Z × Bool) : |margin A B t u v| ≤ 1 + |t| := by
  obtain ⟨z, o⟩ := u
  obtain ⟨z', o'⟩ := v
  have c1 := credit_mem (B.x z) (B.x z')
  have c2 := credit_mem (A.x z) (A.x z')
  have c3 := credit_mem (B.x z') (B.x z)
  have c4 := credit_mem (A.x z') (A.x z)
  have t1 := neg_abs_le t
  have t2 := le_abs_self t
  have t3 := abs_nonneg t
  rw [abs_le]
  cases o <;> cases o' <;> simp [margin, ker, mark] <;> constructor <;> linarith

lemma curb_cast (a : ℚ) : ((curb a : ℚ) : ℝ) = curb (a : ℝ) := by
  simp [curb]

lemma Tuned.cast {b N M θ ζ a₁ a₂ α β κ s : ℚ} (h : Tuned b N M θ ζ a₁ a₂ α β κ s) :
    Tuned (b:ℝ) N M θ ζ a₁ a₂ α β κ s where
  θ_pos := by exact_mod_cast h.θ_pos
  ζ_pos := by exact_mod_cast h.ζ_pos
  a₁_nonneg := by exact_mod_cast h.a₁_nonneg
  a₁_lt := by exact_mod_cast h.a₁_lt
  a₂_nonneg := by exact_mod_cast h.a₂_nonneg
  a₂_lt := by exact_mod_cast h.a₂_lt
  β_nonneg := by exact_mod_cast h.β_nonneg
  first := by exact_mod_cast h.first
  second := by exact_mod_cast h.second
  left := by
    have := (Rat.cast_le (K := ℝ)).mpr h.left
    rw [← curb_cast]; push_cast at this ⊢; exact this
  cross := by
    have := (Rat.cast_le (K := ℝ)).mpr h.cross
    rw [← curb_cast]; push_cast at this ⊢; exact this
  right := by
    have := (Rat.cast_le (K := ℝ)).mpr h.right
    rw [← curb_cast]; push_cast at this ⊢; exact this

/-- One pair of groups, one value of `t`. -/
lemma pair_error (A B : Score (Fin K) Z) {a b : Z → Fin q}
    (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ)) {n : Fin K → Bool → ℕ} (t : ℚ) (c : Dial)
    (g h : Fin K) (hT : Tuned (1 + |t|) (partSize n g (sideA g h) : ℚ) (partSize n h (sideB g h))
      c.θ c.ζ c.a₁ c.a₂ c.α c.β c.κ c.s) :
    prob (fun i : People n => A.law i.1) (fun X =>
      square t (digests a b X g (sideA g h)) (digests a b X h (sideB g h)) (partSize n g (sideA g h))
        (partSize n h (sideB g h)) ≤ c.s ∧
      ((upper t c (digests a b X g (sideA g h)) (digests a b X h (sideB g h)) (partSize n g (sideA g h))
        (partSize n h (sideB g h)) : ℚ) : ℝ) ≤ A.cross (margin A B t) g h) ≤ Real.exp (-(c.l : ℝ)) := by
  have hp : ∀ i : People n, IsBlend (A.law i.1) := fun i => A.law_blend i.1
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast hT.θ_pos
  have b0 : 0 < c.θ * (1 + |t|) := mul_pos hT.θ_pos (by positivity)
  have hb1 : 0 ≤ 2 * c.β * (1 + |t|) ^ 2 := mul_nonneg (mul_nonneg two_pos.le hT.β_nonneg) (sq_nonneg _)
  have N0 : 0 < partSize n g (sideA g h) := by
    rcases Nat.eq_zero_or_pos (partSize n g (sideA g h)) with e | e
    · have := hT.first; rw [e] at this; simp at this; linarith
    · exact e
  have M0 : 0 < partSize n h (sideB g h) := by
    rcases Nat.eq_zero_or_pos (partSize n h (sideB g h)) with e | e
    · have := hT.second; rw [e] at this; simp at this; linarith
    · exact e
  -- the abstract statement
  have main : ∀ {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] [Nonempty S] [Nonempty T]
      (e : S ⊕ T → People n), Function.Injective e → (∀ i, (e (Sum.inl i)).1 = g) →
      (∀ j, (e (Sum.inr j)).1 = h) → Fintype.card S = partSize n g (sideA g h) →
      Fintype.card T = partSize n h (sideB g h) →
      (∀ X, digests a b X g (sideA g h) = digestOf a b fun i => X (e (Sum.inl i))) →
      (∀ X, digests a b X h (sideB g h) = digestOf a b fun j => X (e (Sum.inr j))) →
      prob (fun i : People n => A.law i.1) (fun X =>
        square t (digests a b X g (sideA g h)) (digests a b X h (sideB g h)) (partSize n g (sideA g h))
          (partSize n h (sideB g h)) ≤ c.s ∧
        ((upper t c (digests a b X g (sideA g h)) (digests a b X h (sideB g h)) (partSize n g (sideA g h))
          (partSize n h (sideB g h)) : ℚ) : ℝ) ≤ A.cross (margin A B t) g h) ≤ Real.exp (-(c.l : ℝ)) := by
    intro S T _ _ _ _ _ _ e he h1 h2 cS cT d1 d2
    have hT' := hT.cast
    rw [← cS, ← cT] at hT'
    push_cast at hT'
    have := variance_tail (p := fun i : People n => A.law i.1) hp he (μ := A.law g) (ν := A.law h)
      (fun i => by rw [h1]) (fun j => by rw [h2]) (k := fun u v => -margin A B t u v)
      (fun u v => by rw [abs_neg]; exact margin_abs A B t u v) hT' c.l
    refine (prob_mono hp fun X hX => ?_).trans this
    rw [d1, d2, ← cS, ← cT] at hX
    refine ⟨?_, ?_⟩
    · rw [square_link A B ha hb]; exact_mod_cast hX.1
    · have l := gauge_link A B ha hb t (fun i => X (e (Sum.inl i))) (fun j => X (e (Sum.inr j))) c hT.θ_pos
      have m := mul_le_mul_of_nonneg_left hX.2 hθ.le
      rw [l] at m
      have cr : ∑ u, A.law g u * ∑ v, A.law h v * -margin A B t u v = -A.cross (margin A B t) g h := by
        simp only [Score.cross, mul_neg, sum_neg_distrib]
      rw [cr]; linarith
  by_cases hgh : g = h
  · subst hgh
    have sA : sideA g g = .yes := by simp [sideA]
    have sB : sideB g g = .no := by simp [sideB]
    rw [sA] at N0; rw [sB] at M0
    have : Nonempty (Fin (n g true)) := ⟨⟨0, N0⟩⟩
    have : Nonempty (Fin (n g false)) := ⟨⟨0, M0⟩⟩
    refine main (S := Fin (n g true)) (T := Fin (n g false))
      (Sum.elim (fun i => ⟨g, true, i⟩) fun j => ⟨g, false, j⟩) ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_
    · rintro (i | i) (j | j) hij <;> simp at hij ⊢ <;> exact hij
    · rw [sA]; simp [partSize]
    · rw [sB]; simp [partSize]
    · intro X; rw [sA]; rfl
    · intro X; rw [sB]; rfl
  · have sA : sideA g h = .whole := by simp [sideA, hgh]
    have sB : sideB g h = .whole := by simp [sideB, hgh]
    have cg : ∀ g, Fintype.card (Σ c, Fin (n g c)) = partSize n g .whole := fun g => by
      rw [Fintype.card_sigma, Fintype.sum_bool]; simp [partSize]
    rw [sA] at N0; rw [sB] at M0
    have : Nonempty (Σ c, Fin (n g c)) := Fintype.card_pos_iff.mp (by rw [cg]; exact N0)
    have : Nonempty (Σ c, Fin (n h c)) := Fintype.card_pos_iff.mp (by rw [cg]; exact M0)
    refine main (S := Σ c, Fin (n g c)) (T := Σ c, Fin (n h c))
      (Sum.elim (fun i => ⟨g, i⟩) fun j => ⟨h, j⟩) ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_
    · rintro (i | i) (j | j) hij
      · simp only [Sum.elim_inl] at hij; simpa using hij
      · exact absurd (congrArg Sigma.fst hij) hgh
      · exact absurd (congrArg Sigma.fst hij).symm hgh
      · simp only [Sum.elim_inr] at hij; simpa using hij
    · rw [sA, cg]
    · rw [sB, cg]
    · intro X; rw [sA, digests, whole_tally]; rfl
    · intro X; rw [sB, digests, whole_tally]; rfl

omit [DecidableEq Z] in
lemma margin_chord (A B : Score (Fin K) Z) (t₀ t₁ r : ℝ) :
    margin A B ((1 - r) * t₀ + r * t₁) = fun u v => (1 - r) * margin A B t₀ u v + r * margin A B t₁ u v := by
  funext u v; simp only [margin]; ring

/-- **A certificate for the populations that uses the variance.** The plan `P` and the end points
`t false`, `t true` are fixed in advance. With probability at least `1 - δ`, whenever the check of the
sample passes, `B` exceeds `A` by at most `(1 - r) t₀ + r t₁` on every blend of the populations. -/
theorem variance_certificate (A B : Score (Fin K) Z) (hpos : A.pos = B.pos) (hneg : A.neg = B.neg)
    {a b : Z → Fin q} (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ)) (n : Fin K → Bool → ℕ) (t : Bool → ℚ)
    (P : Bool → Fin K → Fin K → Dial) {δ : ℚ} (hP : Fits n t P δ) :
    1 - (δ : ℝ) ≤ prob (fun i : People n => A.law i.1) fun X =>
      ∀ r L N d, Passes (digests a b X) n t P r L N d → ∀ w, IsBlend w → 0 < A.prev w → A.prev w < 1 →
        B.auroc w - A.auroc w ≤ (1 - r) * t false + r * t true := by
  classical
  have hp : ∀ i : People n, IsBlend (A.law i.1) := fun i => A.law_blend i.1
  obtain ⟨hT, hδ⟩ := hP
  let Bad : Bool × Fin K × Fin K → (People n → Z × Bool) → Prop := fun j X => j.2.1 ≤ j.2.2 ∧
    square (t j.1) (digests a b X j.2.1 (sideA j.2.1 j.2.2)) (digests a b X j.2.2 (sideB j.2.1 j.2.2))
      (partSize n j.2.1 (sideA j.2.1 j.2.2)) (partSize n j.2.2 (sideB j.2.1 j.2.2)) ≤ (P j.1 j.2.1 j.2.2).s ∧
    ((ceiling (digests a b X) n t P j.1 j.2.1 j.2.2 : ℚ) : ℝ) ≤ A.cross (margin A B (t j.1)) j.2.1 j.2.2
  have e1 : ∀ l : ℕ, Real.exp (-(l:ℝ)) ≤ (3678794412 / 10000000000 : ℝ) ^ l := fun l => by
    have : Real.exp (-(l:ℝ)) = Real.exp (-1) ^ l := by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) l
  have one : ∀ j, prob (fun i : People n => A.law i.1) (Bad j) ≤
      if j.2.1 ≤ j.2.2 then (3678794412 / 10000000000 : ℝ) ^ (P j.1 j.2.1 j.2.2).l else 0 := by
    rintro ⟨e, g, h⟩
    by_cases hgh : g ≤ h
    · rw [ite_eq_left hgh]
      refine le_trans (prob_mono hp fun X hX => hX.2) ((pair_error A B ha hb (t e) (P e g h) g h ?_).trans (e1 _))
      exact hT e g h hgh
    · rw [ite_eq_right hgh]
      refine le_of_eq ?_
      simp [prob, Bad, hgh, mean_const hp]
  have total : prob (fun i : People n => A.law i.1) (fun X => ∃ j, Bad j X) ≤ δ := by
    refine (prob_exists hp Bad).trans ((sum_le_sum fun j _ => one j).trans ?_)
    simp only [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) ((Rat.cast_le (K := ℝ)).mpr hδ)
    simp only [Rat.cast_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    split_ifs <;> push_cast <;> rfl
  have good := prob_not hp fun X => ∃ j, Bad j X
  refine le_trans (by rw [good]; linarith)
    (prob_mono hp (E := fun X => ¬ ∃ j, Bad j X) fun X hX r L N d hC w hw p0 p1 => ?_)
  obtain ⟨⟨r0, r1⟩, hd, hN, hs, he⟩ := hC
  have base : ∀ e g h, g ≤ h → A.cross (margin A B (t e)) g h ≤ ceiling (digests a b X) n t P e g h :=
    fun e g h hgh => by
      by_contra hc
      exact hX ⟨(e, g, h), hgh, hs e g h hgh, (not_le.mp hc).le⟩
  have half1 : ∀ g h, g ≤ h → A.cross (margin A B ((1 - r) * t false + r * t true)) g h ≤
      -∑ i, (d i : ℝ) * L g i * L h i := fun g h hgh => by
    rw [margin_chord, cross_linear]
    have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
    have r1' : (0:ℝ) ≤ 1 - r := by have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
                                   linarith
    have b0 := mul_le_mul_of_nonneg_left (base false g h hgh) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true g h hgh) r0'
    have eq := congrArg (fun x : ℚ => (x : ℝ)) (he g h hgh)
    have nn : (0:ℝ) ≤ N g h := by exact_mod_cast hN g h
    simp only [Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_sum] at eq
    linarith
  refine verdict (L := L) A B hpos hneg hd hw p0 p1 fun g h => ?_
  rcases le_total g h with hgh | hgh
  · exact half1 g h hgh
  · have h1 := half1 h g hgh
    rw [← cross_swap] at h1
    have sw : (fun u v => margin A B ((1 - (r:ℝ)) * t false + r * t true) v u) =
        margin A B ((1 - (r:ℝ)) * t false + r * t true) := by
      funext u v; exact margin_swap A B _ _ _
    rw [sw] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1; exact sum_congr rfl fun i _ => by ring

end theorems

/-! ### Evaluation with stored tables -/

section store
variable {R : ℕ}

instance {b N M θ ζ a₁ a₂ α β κ s : ℚ} : Decidable (Tuned b N M θ ζ a₁ a₂ α β κ s) :=
  decidable_of_iff (0 < θ ∧ 0 < ζ ∧ 0 ≤ a₁ ∧ a₁ < 1 ∧ 0 ≤ a₂ ∧ a₂ < 1 ∧ 0 ≤ β ∧ θ * b + 2 * β * b ^ 2 ≤ a₁ * N ∧
    θ * b ≤ a₂ * M ∧ curb a₁ * (1 + ζ) * θ ^ 2 ≤ α * N ∧ 4 * curb a₁ * β * (1 + 1 / ζ) * s ≤ κ * N ∧
      curb a₂ * θ ^ 2 ≤ β * (1 - κ) * M)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩⟩

instance (n : Fin K → Bool → ℕ) (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Dial) (δ : ℚ) :
    Decidable (Fits n t P δ) := by unfold Fits; infer_instance

instance {Z : Type*} [Fintype Z] (D : Fin K → Part → Digest Z) (n : Fin K → Bool → ℕ) (t : Bool → ℚ)
    (P : Bool → Fin K → Fin K → Dial) (r : ℚ) (L N : Fin K → Fin K → ℚ) (d : Fin K → ℚ) :
    Decidable (Passes D n t P r L N d) := by unfold Passes; infer_instance

/-- A stored function. -/
def keep {α : Type*} {m : ℕ} (f : Fin m → α) : Vector α m := Vector.ofFn f

lemma keep_get {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) : (keep f)[i] = f i := by simp [keep]

/-- A stored table by kind and outcome. -/
abbrev Sheet (R : ℕ) := Vector (ℚ × ℚ) R

def Sheet.of (f : Fin R → Bool → ℚ) : Sheet R := keep fun z => (f z true, f z false)
def Sheet.at (S : Sheet R) (z : Fin R) (o : Bool) : ℚ := if o then S[z].1 else S[z].2

lemma Sheet.at_of (f : Fin R → Bool → ℚ) : (Sheet.of f).at = f := by
  funext z o; rw [Sheet.at, Sheet.of, keep_get]; cases o <;> rfl

/-- A stored summary. -/
structure Card (R : ℕ) where
  count : Sheet R
  first : Sheet R
  second : Sheet R
  total : ℚ × ℚ

def Card.open (c : Card R) : Digest (Fin R) :=
  ⟨c.count.at, c.first.at, c.second.at, fun o => if o then c.total.1 else c.total.2⟩

/-- The summary computed once from stored tables of `κ` and its square. -/
def Card.of (k k2 : Vector (Vector ℚ R) R) (v : Fin R → Bool → ℚ) : Card R :=
  let s := Sheet.of v
  ⟨s, Sheet.of (flow (fun z z' => k[z][z']) s.at), Sheet.of (flow (fun z z' => k2[z][z']) s.at),
    (heads s.at true, heads s.at false)⟩

lemma Card.open_of (κ : Fin R → Fin R → ℚ) (v : Fin R → Bool → ℚ) :
    (Card.of (keep fun z => keep fun z' => κ z z') (keep fun z => keep fun z' => κ z z' ^ 2) v).open =
      digest κ v := by
  simp only [Card.of, Card.open, Sheet.at_of, keep_get, digest]
  congr 1
  funext o; cases o <;> rfl

/-- The program: summaries are computed once, then the check is evaluated. -/
def accepts (a b : Fin R → Fin q) (T : Fin K → Bool → Fin R → Bool → ℚ) (n : Fin K → Bool → ℕ) (t : Bool → ℚ)
    (P : Bool → Fin K → Fin K → Dial) (r : ℚ) (L N : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Bool :=
  let k := keep fun z => keep fun z' => lead a b z z'
  let k2 := keep fun z => keep fun z' => lead a b z z' ^ 2
  let C := keep fun g : Fin K => (Card.of k k2 (crowd T g .whole), Card.of k k2 (crowd T g .yes),
    Card.of k k2 (crowd T g .no))
  decide (Passes (fun g c => match c with
    | .whole => C[g].1.open
    | .yes => C[g].2.1.open
    | .no => C[g].2.2.open) n t P r L N d)

/-- The program is right. -/
theorem accepts_sound (a b : Fin R → Fin q) (T : Fin K → Bool → Fin R → Bool → ℚ) (n : Fin K → Bool → ℕ)
    (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Dial) (r : ℚ) (L N : Fin K → Fin K → ℚ) (d : Fin K → ℚ)
    (h : accepts a b T n t P r L N d = true) :
    Passes (fun g c => digest (lead a b) (crowd T g c)) n t P r L N d := by
  have := of_decide_eq_true h
  simp only [keep_get, Card.open_of] at this
  convert this using 2 with g c
  funext c
  cases c <;> rfl

end store
end BlendAudit
