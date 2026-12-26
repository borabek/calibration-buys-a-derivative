import BlendAudit.DrawsCertificate
import BlendAudit.HouseholdCheck

/-!
# A program for the certificate of any pair function

A household is a list of people with a kind and a whole weight. The weights in the file need not be the true ones: the check
allows each of them to be off by the share `a / b`, in any pattern, also one that depends on the whole sample. The pair functions are tables of
whole numbers over a common denominator. `passes_sound` says that the program accepts only samples that satisfy the check of
`draws_certificate` for the true weights.
-/

open Finset

namespace BlendAudit

variable {K J Z : ℕ}

/-- A household: people with a kind and a weight. -/
abbrev Pack (Z : ℕ) := List (Fin Z × ℕ)

/-- Weight of a kind in a household. -/
def stamp (x : Pack Z) (v : Fin Z) : ℤ := (x.map fun u => if u.1 = v then (u.2 : ℤ) else 0).sum

/-- Total weight of a household. -/
def burden (x : Pack Z) : ℕ := x.foldl (fun s u => s + u.2) 0

lemma sum_stamp (x : Pack Z) (f : Fin Z → ℝ) : ∑ v, (stamp x v : ℝ) * f v = (x.map fun u => (u.2 : ℝ) * f u.1).sum := by
  induction x with
  | nil => simp [stamp]
  | cons u x ih =>
    have : ∀ v, (stamp (u :: x) v : ℝ) * f v = (if u.1 = v then (u.2 : ℝ) * f v else 0) + stamp x v * f v := fun v => by
      simp only [stamp, List.map_cons, List.sum_cons]; push_cast; split_ifs <;> ring
    simp only [this, sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp

lemma stamp_nonneg (x : Pack Z) (v : Fin Z) : 0 ≤ stamp x v :=
  List.sum_nonneg fun a ha => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> simp

lemma burden_eq (x : Pack Z) : (burden x : ℝ) = ∑ v, (stamp x v : ℝ) := by
  have h := sum_stamp x fun _ => 1
  simp only [mul_one] at h
  rw [h, burden]
  have : ∀ (l : Pack Z) (s : ℕ), ((l.foldl (fun s u => s + u.2) s : ℕ) : ℝ) = s + (l.map fun u => (u.2 : ℝ)).sum := fun l => by
    induction l with
    | nil => simp
    | cons u l ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; push_cast; ring
  rw [this]; simp

/-! ### The sample by classes of total weight -/

/-- Households of one half of a group by class. -/
abbrev Shelf (Z : ℕ) := ℕ → List (Pack Z)

/-- Households of a part by class. -/
def batch (D : Bool → Shelf Z) : Part → Shelf Z
  | .whole => fun j => D true j ++ D false j
  | .yes => D true
  | .no => D false

/-- The shelf lists exactly the households `x`. -/
def Covers (C : ℕ) (D : Shelf Z) {I : Type*} [Fintype I] (x : I → Pack Z) : Prop :=
  univ.val.map x = ∑ j ∈ range (C + 1), (D j : Multiset (Pack Z))

lemma Covers.sum {C : ℕ} {D : Shelf Z} {I : Type*} [Fintype I] {x : I → Pack Z} (h : Covers C D x) (f : Pack Z → ℝ) :
    ∑ i, f (x i) = ∑ j ∈ range (C + 1), ((D j).map f).sum := by
  let φ : Multiset (Pack Z) →+ ℝ :=
    { toFun := fun m => (m.map f).sum, map_zero' := by simp, map_add' := fun a b => by simp }
  have e := congrArg φ h
  rw [map_sum] at e
  have l : φ (univ.val.map x) = ∑ i, f (x i) := by
    change (Multiset.map f (univ.val.map x)).sum = _
    rw [Multiset.map_map]; rfl
  rw [← l, e]
  refine sum_congr rfl fun j _ => ?_
  change (Multiset.map f (D j : Multiset (Pack Z))).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe]

section cover
variable {n : Fin K → Bool → ℕ} {C : ℕ} {D : Fin K → Bool → Shelf Z} {y : People n → Pack Z}

lemma cover_sum (h : ∀ g c, Covers C (D g c) fun i => y ⟨g, c, i⟩) (g : Fin K) (p : Part) (f : Pack Z → ℝ) :
    ∑ i, f (y (seat n g p i)) = ∑ j ∈ range (C + 1), ((batch (D g) p j).map f).sum := by
  cases p
  · change ∑ i : Σ c : Bool, Fin (n g c), f (y ⟨g, i⟩) = _
    rw [Fintype.sum_sigma, Fintype.sum_bool, (h g true).sum f, (h g false).sum f, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp [batch]
  · exact (h g true).sum f
  · exact (h g false).sum f

/-- A factor that depends on the household is at most the factor of its class. -/
lemma cover_le (h : ∀ g c, Covers C (D g c) fun i => y ⟨g, c, i⟩) (g : Fin K) (p : Part) {φ f : Pack Z → ℝ} {w : ℕ → ℝ}
    (f0 : ∀ x, 0 ≤ f x) (hw : ∀ c, ∀ j < C + 1, ∀ x ∈ D g c j, φ x ≤ w j) :
    ∑ i, φ (y (seat n g p i)) * f (y (seat n g p i)) ≤ ∑ j ∈ range (C + 1), w j * ((batch (D g) p j).map f).sum := by
  rw [cover_sum h g p fun x => φ x * f x]
  refine sum_le_sum fun j hj => ?_
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (f0 x)
  have hj' := mem_range.mp hj
  cases p
  · rcases List.mem_append.mp hx with h | h
    · exact hw true j hj' x h
    · exact hw false j hj' x h
  · exact hw true j hj' x hx
  · exact hw false j hj' x hx

end cover

/-! ### Tables -/

/-- Add the weights of the households in a list, each household counted `c` of its total weight. -/
def scoop (c : ℕ → ℕ) (l : List (Pack Z)) (S : Vector ℤ Z) : Vector ℤ Z :=
  l.foldl (fun S x => let m : ℤ := c (burden x); x.foldl (fun S u => S.set u.1 (S[u.1] + m * u.2)) S) S

lemma scoop_get (c : ℕ → ℕ) (l : List (Pack Z)) (v : Fin Z) :
    ∀ S : Vector ℤ Z, (scoop c l S)[v] = S[v] + (l.map fun x => (c (burden x) : ℤ) * stamp x v).sum := by
  have one : ∀ (m : ℤ) (x : Pack Z) (S : Vector ℤ Z),
      (x.foldl (fun S u => S.set u.1 (S[u.1] + m * u.2)) S)[v] = S[v] + m * stamp x v := fun m x => by
    induction x with
    | nil => simp [stamp]
    | cons u x ih =>
      intro S
      rw [List.foldl_cons, ih, stamp, stamp, List.map_cons, List.sum_cons]
      by_cases h : u.1 = v
      · subst h; simp; ring
      · have h' : (u.1 : ℕ) ≠ v := fun e => h (Fin.ext e)
        simp [h, h']
  induction l with
  | nil => simp [scoop]
  | cons x l ih =>
    intro S
    have := ih (x.foldl (fun S u => S.set u.1 (S[u.1] + (c (burden x) : ℤ) * u.2)) S)
    rw [scoop, List.foldl_cons]
    rw [scoop] at this
    rw [this, one, List.map_cons, List.sum_cons]; ring

/-- Total weights by kind; a household counts `c` of its total weight. -/
def amount (C : ℕ) (c : ℕ → ℕ) (D : Shelf Z) (v : Fin Z) : ℤ :=
  ∑ j ∈ range (C + 1), ((D j).map fun x => (c (burden x) : ℤ) * stamp x v).sum

/-- The same by one pass. -/
def sweep (C : ℕ) (c : ℕ → ℕ) (D : Shelf Z) : Vector ℤ Z :=
  (List.range (C + 1)).foldl (fun S j => scoop c (D j) S) (keep fun _ => 0)

lemma sweep_get (C : ℕ) (c : ℕ → ℕ) (D : Shelf Z) (v : Fin Z) : (sweep C c D)[v] = amount C c D v := by
  have : ∀ m : ℕ, ((List.range m).foldl (fun S j => scoop c (D j) S) (keep fun _ => 0))[v] =
      ∑ j ∈ range m, ((D j).map fun x => (c (burden x) : ℤ) * stamp x v).sum := fun m => by
    induction m with
    | zero => simp [keep]
    | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scoop_get, ih, sum_range_succ]
  exact this (C + 1)

/-- Summary of a part: total weights, total weights times the weight of the household, and for both pair functions the sum
against each kind, the sum of absolute values and the sum of squares. -/
structure Recap (Z : ℕ) where
  mass : Fin Z → ℤ
  wide : Fin Z → ℤ
  flow : Bool → Fin Z → ℤ
  gross : Bool → Fin Z → ℤ
  sq : Bool → Fin Z → ℤ

def recap (κ : Bool → Fin Z → Fin Z → ℤ) (M W : Fin Z → ℤ) : Recap Z where
  mass := M
  wide := W
  flow e v := ∑ u, M u * κ e u v
  gross e v := ∑ u, M u * |κ e u v|
  sq e v := ∑ u, W u * κ e u v ^ 2

/-- Error of the flow from wrong weights, over the denominator `b²`. -/
def Recap.err (x : Recap Z) (a b : ℕ) (e : Bool) (v : Fin Z) : ℤ := a * (b * |x.flow e v| + (a + b) * x.gross e v)

/-- Bound for the flow, over the denominator `b`. -/
def Recap.crest (x : Recap Z) (a b : ℕ) (e : Bool) : ℕ := univ.sup fun v => (b * |x.flow e v| + a * x.gross e v).natAbs

/-- Sum over the households of the squares of `s |x · F| + x · E`. -/
def blaze (s : ℤ) (F E : Fin Z → ℤ) (l : List (Pack Z)) : ℤ :=
  let F' := keep F
  let E' := keep E
  l.foldl (fun t x => t + (s * |x.foldl (fun p u => p + u.2 * F'[u.1]) 0| + x.foldl (fun p u => p + u.2 * E'[u.1]) 0) ^ 2) 0

/-- Sum of the squared weights of the households. -/
def bulky (l : List (Pack Z)) : ℤ := l.foldl (fun s x => s + (burden x : ℤ) ^ 2) 0

lemma pass_sum (F : Fin Z → ℤ) (x : Pack Z) :
    ((x.foldl (fun p u => p + (u.2 : ℤ) * F u.1) 0 : ℤ) : ℝ) = ∑ v, (stamp x v : ℝ) * F v := by
  rw [foldl_sum fun u : Fin Z × ℕ => (u.2 : ℤ) * F u.1, sum_stamp, zero_add, Int.cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun u _ => by simp

lemma blaze_cast (s : ℤ) (F E : Fin Z → ℤ) (l : List (Pack Z)) : ((blaze s F E l : ℤ) : ℝ) =
    (l.map fun x => (s * |∑ v, (stamp x v : ℝ) * F v| + ∑ v, (stamp x v : ℝ) * E v) ^ 2).sum := by
  simp only [blaze, keep_get]
  rw [foldl_sum fun x : Pack Z =>
    (s * |x.foldl (fun p u => p + (u.2 : ℤ) * F u.1) 0| + x.foldl (fun p u => p + (u.2 : ℤ) * E u.1) 0) ^ 2]
  rw [zero_add, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_abs, pass_sum]

lemma bulky_cast (l : List (Pack Z)) : ((bulky l : ℤ) : ℝ) = (l.map fun x => (burden x : ℝ) ^ 2).sum := by
  rw [bulky, foldl_sum fun x : Pack Z => (burden x : ℤ) ^ 2, zero_add, Int.cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun r _ => by simp

/-! ### The check -/

/-- Data that are fixed before the sample is seen. -/
structure Setup (K J Z : ℕ) where
  /-- last class -/
  C : ℕ
  /-- largest total weight in a class -/
  edge : ℕ → ℚ
  top : ℚ
  /-- the weights may be off by the share `a / b` -/
  a : ℕ
  b : ℕ
  /-- the pair functions and their denominator -/
  κ : Bool → Fin Z → Fin Z → ℤ
  q : ℕ
  /-- their largest absolute values -/
  B : Bool → ℚ
  /-- the linear functions and their denominator -/
  f : Fin J → Fin Z → ℤ
  u : ℕ
  P : Bool → Fin K → Fin K → Knob
  G : Bool → Fin K → Gate
  H : Fin J → Fin K → Gate

variable (s : Setup K J Z)

/-- The allowed error. -/
def Setup.ρ : ℚ := s.a / s.b

/-- The tables are in order. -/
def Setup.Sane : Prop := 0 < s.b ∧ 0 < s.q ∧ 0 < s.u ∧ (∀ e u v, s.κ e u v = s.κ e v u) ∧
  (∀ e u v, (|s.κ e u v| : ℚ) ≤ s.B e * s.q) ∧ (∀ j v, |s.f j v| ≤ s.u) ∧ ∀ j < s.C + 1, s.edge j ≤ s.top

/-- Test of `m`. -/
def Setup.Tests (c : Gate) (x : Recap Z) (e : Bool) : Prop :=
  ∀ v, ((s.b * |x.flow e v| + s.a * x.gross e v : ℤ) : ℚ) / (s.b * s.q) +
    (c.l + curb (c.a * s.top) * c.θ ^ 2 * ((1 + s.ρ) ^ 2 * (x.sq e v / (s.q:ℚ) ^ 2))) / c.θ ≤ c.m

/-- Test of a linear function. -/
def Setup.Drops (c : Gate) (x : Recap Z) (f : Fin Z → ℤ) : Prop :=
  (∀ v, f v ≤ 0) ∨ ((∑ v, x.mass v * (s.b * f v + s.a * |f v|) : ℤ) : ℚ) / (s.b * s.u) +
    (c.l + curb (c.a * s.top) * c.θ ^ 2 * ((1 + s.ρ) ^ 2 * ((∑ v, x.wide v * f v ^ 2 : ℤ) / (s.u:ℚ) ^ 2))) / c.θ ≤ 0

/-- The ranges. -/
def Setup.Holds (m : ℚ) (c : Knob) (x y : Recap Z) (e : Bool) (cy : ℕ → ℤ) : Prop :=
  c.θ * (y.crest s.a s.b e / (s.b * s.q)) + 2 * s.B e * m *
    ((1 + s.ρ) ^ 2 * ∑ j ∈ range (s.C + 1), pull 1 c.θ c.a₂ c.κ (s.edge j) * cy j) ≤ c.Λ ∧
  pull 1 c.θ c.a₂ c.κ s.top * ((1 + s.ρ) ^ 4 * ((∑ v, y.wide v * x.sq e v : ℤ) / (s.q:ℚ) ^ 2)) ≤ c.s

/-- Upper confidence bound. -/
def Setup.lid (c : Knob) (x y : Recap Z) (e : Bool) (hx hy : ℕ → ℤ) : ℚ :=
  ((∑ v, y.mass v * ((s.b:ℤ) ^ 2 * x.flow e v + x.err s.a s.b e v) : ℤ) : ℚ) / ((s.b:ℚ) ^ 2 * s.q) +
    ((∑ j ∈ range (s.C + 1), push 1 c.θ c.ζ c.a₁ (s.edge j) * hx j +
      ∑ j ∈ range (s.C + 1), pull 1 c.θ c.a₂ c.κ (s.edge j) * hy j) / ((s.b:ℚ) ^ 2 * s.q) ^ 2 + c.l) / c.θ

/-- Upper bound for a pair of groups. -/
def Setup.cap (D : Fin K → Bool → Shelf Z) (y : Fin K → Part → Recap Z) (e : Bool) (g h : Fin K) : ℚ :=
  s.lid (s.P e g h) (y g (sideA g h)) (y h (sideB g h)) e
    (fun j => blaze ((s.b:ℤ) ^ 2) ((y h (sideB g h)).flow e) ((y h (sideB g h)).err s.a s.b e) (batch (D g) (sideA g h) j))
    fun j => blaze ((s.b:ℤ) ^ 2) ((y g (sideA g h)).flow e) ((y g (sideA g h)).err s.a s.b e) (batch (D h) (sideB g h) j)

/-- The whole check in terms of the summaries `y`. -/
def Setup.Passes (D : Fin K → Bool → Shelf Z) (y : Fin K → Part → Recap Z) (r : ℚ) (L : Fin K → Fin K → ℚ)
    (d : Fin K → ℚ) : Prop :=
  s.Sane ∧ (0 ≤ r ∧ r ≤ 1) ∧ (∀ i, 0 ≤ d i) ∧ (∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + s.ρ) * burden x ≤ s.edge j) ∧
  (∀ e g, s.Tests (s.G e g) (y g .whole) e) ∧ (∀ j g, s.Drops (s.H j g) (y g .whole) (s.f j)) ∧
  (∀ e g h, g ≤ h → s.Holds (s.G e g).m (s.P e g h) (y g (sideA g h)) (y h (sideB g h)) e
    fun j => bulky (batch (D h) (sideB g h) j)) ∧
  ∀ g h, g ≤ h → (if g = h then 4 else 1) * ((1 - r) * s.cap D y false g h + r * s.cap D y true g h) ≤
    -∑ i, d i * L g i * L h i

/-- The summary of a part of the sample. -/
def Setup.sum (D : Fin K → Bool → Shelf Z) (g : Fin K) (p : Part) : Recap Z :=
  recap s.κ (amount s.C (fun _ => 1) (batch (D g) p)) (amount s.C id (batch (D g) p))

/-! ### Wrong weights -/

section near
variable {V : Type*} [Fintype V] {ρ : ℝ}

/-- `d` is off from `w` by the share `ρ` at most. -/
def Near (ρ : ℝ) (w d : V → ℝ) : Prop := ∀ v, |w v - d v| ≤ ρ * w v

omit [Fintype V] in
lemma Near.le {w d : V → ℝ} (h : Near ρ w d) (v : V) : d v ≤ (1 + ρ) * w v := by
  have := (abs_le.mp (h v)).1; linarith

lemma Near.heft {w d : V → ℝ} (h : Near ρ w d) : ∑ v, d v ≤ (1 + ρ) * ∑ v, w v := by
  rw [mul_sum]; exact sum_le_sum fun v _ => h.le v

omit [Fintype V] in
lemma Near.sum {A : Type*} [Fintype A] {w d : A → V → ℝ} (h : ∀ i, Near ρ (w i) (d i)) :
    Near ρ (fun v => ∑ i, w i v) fun v => ∑ i, d i v := fun v => by
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i v)

lemma Near.dot {w d : V → ℝ} (h : Near ρ w d) (f : V → ℝ) : |∑ v, d v * f v - ∑ v, w v * f v| ≤ ρ * ∑ v, w v * |f v| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [← sub_mul, abs_mul, abs_sub_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h v) (abs_nonneg _)

/-- The sum against a function that is itself known up to an error. -/
lemma Near.twice {w d : V → ℝ} (h : Near ρ w d) (d0 : ∀ v, 0 ≤ d v) {f F G : V → ℝ} (hf : ∀ v, |f v - F v| ≤ ρ * G v) :
    |∑ v, d v * f v - ∑ v, w v * F v| ≤ ∑ v, w v * (ρ * (|F v| + (1 + ρ) * G v)) := by
  have e : ∑ v, d v * f v - ∑ v, w v * F v = (∑ v, d v * F v - ∑ v, w v * F v) + ∑ v, d v * (f v - F v) := by
    simp only [mul_sub, sum_sub_distrib]; ring
  have h1 := h.dot F
  have h2 : |∑ v, d v * (f v - F v)| ≤ ∑ v, (1 + ρ) * w v * (ρ * G v) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (d0 v)]
    have := mul_le_mul_of_nonneg_left (hf v) (d0 v)
    exact this.trans (mul_le_mul_of_nonneg_right (h.le v) ((abs_nonneg _).trans (hf v)))
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

/-- Square of a sum over a household. -/
lemma Near.square {w d : V → ℝ} (h : Near ρ w d) (d0 : ∀ v, 0 ≤ d v) (f : V → ℝ) :
    (∑ v, d v * f v) ^ 2 ≤ (1 + ρ) ^ 2 * ((∑ v, w v) * ∑ v, w v * f v ^ 2) := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun v => √(d v)) fun v => √(d v) * f v
  have e1 : ∀ v, √(d v) * (√(d v) * f v) = d v * f v := fun v => by rw [← mul_assoc, Real.mul_self_sqrt (d0 v)]
  simp only [e1, mul_pow, Real.sq_sqrt (d0 _)] at c
  have h1 := h.heft
  have h2 : ∑ v, d v * f v ^ 2 ≤ (1 + ρ) * ∑ v, w v * f v ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun v _ => by have := mul_le_mul_of_nonneg_right (h.le v) (sq_nonneg (f v)); linarith
  refine c.trans ((mul_le_mul h1 h2 (sum_nonneg fun v _ => mul_nonneg (d0 v) (sq_nonneg _)) ?_).trans (le_of_eq (by ring)))
  exact (sum_nonneg fun v _ => d0 v).trans h1

end near

/-! ### The program accepts only good samples -/

section sound
variable {s} {Ω : Type*} {n : Fin K → Bool → ℕ} {D : Fin K → Bool → Shelf Z} {d : Ω → Fin Z → ℝ} {X : People n → Ω}
  {y : People n → Pack Z}

/-- The pair functions and the linear functions as real functions. -/
noncomputable def Setup.k (s : Setup K J Z) (e : Bool) (u v : Fin Z) : ℝ := s.κ e u v / s.q
noncomputable def Setup.h (s : Setup K J Z) (j : Fin J) (v : Fin Z) : ℝ := s.f j v / s.u

variable (hL : ∀ g c, Covers s.C (D g c) fun i => y ⟨g, c, i⟩)

include hL in
lemma mass_sum (g : Fin K) (p : Part) (v : Fin Z) : (((s.sum D g p).mass v : ℤ) : ℝ) = ∑ i, (stamp (y (seat n g p i)) v : ℝ) := by
  rw [cover_sum hL g p fun x => (stamp x v : ℝ)]
  simp only [Setup.sum, recap, amount, Nat.cast_one, one_mul]
  rw [Int.cast_sum]
  exact sum_congr rfl fun j _ => by rw [Int.cast_list_sum, List.map_map]; rfl

include hL in
lemma wide_sum (g : Fin K) (p : Part) (v : Fin Z) :
    (((s.sum D g p).wide v : ℤ) : ℝ) = ∑ i, (burden (y (seat n g p i)) : ℝ) * stamp (y (seat n g p i)) v := by
  rw [cover_sum hL g p fun x => (burden x : ℝ) * stamp x v]
  simp only [Setup.sum, recap, amount, id]
  rw [Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun x _ => by simp

lemma flow_eq (g : Fin K) (p : Part) (e : Bool) (v : Fin Z) :
    (((s.sum D g p).flow e v : ℤ) : ℝ) / s.q = ∑ u, ((s.sum D g p).mass u : ℝ) * s.k e u v := by
  simp only [Setup.sum, recap, Setup.k]; push_cast; rw [sum_div]; exact sum_congr rfl fun u _ => by ring

lemma gross_eq (g : Fin K) (p : Part) (e : Bool) (v : Fin Z) :
    (((s.sum D g p).gross e v : ℤ) : ℝ) / s.q = ∑ u, ((s.sum D g p).mass u : ℝ) * |s.k e u v| := by
  simp only [Setup.sum, recap, Setup.k]; push_cast; rw [sum_div]
  exact sum_congr rfl fun u _ => by rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ s.q)]; ring

lemma sq_eq (g : Fin K) (p : Part) (e : Bool) (v : Fin Z) :
    (((s.sum D g p).sq e v : ℤ) : ℝ) / (s.q:ℝ) ^ 2 = ∑ u, ((s.sum D g p).wide u : ℝ) * s.k e u v ^ 2 := by
  simp only [Setup.sum, recap, Setup.k]; push_cast; rw [sum_div]; exact sum_congr rfl fun u _ => by ring

/-- The error table as a real function. -/
lemma err_eq (hs : s.Sane) (x : Recap Z) (e : Bool) (v : Fin Z) : ((x.err s.a s.b e v : ℤ) : ℝ) / ((s.b:ℝ) ^ 2 * s.q) =
    s.ρ * (|(x.flow e v : ℝ) / s.q| + (1 + s.ρ) * (x.gross e v / s.q)) := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  rw [abs_div, abs_of_pos hq, Recap.err, Setup.ρ]; push_cast; field_simp; ring

variable (d0 : ∀ x v, 0 ≤ d x v) (near : ∀ i, Near (s.ρ : ℝ) (fun v => (stamp (y i) v : ℝ)) (d (X i)))

include hL near in
lemma total_near (g : Fin K) (p : Part) :
    Near (s.ρ : ℝ) (fun v => ((s.sum D g p).mass v : ℝ)) fun v => ∑ i, d (X (seat n g p i)) v := by
  have := Near.sum fun i => near (seat n g p i)
  simpa only [← mass_sum hL] using this

lemma facing_total (k : Fin Z → Fin Z → ℝ) (g : Fin K) (p : Part) (v : Fin Z) :
    ∑ i, facing k d v (X (seat n g p i)) = ∑ u, (∑ i, d (X (seat n g p i)) u) * k u v := by
  simp only [facing, sum_mul]; exact sum_comm

include hL near in
/-- The sum against a kind. -/
lemma facing_near (g : Fin K) (p : Part) (e : Bool) (v : Fin Z) :
    |∑ i, facing (s.k e) d v (X (seat n g p i)) - (s.sum D g p).flow e v / s.q| ≤ s.ρ * ((s.sum D g p).gross e v / s.q) := by
  rw [facing_total, flow_eq, gross_eq]
  exact (total_near hL near g p).dot fun u => s.k e u v

include hL near in
lemma facing_crest (hs : s.Sane) (g : Fin K) (p : Part) (e : Bool) (v : Fin Z) :
    |∑ i, facing (s.k e) d v (X (seat n g p i))| ≤
      ((s.b * |(s.sum D g p).flow e v| + s.a * (s.sum D g p).gross e v : ℤ) : ℝ) / (s.b * s.q) := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have h := facing_near hL near g p e v
  have t := abs_sub_abs_le_abs_sub (∑ i, facing (s.k e) d v (X (seat n g p i))) ((s.sum D g p).flow e v / s.q)
  have r : ((s.b * |(s.sum D g p).flow e v| + s.a * (s.sum D g p).gross e v : ℤ) : ℝ) / (s.b * s.q) =
      |((s.sum D g p).flow e v : ℝ) / s.q| + s.ρ * ((s.sum D g p).gross e v / s.q) := by
    rw [abs_div, abs_of_pos hq, Setup.ρ]; push_cast; field_simp
  rw [r]; linarith

lemma ρ_nonneg : (0:ℝ) ≤ s.ρ := by rw [Setup.ρ]; push_cast; positivity

include near d0 in
/-- Squared sums of one household. -/
lemma own_square (i : People n) (f : Fin Z → ℝ) : (∑ v, d (X i) v * f v) ^ 2 ≤
    (1 + (s.ρ:ℝ)) ^ 2 * (burden (y i) * ∑ v, (stamp (y i) v : ℝ) * f v ^ 2) := by
  have := (near i).square (d0 _) f
  rwa [← burden_eq] at this

include hL in
lemma wide_total (g : Fin K) (p : Part) (f : Fin Z → ℝ) :
    ∑ i, (burden (y (seat n g p i)) * ∑ v, (stamp (y (seat n g p i)) v : ℝ) * f v) = ∑ v, ((s.sum D g p).wide v : ℝ) * f v := by
  simp only [wide_sum hL, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring

include hL near d0 in
lemma squares_near (g : Fin K) (p : Part) (f : Fin Z → ℝ) : ∑ i, (∑ v, d (X (seat n g p i)) v * f v) ^ 2 ≤
    (1 + (s.ρ:ℝ)) ^ 2 * ∑ v, ((s.sum D g p).wide v : ℝ) * f v ^ 2 := by
  rw [← wide_total hL, mul_sum]
  exact sum_le_sum fun i _ => own_square d0 near _ f

lemma meeting_total (k : Fin Z → Fin Z → ℝ) (g : Fin K) (p : Part) (z : Ω) :
    ∑ i, meeting k d (X (seat n g p i)) z = ∑ v, d z v * ∑ i, facing k d v (X (seat n g p i)) := by
  simp only [meeting, mul_sum]; exact sum_comm

lemma meeting_symm {k : Fin Z → Fin Z → ℝ} (hk : ∀ u v, k u v = k v u) (x z : Ω) : meeting k d x z = meeting k d z x := by
  simp only [meeting, facing, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hk]; ring

include hL near d0 in
lemma meeting_squares (g h : Fin K) (p p' : Part) (e : Bool) :
    ∑ i, ∑ j, meeting (s.k e) d (X (seat n g p i)) (X (seat n h p' j)) ^ 2 ≤ (1 + (s.ρ:ℝ)) ^ 4 *
      ((∑ v, ((s.sum D h p').wide v : ℝ) * (s.sum D g p).sq e v) / (s.q:ℝ) ^ 2) := by
  rw [sum_comm]
  have one : ∀ j, ∑ i, meeting (s.k e) d (X (seat n g p i)) (X (seat n h p' j)) ^ 2 ≤
      (1 + (s.ρ:ℝ)) ^ 4 * (burden (y (seat n h p' j)) *
        ∑ v, (stamp (y (seat n h p' j)) v : ℝ) * ((s.sum D g p).sq e v / (s.q:ℝ) ^ 2)) := fun j => by
    have a1 : ∀ i, meeting (s.k e) d (X (seat n g p i)) (X (seat n h p' j)) ^ 2 ≤ (1 + (s.ρ:ℝ)) ^ 2 *
        (burden (y (seat n h p' j)) * ∑ v, (stamp (y (seat n h p' j)) v : ℝ) * facing (s.k e) d v (X (seat n g p i)) ^ 2) :=
      fun i => own_square d0 near (seat n h p' j) fun v => facing (s.k e) d v (X (seat n g p i))
    refine (sum_le_sum fun i _ => a1 i).trans ?_
    rw [← mul_sum, ← mul_sum, sum_comm]
    simp only [← mul_sum]
    have a2 : ∀ v, ∑ i, facing (s.k e) d v (X (seat n g p i)) ^ 2 ≤
        (1 + (s.ρ:ℝ)) ^ 2 * ((s.sum D g p).sq e v / (s.q:ℝ) ^ 2) := fun v => by
      rw [sq_eq]; exact squares_near hL d0 near g p fun u => s.k e u v
    have r0 := ρ_nonneg (s := s)
    calc _ ≤ (1 + (s.ρ:ℝ)) ^ 2 * (burden (y (seat n h p' j)) * ∑ v, (stamp (y (seat n h p' j)) v : ℝ) *
          ((1 + (s.ρ:ℝ)) ^ 2 * ((s.sum D g p).sq e v / (s.q:ℝ) ^ 2))) := by
            gcongr with v
            · exact_mod_cast stamp_nonneg _ v
            · exact a2 v
      _ = _ := by
        have : ∑ v, (stamp (y (seat n h p' j)) v : ℝ) * ((1 + (s.ρ:ℝ)) ^ 2 * ((s.sum D g p).sq e v / (s.q:ℝ) ^ 2)) =
            (1 + (s.ρ:ℝ)) ^ 2 * ∑ v, (stamp (y (seat n h p' j)) v : ℝ) * ((s.sum D g p).sq e v / (s.q:ℝ) ^ 2) := by
          rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
        rw [this]; ring
  refine (sum_le_sum fun j _ => one j).trans (le_of_eq ?_)
  rw [← mul_sum, wide_total hL, sum_div]
  congr 1; exact sum_congr rfl fun v _ => by ring

include hL near d0 in
/-- The sum over one side against a household of the other. -/
lemma meeting_near (hs : s.Sane) (g : Fin K) (p : Part) (e : Bool) (i : People n) :
    (∑ j, meeting (s.k e) d (X (seat n g p j)) (X i)) ^ 2 ≤
      (((s.b:ℤ) ^ 2 : ℤ) * |∑ v, (stamp (y i) v : ℝ) * (s.sum D g p).flow e v| +
        ∑ v, (stamp (y i) v : ℝ) * (s.sum D g p).err s.a s.b e v) ^ 2 / ((s.b:ℝ) ^ 2 * s.q) ^ 2 := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have h := (near i).twice (d0 _) fun v => facing_near hL near g p e v
  rw [meeting_total, ← div_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have t := abs_sub_abs_le_abs_sub (∑ v, d (X i) v * ∑ j, facing (s.k e) d v (X (seat n g p j)))
    (∑ v, (stamp (y i) v : ℝ) * ((s.sum D g p).flow e v / s.q))
  simp only [← err_eq hs] at h
  have e1 : |∑ v, (stamp (y i) v : ℝ) * ((s.sum D g p).flow e v / s.q)| =
      ((s.b:ℤ) ^ 2 : ℤ) * |∑ v, (stamp (y i) v : ℝ) * (s.sum D g p).flow e v| / ((s.b:ℝ) ^ 2 * s.q) := by
    have : ∑ v, (stamp (y i) v : ℝ) * ((s.sum D g p).flow e v / s.q) =
        (∑ v, (stamp (y i) v : ℝ) * (s.sum D g p).flow e v) / s.q := by
      rw [sum_div]; exact sum_congr rfl fun v _ => by ring
    rw [this, abs_div, abs_of_pos hq]; push_cast; field_simp
  have e2 : ∑ v, (stamp (y i) v : ℝ) * ((s.sum D g p).err s.a s.b e v / ((s.b:ℝ) ^ 2 * s.q)) =
      (∑ v, (stamp (y i) v : ℝ) * (s.sum D g p).err s.a s.b e v) / ((s.b:ℝ) ^ 2 * s.q) := by
    rw [sum_div]; exact sum_congr rfl fun v _ => by ring
  rw [e2] at h
  rw [add_div, ← e1]; linarith

include hL near d0 in
lemma meeting_sum (hs : s.Sane) (g h : Fin K) (p p' : Part) (e : Bool) :
    ∑ i, ∑ j, meeting (s.k e) d (X (seat n g p i)) (X (seat n h p' j)) ≤
      (∑ v, ((s.sum D h p').mass v : ℝ) * ((s.b:ℝ) ^ 2 * (s.sum D g p).flow e v + (s.sum D g p).err s.a s.b e v)) /
        ((s.b:ℝ) ^ 2 * s.q) := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have t := (total_near hL near h p').twice (fun v => sum_nonneg fun i _ => d0 _ v) fun v => facing_near hL near g p e v
  simp only [← err_eq hs] at t
  rw [sum_comm]
  simp only [meeting_total]
  have e1 : ∑ j, ∑ v, d (X (seat n h p' j)) v * ∑ i, facing (s.k e) d v (X (seat n g p i)) =
      ∑ v, (∑ j, d (X (seat n h p' j)) v) * ∑ i, facing (s.k e) d v (X (seat n g p i)) := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [sum_mul]
  have e2 : (∑ v, ((s.sum D h p').mass v : ℝ) * ((s.b:ℝ) ^ 2 * (s.sum D g p).flow e v + (s.sum D g p).err s.a s.b e v)) /
      ((s.b:ℝ) ^ 2 * s.q) = ∑ v, ((s.sum D h p').mass v : ℝ) * ((s.sum D g p).flow e v / s.q) +
        ∑ v, ((s.sum D h p').mass v : ℝ) * ((s.sum D g p).err s.a s.b e v / ((s.b:ℝ) ^ 2 * s.q)) := by
    rw [sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by field_simp
  rw [e1, e2]
  linarith [(abs_le.mp t).2]

lemma pull_one (θ a₂ κ x : ℚ) : ((pull 1 θ a₂ κ x : ℚ) : ℝ) = pull (1:ℝ) θ a₂ κ x := by
  simp only [pull]; push_cast [curb_cast]; rfl

lemma push_one (θ ζ a₁ x : ℚ) : ((push 1 θ ζ a₁ x : ℚ) : ℝ) = push (1:ℝ) θ ζ a₁ x := by
  simp only [push]; push_cast [curb_cast]; rfl

lemma pull_mono {c : Knob} {top x x' : ℝ} (h : 0 ≤ (c.a₂:ℝ)) (h1 : (c.a₂:ℝ) * top < 1) (hκ : (c.κ:ℝ) < 1) (x0 : 0 ≤ x)
    (hx : x ≤ x') (ht : x' ≤ top) : pull (1:ℝ) c.θ c.a₂ c.κ x ≤ pull (1:ℝ) c.θ c.a₂ c.κ x' := by
  have := curb_mono (mul_nonneg h x0) (mul_le_mul_of_nonneg_left hx h) ((mul_le_mul_of_nonneg_left ht h).trans_lt h1)
  have : 0 < 1 - (c.κ:ℝ) := by linarith
  simp only [pull]; gcongr

lemma push_mono {c : Knob} {top x x' : ℝ} (h : 0 ≤ (c.a₁:ℝ)) (h1 : (c.a₁:ℝ) * top < 1) (hζ : 0 < (c.ζ:ℝ)) (x0 : 0 ≤ x)
    (hx : x ≤ x') (ht : x' ≤ top) : push (1:ℝ) c.θ c.ζ c.a₁ x ≤ push (1:ℝ) c.θ c.ζ c.a₁ x' := by
  have := curb_mono (mul_nonneg h x0) (mul_le_mul_of_nonneg_left hx h) ((mul_le_mul_of_nonneg_left ht h).trans_lt h1)
  simp only [push]; gcongr

lemma pull_nonneg {c : Knob} {top x : ℝ} (h : 0 ≤ (c.a₂:ℝ)) (h1 : (c.a₂:ℝ) * top < 1) (hκ : (c.κ:ℝ) < 1) (x0 : 0 ≤ x)
    (ht : x ≤ top) : 0 ≤ pull (1:ℝ) c.θ c.a₂ c.κ x := by
  have := curb_ge (mul_nonneg h x0) ((mul_le_mul_of_nonneg_left ht h).trans_lt h1)
  have : 0 < 1 - (c.κ:ℝ) := by linarith
  have : 0 ≤ curb ((c.a₂:ℝ) * x) := by linarith
  simp only [pull]; positivity

include hL near d0 in
/-- A factor that grows with the weight of the household is at most its value at the edge of the class. -/
lemma class_le {top : ℝ} (edge_top : ∀ j < s.C + 1, (s.edge j : ℝ) ≤ top)
    (filed : ∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + (s.ρ:ℝ)) * burden x ≤ s.edge j) (g : Fin K) (p : Part) {φ : ℝ → ℝ}
    (φ0 : ∀ x, 0 ≤ x → x ≤ top → 0 ≤ φ x) (mono : ∀ x x', 0 ≤ x → x ≤ x' → x' ≤ top → φ x ≤ φ x') {f : Pack Z → ℝ}
    (f0 : ∀ x, 0 ≤ f x) {a : People n → ℝ} (a0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ f (y i)) :
    ∑ i, φ (heftOf d (X (seat n g p i))) * a (seat n g p i) ≤
      ∑ j ∈ range (s.C + 1), φ (s.edge j) * ((batch (D g) p j).map f).sum := by
  have r0 := ρ_nonneg (s := s)
  have inTop : ∀ i, (1 + (s.ρ:ℝ)) * burden (y (seat n g p i)) ≤ top := fun i => by
    have : ∀ i' : People n, (1 + (s.ρ:ℝ)) * burden (y i') ≤ top := fun ⟨g', o, i'⟩ => by
      have m1 : y ⟨g', o, i'⟩ ∈ ∑ j ∈ range (s.C + 1), (D g' o j : Multiset (Pack Z)) := by
        rw [← hL g' o]; exact Multiset.mem_map_of_mem _ (mem_univ_val i')
      obtain ⟨j', hj', hm⟩ := Multiset.mem_sum.mp m1
      exact (filed g' o j' (mem_range.mp hj') _ (Multiset.mem_coe.mp hm)).trans (edge_top j' (mem_range.mp hj'))
    exact this _
  have cl := cover_le hL g p (φ := fun x => if (1 + (s.ρ:ℝ)) * burden x ≤ top then φ ((1 + (s.ρ:ℝ)) * burden x) else 0)
    (w := fun j => φ (s.edge j)) f0 fun o j hj x hx => by
      have f1 := filed g o j hj x hx
      rw [ite_eq_left (f1.trans (edge_top j hj))]
      exact mono _ _ (by positivity) f1 (edge_top j hj)
  refine le_trans (sum_le_sum fun i _ => ?_) cl
  rw [ite_eq_left (inTop i)]
  have h1 : heftOf d (X (seat n g p i)) ≤ (1 + (s.ρ:ℝ)) * burden (y (seat n g p i)) := by
    rw [burden_eq]; exact (near _).heft
  exact mul_le_mul (mono _ _ (sum_nonneg fun v _ => d0 _ v) h1 (inTop i)) (ha _) (a0 _) (φ0 _ (by positivity) (inTop i))

include hL near d0 in
/-- The squares of one side, by classes. -/
lemma side_le (hs : s.Sane) (filed : ∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + (s.ρ:ℝ)) * burden x ≤ s.edge j) (e : Bool)
    (g' h' : Fin K) (p p' : Part) (φ : ℝ → ℝ) (φ0 : ∀ x : ℝ, 0 ≤ x → x ≤ s.top → 0 ≤ φ x)
    (mono : ∀ x x' : ℝ, 0 ≤ x → x ≤ x' → x' ≤ s.top → φ x ≤ φ x') :
    ∑ i, φ (heftOf d (X (seat n g' p i))) * (∑ j, meeting (s.k e) d (X (seat n h' p' j)) (X (seat n g' p i))) ^ 2 ≤
      (∑ j ∈ range (s.C + 1), φ (s.edge j) * blaze ((s.b:ℤ) ^ 2) ((s.sum D h' p').flow e)
        ((s.sum D h' p').err s.a s.b e) (batch (D g') p j)) / ((s.b:ℝ) ^ 2 * s.q) ^ 2 := by
  have edge_top : ∀ j < s.C + 1, (s.edge j : ℝ) ≤ s.top := fun j hj => by exact_mod_cast hs.2.2.2.2.2.2 j hj
  have cl := class_le hL d0 near edge_top filed g' p (X := X) φ0 mono
    (f := fun x => (((s.b:ℤ) ^ 2 : ℤ) * |∑ v, (stamp x v : ℝ) * (s.sum D h' p').flow e v| +
      ∑ v, (stamp x v : ℝ) * (s.sum D h' p').err s.a s.b e v) ^ 2 * (1 / ((s.b:ℝ) ^ 2 * s.q) ^ 2))
    (fun x => by positivity) (a := fun i => (∑ j, meeting (s.k e) d (X (seat n h' p' j)) (X i)) ^ 2) (fun i => sq_nonneg _)
    fun i => (meeting_near hL d0 near hs h' p' e i).trans (le_of_eq (div_eq_mul_one_div _ _))
  refine cl.trans (le_of_eq ?_)
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [List.sum_map_mul_right, blaze_cast]; ring

include hL near d0 in
/-- The bound of the program is at least the bound of the theorem. -/
lemma ceil_le (hs : s.Sane) (filed : ∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + (s.ρ:ℝ)) * burden x ≤ s.edge j) {e : Bool}
    {g h : Fin K} (hT : Fitted (s.G e g).m s.top 1 1 (s.P e g h).θ (s.P e g h).ζ (s.P e g h).a₁ (s.P e g h).a₂ (s.P e g h).κ
      (s.P e g h).s (s.P e g h).Λ) : ceil d X (s.k e) (s.P e g h) g h ≤ ((s.cap D (s.sum D) e g h : ℚ) : ℝ) := by
  have ksym : ∀ e u v, s.k e u v = s.k e v u := fun e u v => by simp only [Setup.k]; rw [hs.2.2.2.1]
  have hT' := hT.cast
  push_cast at hT'
  set c := s.P e g h
  have hθ : (0:ℝ) < c.θ := hT'.θ_pos
  have m1 := meeting_sum hL d0 near hs g h (sideA g h) (sideB g h) e (X := X)
  have gen := side_le hL d0 near hs filed e (X := X)
  have u1 := gen g h (sideA g h) (sideB g h) (push (1:ℝ) c.θ c.ζ c.a₁)
    (fun x x0 xt => by
      have := curb_ge (mul_nonneg hT'.a₁_nonneg x0) ((mul_le_mul_of_nonneg_left xt hT'.a₁_nonneg).trans_lt hT'.a₁_lt)
      have : 0 ≤ curb ((c.a₁:ℝ) * x) := by linarith
      have := hT'.ζ_pos
      simp only [push]; positivity)
    fun x x' x0 xx xt => push_mono hT'.a₁_nonneg hT'.a₁_lt hT'.ζ_pos x0 xx xt
  have u2 := gen h g (sideB g h) (sideA g h) (pull (1:ℝ) c.θ c.a₂ c.κ)
    (fun x x0 xt => pull_nonneg hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt x0 xt)
    fun x x' x0 xx xt => pull_mono hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt x0 xx xt
  have swap : ∀ x : Ω, ∑ j, meeting (s.k e) d (X (seat n h (sideB g h) j)) x =
      ∑ j, meeting (s.k e) d x (X (seat n h (sideB g h) j)) := fun x =>
    sum_congr rfl fun j _ => meeting_symm (ksym e) _ _
  simp only [swap] at u1
  have lf : ((s.cap D (s.sum D) e g h : ℚ) : ℝ) =
      (∑ v, ((s.sum D h (sideB g h)).mass v : ℝ) * ((s.b:ℝ) ^ 2 * (s.sum D g (sideA g h)).flow e v +
          (s.sum D g (sideA g h)).err s.a s.b e v)) / ((s.b:ℝ) ^ 2 * s.q) +
        ((∑ j ∈ range (s.C + 1), push (1:ℝ) c.θ c.ζ c.a₁ (s.edge j) * blaze ((s.b:ℤ) ^ 2) ((s.sum D h (sideB g h)).flow e)
            ((s.sum D h (sideB g h)).err s.a s.b e) (batch (D g) (sideA g h) j) +
          ∑ j ∈ range (s.C + 1), pull (1:ℝ) c.θ c.a₂ c.κ (s.edge j) * blaze ((s.b:ℤ) ^ 2) ((s.sum D g (sideA g h)).flow e)
            ((s.sum D g (sideA g h)).err s.a s.b e) (batch (D h) (sideB g h) j)) / ((s.b:ℝ) ^ 2 * s.q) ^ 2 + c.l) / c.θ := by
    rw [Setup.cap, Setup.lid]; push_cast [push_one, pull_one]; rfl
  rw [lf, ceil, div_le_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne', drawGauge]
  simp only [sum_neg_distrib, neg_sq, mul_neg]
  have m2 := mul_le_mul_of_nonneg_right m1 hθ.le
  rw [add_div]
  have v2 : ∑ j, lure d c (X (seat n h (sideB g h) j)) *
      (∑ i, meeting (s.k e) d (X (seat n g (sideA g h) i)) (X (seat n h (sideB g h) j))) ^ 2 ≤ _ := u2
  linarith

include hL near d0 in
/-- **A sample that the program accepts passes the check for the true weights.** -/
theorem passes_sound (htop : ∀ x, heftOf d x ≤ s.top) {δ : ℚ} (hP : Keeps s.top s.B s.P s.G s.H δ) {r : ℚ}
    {L : Fin K → Fin K → ℚ} {t : Fin K → ℚ} (h : s.Passes D (s.sum D) r L t) :
    Grants d X s.k s.B s.h s.top s.P s.G s.H r L t := by
  obtain ⟨hs, hr, ht, hf, h1, h2, h3, h4⟩ := h
  obtain ⟨hT, hG, hH, -⟩ := hP
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hs.2.2.1
  have ksym : ∀ e u v, s.k e u v = s.k e v u := fun e u v => by simp only [Setup.k]; rw [hs.2.2.2.1]
  have edge_top : ∀ j < s.C + 1, (s.edge j : ℝ) ≤ s.top := fun j hj => by exact_mod_cast hs.2.2.2.2.2.2 j hj
  have r0 := ρ_nonneg (s := s)
  have heft0 : ∀ x : Ω, 0 ≤ heftOf d x := fun x => sum_nonneg fun v _ => d0 x v
  have heftle : ∀ i, heftOf d (X i) ≤ (1 + (s.ρ:ℝ)) * burden (y i) := fun i => by
    rw [burden_eq]; exact (near i).heft
  have filed : ∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + (s.ρ:ℝ)) * burden x ≤ s.edge j := fun g c j hj x hx => by
    exact_mod_cast hf g c j hj x hx
  have gate0 : ∀ c : Gate, 0 ≤ c.a → c.a * s.top < 1 → ∀ g : Fin K, ∀ x : ℝ, 0 ≤ x → 0 ≤ curb ((c.a:ℝ) * s.top) * (c.θ:ℝ) ^ 2 ∨
      (∀ g : Fin K, ∀ i : Crew n g .whole, False) := fun c c1 c2 g x _ => by
    by_cases hne : ∃ g : Fin K, Nonempty (Crew n g .whole)
    · obtain ⟨g, ⟨i⟩⟩ := hne
      have t0 : (0:ℝ) ≤ s.top := (heft0 (X (seat n g .whole i))).trans (htop _)
      have := curb_ge (mul_nonneg (by exact_mod_cast c1 : (0:ℝ) ≤ c.a) t0) (by exact_mod_cast c2)
      left; have : 0 ≤ curb ((c.a:ℝ) * s.top) := by linarith
      positivity
    · right; intro g i; exact hne ⟨g, ⟨i⟩⟩
  -- a test with a bound for the squares
  have test : ∀ (c : Gate) (g : Fin K) (S S' : ℝ), 0 < c.θ → 0 ≤ c.a → c.a * s.top < 1 → S ≤ S' →
      ((∀ i : Crew n g .whole, False) → S = 0 ∧ S' = 0) →
      (c.l + curb ((c.a:ℝ) * s.top) * (c.θ:ℝ) ^ 2 * S) / c.θ ≤ (c.l + curb ((c.a:ℝ) * s.top) * (c.θ:ℝ) ^ 2 * S') / c.θ := by
    intro c g S S' c0 c1 c2 hS hz
    have hθ : (0:ℝ) < c.θ := by exact_mod_cast c0
    rcases gate0 c c1 c2 g 0 le_rfl with h | h
    · refine div_le_div_of_nonneg_right ?_ hθ.le
      have := mul_le_mul_of_nonneg_left hS h; linarith
    · obtain ⟨e1, e2⟩ := hz (h g); rw [e1, e2]
  have wide0 : ∀ g, (∀ i : Crew n g .whole, False) → ∀ v, ((s.sum D g .whole).wide v : ℝ) = 0 := fun g h v => by
    rw [wide_sum hL]; exact sum_eq_zero fun i _ => (h i).elim
  refine ⟨hr, ht, fun e g v => ?_, fun j g => ?_, fun e g h hgh => ?_, fun g h hgh => ?_⟩
  · obtain ⟨-, g2, g3, g4, -⟩ := hG e g
    have a0 := (Rat.cast_le (K := ℝ)).mpr (h1 e g v)
    push_cast [curb_cast] at a0
    have a1 := facing_crest hL near hs g .whole e v
    push_cast at a1
    have a2 := squares_near hL d0 near g .whole fun u => s.k e u v
    rw [← sq_eq] at a2
    refine le_trans (add_le_add a1 (test (s.G e g) g _ _ g2 g3 g4 a2 fun he => ⟨sum_eq_zero fun i _ => (he i).elim, ?_⟩)) a0
    rw [sq_eq]; simp [wide0 g he]
  · rcases h2 j g with a0 | a0
    · left; intro v
      have : (s.f j v : ℝ) ≤ 0 := by exact_mod_cast a0 v
      exact div_nonpos_of_nonpos_of_nonneg this hu.le
    · right
      obtain ⟨g2, g3, g4, -⟩ := hH j g
      have a0 := (Rat.cast_le (K := ℝ)).mpr a0
      push_cast [curb_cast] at a0
      have a2 := squares_near hL d0 near g .whole (s.h j)
      have e2 : ∑ v, ((s.sum D g .whole).wide v : ℝ) * s.h j v ^ 2 =
          (∑ v, ((s.sum D g .whole).wide v : ℝ) * (s.f j v : ℝ) ^ 2) / (s.u:ℝ) ^ 2 := by
        rw [sum_div]; exact sum_congr rfl fun v _ => by rw [Setup.h]; ring
      rw [e2] at a2
      have a1 := (abs_le.mp ((total_near hL near g .whole).dot (s.h j))).2
      have e1 : ∑ v, (∑ i, d (X (seat n g .whole i)) v) * s.h j v = ∑ i, ∑ v, d (X (seat n g .whole i)) v * s.h j v := by
        simp only [sum_mul]; exact sum_comm
      have e3 : (∑ v, ((s.sum D g .whole).mass v : ℝ) * (s.b * s.f j v + s.a * |(s.f j v : ℝ)|)) / (s.b * s.u) =
          ∑ v, ((s.sum D g .whole).mass v : ℝ) * s.h j v + s.ρ * ∑ v, ((s.sum D g .whole).mass v : ℝ) * |s.h j v| := by
        rw [sum_div, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [Setup.h, abs_div, abs_of_pos hu, Setup.ρ]; push_cast; field_simp
      rw [e3] at a0
      rw [e1] at a1
      refine le_trans (add_le_add (by linarith) (test (s.H j g) g _ _ g2 g3 g4 a2 fun he =>
        ⟨sum_eq_zero fun i _ => (he i).elim, ?_⟩)) a0
      simp [wide0 g he]
  · -- the ranges
    have hT' := (hT e g h hgh).cast
    push_cast at hT'
    obtain ⟨b1, b2⟩ := h3 e g h hgh
    have b1 := (Rat.cast_le (K := ℝ)).mpr b1
    have b2 := (Rat.cast_le (K := ℝ)).mpr b2
    push_cast [pull_one] at b1 b2
    set c := s.P e g h
    have B0 : (0:ℝ) ≤ s.B e ∨ IsEmpty (Fin Z) := by
      rcases isEmpty_or_nonempty (Fin Z) with hZ | ⟨⟨v⟩⟩
      · exact Or.inr hZ
      · left
        have h5 := (Rat.cast_le (K := ℝ)).mpr (hs.2.2.2.2.1 e v v)
        push_cast at h5
        by_contra hh
        have := mul_neg_of_neg_of_pos (not_le.mp hh) hq
        linarith [abs_nonneg (s.κ e v v : ℝ)]
    have m0 : (0:ℝ) ≤ (s.G e g).m := by exact_mod_cast (hG e g).1
    have lure_le : ∀ x : Ω, lure d c x ≤ pull (1:ℝ) c.θ c.a₂ c.κ (s.top:ℝ) := fun x =>
      pull_mono hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt (heft0 x) (htop x) le_rfl
    refine ⟨⟨((s.sum D h (sideB g h)).crest s.a s.b e : ℝ) / (s.b * s.q), fun u => ?_, ?_⟩, ?_⟩
    · simp only [sum_neg_distrib, abs_neg]
      have e1 : ∑ j, meeting (s.k e) d u (X (seat n h (sideB g h) j)) =
          ∑ v, d u v * ∑ j, facing (s.k e) d v (X (seat n h (sideB g h) j)) := by
        rw [← meeting_total]; exact sum_congr rfl fun j _ => meeting_symm (ksym e) _ _
      rw [e1, heftOf, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_of_nonneg (d0 u v), mul_comm]
      refine mul_le_mul_of_nonneg_right ((facing_crest hL near hs h (sideB g h) e v).trans ?_) (d0 u v)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : ((s.b * |(s.sum D h (sideB g h)).flow e v| + s.a * (s.sum D h (sideB g h)).gross e v : ℤ)).natAbs ≤
          (s.sum D h (sideB g h)).crest s.a s.b e :=
        le_sup (f := fun v => (s.b * |(s.sum D h (sideB g h)).flow e v| + s.a * (s.sum D h (sideB g h)).gross e v).natAbs)
          (mem_univ v)
      exact (Int.cast_le.mpr Int.le_natAbs).trans (by exact_mod_cast this)
    · refine le_trans ?_ b1
      have sz : ∑ j, lure d c (X (seat n h (sideB g h) j)) * heftOf d (X (seat n h (sideB g h) j)) ^ 2 ≤
          (1 + (s.ρ:ℝ)) ^ 2 * ∑ j ∈ range (s.C + 1), pull (1:ℝ) c.θ c.a₂ c.κ (s.edge j) * bulky (batch (D h) (sideB g h) j) := by
        have cl := class_le hL d0 near edge_top filed h (sideB g h) (X := X) (φ := pull (1:ℝ) c.θ c.a₂ c.κ)
          (fun x x0 xt => pull_nonneg hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt x0 xt)
          (fun x x' x0 xx xt => pull_mono hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt x0 xx xt)
          (f := fun x => (1 + (s.ρ:ℝ)) ^ 2 * (burden x : ℝ) ^ 2) (fun x => by positivity)
          (a := fun i => heftOf d (X i) ^ 2) (fun i => sq_nonneg _)
          fun i => by rw [← mul_pow]; exact pow_le_pow_left₀ (heft0 _) (heftle i) 2
        refine cl.trans (le_of_eq ?_)
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [List.sum_map_mul_left, bulky_cast]; ring
      rcases B0 with hB | hZ
      · have := mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ 2 * (s.B e:ℝ) * (s.G e g).m)
        linarith
      · have z1 : ∀ x : Ω, heftOf d x = 0 := fun x => by simp [heftOf]
        have z2 : ∀ x : Pack Z, burden x = 0 := fun x => by
          have := burden_eq x; simp at this; exact_mod_cast this
        have z3 : ∀ l : List (Pack Z), ((bulky l : ℤ) : ℝ) = 0 := fun l => by rw [bulky_cast]; simp [z2]
        simp [z1, z3]
    · simp only [neg_sq]
      refine le_trans ?_ b2
      have sq := meeting_squares hL d0 near g h (sideA g h) (sideB g h) e (X := X)
      by_cases hne : Nonempty Ω
      · obtain ⟨x⟩ := hne
        have η0 : 0 ≤ pull (1:ℝ) c.θ c.a₂ c.κ (s.top:ℝ) :=
          pull_nonneg hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt ((heft0 x).trans (htop x)) le_rfl
        refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (lure_le _) (sq_nonneg _)).trans ?_
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left sq η0
      · have no : ∀ (g : Fin K) (p : Part), Crew n g p → False := fun g p i => hne ⟨X (seat n g p i)⟩
        have w0 : ∀ v, ((s.sum D h (sideB g h)).wide v : ℝ) = 0 := fun v => by
          rw [wide_sum hL]; exact sum_eq_zero fun i _ => (no _ _ i).elim
        simp only [w0, zero_mul, sum_const_zero, zero_div, mul_zero]
        exact le_of_eq (sum_eq_zero fun i _ => (no _ _ i).elim)
  · -- the certificate
    have c0 := (Rat.cast_le (K := ℝ)).mpr (h4 g h hgh)
    have lid_le := fun e => ceil_le hL d0 near hs filed (hT e g h hgh)
    have q0 : (0:ℝ) ≤ r := by exact_mod_cast hr.1
    have q1 : (0:ℝ) ≤ 1 - r := by
      have : (r:ℝ) ≤ 1 := by exact_mod_cast hr.2
      linarith
    have f0 := mul_le_mul_of_nonneg_left (lid_le false) q1
    have f1 := mul_le_mul_of_nonneg_left (lid_le true) q0
    push_cast at c0
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add f0 f1) (by split_ifs <;> norm_num)) ?_
    refine le_trans (le_of_eq ?_) c0
    split_ifs <;> simp

end sound
/-! ### The program -/

instance : Decidable s.Sane := by unfold Setup.Sane; infer_instance
instance (c : Gate) (x : Recap Z) (e : Bool) : Decidable (s.Tests c x e) := by unfold Setup.Tests; infer_instance
instance (c : Gate) (x : Recap Z) (f : Fin Z → ℤ) : Decidable (s.Drops c x f) := by unfold Setup.Drops; infer_instance
instance (m : ℚ) (c : Knob) (x y : Recap Z) (e : Bool) (cy : ℕ → ℤ) : Decidable (s.Holds m c x y e cy) := by
  unfold Setup.Holds; infer_instance
instance (D : Fin K → Bool → Shelf Z) (y : Fin K → Part → Recap Z) (r : ℚ) (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) :
    Decidable (s.Passes D y r L d) := by unfold Setup.Passes; infer_instance
instance (top : ℚ) (b : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate)
    (H : Fin J → Fin K → Gate) (δ : ℚ) : Decidable (Keeps top b P G H δ) := by unfold Keeps; infer_instance

/-- A summary with stored tables. -/
structure Ledger (Z : ℕ) where
  mass : Vector ℤ Z
  wide : Vector ℤ Z
  flow : Vector ℤ Z × Vector ℤ Z
  gross : Vector ℤ Z × Vector ℤ Z
  sq : Vector ℤ Z × Vector ℤ Z

def Ledger.open (x : Ledger Z) : Recap Z where
  mass v := x.mass[v]
  wide v := x.wide[v]
  flow e v := if e then x.flow.1[v] else x.flow.2[v]
  gross e v := if e then x.gross.1[v] else x.gross.2[v]
  sq e v := if e then x.sq.1[v] else x.sq.2[v]

def Ledger.of (x : Recap Z) : Ledger Z where
  mass := keep x.mass
  wide := keep x.wide
  flow := (keep (x.flow true), keep (x.flow false))
  gross := (keep (x.gross true), keep (x.gross false))
  sq := (keep (x.sq true), keep (x.sq false))

lemma Ledger.open_of (x : Recap Z) : (Ledger.of x).open = x := by
  obtain ⟨m, w, f, g, q⟩ := x
  simp only [Ledger.open, Ledger.of, keep_get, Recap.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> (funext e v; cases e <;> rfl)

/-- The summary of a part, computed in one pass. -/
def Setup.ledger (D : Fin K → Bool → Shelf Z) (g : Fin K) (p : Part) : Ledger Z :=
  let M := sweep s.C (fun _ => 1) (batch (D g) p)
  let W := sweep s.C id (batch (D g) p)
  Ledger.of (recap s.κ (fun v => M[v]) fun v => W[v])

lemma ledger_open (D : Fin K → Bool → Shelf Z) (g : Fin K) (p : Part) : (s.ledger D g p).open = s.sum D g p := by
  simp only [Setup.ledger, Ledger.open_of, sweep_get, Setup.sum]

/-- The program: the summaries are computed once, then the check is evaluated. -/
def Setup.accepts (D : Fin K → Bool → Shelf Z) (r : ℚ) (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Bool :=
  let T := keep fun g : Fin K => (s.ledger D g .whole, s.ledger D g .yes, s.ledger D g .no)
  decide (s.Passes D (fun g p => match p with
      | .whole => T[g].1.open
      | .yes => T[g].2.1.open
      | .no => T[g].2.2.open) r L d)

/-- The program is right. -/
theorem ledger_sound {D : Fin K → Bool → Shelf Z} {r : ℚ} {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ}
    (h : s.accepts D r L d = true) : s.Passes D (s.sum D) r L d := by
  have := of_decide_eq_true h
  simp only [keep_get, ledger_open] at this
  convert this using 2 with g
  funext p; cases p <;> rfl

end BlendAudit
