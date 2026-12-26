import BlendAudit.DrawsBound
import BlendAudit.HouseholdCertificate

/-!
# A certificate for any pair function, from draws with different laws

Each draw is a household with a non-negative mass for each kind of person. The draws are independent, but
each may have its own law. The populations are the expected masses. The certificate shows that a quadratic form with a bounded pair function is
not positive on every blend, and that some linear functions are not positive in every group. At the end the
draws may also depend on each other, as long as no sample is more than `C` times as likely as under independence.
-/

open Finset

namespace BlendAudit

variable {K : ℕ} {J V Ω : Type*} [Fintype J] [Fintype V] [Fintype Ω]

/-- Total mass of a household. -/
def heftOf (d : Ω → V → ℝ) (x : Ω) : ℝ := ∑ v, d x v

/-- Sum of a pair function over a household, against one person. -/
def facing (k : V → V → ℝ) (d : Ω → V → ℝ) (v : V) (x : Ω) : ℝ := ∑ u, d x u * k u v

/-- Sum of a pair function over two households. -/
def meeting (k : V → V → ℝ) (d : Ω → V → ℝ) (x y : Ω) : ℝ := ∑ v, d y v * facing k d v x

/-- The form of a pair function on two populations. -/
def kernelSum (k : V → V → ℝ) (μ ν : V → ℝ) : ℝ := ∑ u, ∑ v, μ u * ν v * k u v

omit [Fintype Ω] in
lemma facing_abs {k : V → V → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) {d : Ω → V → ℝ} (d0 : ∀ x v, 0 ≤ d x v) (v : V)
    (x : Ω) : |facing k d v x| ≤ b * heftOf d x := by
  rw [facing, heftOf, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg (d0 x u), mul_comm]
  exact mul_le_mul_of_nonneg_right (hk u v) (d0 x u)

omit [Fintype Ω] in
lemma meeting_abs {k : V → V → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) {d : Ω → V → ℝ} (d0 : ∀ x v, 0 ≤ d x v)
    (x y : Ω) : |meeting k d x y| ≤ b * (heftOf d x * heftOf d y) := by
  have : b * (heftOf d x * heftOf d y) = ∑ v, d y v * (b * heftOf d x) := by
    rw [← sum_mul]; simp only [heftOf]; ring
  rw [meeting, this]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_of_nonneg (d0 y v)]
  exact mul_le_mul_of_nonneg_left (facing_abs hk d0 v x) (d0 y v)

/-! ### Populations -/

/-- The part of a pair of numbers that belongs to a part of the sample. -/
def partOf (S : Bool → ℝ) : Part → ℝ
  | .whole => S true + S false
  | .yes => S true
  | .no => S false

lemma partOf_pos {S : Bool → ℝ} (h : ∀ c, 0 < S c) (c : Part) : 0 < partOf S c := by
  cases c
  · exact add_pos (h _) (h _)
  · exact h _
  · exact h _

/-- In group `g` both halves of the sample represent the population `ν g`: the expected mass of each kind is
proportional to it. The factors `S g c` need not be known. -/
def Shows {n : Fin K → Bool → ℕ} (d : Ω → V → ℝ) (p : People n → Ω → ℝ) (S : Fin K → Bool → ℝ)
    (ν : Fin K → V → ℝ) : Prop :=
  ∀ g c v, ∑ i : Fin (n g c), ∑ x, p ⟨g, c, i⟩ x * d x v = S g c * ν g v

section means
variable {n : Fin K → Bool → ℕ} {d : Ω → V → ℝ} {p : People n → Ω → ℝ} {S : Fin K → Bool → ℝ} {ν : Fin K → V → ℝ}

omit [Fintype V] in
lemma Shows.part (h : Shows d p S ν) (g : Fin K) (c : Part) (v : V) :
    ∑ i, ∑ x, p (seat n g c i) x * d x v = partOf (S g) c * ν g v := by
  cases c
  · change ∑ i : Σ c : Bool, Fin (n g c), ∑ x, p ⟨g, i⟩ x * d x v = _
    rw [Fintype.sum_sigma, Fintype.sum_bool, h g true v, h g false v, partOf]; ring
  · exact h g true v
  · exact h g false v

lemma Shows.linear (h : Shows d p S ν) (g : Fin K) (c : Part) (f : V → ℝ) :
    ∑ i, ∑ x, p (seat n g c i) x * ∑ v, d x v * f v = partOf (S g) c * ∑ v, ν g v * f v := by
  have : ∀ v, partOf (S g) c * (ν g v * f v) = ∑ i, ∑ x, p (seat n g c i) x * (d x v * f v) := fun v => by
    rw [← mul_assoc, ← h.part g c v, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
  rw [mul_sum]
  simp only [this, mul_sum]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma Shows.facing (h : Shows d p S ν) (k : V → V → ℝ) (g : Fin K) (c : Part) (v : V) :
    ∑ i, ∑ x, p (seat n g c i) x * facing k d v x = partOf (S g) c * ∑ u, ν g u * k u v :=
  h.linear g c fun u => k u v

lemma Shows.meeting (h : Shows d p S ν) (k : V → V → ℝ) (g g' : Fin K) (c c' : Part) :
    ∑ j, ∑ y, p (seat n g' c' j) y * ∑ i, ∑ x, p (seat n g c i) x * meeting k d x y =
      partOf (S g) c * partOf (S g') c' * kernelSum k (ν g) (ν g') := by
  have e : ∀ y, ∑ i, ∑ x, p (seat n g c i) x * BlendAudit.meeting k d x y =
      ∑ v, d y v * (partOf (S g) c * ∑ u, ν g u * k u v) := fun y => by
    simp only [← h.facing k g c, BlendAudit.meeting, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by ring
  simp only [e]
  rw [h.linear g' c' fun v => partOf (S g) c * ∑ u, ν g u * k u v, kernelSum, sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

end means

/-! ### Plan and check -/

/-- The plan keeps its conditions and spends at most `δ`. The gates `H` belong to the linear functions. -/
def Keeps (top : ℚ) (b : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate)
    (H : J → Fin K → Gate) (δ : ℚ) : Prop :=
  (∀ e g h, g ≤ h → Fitted (G e g).m top 1 1
      (P e g h).θ (P e g h).ζ (P e g h).a₁ (P e g h).a₂ (P e g h).κ (P e g h).s (P e g h).Λ) ∧
  (∀ e g, 0 ≤ (G e g).m ∧ 0 < (G e g).θ ∧ 0 ≤ (G e g).a ∧ (G e g).a * top < 1 ∧ (G e g).θ * b e ≤ (G e g).a) ∧
  (∀ j g, 0 < (H j g).θ ∧ 0 ≤ (H j g).a ∧ (H j g).a * top < 1 ∧ (H j g).θ ≤ (H j g).a) ∧
  ∑ e, ∑ g, ∑ h, (if g ≤ h then (3678794412 / 10000000000 : ℚ) ^ (P e g h).l else 0) +
    ∑ e, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (G e g).l +
      ∑ j, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (H j g).l ≤ δ

section observe
variable {Ω : Type*} {n : Fin K → Bool → ℕ} (d : Ω → V → ℝ) (X : People n → Ω)

/-- The test of `m` in group `g`. -/
def Lifts (k : V → V → ℝ) (top : ℝ) (c : Gate) (g : Fin K) : Prop :=
  ∀ v, |∑ i, facing k d v (X (seat n g .whole i))| +
    (c.l + curb (c.a * top) * (c.θ:ℝ) ^ 2 * ∑ i, facing k d v (X (seat n g .whole i)) ^ 2) / c.θ ≤ c.m

/-- The test of a linear function in group `g`. -/
def Sinks (h : V → ℝ) (top : ℝ) (c : Gate) (g : Fin K) : Prop :=
  (∀ v, h v ≤ 0) ∨ ∑ i, ∑ v, d (X (seat n g .whole i)) v * h v +
    (c.l + curb (c.a * top) * (c.θ:ℝ) ^ 2 * ∑ i, (∑ v, d (X (seat n g .whole i)) v * h v) ^ 2) / c.θ ≤ 0

/-- Weights for the second household. -/
noncomputable def lure (c : Knob) (x : Ω) : ℝ := pull 1 c.θ c.a₂ c.κ (heftOf d x)

/-- The sample stays inside the ranges of the plan. -/
def Stays (k : V → V → ℝ) (b : ℝ) (m : ℚ) (c : Knob) (g h : Fin K) : Prop :=
  Still (fun x y => -meeting k d x y) (lure d c) (heftOf d) b m c.θ c.Λ (fun j => X (seat n h (sideB g h) j)) ∧
  ∑ i, ∑ j, lure d c (X (seat n h (sideB g h) j)) *
    (-meeting k d (X (seat n g (sideA g h) i)) (X (seat n h (sideB g h) j))) ^ 2 ≤ c.s

/-- Upper confidence bound for a pair of groups. -/
noncomputable def ceil (k : V → V → ℝ) (c : Knob) (g h : Fin K) : ℝ :=
  (c.l - drawGauge c.θ (fun x => push 1 c.θ c.ζ c.a₁ (heftOf d x)) (lure d c) (fun x y => -meeting k d x y)
    (fun i => X (seat n g (sideA g h) i)) (fun j => X (seat n h (sideB g h) j))) / c.θ

/-- The check of the sample. In a single group the two halves are used, so its entry counts four times. -/
def Grants (k : Bool → V → V → ℝ) (b : Bool → ℚ) (f : J → V → ℝ) (top : ℝ) (P : Bool → Fin K → Fin K → Knob)
    (G : Bool → Fin K → Gate) (H : J → Fin K → Gate) (r : ℚ) (L : Fin K → Fin K → ℚ) (D : Fin K → ℚ) : Prop :=
  (0 ≤ r ∧ r ≤ 1) ∧ (∀ i, 0 ≤ D i) ∧ (∀ e g, Lifts d X (k e) top (G e g) g) ∧ (∀ j g, Sinks d X (f j) top (H j g) g) ∧
  (∀ e g h, g ≤ h → Stays d X (k e) (b e) (G e g).m (P e g h) g h) ∧
  ∀ g h, g ≤ h → (if g = h then 4 else 1) * ((1 - r) * ceil d X (k false) (P false g h) g h +
    r * ceil d X (k true) (P true g h) g h) ≤ -∑ i, (D i : ℝ) * L g i * L h i

end observe

section theorems
variable [DecidableEq Ω] {n : Fin K → Bool → ℕ} {d : Ω → V → ℝ} {p : People n → Ω → ℝ} {S : Fin K → Bool → ℝ}
  {ν : Fin K → V → ℝ} {top : ℚ}

/-- The true sums against one person are at most `m`. -/
def Mild (d : Ω → V → ℝ) (p : People n → Ω → ℝ) (k : V → V → ℝ) (m : ℚ) (g : Fin K) : Prop :=
  ∀ v, |∑ i, ∑ x, p (seat n g .whole i) x * facing k d v x| ≤ m

lemma meet_loss (hp : ∀ i, IsBlend (p i)) (d0 : ∀ x v, 0 ≤ d x v) (hS : Shows d p S ν) (S0 : ∀ g c, 0 < S g c)
    (ht : ∀ x, heftOf d x ≤ top) {k : V → V → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) (m : ℚ) (c : Knob) (g h : Fin K)
    (hm : 0 ≤ m) (hT : Fitted m top 1 1 c.θ c.ζ c.a₁ c.a₂ c.κ c.s c.Λ) (hq : Mild d p k m g) :
    prob p (fun X => Stays d X k b m c g h ∧ ceil d X k c g h ≤
      partOf (S g) (sideA g h) * partOf (S h) (sideB g h) * kernelSum k (ν g) (ν h)) ≤ Real.exp (-(c.l : ℝ)) := by
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast hT.θ_pos
  have hT' := hT.cast
  push_cast at hT'
  have part_le : partOf (S g) (sideA g h) ≤ partOf (S g) .whole := by
    have h1 := (S0 g true).le
    have h2 := (S0 g false).le
    cases sideA g h <;> simp only [partOf] <;> linarith
  have hm' : ∀ v, |∑ i, ∑ x, p (seat n g (sideA g h) i) x * facing k d v x| ≤ m := fun v => by
    have q := hq v
    rw [hS.facing, abs_mul, abs_of_pos (partOf_pos (S0 g) _)] at q ⊢
    exact (mul_le_mul_of_nonneg_right part_le (abs_nonneg _)).trans q
  have := draws_tail hp (seats_inj n g h) (k := fun x y => -meeting k d x y) (σ := heftOf d) (b := b) (m := m) (top := top)
    (by exact_mod_cast hm) (fun x => sum_nonneg fun v _ => d0 x v) ht
    (fun x y => by rw [abs_neg]; exact meeting_abs hk d0 _ _)
    (fun y => by
      simp only [Sum.elim_inl, mul_neg, sum_neg_distrib, abs_neg]
      have e : ∑ i, ∑ x, p (seat n g (sideA g h) i) x * meeting k d x y =
          ∑ v, d y v * ∑ i, ∑ x, p (seat n g (sideA g h) i) x * facing k d v x := by
        simp only [meeting, mul_sum]
        symm
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by ring
      rw [e, heftOf, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      rw [abs_mul, abs_of_nonneg (d0 y v), mul_comm]
      exact mul_le_mul_of_nonneg_right (hm' v) (d0 y v))
    hT' (η := lure d c) (fun _ => rfl) c.l
  refine (prob_mono hp fun X hX => ?_).trans this
  refine ⟨hX.1, ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, sum_neg_distrib]
  rw [hS.meeting k g h]
  have h2 := hX.2
  rw [ceil, div_le_iff₀ hθ] at h2
  linarith

lemma line_loss (hp : ∀ i, IsBlend (p i)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top) {k : Ω → ℝ} {b : ℝ}
    (hk : ∀ x, |k x| ≤ b * heftOf d x) (c : Gate) (g : Fin K) (h1 : 0 < c.θ) (h2 : 0 ≤ c.a) (h3 : c.a * top < 1)
    (h4 : (c.θ:ℝ) * b ≤ c.a) (y : ℝ) (hy : y < ∑ i, ∑ x, p (seat n g .whole i) x * k x) :
    prob p (fun X => ∑ i, k (X (seat n g .whole i)) +
      (c.l + curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 * ∑ i, k (X (seat n g .whole i)) ^ 2) / c.θ ≤ y) ≤ Real.exp (-(c.l : ℝ)) := by
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast h1
  have := draws_single hp (seat_inj n g .whole) (k := fun x => -k x) (σ := heftOf d) (b := b) (top := top) (θ := c.θ)
    (a := c.a) hθ (by exact_mod_cast h2) (fun x => sum_nonneg fun v _ => d0 x v) ht (by exact_mod_cast h3)
    (fun x => by rw [abs_neg]; exact hk x) h4 c.l
  refine (prob_mono hp fun X hX => ?_).trans this
  simp only [mul_neg, sum_neg_distrib, neg_sq]
  have l2 : (c.l + curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 * ∑ i, k (X (seat n g .whole i)) ^ 2) / c.θ ≤
    ∑ i, ∑ x, p (seat n g .whole i) x * k x - ∑ i, k (X (seat n g .whole i)) := by linarith
  rw [div_le_iff₀ hθ] at l2
  linarith

lemma lift_loss (hp : ∀ i, IsBlend (p i)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top) {k : V → V → ℝ} {b : ℚ}
    (hk : ∀ u v, |k u v| ≤ b) (c : Gate) (g : Fin K) (h1 : 0 < c.θ) (h2 : 0 ≤ c.a) (h3 : c.a * top < 1)
    (h4 : c.θ * b ≤ c.a) (hq : ¬ Mild d p k c.m g) :
    prob p (fun X => Lifts d X k top c g) ≤ Real.exp (-(c.l : ℝ)) := by
  rw [Mild] at hq
  push Not at hq
  obtain ⟨v, hv⟩ := hq
  have go : ∀ ε : ℝ, |ε| = 1 → (c.m:ℝ) < ∑ i, ∑ x, p (seat n g .whole i) x * (ε * facing k d v x) →
      prob p (fun X => Lifts d X k top c g) ≤ Real.exp (-(c.l : ℝ)) := fun ε hε hlt => by
    refine (prob_mono hp fun X hX => ?_).trans (line_loss hp d0 ht (k := fun x => ε * facing k d v x) (b := b)
      (fun x => by rw [abs_mul, hε, one_mul]; exact facing_abs hk d0 v x) c g h1 h2 h3 (by exact_mod_cast h4) c.m hlt)
    have ε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
    have s1 : ∀ x, (ε * facing k d v x) ^ 2 = facing k d v x ^ 2 := fun x => by rw [mul_pow, ε2, one_mul]
    simp only [s1]
    rw [← mul_sum]
    refine le_trans (add_le_add_left ?_ _) (hX v)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hε, one_mul]
  rcases lt_abs.mp hv with h | h
  · exact go 1 (by simp) (by simpa using h)
  · refine go (-1) (by simp) (h.trans_le (le_of_eq ?_))
    simp only [neg_one_mul, mul_neg, sum_neg_distrib]

/-- **A certificate for any pair function.** With probability at least `1 - δ`, whenever the check of the sample is passed, the form
is not positive on any blend, and the linear functions are not positive in any group. -/
theorem draws_certificate (hp : ∀ i, IsBlend (p i)) (d0 : ∀ x v, 0 ≤ d x v) (hS : Shows d p S ν)
    (S0 : ∀ g c, 0 < S g c) (ν0 : ∀ g v, 0 ≤ ν g v) (ht : ∀ x, heftOf d x ≤ top) {k : Bool → V → V → ℝ} {b : Bool → ℚ}
    (hk : ∀ e u v, |k e u v| ≤ b e) (sym : ∀ e u v, k e u v = k e v u) {f : J → V → ℝ} (hf : ∀ j v, |f j v| ≤ 1)
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {H : J → Fin K → Gate} {δ : ℚ}
    (hP : Keeps top b P G H δ) :
    1 - (δ : ℝ) ≤ prob p fun X => ∀ r L D, Grants d X k b f top P G H r L D →
      (∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → (1 - r) * ∑ g, ∑ h, w g * w h * kernelSum (k false) (ν g) (ν h) +
        r * ∑ g, ∑ h, w g * w h * kernelSum (k true) (ν g) (ν h) ≤ 0) ∧ ∀ j g, ∑ v, ν g v * f j v ≤ 0 := by
  classical
  obtain ⟨hT, hG, hH, hδ⟩ := hP
  let W : Bool → Fin K → Fin K → ℝ := fun e g h =>
    partOf (S g) (sideA g h) * partOf (S h) (sideB g h) * kernelSum (k e) (ν g) (ν h)
  let Bad₁ : Bool × Fin K × Fin K → (People n → Ω) → Prop := fun j X => j.2.1 ≤ j.2.2 ∧
    Mild d p (k j.1) (G j.1 j.2.1).m j.2.1 ∧
    Stays d X (k j.1) (b j.1) (G j.1 j.2.1).m (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ∧
    ceil d X (k j.1) (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ≤ W j.1 j.2.1 j.2.2
  let Bad₂ : Bool × Fin K → (People n → Ω) → Prop := fun j X =>
    ¬ Mild d p (k j.1) (G j.1 j.2).m j.2 ∧ Lifts d X (k j.1) top (G j.1 j.2) j.2
  let Bad₃ : J × Fin K → (People n → Ω) → Prop := fun j X =>
    0 < ∑ v, ν j.2 v * f j.1 v ∧ Sinks d X (f j.1) top (H j.1 j.2) j.2
  have e1 : ∀ l : ℕ, Real.exp (-(l:ℝ)) ≤ (3678794412 / 10000000000 : ℝ) ^ l := fun l => by
    have : Real.exp (-(l:ℝ)) = Real.exp (-1) ^ l := by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) l
  have zero : ∀ E : (People n → Ω) → Prop, (∀ X, ¬ E X) → prob p E = 0 := fun E hE => by
    simp [prob, hE, mean_const hp]
  have one : ∀ j, prob p (Bad₁ j) ≤
      if j.2.1 ≤ j.2.2 then (3678794412 / 10000000000 : ℝ) ^ (P j.1 j.2.1 j.2.2).l else 0 := by
    rintro ⟨e, g, h⟩
    by_cases hgh : g ≤ h
    · rw [ite_eq_left hgh]
      by_cases hq : Mild d p (k e) (G e g).m g
      · exact (prob_mono hp fun X hX => hX.2.2).trans
          ((meet_loss hp d0 hS S0 ht (hk e) _ (P e g h) g h (hG e g).1 (hT e g h hgh) hq).trans (e1 _))
      · rw [zero _ fun X hX => hq hX.2.1]; positivity
    · rw [ite_eq_right hgh, zero _ fun X hX => hgh hX.1]
  have two : ∀ j, prob p (Bad₂ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (G j.1 j.2).l := by
    rintro ⟨e, g⟩
    by_cases hq : Mild d p (k e) (G e g).m g
    · rw [zero _ fun X hX => hX.1 hq]; positivity
    · obtain ⟨_, g2, g3, g4, g5⟩ := hG e g
      exact (prob_mono hp fun X hX => hX.2).trans ((lift_loss hp d0 ht (hk e) (G e g) g g2 g3 g4 g5 hq).trans (e1 _))
  have three : ∀ j, prob p (Bad₃ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (H j.1 j.2).l := by
    rintro ⟨j, g⟩
    by_cases hq : 0 < ∑ v, ν g v * f j v
    · obtain ⟨g2, g3, g4, g5⟩ := hH j g
      refine (prob_mono hp fun X hX => ?_).trans ((line_loss hp d0 ht (k := fun x => ∑ v, d x v * f j v) (b := 1)
        (fun x => ?_) (H j g) g g2 g3 g4 (by rw [mul_one]; exact_mod_cast g5) 0 ?_).trans (e1 _))
      · rcases hX.2 with h | h
        · exact absurd hq (not_lt.mpr (sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (ν0 g v) (h v)))
        · exact h
      · rw [one_mul, heftOf]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (d0 x v)]
        exact mul_le_of_le_one_right (d0 x v) (hf j v)
      · rw [hS.linear g .whole]; exact mul_pos (partOf_pos (S0 g) _) hq
    · rw [zero _ fun X hX => hq hX.1]; positivity
  have total : prob p (fun X => ((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ≤ δ := by
    refine (prob_or hp _ _).trans ((add_le_add ((prob_or hp _ _).trans (add_le_add
      ((prob_exists hp Bad₁).trans (sum_le_sum fun j _ => one j))
      ((prob_exists hp Bad₂).trans (sum_le_sum fun j _ => two j))))
      ((prob_exists hp Bad₃).trans (sum_le_sum fun j _ => three j))).trans ?_)
    simp only [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) ((Rat.cast_le (K := ℝ)).mpr hδ)
    simp only [Rat.cast_add, Rat.cast_sum]
    congr 1
    · congr 1
      · refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
        split_ifs <;> push_cast <;> rfl
      · exact sum_congr rfl fun e _ => sum_congr rfl fun g _ => by push_cast; rfl
    · exact sum_congr rfl fun e _ => sum_congr rfl fun g _ => by push_cast; rfl
  have good := prob_not hp fun X => ((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X
  refine le_trans (by rw [good]; linarith)
    (prob_mono hp (E := fun X => ¬ (((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X)) fun X hX r L D hC => ?_)
  obtain ⟨⟨r0, r1⟩, hd, ho, hl, hs, hc⟩ := hC
  rw [not_or, not_or] at hX
  obtain ⟨⟨no1, no2⟩, no3⟩ := hX
  refine ⟨fun w w0 => ?_, fun j g => ?_⟩
  swap
  · by_contra h; exact no3 ⟨(j, g), not_le.mp h, hl j g⟩
  have mild : ∀ e g, Mild d p (k e) (G e g).m g := fun e g => by
    by_contra h; exact no2 ⟨(e, g), h, ho e g⟩
  have base : ∀ e g h, g ≤ h → W e g h ≤ ceil d X (k e) (P e g h) g h := fun e g h hgh => by
    by_contra h'
    exact no1 ⟨(e, g, h), hgh, mild e g, hs e g h hgh, (not_le.mp h').le⟩
  have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - r := by
    have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
    linarith
  let D' : Fin K → Fin K → ℝ := fun g h => ∑ i, (D i : ℝ) * L g i * L h i
  let F : Fin K → Fin K → ℝ := fun g h => (1 - r) * kernelSum (k false) (ν g) (ν h) + r * kernelSum (k true) (ν g) (ν h)
  let s : Fin K → ℝ := fun g => partOf (S g) .whole
  have s0 : ∀ g, 0 < s g := fun g => partOf_pos (S0 g) _
  have pair_sym : ∀ e g h, kernelSum (k e) (ν g) (ν h) = kernelSum (k e) (ν h) (ν g) := fun e g h => by
    rw [kernelSum, kernelSum, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [sym e v u]; ring
  have half1 : ∀ g h, g ≤ h → F g h ≤ -(D' g h / (s g * s h)) := fun g h hgh => by
    have b0 := mul_le_mul_of_nonneg_left (base false g h hgh) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true g h hgh) r0'
    have c := hc g h hgh
    have sp : 0 < s g * s h := mul_pos (s0 g) (s0 h)
    rw [← neg_div, le_div_iff₀ sp]
    change _ ≤ -D' g h at c
    by_cases e : g = h
    · subst e
      rw [ite_eq_left rfl] at c
      have q0 : 0 ≤ D' g g := sum_nonneg fun i _ => by
        have : (0:ℝ) ≤ D i := by exact_mod_cast hd i
        have := mul_nonneg this (mul_self_nonneg (L g i : ℝ))
        linarith
      have a1 := S0 g true
      have a2 := S0 g false
      have w1 : ∀ e, W e g g = S g true * S g false * kernelSum (k e) (ν g) (ν g) := fun e => by
        simp [W, sideA, sideB, partOf]
      rw [w1] at b0 b1
      have m1 : 4 * (S g true * S g false) * F g g ≤ -D' g g := by simp only [F]; linarith
      have neg : F g g ≤ 0 := by
        by_contra hh
        have := mul_pos (by positivity : 0 < 4 * (S g true * S g false)) (not_le.mp hh)
        linarith
      have m2 := mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (S g true - S g false))
      simp only [s, partOf]
      linarith
    · rw [ite_eq_right e, one_mul] at c
      have w1 : ∀ e, W e g h = s g * s h * kernelSum (k e) (ν g) (ν h) := fun e' => by
        simp [W, sideA, sideB, e, s]
      rw [w1] at b0 b1
      simp only [F]; linarith
  have all : ∀ g h, F g h ≤ -(D' g h / (s g * s h)) := fun g h => by
    rcases le_total g h with hgh | hgh
    · exact half1 g h hgh
    · refine (le_of_eq ?_).trans ((half1 h g hgh).trans (le_of_eq ?_))
      · simp only [F]; rw [pair_sym false g h, pair_sym true g h]
      · have : D' h g = D' g h := sum_congr rfl fun i _ => by ring
        rw [this, mul_comm (s h)]
  have gram := gram_nonneg (L := L) hd fun g => w g / s g
  have e2 : (1 - (r:ℝ)) * ∑ g, ∑ h, w g * w h * kernelSum (k false) (ν g) (ν h) +
      r * ∑ g, ∑ h, w g * w h * kernelSum (k true) (ν g) (ν h) = ∑ g, ∑ h, w g * w h * F g h := by
    simp only [mul_sum, ← sum_add_distrib, F]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  rw [e2]
  refine (sum_le_sum fun g _ => sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (all g h) (mul_nonneg (w0 g) (w0 h))).trans ?_
  have e3 : ∑ g, ∑ h, w g * w h * -(D' g h / (s g * s h)) = -∑ g, ∑ h, w g / s g * (w h / s h) * D' g h := by
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    have := (s0 g).ne'; have := (s0 h).ne'; field_simp
  rw [e3]
  exact neg_nonpos.mpr gram

omit [DecidableEq Ω] in
/-- **Draws that depend on each other.** If no sample is more than `C` times as likely as under independent draws, a statement that
fails with probability at most `δ` under independence fails with probability at most `C δ`. For example, `C = 1 / q` covers
independent draws under a condition of probability `q`. -/
theorem prob_tilted (hp : ∀ i, IsBlend (p i)) {Q : (People n → Ω) → ℝ} (Q1 : ∑ X, Q X = 1)
    {C δ : ℝ} (hQ : ∀ X, Q X ≤ C * ∏ i, p i (X i)) {E : (People n → Ω) → Prop} [DecidablePred E] (hE : 1 - δ ≤ prob p E) :
    1 - C * δ ≤ ∑ X, if E X then Q X else 0 := by
  classical
  have h := prob_not hp E
  have C0 : 0 ≤ C := by
    have := sum_le_sum fun X (_ : X ∈ univ) => hQ X
    rw [Q1, ← mul_sum] at this
    have one := mean_const hp 1
    simp only [mean, mul_one] at one
    rw [one] at this; linarith
  have bad : ∑ X, (if E X then 0 else Q X) ≤ C * prob p fun X => ¬ E X := by
    rw [prob, mean, mul_sum]
    refine sum_le_sum fun X _ => ?_
    by_cases hX : E X
    · simp [hX]
    · simp only [hX, ite_false, not_false_eq_true, ite_true, mul_one]; exact hQ X
  have split : ∑ X, (if E X then Q X else 0) + ∑ X, (if E X then 0 else Q X) = 1 := by
    rw [← sum_add_distrib, ← Q1]; exact sum_congr rfl fun X _ => by split_ifs <;> simp
  have : C * (prob p fun X => ¬ E X) ≤ C * δ := mul_le_mul_of_nonneg_left (by linarith) C0
  linarith

end theorems
end BlendAudit
