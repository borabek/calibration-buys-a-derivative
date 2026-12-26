import BlendAudit.DesignBound
import BlendAudit.DrawsCertificate

/-!
# A certificate from samples without replacement

In each group the sample has any tame law, for example draws without replacement inside strata that nobody has to know. The population
of a group is the expected mass of its sample. A pair of different groups is bounded as before, with all units. Inside a group
the units depend on each other, so the pair function is written with squares of linear functions, `k ≤ ∑ i, λ i * F i * F i`, and only
sums over single units are used: with a reference `ς * c i` for the value `z i` of `F i`,
`∑ λ i * z i ^ 2 = ς * ∑ 2 * λ i * c i * z i - ς ^ 2 * ∑ λ i * c i ^ 2 + ∑ λ i * (z i - ς * c i) ^ 2`.
-/

open Finset

namespace BlendAudit

variable {K : ℕ} {I J V Ω : Type*} [Fintype I] [Fintype J] [Fintype V] [Fintype Ω]

/-- Expected mass of each kind, when the unit `x` is drawn `M x` times on average. -/
def crowdOf (d : Ω → V → ℝ) (M : Ω → ℝ) (v : V) : ℝ := ∑ x, M x * d x v

/-- Value of a linear function on a household. -/
def valueOn (h : V → ℝ) (d : Ω → V → ℝ) (x : Ω) : ℝ := ∑ v, d x v * h v

lemma crowd_linear (d : Ω → V → ℝ) (M : Ω → ℝ) (h : V → ℝ) : ∑ x, M x * valueOn h d x = ∑ v, crowdOf d M v * h v := by
  simp only [valueOn, crowdOf, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring

lemma crowd_meeting (k : V → V → ℝ) (d : Ω → V → ℝ) (M M' : Ω → ℝ) :
    ∑ y, M' y * ∑ x, M x * meeting k d x y = kernelSum k (crowdOf d M) (crowdOf d M') := by
  have e : ∀ y, ∑ x, M x * meeting k d x y = valueOn (fun v => ∑ u, crowdOf d M u * k u v) d y := fun y => by
    simp only [valueOn, ← crowd_linear d M, mul_sum, meeting]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by
      simp only [facing, mul_sum]; exact sum_congr rfl fun u _ => by ring
  simp only [e, crowd_linear, kernelSum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun u _ => by ring

omit [Fintype Ω] in
lemma valueOn_abs {h : V → ℝ} {b : ℝ} (hh : ∀ v, |h v| ≤ b) {d : Ω → V → ℝ} (d0 : ∀ x v, 0 ≤ d x v) (x : Ω) :
    |valueOn h d x| ≤ b * heftOf d x := by
  rw [valueOn, heftOf, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_of_nonneg (d0 x v), mul_comm]
  exact mul_le_mul_of_nonneg_right (hh v) (d0 x v)

/-! ### Plan and check -/

/-- What is fixed in advance for the entries inside a group: the linear functions, their coefficients, the references, and the gates. -/
structure Mirror (K : ℕ) (I : Type*) (V : Type*) where
  F : I → V → ℚ
  lam : Bool → I → ℚ
  ref : Fin K → I → ℚ
  /-- gates for the values of the linear functions -/
  U : I → Fin K → Gate
  /-- gates for the combination with the references, and its largest absolute value -/
  W : Bool → Fin K → Gate
  B : Bool → Fin K → ℚ
  /-- a function above the combination, for example with rounded values -/
  T : Bool → Fin K → V → ℚ

/-- The combination of the linear functions with the references. -/
def Mirror.tilt (o : Mirror K I V) (e : Bool) (g : Fin K) (v : V) : ℚ := ∑ i, 2 * o.lam e i * o.ref g i * o.F i v

/-- The functions are at most one and the squares lie above the pair functions. -/
def Mirror.Above (o : Mirror K I V) (k : Bool → V → V → ℝ) : Prop :=
  (∀ i v, |(o.F i v : ℝ)| ≤ 1) ∧ (∀ e g v, (o.tilt e g v : ℝ) ≤ o.T e g v ∧ |(o.T e g v : ℝ)| ≤ o.B e g) ∧
  ∀ e u v, k e u v ≤ ∑ i, (o.lam e i : ℝ) * o.F i u * o.F i v

/-- A gate for functions up to `b`. -/
def Gate.Good (c : Gate) (top b : ℚ) : Prop := 0 < c.θ ∧ 0 ≤ c.a ∧ c.a * top < 1 ∧ c.θ * b ≤ c.a

/-- The plan keeps its conditions and spends at most `δ`. -/
def Suited (top : ℚ) (b : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate)
    (H : J → Fin K → Gate) (o : Mirror K I V) (δ : ℚ) : Prop :=
  (∀ e g h, g < h → Fitted (G e g).m top 1 1
      (P e g h).θ (P e g h).ζ (P e g h).a₁ (P e g h).a₂ (P e g h).κ (P e g h).s (P e g h).Λ) ∧
  (∀ e g, 0 ≤ (G e g).m ∧ (G e g).Good top (b e)) ∧ (∀ j g, (H j g).Good top 1) ∧
  (∀ i g, (o.U i g).Good top 1) ∧ (∀ e g, (o.W e g).Good top (o.B e g)) ∧
  ∑ e, ∑ g, ∑ h, (if g < h then (3678794412 / 10000000000 : ℚ) ^ (P e g h).l else 0) +
    ∑ e, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (G e g).l + ∑ j, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (H j g).l +
      2 * ∑ i, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (o.U i g).l +
        ∑ e, ∑ g, (3678794412 / 10000000000 : ℚ) ^ (o.W e g).l ≤ δ

section observe
variable {Ω : Type*} {n : Fin K → Bool → ℕ} (d : Ω → V → ℝ) (X : People n → Ω)

/-- Upper confidence bound for a linear function in group `g`. -/
noncomputable def rise (h : V → ℝ) (top : ℝ) (c : Gate) (g : Fin K) : ℝ :=
  ∑ i, valueOn h d (X (seat n g .whole i)) +
    (c.l + curb (c.a * top) * (c.θ:ℝ) ^ 2 * ∑ i, valueOn h d (X (seat n g .whole i)) ^ 2) / c.θ

/-- What the sample shows, in numbers. -/
structure Tally (K : ℕ) (I : Type*) where
  r : ℚ
  L : Fin K → Fin K → ℚ
  D : Fin K → ℚ
  /-- factors of the references -/
  ς : Fin K → ℚ
  /-- upper bounds for the combination, for the linear functions, and for their negatives -/
  A : Bool → Fin K → ℚ
  hi : I → Fin K → ℚ
  lo : I → Fin K → ℚ

/-- Upper bound for an entry inside a group. -/
def Tally.peak (c : Tally K I) (o : Mirror K I V) (e : Bool) (g : Fin K) : ℚ :=
  c.ς g * c.A e g - c.ς g ^ 2 * ∑ i, o.lam e i * o.ref g i ^ 2 +
    ∑ i, max (o.lam e i) 0 * max (c.hi i g - c.ς g * o.ref g i) (c.lo i g + c.ς g * o.ref g i) ^ 2

/-- The check of the sample. -/
def Admits (k : Bool → V → V → ℝ) (b : Bool → ℚ) (f : J → V → ℝ) (top : ℝ) (P : Bool → Fin K → Fin K → Knob)
    (G : Bool → Fin K → Gate) (H : J → Fin K → Gate) (o : Mirror K I V) (c : Tally K I) : Prop :=
  (0 ≤ c.r ∧ c.r ≤ 1) ∧ (∀ i, 0 ≤ c.D i) ∧ (∀ g, 0 ≤ c.ς g) ∧ (∀ e g, Lifts d X (k e) top (G e g) g) ∧
  (∀ j g, Sinks d X (f j) top (H j g) g) ∧ (∀ e g h, g < h → Stays d X (k e) (b e) (G e g).m (P e g h) g h) ∧
  (∀ e g, rise d X (fun v => o.T e g v) top (o.W e g) g ≤ c.A e g) ∧
  (∀ i g, rise d X (fun v => o.F i v) top (o.U i g) g ≤ c.hi i g) ∧
  (∀ i g, rise d X (fun v => -o.F i v) top (o.U i g) g ≤ c.lo i g) ∧
  (∀ g h, g < h → (1 - c.r) * ceil d X (k false) (P false g h) g h + c.r * ceil d X (k true) (P true g h) g h ≤
    -∑ i, (c.D i : ℝ) * c.L g i * c.L h i) ∧
  ∀ g, ((1 - c.r) * c.peak o false g + c.r * c.peak o true g : ℚ) ≤ -∑ i, c.D i * c.L g i * c.L g i

end observe

/-! ### The entries inside a group -/

omit [Fintype V] in
/-- The identity behind `peak`: with `z` the values of the linear functions. -/
lemma peak_le (o : Mirror K I V) (c : Tally K I) (e : Bool) (g : Fin K) (hς : 0 ≤ c.ς g) {z : I → ℝ}
    (hA : ∑ i, 2 * (o.lam e i : ℝ) * o.ref g i * z i ≤ c.A e g) (h1 : ∀ i, z i ≤ c.hi i g) (h2 : ∀ i, -z i ≤ c.lo i g) :
    ∑ i, (o.lam e i : ℝ) * z i ^ 2 ≤ c.peak o e g := by
  have hς' : (0:ℝ) ≤ c.ς g := by exact_mod_cast hς
  have one : ∀ i, (o.lam e i : ℝ) * (z i - c.ς g * o.ref g i) ^ 2 ≤
      max (o.lam e i : ℝ) 0 * max (c.hi i g - c.ς g * o.ref g i : ℝ) (c.lo i g + c.ς g * o.ref g i) ^ 2 := fun i => by
    refine (mul_le_mul_of_nonneg_right (le_max_left _ 0) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le']
    exact ⟨(sub_le_sub_right (h1 i) _).trans (le_max_left _ _),
      le_trans (by linarith [h2 i]) (le_max_right _ _)⟩
  have s := sum_le_sum fun i (_ : i ∈ univ) => one i
  have e1 : ∑ i, (o.lam e i : ℝ) * z i ^ 2 = c.ς g * ∑ i, 2 * (o.lam e i : ℝ) * o.ref g i * z i -
      (c.ς g : ℝ) ^ 2 * ∑ i, (o.lam e i : ℝ) * o.ref g i ^ 2 + ∑ i, (o.lam e i : ℝ) * (z i - c.ς g * o.ref g i) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, Tally.peak]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hA hς']

/-- The form of the squares. -/
lemma mirror_form (o : Mirror K I V) (e : Bool) {k : V → V → ℝ}
    (hk : ∀ u v, k u v ≤ ∑ i, (o.lam e i : ℝ) * o.F i u * o.F i v) {ν : V → ℝ} (ν0 : ∀ v, 0 ≤ ν v) :
    kernelSum k ν ν ≤ ∑ i, (o.lam e i : ℝ) * (∑ v, ν v * o.F i v) ^ 2 := by
  have : ∑ i, (o.lam e i : ℝ) * (∑ v, ν v * o.F i v) ^ 2 =
      kernelSum (fun u v => ∑ i, (o.lam e i : ℝ) * o.F i u * o.F i v) ν ν := by
    have sq' : ∀ i, (o.lam e i : ℝ) * (∑ v, ν v * o.F i v) ^ 2 =
        ∑ u, ∑ v, ν u * ν v * ((o.lam e i : ℝ) * o.F i u * o.F i v) := fun i => by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    simp only [sq', kernelSum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by rw [mul_sum]
  rw [this]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hk u v) (mul_nonneg (ν0 u) (ν0 v))

/-! ### The theorem -/

section theorems
variable {n : Fin K → Bool → ℕ} {d : Ω → V → ℝ} {Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ}
  {M : Fin K → Ω → ℝ} {top : ℚ}

/-- The law of the whole sample: the groups are independent. -/
def wholeLaw (Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ) : (People n → Ω) → ℝ := joined Q

lemma whole_blend (hQ : ∀ g, TameLaw (Q g) (M g)) : IsBlend (wholeLaw Q) := joined_blend fun g => (hQ g).law

lemma rise_loss (hQ : ∀ g, TameLaw (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top) {h : V → ℝ} {b : ℚ}
    (hh : ∀ v, |h v| ≤ b) (c : Gate) (hc : c.Good top b) (g : Fin K) :
    chance (wholeLaw Q) (fun X => rise d X h top c g ≤ ∑ v, crowdOf d (M g) v * h v) ≤ Real.exp (-(c.l : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast h1
  have := tame_single hQ g (k := fun x => -valueOn h d x) (σ := heftOf d) (b := b) (top := top) (θ := c.θ)
    (a := c.a) hθ (by exact_mod_cast h2) (fun x => sum_nonneg fun v _ => d0 x v) ht (by exact_mod_cast h3)
    (fun x => by rw [abs_neg]; exact valueOn_abs hh d0 x) (by exact_mod_cast h4) c.l
  refine (chance_mono (whole_blend hQ).1 fun X hX => ?_).trans this
  simp only [mul_neg, sum_neg_distrib, neg_sq, crowd_linear]
  rw [rise] at hX
  have l2 : (c.l + curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 * ∑ i, valueOn h d (X (seat n g .whole i)) ^ 2) / c.θ ≤
    ∑ v, crowdOf d (M g) v * h v - ∑ i, valueOn h d (X (seat n g .whole i)) := by linarith
  rw [div_le_iff₀ hθ] at l2
  change _ ≤ -((c.θ:ℝ) * ∑ i, valueOn h d (X (seat n g .whole i))) -
    curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 * ∑ i, valueOn h d (X (seat n g .whole i)) ^ 2
  linarith

/-- The true sums against one person are at most `m`. -/
def Serene (d : Ω → V → ℝ) (M : Ω → ℝ) (k : V → V → ℝ) (m : ℚ) : Prop := ∀ v, |∑ u, crowdOf d M u * k u v| ≤ m

lemma lift_risk (hQ : ∀ g, TameLaw (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top) {k : V → V → ℝ} {b : ℚ}
    (hk : ∀ u v, |k u v| ≤ b) (c : Gate) (hc : c.Good top b) (g : Fin K) (hq : ¬ Serene d (M g) k c.m) :
    chance (wholeLaw Q) (fun X => Lifts d X k top c g) ≤ Real.exp (-(c.l : ℝ)) := by
  rw [Serene] at hq
  push Not at hq
  obtain ⟨v, hv⟩ := hq
  have go : ∀ ε : ℝ, |ε| = 1 → (c.m:ℝ) < ∑ u, crowdOf d (M g) u * (ε * k u v) →
      chance (wholeLaw Q) (fun X => Lifts d X k top c g) ≤ Real.exp (-(c.l : ℝ)) := fun ε hε hlt => by
    refine (chance_mono (whole_blend hQ).1 fun X hX => ?_).trans (rise_loss hQ d0 ht (h := fun u => ε * k u v) (b := b)
      (fun u => by rw [abs_mul, hε, one_mul]; exact hk u v) c hc g)
    refine le_trans ?_ hlt.le
    have ε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
    have s0 : ∀ x, valueOn (fun u => ε * k u v) d x = ε * facing k d v x := fun x => by
      rw [valueOn, facing, mul_sum]; exact sum_congr rfl fun u _ => by ring
    have s1 : ∀ x, (ε * facing k d v x) ^ 2 = facing k d v x ^ 2 := fun x => by rw [mul_pow, ε2, one_mul]
    simp only [rise, s0, s1]
    rw [← mul_sum]
    refine le_trans (add_le_add_left ?_ _) (hX v)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hε, one_mul]
  have pull : ∀ ε : ℝ, ∑ u, crowdOf d (M g) u * (ε * k u v) = ε * ∑ u, crowdOf d (M g) u * k u v := fun ε => by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  rcases lt_abs.mp hv with h | h
  · exact go 1 (by simp) (by rw [pull, one_mul]; exact h)
  · exact go (-1) (by simp) (by rw [pull, neg_one_mul]; exact h)

lemma meet_risk [DecidableEq Ω] (hQ : ∀ g, TameLaw (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top)
    {k : V → V → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) (m : ℚ) (c : Knob) (g h : Fin K) (hgh : g < h) (hm : 0 ≤ m)
    (hT : Fitted m top 1 1 c.θ c.ζ c.a₁ c.a₂ c.κ c.s c.Λ) (hq : Serene d (M g) k m) :
    chance (wholeLaw Q) (fun X => Stays d X k b m c g h ∧ ceil d X k c g h ≤
      kernelSum k (crowdOf d (M g)) (crowdOf d (M h))) ≤ Real.exp (-(c.l : ℝ)) := by
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast hT.θ_pos
  have hT' := hT.cast
  push_cast at hT'
  have eA : sideA g h = .whole := by simp [sideA, hgh.ne]
  have eB : sideB g h = .whole := by simp [sideB, hgh.ne]
  have := tame_tail hQ (t := g) (t' := h) hgh.ne' (k := fun x y => -meeting k d x y) (σ := heftOf d) (b := b) (m := m)
    (top := top) (by exact_mod_cast hm) (fun x => sum_nonneg fun v _ => d0 x v) ht
    (fun x y => by rw [abs_neg]; exact meeting_abs hk d0 _ _)
    (fun y => by
      simp only [mul_neg, sum_neg_distrib, abs_neg]
      have e : ∑ x, M g x * meeting k d x y = valueOn (fun v => ∑ u, crowdOf d (M g) u * k u v) d y := by
        simp only [valueOn, ← crowd_linear d (M g), mul_sum, meeting]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by
          simp only [facing, mul_sum]; exact sum_congr rfl fun u _ => by ring
      rw [e]; exact valueOn_abs hq d0 y)
    hT' (η := lure d c) (fun x => rfl) c.l
  refine (chance_mono (whole_blend hQ).1 fun X hX => ?_).trans this
  obtain ⟨h1, h2⟩ := hX
  refine ⟨?_, ?_⟩
  · unfold Stays at h1
    generalize sideA g h = p at h1 eA
    generalize sideB g h = p' at h1 eB
    subst eA; subst eB
    exact h1
  · unfold ceil at h2
    generalize sideA g h = p at h2 eA
    generalize sideB g h = p' at h2 eB
    subst eA; subst eB
    rw [div_le_iff₀ hθ] at h2
    simp only [mul_neg, sum_neg_distrib, crowd_meeting]
    change _ ≤ drawGauge (c.θ:ℝ) (fun x => push 1 c.θ c.ζ c.a₁ (heftOf d x)) (lure d c) (fun x y => -meeting k d x y)
      (fun i => X (seat n g .whole i)) (fun j => X (seat n h .whole j))
    linarith

/-- **A certificate from tame samples.** With probability at least `1 - δ`, whenever the check of the sample is passed, the form
is not positive on any blend, and the linear functions are not positive in any group. -/
theorem design_certificate [DecidableEq Ω] (hQ : ∀ g, TameLaw (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v)
    (ht : ∀ x, heftOf d x ≤ top) {k : Bool → V → V → ℝ} {b : Bool → ℚ}
    (hk : ∀ e u v, |k e u v| ≤ b e) (sym : ∀ e u v, k e u v = k e v u) {f : J → V → ℝ} (hf : ∀ j v, |f j v| ≤ 1)
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {H : J → Fin K → Gate} {o : Mirror K I V} (ho : o.Above k)
    {δ : ℚ} (hP : Suited top b P G H o δ) :
    1 - (δ : ℝ) ≤ chance (wholeLaw Q) fun X => ∀ c : Tally K I, Admits d X k b f top P G H o c →
      (∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) →
        (1 - c.r) * ∑ g, ∑ h, w g * w h * kernelSum (k false) (crowdOf d (M g)) (crowdOf d (M h)) +
          c.r * ∑ g, ∑ h, w g * w h * kernelSum (k true) (crowdOf d (M g)) (crowdOf d (M h)) ≤ 0) ∧
      ∀ j g, ∑ v, crowdOf d (M g) v * f j v ≤ 0 := by
  classical
  obtain ⟨hT, hG, hH, hU, hW, hδ⟩ := hP
  obtain ⟨o1, o2, o3⟩ := ho
  have hB := whole_blend hQ
  set ν : Fin K → V → ℝ := fun g => crowdOf d (M g) with hν
  have ν0 : ∀ g v, 0 ≤ ν g v := fun g v => sum_nonneg fun x _ => mul_nonneg ((hQ g).pos x) (d0 x v)
  have F1 : ∀ i v, |((o.F i v : ℚ) : ℝ)| ≤ ((1:ℚ) : ℝ) := fun i v => by rw [Rat.cast_one]; exact o1 i v
  have F2 : ∀ i v, |-((o.F i v : ℚ) : ℝ)| ≤ ((1:ℚ) : ℝ) := fun i v => by rw [abs_neg]; exact F1 i v
  have f1 : ∀ j v, |f j v| ≤ ((1:ℚ) : ℝ) := fun j v => by rw [Rat.cast_one]; exact hf j v
  let Bad₁ : Bool × Fin K × Fin K → (People n → Ω) → Prop := fun j X => j.2.1 < j.2.2 ∧
    Serene d (M j.2.1) (k j.1) (G j.1 j.2.1).m ∧
    Stays d X (k j.1) (b j.1) (G j.1 j.2.1).m (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ∧
    ceil d X (k j.1) (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ≤ kernelSum (k j.1) (ν j.2.1) (ν j.2.2)
  let Bad₂ : Bool × Fin K → (People n → Ω) → Prop := fun j X =>
    ¬ Serene d (M j.2) (k j.1) (G j.1 j.2).m ∧ Lifts d X (k j.1) top (G j.1 j.2) j.2
  let Bad₃ : J × Fin K → (People n → Ω) → Prop := fun j X => rise d X (f j.1) top (H j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * f j.1 v
  let Bad₄ : I × Fin K → (People n → Ω) → Prop := fun j X =>
    rise d X (fun v => o.F j.1 v) top (o.U j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * o.F j.1 v
  let Bad₅ : I × Fin K → (People n → Ω) → Prop := fun j X =>
    rise d X (fun v => -o.F j.1 v) top (o.U j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * -o.F j.1 v
  let Bad₆ : Bool × Fin K → (People n → Ω) → Prop := fun j X =>
    rise d X (fun v => o.T j.1 j.2 v) top (o.W j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * o.T j.1 j.2 v
  have e1 : ∀ l : ℕ, Real.exp (-(l:ℝ)) ≤ (3678794412 / 10000000000 : ℝ) ^ l := fun l => by
    have : Real.exp (-(l:ℝ)) = Real.exp (-1) ^ l := by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) l
  have one : ∀ j, chance (wholeLaw Q) (Bad₁ j) ≤
      if j.2.1 < j.2.2 then (3678794412 / 10000000000 : ℝ) ^ (P j.1 j.2.1 j.2.2).l else 0 := by
    rintro ⟨e, g, h⟩
    by_cases hgh : g < h
    · rw [ite_eq_left hgh]
      by_cases hq : Serene d (M g) (k e) (G e g).m
      · exact (chance_mono hB.1 fun X hX => hX.2.2).trans
          ((meet_risk hQ d0 ht (hk e) _ (P e g h) g h hgh (hG e g).1 (hT e g h hgh) hq).trans (e1 _))
      · rw [chance_none fun X hX => hq hX.2.1]; positivity
    · rw [ite_eq_right hgh, chance_none fun X hX => hgh hX.1]
  have two : ∀ j, chance (wholeLaw Q) (Bad₂ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (G j.1 j.2).l := by
    rintro ⟨e, g⟩
    by_cases hq : Serene d (M g) (k e) (G e g).m
    · rw [chance_none fun X hX => hX.1 hq]; positivity
    · exact (chance_mono hB.1 fun X hX => hX.2).trans ((lift_risk hQ d0 ht (hk e) (G e g) (hG e g).2 g hq).trans (e1 _))
  have three : ∀ j, chance (wholeLaw Q) (Bad₃ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (H j.1 j.2).l := fun j =>
    (rise_loss hQ d0 ht (f1 j.1) _ (hH j.1 j.2) j.2).trans (e1 _)
  have four : ∀ j, chance (wholeLaw Q) (Bad₄ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (o.U j.1 j.2).l := fun j =>
    (rise_loss hQ d0 ht (F1 j.1) _ (hU j.1 j.2) j.2).trans (e1 _)
  have five : ∀ j, chance (wholeLaw Q) (Bad₅ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (o.U j.1 j.2).l := fun j =>
    (rise_loss hQ d0 ht (F2 j.1) _ (hU j.1 j.2) j.2).trans (e1 _)
  have six : ∀ j, chance (wholeLaw Q) (Bad₆ j) ≤ (3678794412 / 10000000000 : ℝ) ^ (o.W j.1 j.2).l := fun j =>
    (rise_loss hQ d0 ht (fun v => (o2 j.1 j.2 v).2) _ (hW j.1 j.2) j.2).trans (e1 _)
  let Bad : (People n → Ω) → Prop := fun X =>
    ((((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ∨ (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X) ∨ ∃ j, Bad₆ j X
  have total : chance (wholeLaw Q) Bad ≤ δ := by
    have u1 := (chance_exists hB.1 Bad₁).trans (sum_le_sum fun j _ => one j)
    have u2 := (chance_exists hB.1 Bad₂).trans (sum_le_sum fun j _ => two j)
    have u3 := (chance_exists hB.1 Bad₃).trans (sum_le_sum fun j _ => three j)
    have u4 := (chance_exists hB.1 Bad₄).trans (sum_le_sum fun j _ => four j)
    have u5 := (chance_exists hB.1 Bad₅).trans (sum_le_sum fun j _ => five j)
    have u6 := (chance_exists hB.1 Bad₆).trans (sum_le_sum fun j _ => six j)
    have v1 := chance_or hB.1 (fun X => ∃ j, Bad₁ j X) fun X => ∃ j, Bad₂ j X
    have v2 := chance_or hB.1 (fun X => (∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) fun X => ∃ j, Bad₃ j X
    have v3 := chance_or hB.1 (fun X => ∃ j, Bad₄ j X) fun X => ∃ j, Bad₅ j X
    have v4 := chance_or hB.1 (fun X => ((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X)
      fun X => (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X
    have v5 := chance_or hB.1 (fun X => (((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ∨
      (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X) fun X => ∃ j, Bad₆ j X
    have hδ' := (Rat.cast_le (K := ℝ)).mpr hδ
    simp only [Fintype.sum_prod_type] at u1 u2 u3 u4 u5 u6
    push_cast [apply_ite (Rat.cast (K := ℝ))] at hδ'
    change chance (wholeLaw Q) (fun X => (((((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ∨
      (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X) ∨ ∃ j, Bad₆ j X)) ≤ δ
    linarith
  have good := chance_not hB.2 Bad
  refine le_trans (by rw [good]; linarith) (chance_mono hB.1 (E := fun X => ¬ Bad X) fun X hX c hC => ?_)
  obtain ⟨⟨r0, r1⟩, hd, hς, ho, hl, hs, hA, hhi, hlo, hoff, hdiag⟩ := hC
  simp only [Bad, not_or] at hX
  obtain ⟨⟨⟨⟨no1, no2⟩, no3⟩, no4, no5⟩, no6⟩ := hX
  refine ⟨fun w w0 => ?_, fun j g => ?_⟩
  swap
  · rcases hl j g with h | h
    · exact sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (ν0 g v) (h v)
    · by_contra hh
      refine no3 ⟨(j, g), le_trans ?_ (not_le.mp hh).le⟩
      exact h
  have calm : ∀ e g, Serene d (M g) (k e) (G e g).m := fun e g => by
    by_contra h; exact no2 ⟨(e, g), h, ho e g⟩
  have r0' : (0:ℝ) ≤ c.r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - c.r := by
    have : (c.r:ℝ) ≤ 1 := by exact_mod_cast r1
    linarith
  let D' : Fin K → Fin K → ℝ := fun g h => ∑ i, (c.D i : ℝ) * c.L g i * c.L h i
  let E : Fin K → Fin K → ℝ := fun g h => (1 - c.r) * kernelSum (k false) (ν g) (ν h) + c.r * kernelSum (k true) (ν g) (ν h)
  have pair_sym : ∀ e g h, kernelSum (k e) (ν g) (ν h) = kernelSum (k e) (ν h) (ν g) := fun e g h => by
    rw [kernelSum, kernelSum, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [sym e v u]; ring
  have off : ∀ g h, g < h → E g h ≤ -D' g h := fun g h hgh => by
    have base : ∀ e, kernelSum (k e) (ν g) (ν h) ≤ ceil d X (k e) (P e g h) g h := fun e => by
      by_contra h'
      exact no1 ⟨(e, g, h), hgh, calm e g, hs e g h hgh, (not_le.mp h').le⟩
    have b0 := mul_le_mul_of_nonneg_left (base false) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true) r0'
    have := hoff g h hgh
    simp only [E, D']; linarith
  have diag : ∀ g, E g g ≤ -D' g g := fun g => by
    have base : ∀ e, kernelSum (k e) (ν g) (ν g) ≤ c.peak o e g := fun e => by
      refine (mirror_form o e (o3 e) (ν0 g)).trans (peak_le o c e g (hς g) ?_ (fun i => ?_) fun i => ?_)
      · have : ¬ Bad₆ (e, g) X := fun h => no6 ⟨_, h⟩
        have up : ∑ v, ν g v * (o.tilt e g v : ℝ) ≤ ∑ v, ν g v * (o.T e g v : ℝ) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (o2 e g v).1 (ν0 g v)
        refine le_trans (le_of_eq ?_) (up.trans ((not_le.mp this).le.trans (hA e g)))
        simp only [Mirror.tilt]
        push_cast
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
      · have : ¬ Bad₄ (i, g) X := fun h => no4 ⟨_, h⟩
        exact (not_le.mp this).le.trans (hhi i g)
      · have : ¬ Bad₅ (i, g) X := fun h => no5 ⟨_, h⟩
        refine le_trans (le_of_eq ?_) ((not_le.mp this).le.trans (hlo i g))
        simp only [mul_neg, sum_neg_distrib]
    have b0 := mul_le_mul_of_nonneg_left (base false) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true) r0'
    have := (Rat.cast_le (K := ℝ)).mpr (hdiag g)
    push_cast at this
    simp only [E, D']; linarith
  have all : ∀ g h, E g h ≤ -D' g h := fun g h => by
    rcases lt_trichotomy g h with hgh | hgh | hgh
    · exact off g h hgh
    · subst hgh; exact diag g
    · refine (le_of_eq ?_).trans ((off h g hgh).trans (le_of_eq ?_))
      · simp only [E]; rw [pair_sym false g h, pair_sym true g h]
      · exact congrArg Neg.neg (sum_congr rfl fun i _ => by ring)
  have gram := gram_nonneg (L := c.L) hd w
  have e2 : (1 - (c.r:ℝ)) * ∑ g, ∑ h, w g * w h * kernelSum (k false) (ν g) (ν h) +
      c.r * ∑ g, ∑ h, w g * w h * kernelSum (k true) (ν g) (ν h) = ∑ g, ∑ h, w g * w h * E g h := by
    simp only [mul_sum, ← sum_add_distrib, E]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  rw [e2]
  refine (sum_le_sum fun g _ => sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (all g h) (mul_nonneg (w0 g) (w0 h))).trans ?_
  simp only [mul_neg, sum_neg_distrib]
  exact neg_nonpos.mpr gram

end theorems
end BlendAudit
