import BlendAudit.DesignCertificate
import BlendAudit.PrecisionCertificate

/-!
# The program for samples without replacement

As in `DrawsCheck`, with all households of a group in every sum and with the entries inside a group from squares of
linear functions. `endorses_sound` says that the program accepts only samples that satisfy the check of `design_certificate` for
the true weights.
-/

open Finset

namespace BlendAudit

variable {K J Z m : ℕ}

/-- Linear functions as tables of whole numbers over the denominator `w`, with coefficients, references and gates. -/
structure Glass (K m Z : ℕ) where
  w : ℕ
  φ : Fin m → Fin Z → ℤ
  /-- the coefficients and their denominator -/
  z : Bool → Fin m → ℤ
  Λ : ℕ
  ref : Fin K → Fin m → ℚ
  τ : Bool → Fin K → Fin Z → ℤ
  U : Fin m → Fin K → Gate
  W : Bool → Fin K → Gate
  B : Bool → Fin K → ℚ

def Glass.lam (l : Glass K m Z) (e : Bool) (i : Fin m) : ℚ := l.z e i / l.Λ

def Glass.mirror (l : Glass K m Z) : Mirror K (Fin m) (Fin Z) where
  F i v := l.φ i v / l.w
  lam := l.lam
  ref := l.ref
  U := l.U
  W := l.W
  B := l.B
  T e g v := l.τ e g v / l.w

/-- The tables of the squares are in order and lie above the pair functions of `s`. -/
def Glass.Sound (l : Glass K m Z) (s : Setup K J Z) : Prop :=
  (0 < l.w ∧ 0 < l.Λ) ∧ (∀ i v, |l.φ i v| ≤ l.w) ∧
  (∀ e g v, ∑ i, 2 * l.lam e i * l.ref g i * l.φ i v ≤ l.τ e g v ∧ (|l.τ e g v| : ℚ) ≤ l.B e g * l.w) ∧
  ∀ e u v, s.κ e u v * (l.w ^ 2 * l.Λ : ℕ) ≤ s.q * ∑ i, l.z e i * l.φ i u * l.φ i v

variable (s : Setup K J Z)

/-- Upper confidence bound for a linear function with the table `φ` over `w`; `S` is a bound for the sum of its squares. -/
def Setup.over (c : Gate) (x : Recap Z) (φ : Fin Z → ℤ) (w : ℕ) (S : ℚ) : ℚ :=
  ((∑ v, x.mass v * (s.b * φ v + s.a * |φ v|) : ℤ) : ℚ) / (s.b * w) + (c.l + curb (c.a * s.top) * c.θ ^ 2 * S) / c.θ

/-- A bound for the squares from the sums by kind. -/
def Setup.flat (x : Recap Z) (φ : Fin Z → ℤ) (w : ℕ) : ℚ := (1 + s.ρ) ^ 2 * ((∑ v, x.wide v * φ v ^ 2 : ℤ) / (w:ℚ) ^ 2)

/-- The squares, household by household. -/
def Setup.sharp (D : Shelf Z) (φ : Fin Z → ℤ) (w : ℕ) : ℚ :=
  ((∑ j ∈ range (s.C + 1), blaze s.b φ (fun v => s.a * |φ v|) (D j) : ℤ) : ℚ) / ((s.b:ℚ) * w) ^ 2

/-- Squares of the linear function `i`: household by household when its coefficient counts, else from the sums by kind. -/
def Setup.power (l : Glass K m Z) (D : Shelf Z) (x : Recap Z) (i : Fin m) : ℚ :=
  if 0 < l.z true i ∨ 0 < l.z false i then s.sharp D (l.φ i) l.w else s.flat x (l.φ i) l.w

/-- What the file states and what the program computes from it. -/
def Setup.tally (l : Glass K m Z) (D : Fin K → Bool → Shelf Z) (y : Fin K → Recap Z) (N : Fin m → Fin K → ℚ) (r : ℚ) (L : Fin K → Fin K → ℚ)
    (d ς : Fin K → ℚ) : Tally K (Fin m) where
  r := r
  L := L
  D := d
  ς := ς
  A e g := s.over (l.W e g) (y g) (l.τ e g) l.w (s.sharp (batch (D g) .whole) (l.τ e g) l.w)
  hi i g := s.over (l.U i g) (y g) (l.φ i) l.w (N i g)
  lo i g := s.over (l.U i g) (y g) (fun v => -l.φ i v) l.w (N i g)

/-- The squares of all linear functions. -/
def Setup.powers (l : Glass K m Z) (D : Fin K → Bool → Shelf Z) (y : Fin K → Recap Z) (i : Fin m) (g : Fin K) : ℚ :=
  s.power l (batch (D g) .whole) (y g) i

/-- The whole check in terms of the summaries `y`. -/
def Setup.Endorses (l : Glass K m Z) (D : Fin K → Bool → Shelf Z) (y : Fin K → Recap Z) (c : Tally K (Fin m)) : Prop :=
  s.Sane ∧ 0 ≤ s.top ∧ (0 ≤ c.r ∧ c.r ≤ 1) ∧ (∀ i, 0 ≤ c.D i) ∧ (∀ g, 0 ≤ c.ς g) ∧
  (∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + s.ρ) * burden x ≤ s.edge j) ∧
  (∀ e g, s.Tests (s.G e g) (y g) e) ∧ (∀ j g, s.Drops (s.H j g) (y g) (s.f j)) ∧
  (∀ e g h, g < h → s.Holds (s.G e g).m (s.P e g h) (y g) (y h) e fun j => bulky (batch (D h) .whole j)) ∧
  (∀ g h, g < h → (1 - c.r) * s.cap D (fun g _ => y g) false g h + c.r * s.cap D (fun g _ => y g) true g h ≤
    -∑ i, c.D i * c.L g i * c.L h i) ∧
  ∀ g, (1 - c.r) * c.peak l.mirror false g + c.r * c.peak l.mirror true g ≤ -∑ i, c.D i * c.L g i * c.L g i

/-! ### The program accepts only good samples -/

section sound
variable {s} {Ω : Type*} {n : Fin K → Bool → ℕ} {D : Fin K → Bool → Shelf Z} {d : Ω → Fin Z → ℝ} {X : People n → Ω}
  {y : People n → Pack Z}

lemma sideA_lt {g h : Fin K} (hgh : g < h) : sideA g h = .whole := by simp [sideA, hgh.ne]
lemma sideB_lt {g h : Fin K} (hgh : g < h) : sideB g h = .whole := by simp [sideB, hgh.ne]

variable (hL : ∀ g c, Covers s.C (D g c) fun i => y ⟨g, c, i⟩) (d0 : ∀ x v, 0 ≤ d x v)
  (near : ∀ i, Near (s.ρ : ℝ) (fun v => (stamp (y i) v : ℝ)) (d (X i)))

lemma gate_le {c : Gate} {b : ℚ} (hc : c.Good s.top b) (h0 : 0 ≤ s.top) {S S' : ℝ} (hS : S ≤ S') :
    (c.l + curb ((c.a:ℝ) * s.top) * (c.θ:ℝ) ^ 2 * S) / c.θ ≤ (c.l + curb ((c.a:ℝ) * s.top) * (c.θ:ℝ) ^ 2 * S') / c.θ := by
  obtain ⟨h1, h2, h3, -⟩ := hc
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast h1
  have := curb_ge (by exact_mod_cast mul_nonneg h2 h0 : (0:ℝ) ≤ (c.a:ℝ) * s.top) (by exact_mod_cast h3)
  refine div_le_div_of_nonneg_right ?_ hθ.le
  have := mul_le_mul_of_nonneg_left hS (by have : 0 ≤ curb ((c.a:ℝ) * s.top) := by linarith
                                           positivity : 0 ≤ curb ((c.a:ℝ) * s.top) * (c.θ:ℝ) ^ 2)
  linarith

include hL near in
/-- The sum of a linear function. -/
lemma line_near (hs : s.Sane) (g : Fin K) (φ : Fin Z → ℤ) {w : ℕ} (hw : 0 < w) :
    ∑ i, valueOn (fun v => ((φ v : ℝ) / w)) d (X (seat n g .whole i)) ≤
      ((∑ v, (s.sum D g .whole).mass v * (s.b * φ v + s.a * |φ v|) : ℤ) : ℝ) / (s.b * w) := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hu : (0:ℝ) < w := by exact_mod_cast hw
  have a1 := (abs_le.mp ((total_near hL near g .whole).dot fun v => (φ v : ℝ) / w)).2
  have e1 : ∑ v, (∑ i, d (X (seat n g .whole i)) v) * ((φ v : ℝ) / w) =
      ∑ i, valueOn (fun v => ((φ v : ℝ) / w)) d (X (seat n g .whole i)) := by
    simp only [sum_mul, valueOn]; exact sum_comm
  have e3 : ((∑ v, (s.sum D g .whole).mass v * (s.b * φ v + s.a * |φ v|) : ℤ) : ℝ) / (s.b * w) =
      ∑ v, ((s.sum D g .whole).mass v : ℝ) * ((φ v : ℝ) / w) +
        s.ρ * ∑ v, ((s.sum D g .whole).mass v : ℝ) * |(φ v : ℝ) / w| := by
    push_cast
    rw [sum_div, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [abs_div, abs_of_pos hu, Setup.ρ]; push_cast; field_simp
  rw [e1] at a1
  rw [e3]; linarith

include hL d0 near in
lemma flat_near (g : Fin K) (φ : Fin Z → ℤ) (w : ℕ) :
    ∑ i, valueOn (fun v => ((φ v : ℝ) / w)) d (X (seat n g .whole i)) ^ 2 ≤ ((s.flat (s.sum D g .whole) φ w : ℚ) : ℝ) := by
  refine (squares_near hL d0 near g .whole fun v => (φ v : ℝ) / w).trans (le_of_eq ?_)
  rw [Setup.flat]; push_cast
  rw [sum_div]
  congr 1
  exact sum_congr rfl fun v _ => by ring

include hL near in
lemma sharp_near (hs : s.Sane) (g : Fin K) (φ : Fin Z → ℤ) {w : ℕ} (hw : 0 < w) :
    ∑ i, valueOn (fun v => ((φ v : ℝ) / w)) d (X (seat n g .whole i)) ^ 2 ≤ ((s.sharp (batch (D g) .whole) φ w : ℚ) : ℝ) := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hu : (0:ℝ) < w := by exact_mod_cast hw
  have e : ((s.sharp (batch (D g) .whole) φ w : ℚ) : ℝ) =
      ∑ i, ((s.b:ℝ) * |∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * φ v| +
        ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * (s.a * |(φ v : ℝ)|)) ^ 2 / ((s.b:ℝ) * w) ^ 2 := by
    rw [cover_sum hL g .whole fun x => ((s.b:ℝ) * |∑ v, (stamp x v : ℝ) * φ v| +
      ∑ v, (stamp x v : ℝ) * (s.a * |(φ v : ℝ)|)) ^ 2 / ((s.b:ℝ) * w) ^ 2]
    rw [Setup.sharp]; push_cast
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [blaze_cast]
    simp only [div_eq_mul_inv, List.sum_map_mul_right]
    push_cast
    rfl
  rw [e]
  refine sum_le_sum fun i _ => ?_
  rw [← div_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have h := (near (seat n g .whole i)).dot fun v => (φ v : ℝ) / w
  have t := abs_sub_abs_le_abs_sub (valueOn (fun v => ((φ v : ℝ) / w)) d (X (seat n g .whole i)))
    (∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * ((φ v : ℝ) / w))
  have r : ((s.b:ℝ) * |∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * φ v| +
      ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * (s.a * |(φ v : ℝ)|)) / (s.b * w) =
      |∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * ((φ v : ℝ) / w)| +
        s.ρ * ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * |(φ v : ℝ) / w| := by
    have r1 : ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * ((φ v : ℝ) / w) =
        (∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * φ v) / w := by
      rw [sum_div]; exact sum_congr rfl fun v _ => by ring
    have r2 : ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * |(φ v : ℝ) / w| =
        (∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * |(φ v : ℝ)|) / w := by
      rw [sum_div]; exact sum_congr rfl fun v _ => by rw [abs_div, abs_of_pos hu]; ring
    have r3 : ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * (s.a * |(φ v : ℝ)|) =
        s.a * ∑ v, (stamp (y (seat n g .whole i)) v : ℝ) * |(φ v : ℝ)| := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [r1, r2, r3, abs_div, abs_of_pos hu, Setup.ρ]; push_cast; field_simp
  rw [r]
  change |valueOn _ d _ - _| ≤ _ at h
  linarith

include hL near d0 in
lemma power_near (hs : s.Sane) {l : Glass K m Z} (hw : 0 < l.w) (g : Fin K) (i : Fin m) :
    ∑ j, valueOn (fun v => ((l.φ i v : ℝ) / l.w)) d (X (seat n g .whole j)) ^ 2 ≤
      ((s.power l (batch (D g) .whole) (s.sum D g .whole) i : ℚ) : ℝ) := by
  unfold Setup.power; split_ifs
  · exact sharp_near hL near hs g (l.φ i) hw
  · exact flat_near hL d0 near g (l.φ i) l.w

lemma value_neg (h : Fin Z → ℝ) (x : Ω) : valueOn (fun v => -h v) d x ^ 2 = valueOn h d x ^ 2 := by
  simp only [valueOn, mul_neg, sum_neg_distrib, neg_sq]

lemma rise_le {h : Fin Z → ℝ} {c : Gate} {b : ℚ} (hc : c.Good s.top b) (h0 : 0 ≤ s.top) (g : Fin K) {φ : Fin Z → ℤ}
    {w : ℕ} {x : Recap Z} {S : ℚ}
    (h1 : ∑ i, valueOn h d (X (seat n g .whole i)) ≤ ((∑ v, x.mass v * (s.b * φ v + s.a * |φ v|) : ℤ) : ℝ) / (s.b * w))
    (h2 : ∑ i, valueOn h d (X (seat n g .whole i)) ^ 2 ≤ S) : rise d X h s.top c g ≤ ((s.over c x φ w S : ℚ) : ℝ) := by
  have := gate_le hc h0 h2
  rw [rise, Setup.over]
  push_cast [curb_cast] at h1 ⊢
  linarith

include hL near d0 in
lemma tests_sound (hs : s.Sane) (h0 : 0 ≤ s.top) {e : Bool} {g : Fin K} {b : ℚ} (hc : (s.G e g).Good s.top b)
    (h : s.Tests (s.G e g) (s.sum D g .whole) e) : Lifts d X (s.k e) s.top (s.G e g) g := fun v => by
  have a0 := (Rat.cast_le (K := ℝ)).mpr (h v)
  push_cast [curb_cast] at a0
  have a1 := facing_crest hL near hs g .whole e v
  push_cast at a1
  have a2 := squares_near hL d0 near g .whole fun u => s.k e u v
  rw [← sq_eq] at a2
  exact (add_le_add a1 (gate_le hc h0 a2)).trans a0

include hL near d0 in
lemma drops_sound (hs : s.Sane) (h0 : 0 ≤ s.top) {j : Fin J} {g : Fin K} {b : ℚ} (hc : (s.H j g).Good s.top b)
    (h : s.Drops (s.H j g) (s.sum D g .whole) (s.f j)) : Sinks d X (s.h j) s.top (s.H j g) g := by
  have hu : (0:ℝ) < s.u := by exact_mod_cast hs.2.2.1
  rcases h with a0 | a0
  · left; intro v
    have : (s.f j v : ℝ) ≤ 0 := by exact_mod_cast a0 v
    exact div_nonpos_of_nonpos_of_nonneg this hu.le
  · right
    have a0 := (Rat.cast_le (K := ℝ)).mpr a0
    have l1 := line_near hL near hs g (s.f j) hs.2.2.1
    have l2 := flat_near hL d0 near g (s.f j) s.u
    have := rise_le hc h0 g l1 l2
    refine le_trans ?_ (this.trans (le_trans (le_of_eq ?_) (a0.trans (le_of_eq Rat.cast_zero))))
    · exact le_of_eq rfl
    · rw [Setup.over, Setup.flat]

include hL near d0 in
lemma holds_sound (hs : s.Sane) (h0 : 0 ≤ s.top) (htop : ∀ x, heftOf d x ≤ s.top)
    (filed : ∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + (s.ρ:ℝ)) * burden x ≤ s.edge j) {e : Bool} {g h : Fin K} (hgh : g < h)
    (hm : 0 ≤ (s.G e g).m) (hB : 0 ≤ s.B e)
    (hT : Fitted (s.G e g).m s.top 1 1 (s.P e g h).θ (s.P e g h).ζ (s.P e g h).a₁ (s.P e g h).a₂ (s.P e g h).κ
      (s.P e g h).s (s.P e g h).Λ)
    (hH : s.Holds (s.G e g).m (s.P e g h) (s.sum D g .whole) (s.sum D h .whole) e fun j => bulky (batch (D h) .whole j)) :
    Stays d X (s.k e) (s.B e) (s.G e g).m (s.P e g h) g h := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast hs.1
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have ksym : ∀ e u v, s.k e u v = s.k e v u := fun e u v => by simp only [Setup.k]; rw [hs.2.2.2.1]
  have edge_top : ∀ j < s.C + 1, (s.edge j : ℝ) ≤ s.top := fun j hj => by exact_mod_cast hs.2.2.2.2.2.2 j hj
  have r0 := ρ_nonneg (s := s)
  have heft0 : ∀ x : Ω, 0 ≤ heftOf d x := fun x => sum_nonneg fun v _ => d0 x v
  have heftle : ∀ i, heftOf d (X i) ≤ (1 + (s.ρ:ℝ)) * burden (y i) := fun i => by
    rw [burden_eq]; exact (near i).heft
  have hT' := hT.cast
  push_cast at hT'
  obtain ⟨b1, b2⟩ := hH
  have b1 := (Rat.cast_le (K := ℝ)).mpr b1
  have b2 := (Rat.cast_le (K := ℝ)).mpr b2
  push_cast [pull_one] at b1 b2
  set c := s.P e g h
  have B0 : (0:ℝ) ≤ s.B e := by exact_mod_cast hB
  have m0 : (0:ℝ) ≤ (s.G e g).m := by exact_mod_cast hm
  have t0 : (0:ℝ) ≤ s.top := by exact_mod_cast h0
  have lure_le : ∀ x : Ω, lure d c x ≤ pull (1:ℝ) c.θ c.a₂ c.κ (s.top:ℝ) := fun x =>
    pull_mono hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt (heft0 x) (htop x) le_rfl
  unfold Stays
  have eA := sideA_lt hgh
  have eB := sideB_lt hgh
  generalize sideA g h = p at eA ⊢
  generalize sideB g h = p' at eB ⊢
  subst eA; subst eB
  refine ⟨⟨((s.sum D h .whole).crest s.a s.b e : ℝ) / (s.b * s.q), fun u => ?_, ?_⟩, ?_⟩
  · simp only [sum_neg_distrib, abs_neg]
    have e1 : ∑ j, meeting (s.k e) d u (X (seat n h .whole j)) =
        ∑ v, d u v * ∑ j, facing (s.k e) d v (X (seat n h .whole j)) := by
      rw [← meeting_total]; exact sum_congr rfl fun j _ => meeting_symm (ksym e) _ _
    rw [e1, heftOf, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (d0 u v), mul_comm]
    refine mul_le_mul_of_nonneg_right ((facing_crest hL near hs h .whole e v).trans ?_) (d0 u v)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : ((s.b * |(s.sum D h .whole).flow e v| + s.a * (s.sum D h .whole).gross e v : ℤ)).natAbs ≤
        (s.sum D h .whole).crest s.a s.b e :=
      le_sup (f := fun v => (s.b * |(s.sum D h .whole).flow e v| + s.a * (s.sum D h .whole).gross e v).natAbs) (mem_univ v)
    exact (Int.cast_le.mpr Int.le_natAbs).trans (by exact_mod_cast this)
  · refine le_trans ?_ b1
    have sz : ∑ j, lure d c (X (seat n h .whole j)) * heftOf d (X (seat n h .whole j)) ^ 2 ≤
        (1 + (s.ρ:ℝ)) ^ 2 * ∑ j ∈ range (s.C + 1), pull (1:ℝ) c.θ c.a₂ c.κ (s.edge j) * bulky (batch (D h) .whole j) := by
      have cl := class_le hL d0 near edge_top filed h .whole (X := X) (φ := pull (1:ℝ) c.θ c.a₂ c.κ)
        (fun x x0 xt => pull_nonneg hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt x0 xt)
        (fun x x' x0 xx xt => pull_mono hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt x0 xx xt)
        (f := fun x => (1 + (s.ρ:ℝ)) ^ 2 * (burden x : ℝ) ^ 2) (fun x => by positivity)
        (a := fun i => heftOf d (X i) ^ 2) (fun i => sq_nonneg _)
        fun i => by rw [← mul_pow]; exact pow_le_pow_left₀ (heft0 _) (heftle i) 2
      refine cl.trans (le_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [List.sum_map_mul_left, bulky_cast]; ring
    have := mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ 2 * (s.B e:ℝ) * (s.G e g).m)
    linarith
  · simp only [neg_sq]
    refine le_trans ?_ b2
    have sq := meeting_squares hL d0 near g h .whole .whole e (X := X)
    have η0 : 0 ≤ pull (1:ℝ) c.θ c.a₂ c.κ (s.top:ℝ) := pull_nonneg hT'.a₂_nonneg hT'.a₂_lt hT'.κ_lt t0 le_rfl
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (lure_le _) (sq_nonneg _)).trans ?_
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left sq η0

lemma cap_whole {e : Bool} {g h : Fin K} (hgh : g < h) :
    s.cap D (fun g _ => s.sum D g .whole) e g h = s.cap D (s.sum D) e g h := by
  simp only [Setup.cap, sideA_lt hgh, sideB_lt hgh]

lemma glass_above {l : Glass K m Z} (hs : s.Sane) (h : l.Sound s) : l.mirror.Above s.k := by
  obtain ⟨⟨h1, h1'⟩, h2, h3, h4⟩ := h
  have hΛ : (0:ℚ) < l.Λ := by exact_mod_cast h1'
  have hw : (0:ℚ) < l.w := by exact_mod_cast h1
  have hq : (0:ℚ) < s.q := by exact_mod_cast hs.2.1
  refine ⟨fun i v => ?_, fun e g v => ⟨?_, ?_⟩, fun e u v => ?_⟩
  · have : |l.mirror.F i v| ≤ 1 := by
      simp only [Glass.mirror]
      rw [abs_div, abs_of_pos hw, div_le_one hw]; exact_mod_cast h2 i v
    exact_mod_cast this
  · have : l.mirror.tilt e g v ≤ l.mirror.T e g v := by
      have e1 : l.mirror.tilt e g v = (∑ i, 2 * l.lam e i * l.ref g i * l.φ i v) / l.w := by
        simp only [Mirror.tilt, Glass.mirror]; rw [sum_div]; exact sum_congr rfl fun i _ => by ring
      rw [e1]; exact div_le_div_of_nonneg_right (h3 e g v).1 hw.le
    exact_mod_cast this
  · have : |l.mirror.T e g v| ≤ l.mirror.B e g := by
      simp only [Glass.mirror]
      rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact_mod_cast (h3 e g v).2
    exact_mod_cast this
  · have : (s.κ e u v : ℚ) / s.q ≤ ∑ i, l.mirror.lam e i * l.mirror.F i u * l.mirror.F i v := by
      have e1 : ∑ i, l.mirror.lam e i * l.mirror.F i u * l.mirror.F i v =
          (∑ i, (l.z e i : ℚ) * l.φ i u * l.φ i v) / ((l.w:ℚ) ^ 2 * l.Λ) := by
        simp only [Glass.mirror, Glass.lam]; rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        field_simp
      rw [e1, div_le_div_iff₀ hq (by positivity)]
      have := (Int.cast_le (R := ℚ)).mpr (h4 e u v)
      push_cast at this
      linarith
    rw [Setup.k]; exact_mod_cast this

include hL near d0 in
/-- **A sample that the program accepts passes the check for the true weights.** -/
theorem endorses_sound (htop : ∀ x, heftOf d x ≤ s.top) {l : Glass K m Z} {δ : ℚ}
    (hP : Suited s.top s.B s.P s.G s.H l.mirror δ) (hw : 0 < l.w) (hB : ∀ e, 0 ≤ s.B e) {r : ℚ} {L : Fin K → Fin K → ℚ}
    {t ς : Fin K → ℚ} (h : s.Endorses l D (fun g => s.sum D g .whole) (s.tally l D (fun g => s.sum D g .whole) (s.powers l D fun g => s.sum D g .whole) r L t ς)) :
    Admits d X s.k s.B s.h s.top s.P s.G s.H l.mirror (s.tally l D (fun g => s.sum D g .whole) (s.powers l D fun g => s.sum D g .whole) r L t ς) := by
  obtain ⟨hs, h0, hr, ht, hς, hf, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hT, hG, hH, hU, hW, -⟩ := hP
  have filed : ∀ g c, ∀ j < s.C + 1, ∀ x ∈ D g c j, (1 + (s.ρ:ℝ)) * burden x ≤ s.edge j := fun g c j hj x hx => by
    exact_mod_cast hf g c j hj x hx
  refine ⟨hr, ht, hς, fun e g => tests_sound hL d0 near hs h0 (hG e g).2 (h1 e g),
    fun j g => drops_sound hL d0 near hs h0 (hH j g) (h2 j g),
    fun e g h hgh => holds_sound hL d0 near hs h0 htop filed hgh (hG e g).1 (hB e) (hT e g h hgh) (h3 e g h hgh),
    fun e g => ?_, fun i g => ?_, fun i g => ?_, fun g h hgh => ?_, h5⟩
  · have := rise_le (hW e g) h0 g (line_near hL near hs g (l.τ e g) hw) (sharp_near hL near hs g (l.τ e g) hw)
    refine le_trans (le_of_eq ?_) this
    simp only [Glass.mirror]; push_cast; rfl
  · have := rise_le (hU i g) h0 g (line_near hL near hs g (l.φ i) hw) (power_near hL d0 near hs hw g i)
    refine le_trans (le_of_eq ?_) this
    simp only [Glass.mirror]; push_cast; rfl
  · have e : (fun v => ((-l.φ i v : ℤ) : ℝ) / l.w) = fun v => -((l.φ i v : ℝ) / l.w) := by
      funext v; push_cast; ring
    have := rise_le (hU i g) h0 g (line_near hL near hs g (fun v => -l.φ i v) hw)
      (S := s.power l (batch (D g) .whole) (s.sum D g .whole) i) (by
        rw [e]; simp only [value_neg]; exact power_near hL d0 near hs hw g i)
    refine le_trans (le_of_eq ?_) this
    simp only [Glass.mirror]; push_cast; simp only [neg_div]
  · have c0 := (Rat.cast_le (K := ℝ)).mpr (h4 g h hgh)
    rw [cap_whole hgh, cap_whole hgh] at c0
    have lid_le := fun e => ceil_le hL d0 near hs filed (hT e g h hgh)
    have q0 : (0:ℝ) ≤ r := by exact_mod_cast hr.1
    have q1 : (0:ℝ) ≤ 1 - r := by
      have : (r:ℝ) ≤ 1 := by exact_mod_cast hr.2
      linarith
    have f0 := mul_le_mul_of_nonneg_left (lid_le false) q1
    have f1 := mul_le_mul_of_nonneg_left (lid_le true) q0
    push_cast at c0
    exact (add_le_add f0 f1).trans c0

end sound

/-! ### The program -/

instance (l : Glass K m Z) : Decidable (l.Sound s) := by unfold Glass.Sound; infer_instance
instance (l : Glass K m Z) (D : Fin K → Bool → Shelf Z) (y : Fin K → Recap Z) (c : Tally K (Fin m)) :
    Decidable (s.Endorses l D y c) := by unfold Setup.Endorses; infer_instance
instance (c : Gate) (top b : ℚ) : Decidable (c.Good top b) := by unfold Gate.Good; infer_instance
instance (top : ℚ) (b : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate)
    (H : Fin J → Fin K → Gate) (o : Mirror K (Fin m) (Fin Z)) (δ : ℚ) : Decidable (Suited top b P G H o δ) := by
  unfold Suited; infer_instance

/-- Stored values of the tally, so that each is computed once. -/
def Tally.stored (c : Tally K (Fin m)) : Tally K (Fin m) :=
  let A := (keep fun g => c.A true g, keep fun g => c.A false g)
  let hi := keep fun i => keep fun g => c.hi i g
  let lo := keep fun i => keep fun g => c.lo i g
  { c with
    A := fun e g => if e then A.1[g] else A.2[g]
    hi := fun i g => hi[i][g]
    lo := fun i g => lo[i][g] }

lemma stored_eq (c : Tally K (Fin m)) : c.stored = c := by
  obtain ⟨r, L, D, ς, A, hi, lo⟩ := c
  simp only [Tally.stored, keep_get, Tally.mk.injEq, true_and, and_true]
  funext e g; cases e <;> rfl

/-- The program: every household is read once for the summaries, then the check is evaluated. -/
def Setup.affirms (l : Glass K m Z) (D : Fin K → Bool → Shelf Z) (r : ℚ) (L : Fin K → Fin K → ℚ) (d ς : Fin K → ℚ) : Bool :=
  let T := keep fun g : Fin K => s.ledger D g .whole
  let N := keep fun i : Fin m => keep fun g : Fin K => s.powers l D (fun g => T[g].open) i g
  decide (s.Endorses l D (fun g => T[g].open) (s.tally l D (fun g => T[g].open) (fun i g => N[i][g]) r L d ς).stored)

theorem affirms_sound {l : Glass K m Z} {D : Fin K → Bool → Shelf Z} {r : ℚ} {L : Fin K → Fin K → ℚ} {d ς : Fin K → ℚ}
    (h : s.affirms l D r L d ς = true) : s.Endorses l D (fun g => s.sum D g .whole)
      (s.tally l D (fun g => s.sum D g .whole) (s.powers l D fun g => s.sum D g .whole) r L d ς) := by
  have := of_decide_eq_true h
  simpa only [keep_get, ledger_open, stored_eq] using this

end BlendAudit
