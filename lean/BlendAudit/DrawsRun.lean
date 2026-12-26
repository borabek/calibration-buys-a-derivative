import BlendAudit.PrecisionCertificate

/-!
# From a plan and a file to a certificate

The tables of whole numbers are computed from the plan, so nothing about them has to be believed. `rank_run` and
`precision_run` state what an accepted file proves.
-/

open Finset

namespace BlendAudit

variable {K R q : ℕ}

/-- What the plan fixes for both metrics. -/
structure Outline (K J : ℕ) where
  C : ℕ
  edge : ℕ → ℚ
  top : ℚ
  a : ℕ
  b : ℕ
  q : ℕ
  u : ℕ
  t : Bool → ℚ
  P : Bool → Fin K → Fin K → Knob
  G : Bool → Fin K → Gate
  H : Fin J → Fin K → Gate

/-- A stored table over pairs of kinds. -/
abbrev Grid (Z : ℕ) := Vector (Vector ℤ Z) Z

def Grid.of {Z : ℕ} (k : Fin Z → Fin Z → ℚ) (q : ℕ) : Grid Z := keep fun u => keep fun v => ⌈k u v * q⌉
def Grid.size {Z : ℕ} (T : Grid Z) : ℕ := univ.sup fun u : Fin Z => univ.sup fun v : Fin Z => (T[u][v]).natAbs

/-- The data of the program from the plan and the tables. -/
def Outline.setup {J Z : ℕ} (o : Outline K J) (T : Grid Z × Grid Z) (F : Vector (Vector ℤ Z) J) (B : ℚ × ℚ) : Setup K J Z where
  C := o.C
  edge := o.edge
  top := o.top
  a := o.a
  b := o.b
  κ e u v := if e then T.1[u][v] else T.2[u][v]
  q := o.q
  B e := if e then B.1 else B.2
  f j v := F[j][v]
  u := o.u
  P := o.P
  G := o.G
  H := o.H

/-- The whole run: the tables are in order, the plan keeps its conditions, and the sample passes. -/
def Setup.verdict {J Z : ℕ} (s : Setup K J Z) (δ : ℚ) (D : Fin K → Bool → Shelf Z) (r : ℚ) (L : Fin K → Fin K → ℚ)
    (d : Fin K → ℚ) : Bool :=
  decide s.Sane && decide (Keeps s.top s.B s.P s.G s.H δ) && s.accepts D r L d

/-! ### AUROC -/

def rankGrid (a b : Fin R → Fin q) (t : ℚ) (Q : ℕ) : Grid (R + R) :=
  let k := keep fun u : Fin (R + R) => kindOf R u
  Grid.of (fun u v => rankKernel a b t k[u] k[v]) Q

def Outline.rank (o : Outline K 0) (a b : Fin R → Fin q) : Setup K 0 (R + R) :=
  let T := rankGrid a b (o.t true) o.q
  let T' := rankGrid a b (o.t false) o.q
  o.setup (T, T') #v[] (T.size / o.q, T'.size / o.q)

lemma rank_fits (o : Outline K 0) (a b : Fin R → Fin q) : FitsRank (o.rank a b) a b o.t := fun e u v => by
  cases e <;> simp only [Outline.rank, Outline.setup, rankGrid, Grid.of, keep_get, ite_true, Bool.false_eq_true, ite_false] <;>
    exact Int.le_ceil _

/-! ### Average precision -/

/-- One score's part depends on the value and the outcome only. -/
abbrev Corner (q : ℕ) := Vector (Vector (ℚ × ℚ) q) q

/-- Entries for outcomes (first, second): the pair of `second` positive and `second` negative. -/
def Slope.corner (x : Slope q) (g : ℚ) (o : Bool) : Corner q :=
  keep fun i => keep fun j => (x.piece g id (i, o) (j, true), x.piece g id (i, o) (j, false))

def Corner.get' (T : Corner q × Corner q) (u v : Fin q × Bool) : ℚ :=
  let r := if u.2 then T.1[u.1][v.1] else T.2[u.1][v.1]
  if v.2 then r.1 else r.2

lemma corner_get (x : Slope q) (g : ℚ) (a : Fin R → Fin q) (u v : Fin R × Bool) :
    Corner.get' (x.corner g true, x.corner g false) (a u.1, u.2) (a v.1, v.2) = x.piece g a u v := by
  obtain ⟨z, o⟩ := u
  obtain ⟨z', o'⟩ := v
  cases o <;> cases o' <;> simp only [Corner.get', Slope.corner, keep_get, ite_true, Bool.false_eq_true, ite_false] <;> rfl

def precGrid (x y : Slope q) (a b : Fin R → Fin q) (t : ℚ) (Q : ℕ) : Grid (R + R) :=
  let k := keep fun u : Fin (R + R) => kindOf R u
  let X := (x.corner (-1) true, x.corner (-1) false)
  let Y := (y.corner 1 true, y.corner 1 false)
  Grid.of (fun u v => Corner.get' Y (b k[u].1, k[u].2) (b k[v].1, k[v].2) + Corner.get' X (a k[u].1, k[u].2) (a k[v].1, k[v].2) -
    t * ((if k[u].2 then 1 else 0) + if k[v].2 then 1 else 0) / 2) Q

/-- The linear functions: `f` minus the flagged share, for both scores. -/
def shareGrid (x y : Slope q) (a b : Fin R → Fin q) (u : ℕ) : Vector (Vector ℤ (R + R)) (q + q) :=
  keep fun j => keep fun v => if h : j.val < q then ⌈(x.f ⟨j, h⟩ - flagged a ⟨j, h⟩ (kindOf R v)) * u⌉
    else ⌈(y.f ⟨j - q, by omega⟩ - flagged b ⟨j - q, by omega⟩ (kindOf R v)) * u⌉

def Outline.precision (o : Outline K (q + q)) (x y : Slope q) (a b : Fin R → Fin q) : Setup K (q + q) (R + R) :=
  let T := precGrid x y a b (o.t true) o.q
  let T' := precGrid x y a b (o.t false) o.q
  o.setup (T, T') (shareGrid x y a b o.u) (T.size / o.q, T'.size / o.q)

lemma precision_fits (o : Outline K (q + q)) {x y : Slope q} (hx : ∀ i, 0 < x.c i ∧ 0 < x.f i) (hy : ∀ i, 0 < y.c i ∧ 0 < y.f i)
    (a b : Fin R → Fin q) : FitsPrecision (o.precision x y a b) x y a b o.t := by
  refine ⟨hx, hy, fun e u v => ?_, fun i v => ?_, fun i v => ?_⟩
  · cases e <;> simp only [Outline.precision, Outline.setup, precGrid, Grid.of, keep_get, corner_get, ite_true,
      Bool.false_eq_true, ite_false] <;> exact Int.le_ceil _
  · have : ((Fin.castAdd q i : Fin (q + q)) : ℕ) < q := i.isLt
    simp only [Outline.precision, Outline.setup, shareGrid, keep_get, this, dite_true]
    exact Int.le_ceil _
  · have h : ¬ ((Fin.natAdd q i : Fin (q + q)) : ℕ) < q := by simp
    have e : (⟨(Fin.natAdd q i : Fin (q + q)) - q, by omega⟩ : Fin q) = i := Fin.ext (by simp)
    simp only [Outline.precision, Outline.setup, shareGrid, keep_get, h, dite_false, e]
    exact Int.le_ceil _

/-! ### What an accepted file proves -/

section run
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : Fin K → Bool → ℕ} {d : Ω → Fin (R + R) → ℝ}
  {p : People n → Ω → ℝ} {S : Fin K → Bool → ℝ} {ν : Fin K → Fin R × Bool → ℝ} {C : ℝ} {δ : ℚ}

/-- The file lists the sampled households with weights that are off by the allowed share at most. -/
def Lists' {J : ℕ} (s : Setup K J (R + R)) (d : Ω → Fin (R + R) → ℝ) (X : People n → Ω) (D : Fin K → Bool → Shelf (R + R)) : Prop :=
  ∃ y : People n → Pack (R + R), (∀ g c, Covers s.C (D g c) fun i => y ⟨g, c, i⟩) ∧
    ∀ i, Near (s.ρ : ℝ) (fun v => (stamp (y i) v : ℝ)) (d (X i))

lemma verdict_and {J Z : ℕ} {s : Setup K J Z} {D : Fin K → Bool → Shelf Z} {r : ℚ} {L : Fin K → Fin K → ℚ} {e : Fin K → ℚ}
    (h : s.verdict δ D r L e = true) : s.Sane ∧ Keeps s.top s.B s.P s.G s.H δ ∧ s.accepts D r L e = true := by
  simpa [Setup.verdict, and_assoc] using h

omit [DecidableEq Ω] in
lemma law_nonneg {top : ℚ} {Q : (People n → Ω) → ℝ} (hS : Survey d p S ν top C Q) (E : (People n → Ω) → Prop) (δ0 : 0 ≤ C * δ)
    [DecidablePred E] (h : ∀ X, E X) : 1 - C * δ ≤ ∑ X, if E X then Q X else 0 := by
  simp only [h, ite_true, hS.joint.2]; linarith

open Classical in
/-- **AUROC.** The files that the program accepts are true on every blend, with probability at least `1 - C δ`. -/
theorem rank_run (o : Outline K 0) (a b : Fin R → Fin q) {Q : (People n → Ω) → ℝ} (hS : Survey d p S ν o.top C Q)
    (δ0 : 0 ≤ C * δ) :
    1 - C * δ ≤ ∑ X, if (∀ D r L e, Lists' (o.rank a b) d X D → (o.rank a b).verdict δ D r L e = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) → 0 < ∑ z, mixOf ν w (z, false) →
        rankScore b (mixOf ν w) - rankScore a (mixOf ν w) ≤ (1 - r) * o.t false + r * o.t true) then Q X else 0 := by
  by_cases hs : (o.rank a b).Sane ∧ Keeps (o.rank a b).top (o.rank a b).B (o.rank a b).P (o.rank a b).G (o.rank a b).H δ
  · refine (rank_certificate (s := o.rank a b) hS hs.1 hs.2 (rank_fits o a b)).trans
      (sum_le_sum fun X _ => ite_le_ite (hS.joint.1 X) fun h D r L e hD hv => ?_)
    obtain ⟨y, h1, h2⟩ := hD
    exact h r ⟨y, D, L, e, h1, h2, (verdict_and hv).2.2⟩
  · exact law_nonneg hS _ δ0 fun X D r L e _ hv => (hs ⟨(verdict_and hv).1, (verdict_and hv).2.1⟩).elim

open Classical in
/-- **Average precision.** The files that the program accepts are true on every blend, with probability at least `1 - C δ`. -/
theorem precision_run (o : Outline K (q + q)) {x y : Slope q} (hx : ∀ i, 0 < x.c i ∧ 0 < x.f i) (hy : ∀ i, 0 < y.c i ∧ 0 < y.f i)
    (a b : Fin R → Fin q) {Q : (People n → Ω) → ℝ} (hS : Survey d p S ν o.top C Q) (δ0 : 0 ≤ C * δ) :
    1 - C * δ ≤ ∑ X, if (∀ D r L e, Lists' (o.precision x y a b) d X D → (o.precision x y a b).verdict δ D r L e = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
        avgPrecision b (mixOf ν w) - avgPrecision a (mixOf ν w) ≤ (1 - r) * o.t false + r * o.t true) then Q X else 0 := by
  by_cases hs : (o.precision x y a b).Sane ∧ Keeps (o.precision x y a b).top (o.precision x y a b).B (o.precision x y a b).P
      (o.precision x y a b).G (o.precision x y a b).H δ
  · refine (precision_certificate (s := o.precision x y a b) hS hs.1 hs.2 (precision_fits o hx hy a b)).trans
      (sum_le_sum fun X _ => ite_le_ite (hS.joint.1 X) fun h D r L e hD hv => ?_)
    obtain ⟨z, h1, h2⟩ := hD
    exact h r ⟨z, D, L, e, h1, h2, (verdict_and hv).2.2⟩
  · exact law_nonneg hS _ δ0 fun X D r L e _ hv => (hs ⟨(verdict_and hv).1, (verdict_and hv).2.1⟩).elim

end run
end BlendAudit
