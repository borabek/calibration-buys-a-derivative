import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# A checker for blends that match evenly spaced levels

All shifts of the levels are cut into short intervals. On each interval a certificate is a function of the place and one multiplier for each level. Together they bound from below the squared distance,
up to a constant, of every matched blend that avoids the groups of a mask. The checker verifies in whole numbers that the certificates are correct at both ends of the interval, and that every choice
of `k` groups avoids one of the masks. What a successful check means is proved in `LevelCells.lean`.
-/

namespace BlendAudit.Levels

/-- Sum of the products of the entries. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

/-- Sum of `a * b ^ 2` over the entries. -/
def dotSq : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * (b * b) + dotSq l m
  | _, _ => 0

/-- A family of groups on places of a circle, with sums that the checker uses: masses in halves, weights in `1/Om`, distances in `1/La`. -/
structure Family where
  k : ℕ
  Om : ℤ
  La : ℤ
  R : ℤ
  mass : List (List ℤ)
  wt : List ℤ
  wd : List ℤ
  /-- mass of the blend at a place, and before it, in `1/(2 Om)` -/
  om : List ℤ
  cl : List ℤ
  /-- masses of the groups before a place, in halves -/
  low : List (List ℤ)
  /-- distance times the difference of the distribution functions of the group and the blend -/
  U : List (List ℤ)

/-- A certificate: the groups it does not cover, a function of the place, the multipliers of the levels, and the bound in between. -/
structure Cert where
  bad : ℕ
  E : List ℤ
  L : List ℤ
  B : ℤ

/-- The shifts in `[T / Z, (T + 1) / Z]`, the places of the levels, and the heights of the groups at the levels, less the levels, in `1/D`, at both ends. -/
structure Cell where
  T : ℕ
  Z : ℕ
  D : ℤ
  h : ℤ
  q : List ℕ
  YA : List (List ℤ)
  YB : List (List ℤ)
  certs : List Cert

/-- Every group outside the mask has at least the value `B` at both ends. -/
def rows (a b B : ℤ) (E L : List ℤ) : ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | m, u :: U, y :: Y, z :: Z => (m % 2 == 1 || (decide (B ≤ a * dot u E + b * dot y L) && decide (B ≤ a * dot u E + b * dot z L))) && rows a b B E L (m / 2) U Y Z
  | _, _, _, _ => true

def Cert.ok (F : Family) (C : Cell) (c : Cert) : Bool :=
  c.E.length == F.wd.length && c.L.length == F.k && decide (dot F.wd c.E = 0) && decide (c.L.sum = 0) && decide (F.Om * C.D * (dotSq F.wd c.E + C.h) ≤ c.B) &&
    rows (C.D * F.R) F.Om c.B c.E c.L c.bad F.U C.YA C.YB

/-- Every choice of groups avoids the mask of one certificate. -/
def Cell.covers (sets : List ℕ) (C : Cell) : Bool := sets.all fun s => C.certs.any fun c => (s &&& c.bad) == 0

/-- One height: `y / D` is the height of a group at the level `n / (k Z)`, less the level, if the level falls into the jump at a place with these sums. -/
def heightOk (F : Family) (C : Cell) (n : ℤ) (q : ℕ) (m l y : ℤ) : Bool :=
  decide (y * (2 * F.om.getD q 0 * (F.k * C.Z)) = C.D * (F.k * C.Z * l * F.om.getD q 0 + (2 * F.Om * n - F.k * C.Z * F.cl.getD q 0) * m - 2 * F.om.getD q 0 * n))

def heights (F : Family) (C : Cell) (t : ℤ) (Y : List (List ℤ)) : Bool :=
  (List.range F.mass.length).all fun g => (List.range F.k).all fun j =>
    heightOk F C (j * C.Z + t) (C.q.getD j 0) ((F.mass.getD g []).getD (C.q.getD j 0) 0) ((F.low.getD g []).getD (C.q.getD j 0) 0) ((Y.getD g []).getD j 0)

def Cell.places (F : Family) (C : Cell) : Bool :=
  (List.range F.k).all fun j => decide (C.q.getD j 0 < F.wd.length) && decide (F.k * C.Z * F.cl.getD (C.q.getD j 0) 0 ≤ 2 * F.Om * (j * C.Z + C.T)) &&
    decide (2 * F.Om * (j * C.Z + C.T + 1) ≤ F.k * C.Z * (F.cl.getD (C.q.getD j 0) 0 + F.om.getD (C.q.getD j 0) 0))

def Cell.ok (F : Family) (sets : List ℕ) (C : Cell) : Bool :=
  decide (0 < C.Z) && decide (0 < C.D) && C.YA.length == F.mass.length && C.YB.length == F.mass.length && C.places F && heights F C C.T C.YA && heights F C (C.T + 1) C.YB && C.certs.all (Cert.ok F C) && C.covers sets

end BlendAudit.Levels
