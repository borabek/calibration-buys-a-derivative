import Mathlib

/-!
# Three orders of one set

Odd integers sit on the `3 ^ h` leaves of the complete ternary tree. Each cyclic order of the children, used at every node, orders the leaves.
Then the partial sums have a mean square of order `h` in at least one of the three orders, however the integers are chosen.
The proof splits the variance of the partial sums at the root and goes on by induction.
-/

open Finset

namespace BlendAudit.ThreeOrders

/-- Numbers on the leaves of the complete ternary tree of depth `h`. -/
def Tree : ℕ → Type
  | 0 => ℝ
  | h + 1 => Fin 3 → Tree h

/-- Sum of all leaves. -/
def tot : (h : ℕ) → Tree h → ℝ
  | 0, x => x
  | h + 1, x => tot h (x 0) + tot h (x 1) + tot h (x 2)

/-- Sum of the siblings that come before child `c`, if the children are visited in the order `σ, σ + 1, σ + 2`. -/
def before (X : Fin 3 → ℝ) (σ c : Fin 3) : ℝ :=
  if c = σ then 0 else if c = σ + 1 then X σ else X σ + X (σ + 1)

/-- Mean over the leaves of the sum before the leaf plus half the leaf. -/
noncomputable def mean (σ : Fin 3) : (h : ℕ) → Tree h → ℝ
  | 0, x => (show ℝ from x) / 2
  | h + 1, x => (∑ c, (before (fun d => tot h (x d)) σ c + mean σ h (x c))) / 3

/-- Mean over the leaves of the square of the same number. -/
noncomputable def square (σ : Fin 3) : (h : ℕ) → Tree h → ℝ
  | 0, x => (show ℝ from x) ^ 2 / 4
  | h + 1, x => (∑ c, (before (fun d => tot h (x d)) σ c ^ 2 + 2 * before (fun d => tot h (x d)) σ c * mean σ h (x c) + square σ h (x c))) / 3

/-- All sums below a node are at least one in absolute value. This is what odd integers give. -/
def Big : (h : ℕ) → Tree h → Prop
  | 0, x => 1 ≤ (show ℝ from x) ^ 2
  | h + 1, x => 1 ≤ tot (h + 1) x ^ 2 ∧ ∀ c, Big h (x c)

lemma Big.tot_sq : ∀ {h : ℕ} {x : Tree h}, Big h x → 1 ≤ tot h x ^ 2
  | 0, _, hx => hx
  | _ + 1, _, hx => hx.1

lemma mean_zero (σ : Fin 3) (x : Tree 0) : mean σ 0 x = tot 0 x / 2 := rfl
lemma square_zero (σ : Fin 3) (x : Tree 0) : square σ 0 x = tot 0 x ^ 2 / 4 := rfl

/-- The three means add up to three halves of the total. -/
lemma sum_mean : ∀ (h : ℕ) (x : Tree h), mean 0 h x + mean 1 h x + mean 2 h x = 3 / 2 * tot h x
  | 0, x => by simp only [mean_zero]; ring
  | h + 1, x => by
    have a := sum_mean h (x 0); have b := sum_mean h (x 1); have c := sum_mean h (x 2)
    simp only [mean, tot, before, Fin.sum_univ_three]
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
    linarith

/-- The variance over the leaves, summed over the three orders, grows with the depth. -/
lemma variance_grows : ∀ (h : ℕ) (x : Tree h), Big h x →
    (8 * h + 1 - tot h x ^ 2) / 36 ≤ ∑ σ, (square σ h x - mean σ h x ^ 2)
  | 0, x, hx => by
    have : 1 ≤ tot 0 x ^ 2 := hx.tot_sq
    have e : ∀ σ : Fin 3, square σ 0 x - mean σ 0 x ^ 2 = 0 := fun σ => by rw [mean_zero, square_zero]; ring
    simp only [e, sum_const_zero]; push_cast; linarith
  | h + 1, x, hx => by
    have i0 := variance_grows h (x 0) (hx.2 0); have i1 := variance_grows h (x 1) (hx.2 1); have i2 := variance_grows h (x 2) (hx.2 2)
    have t0 := (hx.2 0).tot_sq; have t1 := (hx.2 1).tot_sq; have t2 := (hx.2 2).tot_sq
    have m0 := sum_mean h (x 0); have m1 := sum_mean h (x 1); have m2 := sum_mean h (x 2)
    simp only [square, mean, tot, before, Fin.sum_univ_three] at i0 i1 i2 ⊢
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] 
    simp only [Fin.isValue, ite_true, show ((1 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 0) = False by decide, show ((0 : Fin 3) = 1) = False by decide,
      show ((2 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false] 
    generalize tot h (x 0) = X at *; generalize tot h (x 1) = Y at *; generalize tot h (x 2) = Z at *
    generalize square 0 h (x 0) = q00 at *; generalize square 1 h (x 0) = q10 at *; generalize square 2 h (x 0) = q20 at *
    generalize square 0 h (x 1) = q01 at *; generalize square 1 h (x 1) = q11 at *; generalize square 2 h (x 1) = q21 at *
    generalize square 0 h (x 2) = q02 at *; generalize square 1 h (x 2) = q12 at *; generalize square 2 h (x 2) = q22 at *
    generalize mean 0 h (x 0) = p00 at *; generalize mean 1 h (x 0) = p10 at *
    generalize mean 0 h (x 1) = p01 at *; generalize mean 1 h (x 1) = p11 at *
    generalize mean 0 h (x 2) = p02 at *; generalize mean 1 h (x 2) = p12 at *
    have e0 : mean 2 h (x 0) = 3 / 2 * X - p00 - p10 := by linarith
    have e1 : mean 2 h (x 1) = 3 / 2 * Y - p01 - p11 := by linarith
    have e2 : mean 2 h (x 2) = 3 / 2 * Z - p02 - p12 := by linarith
    rw [e0] at i0; rw [e1] at i1; rw [e2] at i2; rw [e0, e1, e2]
    push_cast
    have key : ∀ u0 u1 u2 : ℝ, (u0 + u1 + u2) ^ 2 ≤ 3 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := fun u0 u1 u2 => by nlinarith [sq_nonneg (u0 - u1), sq_nonneg (u1 - u2), sq_nonneg (u0 - u2)]
    have k1 := key (p00 - (X + p01)) (Y + Z + p10 - p11) (Z + (3 / 2 * X - p00 - p10) - (Z + X + (3 / 2 * Y - p01 - p11)))
    have k2 := key (X + p01 - (X + Y + p02)) (p11 - (Y + p12)) (Z + X + (3 / 2 * Y - p01 - p11) - (3 / 2 * Z - p02 - p12))
    have k3 := key (p00 - (X + Y + p02)) (Y + Z + p10 - (Y + p12)) (Z + (3 / 2 * X - p00 - p10) - (3 / 2 * Z - p02 - p12))
    linarith [k1, k2, k3, i0, i1, i2, t0, t1, t2]

/-- **Three orders.** The mean square of the partial sums over the leaves, summed over the three orders. -/
theorem sum_square_ge {h : ℕ} {x : Tree h} (hx : Big h x) : (8 * (h:ℝ) + 1) / 36 ≤ ∑ σ, square σ h x := by
  have a := variance_grows h x hx
  have b := sum_mean h x
  have t := hx.tot_sq
  simp only [Fin.sum_univ_three] at a ⊢
  have c : (mean 0 h x + mean 1 h x + mean 2 h x) ^ 2 ≤ 3 * (mean 0 h x ^ 2 + mean 1 h x ^ 2 + mean 2 h x ^ 2) := by
    nlinarith [sq_nonneg (mean 0 h x - mean 1 h x), sq_nonneg (mean 1 h x - mean 2 h x), sq_nonneg (mean 0 h x - mean 2 h x)]
  rw [b] at c
  linarith

end BlendAudit.ThreeOrders
