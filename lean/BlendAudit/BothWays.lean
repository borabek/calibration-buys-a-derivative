import BlendAudit.VisitsReversal

/-!
# Orders read in both directions

`p` groups, `p` a prime, are seen in the orders `r ↦ j * r mod p` for `j = 1, …, t`, each once forwards and once backwards.
Then the sums over the last places cannot all be small, for any real weights: their sum need not be zero.
The reversals for very different event rates use this inside small sets of groups, where the weights of a set may have any sum.
-/

open Finset

namespace BlendAudit

variable {p : ℕ} [Fact p.Prime]

/-- A sum over places against the same sum one place later. -/
lemma run_later (j : ℕ) (z : Fin p → ℝ) : ∑ r ∈ range p, run (circle j) z r ^ 2 ≤ ∑ r ∈ range p, run (circle j) z (r + 1) ^ 2 := by
  have a := sum_range_succ (fun r => run (circle j) z r ^ 2) p
  have b := sum_range_succ' (fun r => run (circle j) z r ^ 2) p
  have c : run (circle j) z 0 = 0 := by simp [run]
  rw [c] at b
  nlinarith [sq_nonneg (run (circle j) z p)]

/-- **Both directions.** No real weights are balanced along the orders `1, …, t` read forwards and backwards. -/
theorem both_ways (z : Fin p → ℝ) {t : ℕ} (ht : 1 ≤ t) (hp : t < p) :
    ((t:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2 + 2) * ∑ g, z g ^ 2 ≤
      ∑ j ∈ Icc 1 t, ∑ r ∈ range p, (run (circle j) z (r + 1) ^ 2 + (∑ g, z g - run (circle j) z r) ^ 2) := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have p0 : (0:ℝ) < p := by linarith
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (t:ℝ) + 1 ≤ p := by exact_mod_cast hp
  set Z := ∑ g, z g with hZ
  set X := ∑ j ∈ Icc 1 t, ∑ r ∈ range p, (run (circle j) z (r + 1) ^ 2 + (Z - run (circle j) z r) ^ 2) with hX
  let y : Fin p → ℝ := fun g => z g - Z / p
  have y0 : ∑ g, y g = 0 := by
    simp only [y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; simp [hZ]
  have y2 : ∑ g, y g ^ 2 = ∑ g, z g ^ 2 - Z ^ 2 / p := by
    have : ∀ g, y g ^ 2 = z g ^ 2 - 2 * (Z / p) * z g + (Z / p) ^ 2 := fun g => by simp only [y]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hZ]
    field_simp; ring
  have ry : ∀ j r, run (circle j) y r = run (circle j) z r - r / p * Z := fun j r => by
    simp only [run, y, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have split : ∀ j, ∑ r ∈ range p, (run (circle j) z r ^ 2 + (Z - run (circle j) z r) ^ 2) ≤
      ∑ r ∈ range p, (run (circle j) z (r + 1) ^ 2 + (Z - run (circle j) z r) ^ 2) := fun j => by
    rw [sum_add_distrib, sum_add_distrib]; linarith [run_later j z]
  have A : ((t:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) * (∑ g, z g ^ 2 - Z ^ 2 / p) ≤ X := by
    rw [← y2]
    refine (runs_apart y y0 ht hp).trans (sum_le_sum fun j _ => (sum_le_sum fun r hr => ?_).trans (split j))
    have r1 : (r:ℝ) / p ≤ 1 := by rw [div_le_one p0]; exact_mod_cast (mem_range.1 hr).le
    have r0 : (0:ℝ) ≤ r / p := by positivity
    rw [ry]
    set θ := (r:ℝ) / p
    set R := run (circle j) z r
    nlinarith [mul_nonneg (mul_nonneg r0 (sub_nonneg.2 r1)) (sq_nonneg Z), mul_nonneg r0 (sq_nonneg R), mul_nonneg (sub_nonneg.2 r1) (sq_nonneg (Z - R))]
  have B : (t:ℝ) * (p * (Z ^ 2 / 2)) ≤ X := by
    have : ∀ j ∈ Icc 1 t, (p:ℝ) * (Z ^ 2 / 2) ≤ ∑ r ∈ range p, (run (circle j) z (r + 1) ^ 2 + (Z - run (circle j) z r) ^ 2) := fun j _ => by
      refine le_trans ?_ (split j)
      have := sum_le_sum fun r (_ : r ∈ range p) => (show Z ^ 2 / 2 ≤ run (circle j) z r ^ 2 + (Z - run (circle j) z r) ^ 2 by nlinarith [sq_nonneg (2 * run (circle j) z r - Z)])
      simpa using this
    have s := sum_le_sum this
    simpa using s
  have C : ((t:ℝ) + 1) ^ 2 * (Z ^ 2 / p) ≤ 2 * X := by
    have a : ((t:ℝ) + 1) ^ 2 * (Z ^ 2 / p) ≤ (t + 1) * Z ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ p0]
      nlinarith [mul_le_mul_of_nonneg_left tp (mul_nonneg (by linarith : (0:ℝ) ≤ t + 1) (sq_nonneg Z))]
    have b : ((t:ℝ) + 1) * Z ^ 2 ≤ t * (p * Z ^ 2) := by
      have : (t:ℝ) + 1 ≤ t * p := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg Z)]
    linarith
  have π2 : (0:ℝ) < 4 * Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at A ⊢
  nlinarith

end BlendAudit
