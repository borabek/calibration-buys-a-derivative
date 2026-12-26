import Mathlib

/-!
# Certificates in exact arithmetic

Input: counts of positives and negatives by group and score level for two scores, a rational `t`, and a
certificate `(L, d, N)`. If the finite check passes, then on **every** blend of the groups the AUROC of `B`
exceeds the AUROC of `A` by at most `t`. No assumption on calibration or prevalence.
-/

open Finset

namespace BlendAudit

/-- Ties count one half. -/
def half (l m : ℕ) : ℚ := if m < l then 1 else if l = m then 1 / 2 else 0

variable {n : ℕ}

/-- Counts by group and score level. -/
structure Table (n q : ℕ) where
  pos : Fin n → Fin q → ℚ
  neg : Fin n → Fin q → ℚ

namespace Table
variable {q : ℕ} (T : Table n q)

/-- Correctly ranked pairs, positive from `i`, negative from `j`. -/
def wins (i j : Fin n) : ℚ := ∑ l, T.pos i l * ∑ m, T.neg j m * half l m

/-- All pairs, positive from `i`, negative from `j`. -/
def all (i j : Fin n) : ℚ := (∑ l, T.pos i l) * ∑ m, T.neg j m

/-- AUROC when every person of group `i` has weight `w i`. -/
noncomputable def auroc (w : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, w i * w j * (T.wins i j : ℝ)) / ∑ i, ∑ j, w i * w j * (T.all i j : ℝ)

end Table

/-- The finite check, on matrices. -/
def Valid (U P : Fin n → Fin n → ℚ) (t : ℚ) (L N : Fin n → Fin n → ℚ) (d : Fin n → ℚ) : Prop :=
  (∀ r, 0 ≤ d r) ∧ (∀ i j, 0 ≤ N i j) ∧
    ∀ i j, t * (P i j + P j i) - (U i j + U j i) = (∑ r, d r * L i r * L j r) + N i j

instance (U P : Fin n → Fin n → ℚ) (t : ℚ) (L N : Fin n → Fin n → ℚ) (d : Fin n → ℚ) :
    Decidable (Valid U P t L N d) := by unfold Valid; infer_instance

lemma sum_symm (M : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    ∑ i, ∑ j, w i * w j * (M i j + M j i) = 2 * ∑ i, ∑ j, w i * w j * M i j := by
  have h : ∑ i, ∑ j, w i * w j * M j i = ∑ i, ∑ j, w i * w j * M i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [mul_add, sum_add_distrib]
  rw [h]; ring

theorem Valid.sound {U P L N : Fin n → Fin n → ℚ} {t : ℚ} {d : Fin n → ℚ} (h : Valid U P t L N d)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, ∑ j, w i * w j * (U i j : ℝ) ≤ t * ∑ i, ∑ j, w i * w j * (P i j : ℝ) := by
  obtain ⟨hd, hN, he⟩ := h
  have e : ∀ i j, w i * w j * ((t : ℝ) * ((P i j : ℝ) + P j i) - ((U i j : ℝ) + U j i))
      = (∑ r, (d r : ℝ) * (w i * L i r) * (w j * L j r)) + w i * w j * N i j := by
    intro i j
    have := congrArg (fun x : ℚ => (x : ℝ)) (he i j)
    push_cast at this
    rw [this, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ => by ring
  have s1 : 0 ≤ ∑ i, ∑ j, ∑ r, (d r : ℝ) * (w i * L i r) * (w j * L j r) := by
    have : ∑ i, ∑ j, ∑ r, (d r : ℝ) * (w i * L i r) * (w j * L j r)
        = ∑ r, (d r : ℝ) * (∑ i, w i * L i r) ^ 2 := by
      calc _ = ∑ i, ∑ r, ∑ j, (d r : ℝ) * (w i * L i r) * (w j * L j r) :=
            sum_congr rfl fun i _ => sum_comm
        _ = ∑ r, ∑ i, ∑ j, (d r : ℝ) * (w i * L i r) * (w j * L j r) := sum_comm
        _ = _ := sum_congr rfl fun r _ => by
            rw [pow_two, sum_mul_sum, mul_sum]
            exact sum_congr rfl fun i _ => by
              rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    exact sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast hd r) (sq_nonneg _)
  have s2 : 0 ≤ ∑ i, ∑ j, w i * w j * (N i j : ℝ) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (by exact_mod_cast hN i j)
  have key : ∑ i, ∑ j, w i * w j * ((t : ℝ) * ((P i j : ℝ) + P j i) - ((U i j : ℝ) + U j i))
      = (∑ i, ∑ j, ∑ r, (d r : ℝ) * (w i * L i r) * (w j * L j r))
        + ∑ i, ∑ j, w i * w j * (N i j : ℝ) := by
    simp only [e, sum_add_distrib]
  have lhs : ∑ i, ∑ j, w i * w j * ((t : ℝ) * ((P i j : ℝ) + P j i) - ((U i j : ℝ) + U j i))
      = t * (2 * ∑ i, ∑ j, w i * w j * (P i j : ℝ)) - 2 * ∑ i, ∑ j, w i * w j * (U i j : ℝ) := by
    rw [← sum_symm (fun i j => (P i j : ℝ)) w, ← sum_symm (fun i j => (U i j : ℝ)) w, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith

/-- The complete check: `A` and `B` describe the same people, and the certificate is valid. -/
def Accepts {q : ℕ} (A B : Table n q) (t : ℚ) (L N : Fin n → Fin n → ℚ) (d : Fin n → ℚ) : Prop :=
  (∀ i, ∑ l, A.pos i l = ∑ l, B.pos i l) ∧ (∀ i, ∑ l, A.neg i l = ∑ l, B.neg i l) ∧
    Valid (fun i j => B.wins i j - A.wins i j) A.all t L N d

instance {q : ℕ} (A B : Table n q) (t : ℚ) (L N : Fin n → Fin n → ℚ) (d : Fin n → ℚ) :
    Decidable (Accepts A B t L N d) := by unfold Accepts; infer_instance

/-- **Verdict for every blend.** -/
theorem Accepts.sound {q : ℕ} {A B : Table n q} {t : ℚ} {L N : Fin n → Fin n → ℚ} {d : Fin n → ℚ}
    (h : Accepts A B t L N d) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, ∑ j, w i * w j * (A.all i j : ℝ)) :
    B.auroc w - A.auroc w ≤ t := by
  obtain ⟨h1, h2, hv⟩ := h
  have hall : B.all = A.all := by
    funext i j
    simp only [Table.all, h1, h2]
  have := hv.sound hw
  unfold Table.auroc
  rw [hall, ← sub_div, div_le_iff₀ hpos]
  refine le_trans (le_of_eq ?_) this
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by push_cast; ring

end BlendAudit
