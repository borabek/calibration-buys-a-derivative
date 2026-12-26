import BlendAudit.BothWays
import BlendAudit.RatesBalance

/-!
# Orders and visits

A set of `q` groups, `q` a prime, takes seats in `2 t` orders: `r ↦ j * r mod q` for `j = 1, …, t`, forwards and backwards.
For several sets the visits are dealt out: one set at a time, and each order in turn.
-/

open Finset

namespace BlendAudit

/-- The minimum of two seats is a sum over the seats before them. -/
lemma seats_min {q a : ℕ} (ha : a < q) (b : ℕ) : ∑ r ∈ range q, (if r ≤ a then (1:ℝ) else 0) * (if r ≤ b then 1 else 0) = min ((a:ℝ) + 1) (b + 1) := by
  have e : ∀ r, (if r ≤ a then (1:ℝ) else 0) * (if r ≤ b then 1 else 0) = if r ≤ min a b then 1 else 0 := fun r => by
    by_cases c : r ≤ a <;> by_cases d : r ≤ b <;> simp [c, d]
  rw [sum_congr rfl fun r _ => e r, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : (range q).filter (fun r => r ≤ min a b) = range (min a b + 1) := by
    ext r; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]; push_cast; rw [min_add_add_right]

variable {q : ℕ} [Fact q.Prime]

/-- Seats from which the sums over the last places are the sums of an order, forwards or backwards. -/
lemma exists_seats {j : ℕ} (h1 : 1 ≤ j) (h2 : j < q) (back : Bool) : ∃ f : Fin q → ℕ, (∀ x, f x < q) ∧
    ∀ z : Fin q → ℝ, ∑ r ∈ range q, (∑ x, if r ≤ f x then z x else 0) ^ 2 =
      if back then ∑ r ∈ range q, run (circle j) z (r + 1) ^ 2 else ∑ r ∈ range q, (∑ x, z x - run (circle j) z r) ^ 2 := by
  let E := Equiv.ofBijective _ (turn_bij (p := q) h1 h2)
  have S : ∀ F : Fin q → ℝ, ∑ x, F x = ∑ i ∈ range q, if h : i < q then F (E ⟨i, h⟩) else 0 := fun F => by
    rw [← E.sum_comp, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < q then F (E ⟨i, h⟩) else 0) q]
    exact sum_congr rfl fun i _ => by simp
  have T : ∀ z : Fin q → ℝ, ∀ i ∈ range q, (if h : i < q then z (E ⟨i, h⟩) else 0) = z (turn j i) := fun z i hi => by rw [dif_pos (mem_range.1 hi)]; rfl
  cases back
  · refine ⟨fun x => (E.symm x).val, fun x => (E.symm x).2, fun z => ?_⟩
    simp only [Bool.false_eq_true, if_false]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    congr 1
    rw [run_circle j z hr.le, ← sum_turn h1 h2 z, S]
    have : ∀ i ∈ range q, (if h : i < q then (if r ≤ (E.symm (E ⟨i, h⟩)).val then z (E ⟨i, h⟩) else 0) else 0) = z (turn j i) - if i < r then z (turn j i) else 0 := fun i hi => by
      rw [dif_pos (mem_range.1 hi), Equiv.symm_apply_apply]
      by_cases c : r ≤ i
      · rw [if_pos c, if_neg (by omega), sub_zero]; rfl
      · rw [if_neg c, if_pos (by omega), sub_self]
    rw [sum_congr rfl this, sum_sub_distrib, ← sum_filter]
    congr 2; ext i; simp only [mem_filter, mem_range]; omega
  · refine ⟨fun x => q - 1 - (E.symm x).val, fun x => by have := prime_pos (p := q); show q - 1 - _ < q; omega, fun z => ?_⟩
    simp only [if_true]
    rw [← sum_range_reflect (fun r => run (circle j) z (r + 1) ^ 2)]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    congr 1
    rw [run_circle j z (by omega), S]
    have : ∀ i ∈ range q, (if h : i < q then (if r ≤ q - 1 - (E.symm (E ⟨i, h⟩)).val then z (E ⟨i, h⟩) else 0) else 0) = if i < q - 1 - r + 1 then z (turn j i) else 0 := fun i hi => by
      have hi := mem_range.1 hi
      rw [dif_pos hi, Equiv.symm_apply_apply]
      by_cases c : r ≤ q - 1 - i
      · rw [if_pos c, if_pos (by omega)]; rfl
      · rw [if_neg c, if_neg (by omega)]
    rw [sum_congr rfl this, ← sum_filter]
    congr 1; ext i; simp only [mem_filter, mem_range]; omega

lemma sum_two_mul (f : ℕ → ℝ) (t : ℕ) : ∑ c ∈ range (2 * t), f c = ∑ i ∈ range t, (f (2 * i) + f (2 * i + 1)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- **Seats for `2 t` turns.** No real weights are balanced. -/
lemma exists_turns {t : ℕ} (ht : 1 ≤ t) (hq : t < q) : ∃ f : ℕ → Fin q → ℕ, (∀ c x, f c x < q) ∧
    ∀ z : Fin q → ℝ, ((t:ℝ) + 1) ^ 2 / 42 * ∑ x, z x ^ 2 ≤ ∑ c ∈ range (2 * t), ∑ r ∈ range q, (∑ x, if r ≤ f c x then z x else 0) ^ 2 := by
  have ex : ∀ c : ℕ, ∃ f : Fin q → ℕ, (∀ x, f x < q) ∧ (c < 2 * t → ∀ z : Fin q → ℝ, ∑ r ∈ range q, (∑ x, if r ≤ f x then z x else 0) ^ 2 =
      if c % 2 = 1 then ∑ r ∈ range q, run (circle (c / 2 + 1)) z (r + 1) ^ 2 else ∑ r ∈ range q, (∑ x, z x - run (circle (c / 2 + 1)) z r) ^ 2) := fun c => by
    by_cases h : c < 2 * t
    · obtain ⟨f, a, b⟩ := exists_seats (q := q) (j := c / 2 + 1) (by omega) (by omega) (decide (c % 2 = 1))
      exact ⟨f, a, fun _ z => by rw [b z]; simp only [decide_eq_true_eq]⟩
    · exact ⟨fun _ => 0, fun _ => prime_pos (p := q), fun h' => absurd h' h⟩
  choose f a b using ex
  refine ⟨f, a, fun z => ?_⟩
  have key := both_ways z ht hq
  have pi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) (sum_nonneg fun _ _ => sq_nonneg _)).trans (key.trans (le_of_eq ?_))
  rw [sum_two_mul, show Icc 1 t = Ico 1 (t + 1) by ext x; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun i hi => ?_
  have hi : i < t := by simpa using hi
  rw [b _ (by omega) z, b _ (by omega) z, if_neg (by omega), if_pos (by omega), show 2 * i / 2 + 1 = 1 + i by omega, show (2 * i + 1) / 2 + 1 = 1 + i by omega, sum_add_distrib, add_comm]

/-- Visits dealt out to `u` sets and, for each set, to `T` turns. -/
lemma deal {J u T : ℕ} (hu : 1 ≤ u) (hT : 1 ≤ T) (h : u * T ≤ J) (X : ℕ → ℕ → ℝ) (hX : ∀ s c, 0 ≤ X s c) :
    (J:ℝ) / (2 * (u * T : ℕ)) * ∑ s ∈ range u, ∑ c ∈ range T, X s c ≤ ∑ j : Fin J, X (j % u) (j / u % T) := by
  have := pick_sum (J := J) (J' := u * T) (Nat.mul_pos hu hT) h (fun i => X ((i - 1) % u) ((i - 1) / u)) fun _ => hX _ _
  have e1 : ∀ j : Fin J, X ((pick (u * T) j - 1) % u) ((pick (u * T) j - 1) / u) = X (j % u) (j / u % T) := fun j => by
    rw [pick, Nat.add_sub_cancel, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
  have e2 : ∑ i ∈ Icc 1 (u * T), X ((i - 1) % u) ((i - 1) / u) = ∑ s ∈ range u, ∑ c ∈ range T, X s c := by
    rw [show Icc 1 (u * T) = Ico 1 (u * T + 1) by ext x; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range, sum_comm]
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    clear this h hT e1
    induction T with
    | zero => simp
    | succ T ih =>
      rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      have := mem_range.1 hs
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, add_zero]
  rwa [e2, sum_congr rfl fun j _ => e1 j] at this

end BlendAudit
