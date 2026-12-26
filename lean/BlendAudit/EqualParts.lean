import BlendAudit.OwnedPlaces
import BlendAudit.OrderedSums

/-!
# Equal parts cost a logarithm

There are `2k` groups and two calibrated scores with outcome rate one half such that `B` wins on no blend of `k` equal parts, and still wins on the uniform blend, by order `log k / k²`.
With free weights on `k` groups the hidden win is at most of order `1 / k²`.
The weights of a blend of `k` equal parts differ from the uniform weights by odd multiples of `1 / (2k)`, and three orders of the groups make their partial sums large.
-/

open Finset

namespace BlendAudit

open ThreeOrders

/-- A blend of `k` equal parts. A group may be used more than once. -/
def EqualParts {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) : Prop := IsBlend v ∧ ∀ g, ∃ m : ℕ, v g = m / k

section places

variable {n h : ℕ} (hn : 3 ^ h ≤ 2 * n)

lemma groups_pos {n h : ℕ} (hn : 3 ^ h ≤ 2 * n) : 0 < 2 * n := lt_of_lt_of_le (by positivity) hn

/-- The groups in the order `0`, then in the order `1`, then in the order `2`. -/
noncomputable def listed (m : ℕ) : Fin (2 * n) := order (m / (2 * n)) h hn ⟨m % (2 * n), Nat.mod_lt _ (groups_pos hn)⟩

/-- The same list, followed by its mirror image. -/
noncomputable def owner (m : ℕ) : Fin (2 * n) := if m < 3 * (2 * n) then listed hn m else listed hn (6 * (2 * n) - 1 - m)

lemma listed_block (s r : ℕ) (hr : r < 2 * n) : listed hn (2 * n * s + r) = order s h hn ⟨r, hr⟩ := by
  have p := groups_pos hn
  unfold listed
  have a : (2 * n * s + r) / (2 * n) = s := by rw [Nat.mul_add_div p, Nat.div_eq_of_lt hr, add_zero]
  have b : (2 * n * s + r) % (2 * n) = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [a, b]

/-- Every block of the list contains every group once. -/
lemma sum_block (z : Fin (2 * n) → ℝ) (s : ℕ) : ∑ r ∈ range (2 * n), z (listed hn (2 * n * s + r)) = ∑ g, z g := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => z (listed hn (2 * n * s + r)))]
  simp only [listed_block hn s _ (Fin.is_lt _)]
  exact Equiv.sum_comp (order s h hn) z

lemma sum_listed (z : Fin (2 * n) → ℝ) : ∑ m ∈ range (3 * (2 * n)), z (listed hn m) = 3 * ∑ g, z g := by
  rw [mul_comm 3, sum_three (2 * n) fun m => z (listed hn m), sum_block, sum_block, sum_block]; ring

lemma sum_owner (z : Fin (2 * n) → ℝ) : ∑ m ∈ range (6 * (2 * n)), z (owner hn m) = 6 * ∑ g, z g := by
  rw [show 6 * (2 * n) = 3 * (2 * n) + 3 * (2 * n) by ring, sum_range_add]
  have a : ∑ m ∈ range (3 * (2 * n)), z (owner hn m) = 3 * ∑ g, z g := by
    rw [← sum_listed hn]; exact sum_congr rfl fun m hm => by rw [owner, ite_eq_left (mem_range.1 hm)]
  have b : ∑ m ∈ range (3 * (2 * n)), z (owner hn (3 * (2 * n) + m)) = 3 * ∑ g, z g := by
    rw [← sum_listed hn, ← sum_range_reflect]
    exact sum_congr rfl fun m hm => by
      have := mem_range.1 hm
      rw [owner, ite_eq_right (by omega)]; congr 2; omega
  rw [a, b]; ring

lemma owner_fair : Fair (6 * (2 * n)) 6 (owner hn) where
  pos := by norm_num
  count g := by
    have := sum_owner hn fun g' => if g' = g then (1:ℝ) else 0
    rw [sum_boole] at this
    simp only [sum_ite_eq', mem_univ, if_true, mul_one] at this
    exact_mod_cast this
  mirror m hm := by
    have p := groups_pos hn
    unfold owner
    by_cases c : m < 3 * (2 * n)
    · rw [ite_eq_left c, ite_eq_right (by omega)]; congr 1; omega
    · rw [ite_eq_right c, ite_eq_left (by omega)]

/-- Behind full blocks only the last block counts, if the weights add up to zero. -/
lemma run_block {z : Fin (2 * n) → ℝ} (hz : ∑ g, z g = 0) {s r : ℕ} (hs : s < 3) (hr : r ≤ 2 * n) :
    run (owner hn) z (2 * n * s + r) = ∑ q ∈ range r, z (listed hn (2 * n * s + q)) := by
  have full : ∀ s ≤ 3, ∑ m ∈ range (2 * n * s), z (listed hn m) = 0 := fun s _ => by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.mul_succ, sum_range_add, ih (by omega), sum_block, hz, add_zero]
  have e : run (owner hn) z (2 * n * s + r) = ∑ m ∈ range (2 * n * s + r), z (listed hn m) := sum_congr rfl fun m hm => by
    rw [owner, ite_eq_left]
    have a := mem_range.1 hm
    have b : 2 * n * s ≤ 2 * n * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [e, sum_range_add, full s hs.le, zero_add]

/-- The mean of two neighbours is no larger in square than the mean of the squares. -/
lemma half_le (f : ℕ → ℝ) (N : ℕ) : ∑ r ∈ range N, half f r ^ 2 ≤ ∑ r ∈ range (N + 1), (∑ q ∈ range r, f q) ^ 2 := by
  have a := sum_range_succ (fun r => (∑ q ∈ range r, f q) ^ 2) N
  have b := sum_range_succ' (fun r => (∑ q ∈ range r, f q) ^ 2) N
  have c : ∑ r ∈ range N, half f r ^ 2 ≤ ∑ r ∈ range N, ((∑ q ∈ range r, f q) ^ 2 + (∑ q ∈ range (r + 1), f q) ^ 2) / 2 := sum_le_sum fun r _ => by
    rw [half, sum_range_succ]; nlinarith [sq_nonneg (f r)]
  rw [← sum_div, sum_add_distrib] at c
  have d : (0:ℝ) ≤ (∑ q ∈ range N, f q) ^ 2 := sq_nonneg _
  simp only [range_zero, sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at b
  linarith

/-- **The partial sums are large.** Odd weights with sum zero have large partial sums along the places. -/
lemma runs_large (hlt : 3 ^ h < 2 * n) {z : Fin (2 * n) → ℝ} (hz : ∑ g, z g = 0) (odd : ∀ g, ∃ m : ℤ, z g = 2 * m + 1) :
    2 * (3 ^ h * ((8 * (h:ℝ) + 1) / 36)) ≤ ∑ k : Fin (6 * (2 * n) + 1), run (owner hn) z k ^ 2 := by
  have p := groups_pos hn
  let f : ℕ → ℝ := fun i => if hi : i < (2 * n) then z ⟨i, hi⟩ else 1
  have hf : ∀ i < 3 ^ h, ∃ m : ℤ, f i = 2 * m + 1 := fun i hi => by simp only [f]; rw [dite_eq_left (hi.trans hlt)]; exact odd _
  have three := three_orders h f hf
  have block : ∀ s < 3, ∑ r ∈ range (3 ^ h), half (fun q => f (leaf s h q)) r ^ 2 ≤ ∑ r ∈ range (2 * n), run (owner hn) z ((2 * n) * s + r) ^ 2 := fun s hs => by
    refine (half_le _ _).trans ?_
    have sub : range (3 ^ h + 1) ⊆ range (2 * n) := range_subset_range.2 hlt
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    rw [run_block hn hz hs (by omega)]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    have hq' : q < 3 ^ h := by have := mem_range.1 hq; omega
    rw [listed_block hn s q (hq'.trans hlt)]
    have v : (order s h hn ⟨q, hq'.trans hlt⟩) = ⟨leaf s h q, (leaf_lt s h q).trans hlt⟩ := Fin.ext (by rw [order_val]; simp only [place, hq', if_true])
    rw [v]; simp only [f]; rw [dite_eq_left ((leaf_lt s h q).trans hlt)]
  have first : ∑ σ : Fin 3, ∑ r ∈ range (3 ^ h), half (fun q => f (leaf σ h q)) r ^ 2 ≤ ∑ k ∈ range ((2 * n) * 3), run (owner hn) z k ^ 2 := by
    rw [sum_three (2 * n) fun k => run (owner hn) z k ^ 2, Fin.sum_univ_three]
    exact add_le_add (add_le_add (block 0 (by norm_num)) (block 1 (by norm_num))) (block 2 (by norm_num))
  have H := owner_fair hn
  rw [Fin.sum_univ_eq_sum_range (fun k => run (owner hn) z k ^ 2) (6 * (2 * n) + 1), show 6 * (2 * n) + 1 = (2 * n) * 3 + ((2 * n) * 3 + 1) by ring, sum_range_add]
  have second : ∑ k ∈ range ((2 * n) * 3), run (owner hn) z k ^ 2 ≤ ∑ k ∈ range ((2 * n) * 3 + 1), run (owner hn) z ((2 * n) * 3 + k) ^ 2 := by
    rw [← sum_range_reflect (fun k => run (owner hn) z ((2 * n) * 3 + k) ^ 2)]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ _)) fun _ _ _ => sq_nonneg _) (le_of_eq ?_)
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [show (2 * n) * 3 + ((2 * n) * 3 + 1 - 1 - k) = 6 * (2 * n) - k by omega, H.run_mirror z (by omega), hz]; ring
  linarith

end places
end BlendAudit
