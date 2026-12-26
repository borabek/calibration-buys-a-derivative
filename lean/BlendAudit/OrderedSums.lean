import BlendAudit.ThreeOrders

/-!
# Partial sums in the three orders

The cyclic orders of the ternary tree as lists of its leaves, which are numbered `0, …, 3 ^ h - 1`, and as permutations of a larger set that leave the other elements in place.
-/

open Finset

namespace BlendAudit.ThreeOrders

/-- The tree with the number `f i` on leaf `i`. -/
def tree : (h : ℕ) → (ℕ → ℝ) → Tree h
  | 0, f => f 0
  | h + 1, f => fun c => tree h fun i => f (c.val * 3 ^ h + i)

/-- The leaf at place `r` in the order `s`: the children of every node are visited in the order `s, s + 1, s + 2`. -/
def leaf (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, r => (r / 3 ^ h + s) % 3 * 3 ^ h + leaf s h (r % 3 ^ h)

lemma leaf_block (s h j r : ℕ) (hr : r < 3 ^ h) : leaf s (h + 1) (3 ^ h * j + r) = (j + s) % 3 * 3 ^ h + leaf s h r := by
  have p : 0 < 3 ^ h := by positivity
  rw [leaf, Nat.mul_add_div p, Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, add_zero]

lemma leaf_lt (s : ℕ) : ∀ (h r : ℕ), leaf s h r < 3 ^ h
  | 0, _ => by simp [leaf]
  | h + 1, r => by
    have a := leaf_lt s h (r % 3 ^ h)
    have b : (r / 3 ^ h + s) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [leaf, pow_succ]
    nlinarith

lemma leaf_inj (s : ℕ) : ∀ (h : ℕ) {a b : ℕ}, a < 3 ^ h → b < 3 ^ h → leaf s h a = leaf s h b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | h + 1, a, b, ha, hb, e => by
    have p : 0 < 3 ^ h := by positivity
    rw [leaf, leaf] at e
    have la := leaf_lt s h (a % 3 ^ h); have lb := leaf_lt s h (b % 3 ^ h)
    have d : (a / 3 ^ h + s) % 3 = (b / 3 ^ h + s) % 3 := by
      have := congrArg (· / 3 ^ h) e
      simp only [mul_comm _ (3 ^ h), Nat.mul_add_div p, Nat.div_eq_of_lt la, Nat.div_eq_of_lt lb, add_zero] at this
      exact this
    have m : a % 3 ^ h = b % 3 ^ h := leaf_inj s h (Nat.mod_lt _ p) (Nat.mod_lt _ p) (by rw [d] at e; exact Nat.add_left_cancel e)
    have da : a / 3 ^ h < 3 := by rw [Nat.div_lt_iff_lt_mul p]; rw [pow_succ] at ha; linarith
    have db : b / 3 ^ h < 3 := by rw [Nat.div_lt_iff_lt_mul p]; rw [pow_succ] at hb; linarith
    have q : a / 3 ^ h = b / 3 ^ h := by
      clear e
      generalize a / 3 ^ h = u at *; generalize b / 3 ^ h = v at *; omega
    rw [← Nat.div_add_mod a (3 ^ h), ← Nat.div_add_mod b (3 ^ h), q, m]

lemma sum_three (n : ℕ) (g : ℕ → ℝ) : ∑ r ∈ range (n * 3), g r = ∑ r ∈ range n, g (n * 0 + r) + ∑ r ∈ range n, g (n * 1 + r) + ∑ r ∈ range n, g (n * 2 + r) := by
  rw [show n * 3 = n + n + n by ring, sum_range_add, sum_range_add]
  simp only [mul_zero, zero_add, mul_one, show n * 2 = n + n by ring]

/-- The sum over all leaves does not depend on the order. -/
lemma sum_leaf (σ : Fin 3) : ∀ (h : ℕ) (f : ℕ → ℝ), ∑ r ∈ range (3 ^ h), f (leaf σ h r) = tot h (tree h f)
  | 0, f => by simp [leaf, tree, tot]
  | h + 1, f => by
    have e : ∀ j, ∑ r ∈ range (3 ^ h), f (leaf σ (h + 1) (3 ^ h * j + r)) = tot h (tree h fun i => f ((j + σ) % 3 * 3 ^ h + i)) := fun j => by
      rw [← sum_leaf σ h]
      exact sum_congr rfl fun r hr => by rw [leaf_block _ _ _ _ (mem_range.1 hr)]
    rw [pow_succ, sum_three, e, e, e]
    fin_cases σ <;> simp [tot, tree] <;> ring

/-- Sum before place `r`, plus half of the number at place `r`, after a start `c`. -/
noncomputable def half (f : ℕ → ℝ) (r : ℕ) : ℝ := ∑ q ∈ range r, f q + f r / 2

lemma half_block (σ : Fin 3) (h : ℕ) (f : ℕ → ℝ) (j r : ℕ) (hr : r < 3 ^ h) :
    half (fun q => f (leaf σ (h + 1) q)) (3 ^ h * j + r) = ∑ q ∈ range (3 ^ h * j), f (leaf σ (h + 1) q) + half (fun q => (fun i => f ((j + σ) % 3 * 3 ^ h + i)) (leaf σ h q)) r := by
  rw [half, half, sum_range_add, leaf_block _ _ _ _ hr, add_assoc]
  congr 2
  exact sum_congr rfl fun q hq => by rw [leaf_block _ _ _ _ ((mem_range.1 hq).trans hr)]

/-- The squares of the partial sums in the order `σ`. -/
lemma sum_half_sq (σ : Fin 3) : ∀ (h : ℕ) (f : ℕ → ℝ) (c : ℝ),
    ∑ r ∈ range (3 ^ h), (c + half (fun q => f (leaf σ h q)) r) ^ 2 = 3 ^ h * (c ^ 2 + 2 * c * mean σ h (tree h f) + square σ h (tree h f))
  | 0, f, c => by
    rw [mean_zero, square_zero]
    simp [half, leaf, tree, tot]; ring
  | h + 1, f, c => by
    have b : ∀ j, ∑ r ∈ range (3 ^ h), (c + half (fun q => f (leaf σ (h + 1) q)) (3 ^ h * j + r)) ^ 2 =
        3 ^ h * ((c + ∑ q ∈ range (3 ^ h * j), f (leaf σ (h + 1) q)) ^ 2 + 2 * (c + ∑ q ∈ range (3 ^ h * j), f (leaf σ (h + 1) q)) * mean σ h (tree h fun i => f ((j + σ) % 3 * 3 ^ h + i))
          + square σ h (tree h fun i => f ((j + σ) % 3 * 3 ^ h + i))) := fun j => by
      rw [← sum_half_sq σ h]
      exact sum_congr rfl fun r hr => by rw [half_block _ _ _ _ _ (mem_range.1 hr), add_assoc]
    have e : ∀ j, ∑ r ∈ range (3 ^ h), f (leaf σ (h + 1) (3 ^ h * j + r)) = tot h (tree h fun i => f ((j + σ) % 3 * 3 ^ h + i)) := fun j => by
      rw [← sum_leaf σ h]
      exact sum_congr rfl fun r hr => by rw [leaf_block _ _ _ _ (mem_range.1 hr)]
    have s0 : ∑ q ∈ range (3 ^ h * 0), f (leaf σ (h + 1) q) = 0 := by simp
    have s1 : ∑ q ∈ range (3 ^ h * 1), f (leaf σ (h + 1) q) = tot h (tree h fun i => f ((0 + σ) % 3 * 3 ^ h + i)) := by rw [← e 0]; simp
    have s2 : ∑ q ∈ range (3 ^ h * 2), f (leaf σ (h + 1) q) = tot h (tree h fun i => f ((0 + σ) % 3 * 3 ^ h + i)) + tot h (tree h fun i => f ((1 + σ) % 3 * 3 ^ h + i)) := by
      rw [← e 0, ← e 1, show 3 ^ h * 2 = 3 ^ h + 3 ^ h by ring, sum_range_add]; simp
    rw [pow_succ, sum_three, b, b, b, s0, s1, s2]
    fin_cases σ <;> simp [mean, square, before, tree, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] <;> ring

/-- Odd integers on the leaves keep all sums away from zero. -/
lemma tot_odd : ∀ (h : ℕ) (f : ℕ → ℝ), (∀ i < 3 ^ h, ∃ m : ℤ, f i = 2 * m + 1) → ∃ m : ℤ, tot h (tree h f) = 2 * m + 1
  | 0, f, hf => hf 0 (by simp)
  | h + 1, f, hf => by
    have sub : ∀ c : Fin 3, ∃ m : ℤ, tot h (tree h fun i => f (c.val * 3 ^ h + i)) = 2 * m + 1 := fun c =>
      tot_odd h _ fun i hi => hf _ (by have := c.2; rw [pow_succ]; nlinarith)
    obtain ⟨a, ha⟩ := sub 0; obtain ⟨b, hb⟩ := sub 1; obtain ⟨c, hc⟩ := sub 2
    exact ⟨a + b + c + 1, by simp only [tot, tree, ha, hb, hc]; push_cast; ring⟩

lemma odd_sq {y : ℝ} (hy : ∃ m : ℤ, y = 2 * m + 1) : 1 ≤ y ^ 2 := by
  obtain ⟨m, rfl⟩ := hy
  have : (1:ℤ) ≤ (2 * m + 1) ^ 2 := by
    have : 0 < (2 * m + 1) ^ 2 := by have : 2 * m + 1 ≠ 0 := by omega
                                     positivity
    omega
  exact_mod_cast this

lemma big_tree : ∀ (h : ℕ) (f : ℕ → ℝ), (∀ i < 3 ^ h, ∃ m : ℤ, f i = 2 * m + 1) → Big h (tree h f)
  | 0, f, hf => odd_sq (hf 0 (by simp))
  | h + 1, f, hf => ⟨odd_sq (tot_odd (h + 1) f hf), fun c => big_tree h _ fun i hi => hf _ (by have := c.2; rw [pow_succ]; nlinarith)⟩

/-- **Partial sums of odd integers in three orders.** -/
theorem three_orders (h : ℕ) (f : ℕ → ℝ) (hf : ∀ i < 3 ^ h, ∃ m : ℤ, f i = 2 * m + 1) :
    3 ^ h * ((8 * (h:ℝ) + 1) / 36) ≤ ∑ σ : Fin 3, ∑ r ∈ range (3 ^ h), half (fun q => f (leaf σ h q)) r ^ 2 := by
  have e : ∀ σ : Fin 3, ∑ r ∈ range (3 ^ h), half (fun q => f (leaf σ h q)) r ^ 2 = 3 ^ h * square σ h (tree h f) := fun σ => by
    have := sum_half_sq σ h f 0
    simpa using this
  simp only [e, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_square_ge (big_tree h f hf)) (by positivity)

/-- The order `s` on a larger set: the leaves first, the other elements behind them in their own order. -/
def place (s h r : ℕ) : ℕ := if r < 3 ^ h then leaf s h r else r

lemma place_lt {s h n r : ℕ} (hn : 3 ^ h ≤ n) (hr : r < n) : place s h r < n := by
  unfold place; split_ifs
  · exact (leaf_lt s h r).trans_le hn
  · exact hr

lemma place_inj {s h a b : ℕ} (e : place s h a = place s h b) : a = b := by
  have la := leaf_lt s h a; have lb := leaf_lt s h b
  unfold place at e; split_ifs at e with ha hb hb
  · exact leaf_inj s h ha hb e
  · omega
  · omega
  · exact e

/-- The order `s` as a permutation. -/
noncomputable def order (s h : ℕ) {n : ℕ} (hn : 3 ^ h ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun r => ⟨place s h r, place_lt hn r.2⟩) (Finite.injective_iff_bijective.1 fun _ _ e => Fin.ext (place_inj (Fin.mk.inj_iff.1 e)))

lemma order_val (s h : ℕ) {n : ℕ} (hn : 3 ^ h ≤ n) (r : Fin n) : (order s h hn r).val = place s h r := rfl

end BlendAudit.ThreeOrders
