import BlendAudit.KernelLaw

/-!
# The lower bound for any kernel, from test vectors

The groups are given by the means `y i` of the feature map of a kernel. If every group has its own test vector, orthogonal to the others and blind to the other groups,
then a blend of half of the groups stays away from the uniform blend. For a kernel on the line or in space the test vectors are disjoint bumps, and their norm gives the rate.
-/

open Finset
open scoped InnerProductSpace

namespace BlendAudit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lower bound by test vectors.** Of `2k` groups a blend uses at most `k`. If `⟪y i, ψ j⟫ = a` for `i = j` and `0` otherwise, and the `ψ j` are orthogonal with norm at most `b`,
then the squared distance from the uniform blend is at least `a ^ 2 / (4 k b ^ 2)`. -/
theorem kernel_lower {k : ℕ} (hk : 1 ≤ k) (y ψ : Fin (2 * k) → H) {a b : ℝ} (hb : 0 < b) (pair : ∀ i j, ⟪y i, ψ j⟫_ℝ = if i = j then a else 0)
    (orth : ∀ i j, i ≠ j → ⟪ψ i, ψ j⟫_ℝ = 0) (size : ∀ j, ‖ψ j‖ ≤ b) (v : Fin (2 * k) → ℝ) (hs : (supp v).card ≤ k) :
    a ^ 2 / (4 * k * b ^ 2) ≤ ‖∑ i, v i • y i - ∑ i, (1 / (2 * (k:ℝ))) • y i‖ ^ 2 := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set M := univ \ supp v with hM
  have card : (k:ℝ) ≤ M.card := by
    have : M.card = 2 * k - (supp v).card := by rw [hM, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [this]; exact_mod_cast (by omega : k ≤ 2 * k - (supp v).card)
  set d := ∑ i, v i • y i - ∑ i, (1 / (2 * (k:ℝ))) • y i with hd
  have test : ∀ j ∈ M, ⟪d, ψ j⟫_ℝ = -(a / (2 * k)) := fun j hj => by
    have z : v j = 0 := by have := (mem_sdiff.1 hj).2; simpa [supp] using this
    simp only [hd, inner_sub_left, sum_inner, inner_smul_left, pair, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    simp [z]; ring
  have p : ⟪d, ∑ j ∈ M, ψ j⟫_ℝ = -(M.card * (a / (2 * k))) := by rw [inner_sum, sum_congr rfl test, sum_const, nsmul_eq_mul]; ring
  have n : ‖∑ j ∈ M, ψ j‖ ^ 2 ≤ M.card * b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have : ∀ i ∈ M, ⟪ψ i, ∑ j ∈ M, ψ j⟫_ℝ ≤ b ^ 2 := fun i hi => by
      rw [inner_sum, sum_eq_single_of_mem i hi fun j _ h => orth i j h.symm, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (size i) 2
    exact (sum_le_sum this).trans (by rw [sum_const, nsmul_eq_mul])
  have cs := abs_real_inner_le_norm d (∑ j ∈ M, ψ j)
  have sq : (M.card * (a / (2 * k))) ^ 2 ≤ ‖d‖ ^ 2 * (M.card * b ^ 2) := by
    have := pow_le_pow_left₀ (abs_nonneg _) cs 2
    rw [sq_abs, p, neg_sq, mul_pow ‖d‖] at this
    exact this.trans (mul_le_mul_of_nonneg_left n (sq_nonneg ‖d‖))
  have m0 : (0:ℝ) < M.card := k0.trans_le card
  have : (M.card:ℝ) * (a / (2 * k)) ^ 2 ≤ ‖d‖ ^ 2 * b ^ 2 := by
    refine le_of_mul_le_mul_left ?_ m0; nlinarith
  have low := (mul_le_mul_of_nonneg_right card (sq_nonneg (a / (2 * (k:ℝ))))).trans this
  rw [div_le_iff₀ (by positivity)]
  have e : (k:ℝ) * (a / (2 * k)) ^ 2 = a ^ 2 / (4 * k) := by field_simp; norm_num
  rw [e, div_le_iff₀ (by positivity)] at low
  linarith

end BlendAudit
