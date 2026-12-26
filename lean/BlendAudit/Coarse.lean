import BlendAudit.SquareLaw

/-!
# Audit numbers of coarse scores: the upper bounds

Scores with `m + 1` and `n + 1` values, listed from lowest to highest. No calibration is assumed.
`pos g i` and `neg g i` are the masses of positives and negatives of group `g` at value `i`.

Fix the positives of `B` at every value and, for the negatives of `A`, the sums over neighbouring
values. On such a slice the comparison is linear, so a blend that uses few groups does as well.
-/

open Finset

namespace BlendAudit

variable {ι : Type*} [Fintype ι]

/-- A score with `n` ordered values on every group, uncalibrated. -/
structure Coarse (ι : Type*) (n : ℕ) where
  pos : ι → Fin n → ℝ
  neg : ι → Fin n → ℝ

/-- Credit of a positive at value `i` against a negative at value `j`; a tie counts one half. -/
noncomputable def half' {n : ℕ} (i j : Fin n) : ℝ := if j < i then 1 else if i = j then 1 / 2 else 0

namespace Coarse
variable {n : ℕ} (M : Coarse ι n)

/-- Positives of a blend at a value. -/
noncomputable def P (i : Fin n) : (ι → ℝ) →ₗ[ℝ] ℝ := lin fun g => M.pos g i
/-- Negatives of a blend at a value. -/
noncomputable def N (i : Fin n) : (ι → ℝ) →ₗ[ℝ] ℝ := lin fun g => M.neg g i
/-- All positives of a blend. -/
noncomputable def Ptot : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, M.P i
/-- All negatives of a blend. -/
noncomputable def Ntot : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, M.N i
/-- Correctly ranked pairs of a positive and a negative. -/
noncomputable def wins (v : ι → ℝ) : ℝ := ∑ i, ∑ j, M.P i v * M.N j v * half' i j
/-- AUROC of the score on a blend. -/
noncomputable def auroc (v : ι → ℝ) : ℝ := M.wins v / (M.Ptot v * M.Ntot v)

end Coarse

/-- Negatives below `i`, ties one half. -/
noncomputable def under {n : ℕ} (c : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, c j * half' i j

/-- Going up one value adds half of the two neighbouring masses. -/
lemma under_succ {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin n) :
    under c i.succ = under c i.castSucc + (c i.castSucc + c i.succ) / 2 := by
  have h : ∀ j : Fin (n + 1), c j * half' i.succ j = c j * half' i.castSucc j +
      ((if j = i.castSucc then c j / 2 else 0) + if j = i.succ then c j / 2 else 0) := fun j => by
    simp only [half', Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy j.val i.val with h | h | h
    · have h1 : j.val < i.val + 1 := by omega
      have h2 : j.val ≠ i.val := by omega
      have h3 : j.val ≠ i.val + 1 := by omega
      simp [h, h1, h2, h3]
    · have h1 : j.val < i.val + 1 := by omega
      have h3 : j.val ≠ i.val + 1 := by omega
      simp [h]; ring
    · have h1 : ¬ j.val < i.val := by omega
      have h2 : j.val ≠ i.val := by omega
      have h2' : i.val ≠ j.val := by omega
      by_cases h4 : j.val = i.val + 1
      · simp [h4]; ring
      · have h5 : ¬ j.val < i.val + 1 := by omega
        have h6 : i.val + 1 ≠ j.val := by omega
        simp [h1, h2, h2', h4, h5, h6]
  simp only [under, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- If two mass vectors have the same neighbour sums, their `under` differs by a constant. -/
lemma under_shift {n : ℕ} (c d : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, c i.castSucc + c i.succ = d i.castSucc + d i.succ) (i : Fin (n + 1)) :
    under c i = under d i + (under c 0 - under d 0) := by
  induction i using Fin.induction with
  | zero => ring
  | succ i ih => rw [under_succ, under_succ, ih, h i]; ring

lemma Coarse.wins_eq {n : ℕ} (M : Coarse ι n) (v : ι → ℝ) :
    M.wins v = ∑ i, M.P i v * under (fun j => M.N j v) i := by
  simp only [Coarse.wins, under, mul_sum, mul_assoc]

/-- The slice: positives of `B` fixed, neighbour sums of the negatives of `A` fixed. -/
noncomputable def slice {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1)) :
    Fin (n + 1) ⊕ Fin m → (ι → ℝ) →ₗ[ℝ] ℝ
  | .inl i => B.P i
  | .inr i => A.N i.castSucc + A.N i.succ

/-- On the slice the comparison with any threshold `t` is linear. -/
lemma exists_linear {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (hP : ∀ v, A.Ptot v = B.Ptot v) (t : ℝ) (w : ι → ℝ) :
    ∃ G : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ v, (∀ j, slice A B j v = slice A B j w) →
      B.wins v - A.wins v - t * (B.Ptot v * B.Ntot v) = G v := by
  let U : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, half' (0 : Fin (m + 1)) j • A.N j
  have hU : ∀ v, U v = under (fun j => A.N j v) 0 := fun v => by
    simp [U, under, mul_comm]
  refine ⟨(∑ i, ∑ j, (B.P i w * half' i j) • B.N j)
    - ((∑ i, (under (fun j => A.N j w) i - under (fun j => A.N j w) 0) • A.P i) + B.Ptot w • U)
    - (t * B.Ptot w) • B.Ntot, fun v hv => ?_⟩
  have h1 : ∀ i, B.P i v = B.P i w := fun i => hv (.inl i)
  have h2 : ∀ i : Fin m, A.N i.castSucc v + A.N i.succ v = A.N i.castSucc w + A.N i.succ w :=
    fun i => by simpa [slice] using hv (.inr i)
  have hp : B.Ptot v = B.Ptot w := by simp [Coarse.Ptot, h1]
  have hB : B.wins v = ∑ i, ∑ j, B.P i w * half' i j * B.N j v := by
    simp only [Coarse.wins, h1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hA : A.wins v = (∑ i, (under (fun j => A.N j w) i - under (fun j => A.N j w) 0) * A.P i v)
      + B.Ptot w * U v := by
    rw [A.wins_eq, ← hp, ← hP v, hU, Coarse.Ptot, LinearMap.sum_apply, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [under_shift (fun j => A.N j v) (fun j => A.N j w) h2 i]; ring
  rw [hB, hA, hp]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- Scale a weight vector to a blend; the AUROC does not change. -/
lemma Coarse.auroc_smul {n : ℕ} (M : Coarse ι n) (c : ℝ) (hc : c ≠ 0) (v : ι → ℝ) :
    M.auroc (c • v) = M.auroc v := by
  have h : M.wins (c • v) = c * c * M.wins v := by
    simp only [Coarse.wins, map_smul, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [Coarse.auroc, Coarse.auroc, h, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show c * M.Ptot v * (c * M.Ntot v) = c * c * (M.Ptot v * M.Ntot v) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc hc)]

lemma lin_pos {a d : ι → ℝ} (ha : ∀ g, 0 < a g) (hd : ∀ g, 0 ≤ d g) (h0 : d ≠ 0) : 0 < lin a d := by
  rw [lin_apply]
  obtain ⟨g, hg⟩ := Function.ne_iff.mp h0
  exact sum_pos' (fun g _ => mul_nonneg (hd g) (ha g).le)
    ⟨g, mem_univ g, mul_pos (lt_of_le_of_ne (hd g) (Ne.symm hg)) (ha g)⟩

/-- From a sparse weight vector with a good comparison to a sparse blend with a good margin. -/
lemma to_blend {m n : ℕ} (A : Coarse ι m) (B : Coarse ι n) (k : ℕ) (t : ℝ)
    (hP : ∀ v, A.Ptot v = B.Ptot v) (hN : ∀ v, A.Ntot v = B.Ntot v)
    (hp : ∀ v : ι → ℝ, (∀ g, 0 ≤ v g) → v ≠ 0 → 0 < B.Ptot v ∧ 0 < B.Ntot v)
    (u : ι → ℝ) (hu : ∀ g, 0 ≤ u g) (hu0 : u ≠ 0) (hk : (supp u).card ≤ k)
    (h : 0 ≤ B.wins u - A.wins u - t * (B.Ptot u * B.Ntot u)) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ t ≤ B.auroc v - A.auroc v := by
  have hS := sum_pos_of_ne_zero u hu hu0
  refine ⟨(∑ g, u g)⁻¹ • u, ⟨fun g => mul_nonneg (inv_pos.mpr hS).le (hu g), ?_⟩, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · refine le_trans (card_le_card fun i hi => ?_) hk
    simp only [supp, mem_filter, mem_univ, true_and, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact right_ne_zero_of_mul hi
  · rw [A.auroc_smul _ (inv_ne_zero hS.ne'), B.auroc_smul _ (inv_ne_zero hS.ne')]
    obtain ⟨h1, h2⟩ := hp u hu hu0
    rw [Coarse.auroc, Coarse.auroc, hP, hN, ← sub_div, le_div_iff₀ (mul_pos h1 h2)]
    linarith

/-- Positives above `j`, ties one half. -/
noncomputable def above {n : ℕ} (a : Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, a i * half' i j

lemma half'_swap {n : ℕ} (i j : Fin n) : half' i j = 1 - half' j i := by
  simp only [half']
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · simp [h]; norm_num
  · simp [h, not_lt.mpr h.le, h.ne]

lemma above_eq {n : ℕ} (a : Fin n → ℝ) (j : Fin n) : above a j = ∑ i, a i - under a j := by
  simp only [above, under, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [half'_swap]; ring

lemma Coarse.wins_eq' {n : ℕ} (M : Coarse ι n) (v : ι → ℝ) :
    M.wins v = ∑ j, M.N j v * above (fun i => M.P i v) j := by
  simp only [Coarse.wins, above, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Equal neighbour sums: the difference alternates in sign. -/
lemma alternating {n : ℕ} (c d : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, c i.castSucc + c i.succ = d i.castSucc + d i.succ) (i : Fin (n + 1)) :
    c i - d i = (-1) ^ (i : ℕ) * (c 0 - d 0) := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero, pow_zero, one_mul]
  | succ i ih =>
    have := h i
    rw [Fin.val_succ, pow_succ]
    rw [Fin.val_castSucc] at ih
    linarith

lemma sum_diff {n : ℕ} (c d : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, c i.castSucc + c i.succ = d i.castSucc + d i.succ) :
    ∑ i, c i - ∑ i, d i = if Even (n + 1) then 0 else c 0 - d 0 := by
  rw [← sum_sub_distrib, sum_congr rfl fun i _ => alternating c d h i, ← sum_mul,
    Fin.sum_neg_one_pow]
  split_ifs
  · rw [zero_mul]
  · rw [one_mul]

lemma under_zero {n : ℕ} (c : Fin (n + 1) → ℝ) : under c 0 = c 0 / 2 := by
  rw [under, Fin.sum_univ_succ]
  have : ∀ j : Fin n, c j.succ * half' 0 j.succ = 0 := fun j => by
    simp [half', (Fin.succ_ne_zero j).symm]
  rw [sum_eq_zero fun j _ => this j]
  simp only [half', lt_irrefl, ite_true, ite_false]
  ring

/-- Neighbour sums of the positives of `B` and of the negatives of `A`. -/
noncomputable def slice' {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1)) :
    Fin n ⊕ Fin m → (ι → ℝ) →ₗ[ℝ] ℝ
  | .inl i => B.P i.castSucc + B.P i.succ
  | .inr i => A.N i.castSucc + A.N i.succ

/-- The two bilinear terms that are left on the smaller slice. -/
lemma exists_affine' {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (hP : ∀ v, A.Ptot v = B.Ptot v) (w : ι → ℝ) :
    ∃ G : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ v, (∀ j, slice' A B j v = slice' A B j w) →
      B.wins v - A.wins v = G v + (B.Ptot v - B.P 0 v / 2) * B.Ntot v
        - B.Ptot v * (A.N 0 v / 2) := by
  refine ⟨(∑ j, (above (fun i => B.P i w) j - above (fun i => B.P i w) 0) • B.N j)
    - ∑ i, (under (fun j => A.N j w) i - under (fun j => A.N j w) 0) • A.P i, fun v hv => ?_⟩
  have h1 : ∀ i : Fin n, B.P i.castSucc v + B.P i.succ v = B.P i.castSucc w + B.P i.succ w :=
    fun i => by simpa [slice'] using hv (.inl i)
  have h2 : ∀ i : Fin m, A.N i.castSucc v + A.N i.succ v = A.N i.castSucc w + A.N i.succ w :=
    fun i => by simpa [slice'] using hv (.inr i)
  have hB : B.wins v = (∑ j, (above (fun i => B.P i w) j - above (fun i => B.P i w) 0) * B.N j v)
      + (B.Ptot v - B.P 0 v / 2) * B.Ntot v := by
    rw [B.wins_eq', Coarse.Ntot, LinearMap.sum_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [above_eq, above_eq, above_eq, under_shift (fun i => B.P i v) (fun i => B.P i w) h1 j,
      under_zero (fun i => B.P i v), Coarse.Ptot, LinearMap.sum_apply]
    ring
  have hA : A.wins v = (∑ i, (under (fun j => A.N j w) i - under (fun j => A.N j w) 0) * A.P i v)
      + B.Ptot v * (A.N 0 v / 2) := by
    rw [A.wins_eq, ← hP v, Coarse.Ptot, LinearMap.sum_apply, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [under_shift (fun j => A.N j v) (fun j => A.N j w) h2 i, under_zero (fun j => A.N j v)]
    ring
  rw [hB, hA]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Both scores with an even number of values: affine on the smaller slice for every threshold. -/
lemma affine_even {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (hP : ∀ v, A.Ptot v = B.Ptot v) (hN : ∀ v, A.Ntot v = B.Ntot v)
    (hm : Even (m + 1)) (hn : Even (n + 1)) (t : ℝ) (w : ι → ℝ) :
    ∃ (G : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), ∀ v, (∀ j, slice' A B j v = slice' A B j w) →
      B.wins v - A.wins v - t * (B.Ptot v * B.Ntot v) = G v + c := by
  obtain ⟨G, hG⟩ := exists_affine' A B hP w
  refine ⟨G - (B.Ntot w / 2) • B.P 0 - (B.Ptot w / 2) • A.N 0,
    B.Ptot w * B.Ntot w - t * (B.Ptot w * B.Ntot w), fun v hv => ?_⟩
  have h1 := sum_diff (fun i => B.P i v) (fun i => B.P i w)
    (fun i => by simpa [slice'] using hv (.inl i))
  have h2 := sum_diff (fun i => A.N i v) (fun i => A.N i w)
    (fun i => by simpa [slice'] using hv (.inr i))
  rw [ite_eq_left hn] at h1
  rw [ite_eq_left hm] at h2
  have p : B.Ptot v = B.Ptot w := by simp only [Coarse.Ptot, LinearMap.sum_apply]; linarith
  have q : B.Ntot v = B.Ntot w := by
    rw [← hN, ← hN]; simp only [Coarse.Ntot, LinearMap.sum_apply]; linarith
  rw [hG v hv, p, q]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Both scores with an odd number of values: affine on the smaller slice for the sign alone. -/
lemma affine_odd {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (hP : ∀ v, A.Ptot v = B.Ptot v) (hN : ∀ v, A.Ntot v = B.Ntot v)
    (hm : ¬ Even (m + 1)) (hn : ¬ Even (n + 1)) (w : ι → ℝ) :
    ∃ (G : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), ∀ v, (∀ j, slice' A B j v = slice' A B j w) →
      B.wins v - A.wins v = G v + c := by
  obtain ⟨G, hG⟩ := exists_affine' A B hP w
  refine ⟨G + ((B.Ptot w - B.P 0 w) / 2) • B.Ntot + ((B.Ntot w - A.N 0 w) / 2) • B.Ptot, 0,
    fun v hv => ?_⟩
  have h1 := sum_diff (fun i => B.P i v) (fun i => B.P i w)
    (fun i => by simpa [slice'] using hv (.inl i))
  have h2 := sum_diff (fun i => A.N i v) (fun i => A.N i w)
    (fun i => by simpa [slice'] using hv (.inr i))
  rw [ite_eq_right hn] at h1
  rw [ite_eq_right hm] at h2
  have p : B.P 0 v = B.Ptot v - B.Ptot w + B.P 0 w := by
    simp only [Coarse.Ptot, LinearMap.sum_apply]; linarith
  have q : A.N 0 v = B.Ntot v - B.Ntot w + A.N 0 w := by
    rw [← hN, ← hN]; simp only [Coarse.Ntot, LinearMap.sum_apply]; linarith
  rw [hG v hv, p, q]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Two scores on the same people: every group has the same positives and negatives under both. -/
structure Paired {m n : ℕ} (A : Coarse ι m) (B : Coarse ι n) : Prop where
  posA : ∀ g i, 0 ≤ A.pos g i
  negA : ∀ g i, 0 ≤ A.neg g i
  posB : ∀ g i, 0 ≤ B.pos g i
  negB : ∀ g i, 0 ≤ B.neg g i
  pos_eq : ∀ g, ∑ i, A.pos g i = ∑ i, B.pos g i
  neg_eq : ∀ g, ∑ i, A.neg g i = ∑ i, B.neg g i
  pos_pos : ∀ g, 0 < ∑ i, B.pos g i
  neg_pos : ∀ g, 0 < ∑ i, B.neg g i

namespace Paired
variable {m n : ℕ} {A : Coarse ι m} {B : Coarse ι n}

lemma ptot (M : Coarse ι n) (v : ι → ℝ) : M.Ptot v = lin (fun g => ∑ i, M.pos g i) v := by
  simp only [Coarse.Ptot, Coarse.P, LinearMap.sum_apply, lin_apply, mul_sum]
  exact sum_comm
lemma ntot (M : Coarse ι n) (v : ι → ℝ) : M.Ntot v = lin (fun g => ∑ i, M.neg g i) v := by
  simp only [Coarse.Ntot, Coarse.N, LinearMap.sum_apply, lin_apply, mul_sum]
  exact sum_comm
lemma hP (h : Paired A B) (v : ι → ℝ) : A.Ptot v = B.Ptot v := by
  rw [ptot, ptot]; simp only [h.pos_eq]
lemma hN (h : Paired A B) (v : ι → ℝ) : A.Ntot v = B.Ntot v := by
  rw [ntot, ntot]; simp only [h.neg_eq]
lemma hp (h : Paired A B) (v : ι → ℝ) (hv : ∀ g, 0 ≤ v g) (h0 : v ≠ 0) :
    0 < B.Ptot v ∧ 0 < B.Ntot v := by
  rw [ptot, ntot]
  exact ⟨lin_pos h.pos_pos hv h0, lin_pos h.neg_pos hv h0⟩
end Paired

lemma lin_nonneg {a d : ι → ℝ} (ha : ∀ g, 0 ≤ a g) (hd : ∀ g, 0 ≤ d g) : 0 ≤ lin a d := by
  rw [lin_apply]; exact sum_nonneg fun g _ => mul_nonneg (hd g) (ha g)

/-- Nonnegative numbers whose neighbour sums vanish are zero. -/
lemma zero_of_neighbours {n : ℕ} (hn : 0 < n) (c : Fin (n + 1) → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i : Fin n, c i.castSucc + c i.succ = 0) (i : Fin (n + 1)) : c i = 0 := by
  induction i using Fin.cases with
  | zero =>
    have := h ⟨0, hn⟩
    have h1 := hc (Fin.castSucc ⟨0, hn⟩)
    have h2 := hc (Fin.succ ⟨0, hn⟩)
    have : c (Fin.castSucc ⟨0, hn⟩) = 0 := by linarith
    simpa using this
  | succ i => linarith [h i, hc i.castSucc, hc i.succ]

/-- The smaller slice sees every nonnegative direction, unless both scores are constant. -/
lemma slice'_ker {m n : ℕ} {A : Coarse ι (m + 1)} {B : Coarse ι (n + 1)} (h : Paired A B)
    (hmn : 0 < m + n) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (h0 : ∀ j, slice' A B j d = 0) : d = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := h.hp d hd hne
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have := zero_of_neighbours (by omega : 0 < m) (fun i => A.N i d)
      (fun i => lin_nonneg (fun g => h.negA g i) hd)
      (fun i => by simpa [slice'] using h0 (.inr i))
    rw [← h.hN, Coarse.Ntot, LinearMap.sum_apply, sum_eq_zero fun i _ => this i] at h2
    exact lt_irrefl _ h2
  · have := zero_of_neighbours hn (fun i => B.P i d)
      (fun i => lin_nonneg (fun g => h.posB g i) hd)
      (fun i => by simpa [slice'] using h0 (.inl i))
    rw [Coarse.Ptot, LinearMap.sum_apply, sum_eq_zero fun i _ => this i] at h1
    exact lt_irrefl _ h1

lemma gap_eq {m n : ℕ} {A : Coarse ι m} {B : Coarse ι n} (h : Paired A B) {w : ι → ℝ}
    (hw : IsBlend w) :
    B.wins w - A.wins w - (B.auroc w - A.auroc w) * (B.Ptot w * B.Ntot w) = 0 := by
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  obtain ⟨h1, h2⟩ := h.hp w hw.1 hw0
  rw [Coarse.auroc, Coarse.auroc, h.hP, h.hN]
  have := h1.ne'
  have := h2.ne'
  field_simp
  ring

lemma ne_zero_of_supp {m n : ℕ} {A : Coarse ι m} {B : Coarse ι n} {u : ι → ℝ}
    (h : B.wins u - A.wins u ≠ 0) : u ≠ 0 := fun h0 => h (by simp [h0, Coarse.wins])

/-- **Coarse scores, any parity.** With `L_A = m + 1` and `L_B = n + 1` values, blends of at most
`L_A + L_B - 1` groups hide nothing. -/
theorem coarse_audit_number {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (h : Paired A B) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + n + 1 ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v := by
  set t := B.auroc w - A.auroc w with ht
  obtain ⟨G, hG⟩ := exists_linear A B h.hP t w
  have hsee : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → (∀ j, slice A B j d = 0) → d = 0 := fun d hd h0 => by
    by_contra hne
    have h1 := (h.hp d hd hne).1
    rw [Coarse.Ptot, LinearMap.sum_apply,
      sum_eq_zero fun i _ => show B.P i d = 0 from h0 (.inl i)] at h1
    exact lt_irrefl _ h1
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  obtain ⟨u, hu, hu0, hk, hF⟩ := sparse_of_affine (slice A B) hsee
    (fun v => B.wins v - A.wins v - t * (B.Ptot v * B.Ntot v)) w hw.1 G 0
    fun v hv => by rw [hG v hv, add_zero]
  have h1 := gap_eq h hw
  rw [← ht] at h1
  refine to_blend A B _ t h.hP h.hN h.hp u hu (hu0 hw0) ?_ (h1 ▸ hF)
  simp only [Fintype.card_sum, Fintype.card_fin] at hk
  omega

/-- **Both scores with an even number of values**: `L_A + L_B - 2` groups are enough. -/
theorem coarse_audit_number_even {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (h : Paired A B) (hm : Even (m + 1)) (hn : Even (n + 1)) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + n ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v := by
  set t := B.auroc w - A.auroc w with ht
  obtain ⟨G, c, hG⟩ := affine_even A B h.hP h.hN hm hn t w
  have hmn : 0 < m + n := by
    obtain ⟨a, ha⟩ := hm
    omega
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  obtain ⟨u, hu, hu0, hk, hF⟩ := sparse_of_affine (slice' A B) (slice'_ker h hmn)
    (fun v => B.wins v - A.wins v - t * (B.Ptot v * B.Ntot v)) w hw.1 G c hG
  have h1 := gap_eq h hw
  rw [← ht] at h1
  refine to_blend A B _ t h.hP h.hN h.hp u hu (hu0 hw0) ?_ (h1 ▸ hF)
  simp only [Fintype.card_sum, Fintype.card_fin] at hk
  omega

/-- **The verdict alone, both scores with an odd number of values**: if `B` wins on some blend,
it wins on a blend of at most `L_A + L_B - 2` groups. -/
theorem coarse_verdict_odd {m n : ℕ} (A : Coarse ι (m + 1)) (B : Coarse ι (n + 1))
    (h : Paired A B) (hm : ¬ Even (m + 1)) (hn : ¬ Even (n + 1)) (hmn : 0 < m + n)
    (w : ι → ℝ) (hw : IsBlend w) (hwin : A.auroc w < B.auroc w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + n ∧ A.auroc v < B.auroc v := by
  obtain ⟨G, c, hG⟩ := affine_odd A B h.hP h.hN hm hn w
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  obtain ⟨u, hu, hu0, hk, hF⟩ := sparse_of_affine (slice' A B) (slice'_ker h hmn)
    (fun v => B.wins v - A.wins v) w hw.1 G c hG
  obtain ⟨p1, p2⟩ := h.hp w hw.1 hw0
  obtain ⟨q1, q2⟩ := h.hp u hu (hu0 hw0)
  have h1 := gap_eq h hw
  have h2 : 0 < (B.auroc w - A.auroc w) * (B.Ptot w * B.Ntot w) :=
    mul_pos (sub_pos.mpr hwin) (mul_pos p1 p2)
  have h3 : 0 < B.wins u - A.wins u := by
    have : B.wins w - A.wins w ≤ B.wins u - A.wins u := hF
    linarith
  have h4 := mul_pos q1 q2
  obtain ⟨v, v1, v2, v3⟩ := to_blend A B (m + n) ((B.wins u - A.wins u) / (B.Ptot u * B.Ntot u))
    h.hP h.hN h.hp u hu (hu0 hw0)
    (by simp only [Fintype.card_sum, Fintype.card_fin] at hk; omega)
    (by rw [div_mul_cancel₀ _ h4.ne', sub_self])
  exact ⟨v, v1, v2, by linarith [div_pos h3 h4]⟩

/-! ### Calibrated scores -/

variable {S T : Type*} [Fintype S] [Fintype T]

/-- **Calibrated scores**: if `B` takes `|T|` values, blends of at most `|T|` groups hide nothing.
`A` may be any calibrated score with finitely many values. -/
theorem calibrated_audit_number (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card T ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v := by
  classical
  let ℓ : T → (ι → ℝ) →ₗ[ℝ] ℝ := fun s => lin fun g => B.β g s
  have hβ : ∀ v s, ℓ s v = B.βw v s := fun v s => by simp [ℓ, Model.βw]
  have hsum : ∀ v : ι → ℝ, ∑ s, ℓ s v = ∑ g, v g := fun v => by
    simp only [ℓ, lin_apply]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_sum, show ∑ s, B.β g s = 1 from B.mass g, mul_one]
  have hsee : ∀ d : ι → ℝ, (∀ i, 0 ≤ d i) → (∀ j, ℓ j d = 0) → d = 0 := fun d hd h => by
    by_contra hne
    have := sum_pos_of_ne_zero d hd hne
    rw [← hsum, sum_eq_zero fun j _ => h j] at this
    exact lt_irrefl _ this
  have hpA : ∀ v : ι → ℝ, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have hprev : ∀ v : ι → ℝ, B.prev v = ∑ s, B.x s * ℓ s v := fun v => by
    simp only [Model.prev, ℓ, lin_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun g _ => by
      rw [B.calibrated g s, Model.β]; ring
  let F : (ι → ℝ) → ℝ := fun v => -∫ t in (0:ℝ)..1, (A.cdf v t - A.cdf v t * A.cdf v t)
  have nA := A.nice_cdf
  have nD : ∀ v, Nice fun t => A.cdf v t - A.cdf v t * A.cdf v t := fun v =>
    (nA v).sub ((nA v).mul (nA v))
  have hconv : ConvexOn ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} F := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := mul_nonneg ha (hx.1 i)
        have := mul_nonneg hb (hy.1 i)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [map_add, map_smul, map_smul, hx.2 i, hy.2 i, ← add_smul, hab, one_smul]
    · intro x _ y _ a b ha hb hab
      have lA : ∀ t, A.cdf (a • x + b • y) t = a * A.cdf x t + b * A.cdf y t := fun t => by
        simp only [Model.cdf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
          mul_assoc, ← mul_sum]
      have key : a * (∫ t in (0:ℝ)..1, (A.cdf x t - A.cdf x t * A.cdf x t))
          + b * (∫ t in (0:ℝ)..1, (A.cdf y t - A.cdf y t * A.cdf y t))
          ≤ ∫ t in (0:ℝ)..1, (A.cdf (a • x + b • y) t
            - A.cdf (a • x + b • y) t * A.cdf (a • x + b • y) t) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((Nice.const a).mul (nD x)).integrable
            ((Nice.const b).mul (nD y)).integrable]
        refine intervalIntegral.integral_mono_on zero_le_one
          (((Nice.const a).mul (nD x)).add ((Nice.const b).mul (nD y))).integrable
          (nD _).integrable fun t _ => ?_
        rw [lA t]
        obtain rfl : b = 1 - a := by linarith
        nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_self_nonneg (A.cdf x t - A.cdf y t))]
      simp only [F, smul_eq_mul]
      linarith
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn' ℓ hsee F w hw.1 hconv
  have hv : IsBlend v := ⟨v1, by
    rw [← hsum, sum_congr rfl fun j _ => v2 j, hsum]; exact hw.2⟩
  have hp : B.prev v = B.prev w := by rw [hprev, hprev]; simp only [v2]
  have hBv : B.auroc v = B.auroc w := by
    rw [B.auroc_eq hv (hp ▸ h0) (hp ▸ h1), B.auroc_eq hw h0 h1, hp]
    have : ∀ t, B.cdf v t = B.cdf w t := fun t => by
      rw [B.cdf_eq, B.cdf_eq]
      exact sum_congr rfl fun s _ => by rw [← hβ, ← hβ, v2 s]
    simp only [this]
  refine ⟨v, hv, v3, ?_⟩
  rw [hBv, A.auroc_eq hv (by rw [hpA, hp]; exact h0) (by rw [hpA, hp]; exact h1),
    A.auroc_eq hw (by rw [hpA]; exact h0) (by rw [hpA]; exact h1), hpA, hpA, hp]
  have hd : 0 < 2 * (B.prev w * (1 - B.prev w)) := by
    have := mul_pos h0 (sub_pos.mpr h1); linarith
  have := div_le_div_of_nonneg_right (neg_le_neg_iff.mp v4) hd.le
  linarith

end BlendAudit
