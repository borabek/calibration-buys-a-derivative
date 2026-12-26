import BlendAudit.SharesOrders
import BlendAudit.VisitsReversal
import BlendAudit.Tilt

/-!
# The lower bound for any shares

The orders of `SharesOrders` turn into two scores. The winning score puts the groups at places in the order of the visit, the losing score has three values.
For all shares of the visits the hidden win is at least a fixed part of `min over O of (∑ O m) ^ 2 + k ∑ outside O m ^ 2`, divided by `∑ m ^ 2` and `k ^ 2`.
With `visits_shares` this is the law for recurrent events with unequal visits, in both directions.
-/

open Finset

namespace BlendAudit

variable {p : ℕ} [NeZero p]

/-! ### One order and its mirror image -/

/-- The order and its mirror image. -/
def mirrored (σ : Equiv.Perm (Fin p)) (m : ℕ) : Fin p := if h : m < p then σ ⟨m, h⟩ else σ ⟨(2 * p - 1 - m) % p, Nat.mod_lt _ (NeZero.pos p)⟩

lemma mirrored_low (σ : Equiv.Perm (Fin p)) {m : ℕ} (h : m < p) : mirrored σ m = σ ⟨m, h⟩ := dif_pos h

lemma mirrored_flip (σ : Equiv.Perm (Fin p)) {m : ℕ} (h : m < 2 * p) : mirrored σ (2 * p - 1 - m) = mirrored σ m := by
  unfold mirrored
  by_cases c : m < p
  · rw [dif_neg (by omega), dif_pos c]; congr 2
    rw [show 2 * p - 1 - (2 * p - 1 - m) = m by omega, Nat.mod_eq_of_lt c]
  · rw [dif_pos (by omega), dif_neg c]; congr 2
    rw [Nat.mod_eq_of_lt (by omega)]

lemma sum_mirrored (σ : Equiv.Perm (Fin p)) (f : Fin p → ℝ) : ∑ r ∈ range p, f (mirrored σ r) = ∑ g, f g := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => f (mirrored σ r)) p, ← Equiv.sum_comp σ f]
  exact sum_congr rfl fun r _ => by rw [mirrored_low σ r.2]

lemma mirrored_fair (σ : Equiv.Perm (Fin p)) : Fair (2 * p) 2 (mirrored σ) where
  pos := by norm_num
  count := fun g => by
    have h : ∑ m ∈ range (2 * p), (if mirrored σ m = g then (1:ℝ) else 0) = 2 := by
      rw [two_mul, sum_range_add]
      have a : ∑ m ∈ range p, (if mirrored σ m = g then (1:ℝ) else 0) = 1 := by
        rw [sum_mirrored σ fun x => if x = g then (1:ℝ) else 0]; simp
      have b : ∑ m ∈ range p, (if mirrored σ (p + m) = g then (1:ℝ) else 0) = 1 := by
        refine Eq.trans ?_ a
        rw [← sum_range_reflect]
        refine sum_congr rfl fun m hm => ?_
        have := mem_range.1 hm
        rw [← mirrored_flip σ (show m < 2 * p by omega), show p + (p - 1 - m) = 2 * p - 1 - m by omega]
      rw [a, b]; norm_num
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  mirror := fun m hm => mirrored_flip σ hm

omit [NeZero p] in
lemma rest_smul (σ : Equiv.Perm (Fin p)) (c : ℝ) (z : Fin p → ℝ) (a : ℕ) : tailSum σ (fun g => c * z g) a = c * tailSum σ z a := by simp only [tailSum, mul_sum]

/-- Partial sums are the sums over the later places, with the other sign. -/
lemma run_mirrored (σ : Equiv.Perm (Fin p)) (z : Fin p → ℝ) (hz : ∑ g, z g = 0) {k : ℕ} (hk : k ≤ p) : run (mirrored σ) z k = -tailSum σ z k := by
  rw [rest_eq, hz, zero_sub, neg_neg, run]
  symm
  refine sum_bij (fun q _ => q.val) (fun q hq => mem_range.2 (mem_filter.1 hq).2) (fun _ _ _ _ e => Fin.ext e) (fun m hm => ?_) fun q hq => by rw [mirrored_low σ q.2]
  have := mem_range.1 hm
  exact ⟨⟨m, by omega⟩, mem_filter.2 ⟨mem_univ _, this⟩, rfl⟩

/-! ### The two scores -/

/-- The uniform blend. -/
noncomputable def flatBlend (p : ℕ) : Fin p → ℝ := fun _ => 1 / (p:ℝ)

lemma flatBlend_blend : IsBlend (flatBlend p) := by
  have := NeZero.pos p
  exact ⟨fun _ => by unfold flatBlend; positivity, by simp [flatBlend, this.ne']⟩

lemma dev_flatBlend (own : ℕ → Fin p) (k : Fin (2 * p + 1)) : dev (2 * p) 2 own (flatBlend p) k = ((k:ℝ) - p) / (2 * p) := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos p).ne'
  simp only [dev, run, flatBlend, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp

lemma flatBlend_energy (own : ℕ → Fin p) : ∑ k, dev (2 * p) 2 own (flatBlend p) k ^ 2 = ((p:ℝ) + 1) * (2 * p + 1) / (12 * p) := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos p).ne'
  simp only [dev_flatBlend, div_pow, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k:ℝ) - p) ^ 2) (2 * p + 1), sum_sq_shift]
  push_cast; field_simp; ring

lemma flatBlend_abs (own : ℕ → Fin p) : ∑ k, |dev (2 * p) 2 own (flatBlend p) k| = ((p:ℝ) + 1) / 2 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have e : ∀ k : Fin (2 * p + 1), |dev (2 * p) 2 own (flatBlend p) k| = |(k:ℝ) - p| / (2 * p) := fun k => by rw [dev_flatBlend, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * p)]
  simp only [e, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => |(k:ℝ) - p|) (2 * p + 1), show 2 * p + 1 = p + (p + 1) by ring, sum_abs_shift]
  first | done | field_simp

/-- One group alone. -/
noncomputable def unitGroup (g : Fin p) : Fin p → ℝ := fun h => if h = g then 1 else 0

omit [NeZero p] in
lemma unitGroup_sum (g : Fin p) : ∑ h, unitGroup g h = 1 := by simp [unitGroup]

/-- Correlation of a group with the uniform blend for one order. -/
noncomputable def meetAt (own : ℕ → Fin p) (g : Fin p) : ℝ := ∑ k, dev (2 * p) 2 own (unitGroup g) k * dev (2 * p) 2 own (flatBlend p) k

lemma meetAt_mem {own : ℕ → Fin p} (H : Fair (2 * p) 2 own) (g : Fin p) : 0 ≤ meetAt own g ∧ meetAt own g ≤ ((p:ℝ) + 1) / 4 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have e0 : ∀ h, 0 ≤ unitGroup g h := fun h => by unfold unitGroup; split_ifs <;> norm_num
  have mono : ∀ a b, a ≤ b → run own (unitGroup g) a ≤ run own (unitGroup g) b := fun a b hab =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hab) fun _ _ _ => e0 _
  have r0 : ∀ a, 0 ≤ run own (unitGroup g) a := fun a => sum_nonneg fun _ _ => e0 _
  have pt : ∀ k : Fin (2 * p + 1), 0 ≤ dev (2 * p) 2 own (unitGroup g) k * dev (2 * p) 2 own (flatBlend p) k ∧
      dev (2 * p) 2 own (unitGroup g) k * dev (2 * p) 2 own (flatBlend p) k ≤ |dev (2 * p) 2 own (flatBlend p) k| / 2 := fun k => by
    have hk : k.val ≤ 2 * p := by have := k.2; omega
    have m := H.run_mirror (unitGroup g) hk
    rw [unitGroup_sum] at m
    have a0 := r0 k; have a1 := r0 (2 * p - k)
    have de : dev (2 * p) 2 own (unitGroup g) k = run own (unitGroup g) k / 2 - 1 / 2 := by simp only [dev]; norm_num
    rcases le_total k.val p with c | c
    · have s := mono k (2 * p - k) (by omega)
      have c' : (k:ℝ) - p ≤ 0 := sub_nonpos.2 (by exact_mod_cast c)
      have w0 : dev (2 * p) 2 own (flatBlend p) k ≤ 0 := by rw [dev_flatBlend]; exact div_nonpos_of_nonpos_of_nonneg c' (by positivity)
      rw [abs_of_nonpos w0, de]; push_cast at m
      constructor <;> nlinarith
    · have s := mono (2 * p - k) k (by omega)
      have c' : 0 ≤ (k:ℝ) - p := sub_nonneg.2 (by exact_mod_cast c)
      have w0 : 0 ≤ dev (2 * p) 2 own (flatBlend p) k := by rw [dev_flatBlend]; exact div_nonneg c' (by positivity)
      rw [abs_of_nonneg w0, de]; push_cast at m
      constructor <;> nlinarith
  refine ⟨sum_nonneg fun k _ => (pt k).1, (sum_le_sum fun k _ => (pt k).2).trans (le_of_eq ?_)⟩
  rw [← sum_div, flatBlend_abs]; ring

lemma meetAt_sum (own : ℕ → Fin p) {v : Fin p → ℝ} (hv : ∑ g, v g = 1) :
    ∑ g, v g * meetAt own g = ∑ k, dev (2 * p) 2 own v k * dev (2 * p) 2 own (flatBlend p) k := by
  have lin : ∀ k, run own v k = ∑ g, v g * run own (unitGroup g) k := fun k => by
    simp only [run, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun m _ => by simp [unitGroup]
  have l : ∀ k : Fin (2 * p + 1), dev (2 * p) 2 own v k = ∑ g, v g * dev (2 * p) 2 own (unitGroup g) k := fun k => by
    simp only [dev, mul_sub, sum_sub_distrib, ← sum_mul, hv]
    rw [lin, sum_div, one_mul]; congr 1; exact sum_congr rfl fun g _ => by ring
  simp only [meetAt, l, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun g _ => by ring

/-- At outcome rate one half the pooled concordance is the weighted mean of the AUROCs. -/
lemma pooled_weighted {ι S : Type*} [Fintype ι] [Fintype S] {J : ℕ} (m : Fin J → ℝ) (M : Fin J → Model ι S) (hM : ∀ j g, ∑ s, (M j).pos g s = 1 / 2) {v : ι → ℝ} (hv : IsBlend v) :
    pooled m M v = (∑ j, m j ^ 2 * (M j).auroc v) / ∑ j, m j ^ 2 := by
  have q : ∀ j, (M j).prev v = 1 / 2 := fun j => by simp only [Model.prev, hM, ← sum_mul, hv.2, one_mul]
  have w : ∀ j, (M j).won v = (M j).auroc v / 4 := fun j => by
    have : (M j).auroc v = (M j).won v / ((M j).prev v * (1 - (M j).prev v)) := rfl
    rw [this, q]; ring
  simp only [pooled, Model.pairs, q, w, ← mul_div_assoc, ← sum_div, ← sum_mul]
  rw [show (1:ℝ) / 2 * (1 - 1 / 2) = 1 / 4 by norm_num, mul_one_div, div_div_div_cancel_right₀ (by norm_num)]

/-- **Every visit costs its share.** For `p ≥ 4` groups and any shares there is a set `O` of visits such that `B` wins on no blend of at most `p / 2` groups, and on the uniform blend
by at least a fixed part of `((∑ O m) ^ 2 + p ∑ outside O m ^ 2) / (∑ m ^ 2) / p ^ 2`. -/
theorem shares_reversal (hp : 4 ≤ p) {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (hm : ∃ j, m j ≠ 0) :
    ∃ (A : Fin J → Model (Fin p) (Fin 3 ⊕ Fin 4)) (B : Fin J → Model (Fin p) (Fin (2 * p) ⊕ Fin 4)) (O : Finset (Fin J)),
      (∀ j g, ∑ s, (A j).pos g s = 1 / 2) ∧ (∀ j g, ∑ s, (B j).pos g s = 1 / 2) ∧
      (∀ v, IsBlend v → 2 * (supp v).card ≤ p → pooled m B v ≤ pooled m A v) ∧
      ∃ w, IsBlend w ∧ (sharesCost m p O / ∑ j, m j ^ 2) / (10 ^ 32 * (p:ℝ) ^ 2) ≤ pooled m B w - pooled m A w := by
  classical
  obtain ⟨σ, O, cap, hσ⟩ := orders_shares (n := p) (by omega) m m0
  set S2 := ∑ j, m j ^ 2 with hS
  have S0' : 0 < S2 := by
    obtain ⟨j, hj⟩ := hm
    exact lt_of_lt_of_le (by positivity) (single_le_sum (fun j _ => sq_nonneg (m j)) (mem_univ j))
  set P := sharesCost m p O with hP
  have P0 : 0 ≤ P := by rw [hP, sharesCost]; have := sum_nonneg fun j (_ : j ∈ Oᶜ) => sq_nonneg (m j); positivity
  have p0 : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have p5 : (4:ℝ) ≤ p := by exact_mod_cast hp
  let own : Fin J → ℕ → Fin p := fun i => mirrored (σ i)
  let H := fun i : Fin J => mirrored_fair (σ i)
  set K : ℝ := 2 * p + 1 with hK
  have K0 : 0 < K := by positivity
  set N : ℝ := ((p:ℝ) + 1) / (12 * p) with hN
  have N1 : N ≤ 5 / 48 := by rw [hN, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have N0 : 1 / 12 ≤ N := by rw [hN, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  let ℓ : Fin p → ℝ := fun g => (∑ i, m i ^ 2 * meetAt (own i) g) / (S2 * K)
  have ℓ0 : ∀ g, 0 ≤ ℓ g := fun g => div_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (meetAt_mem (H i) g).1) (by positivity)
  have ℓ1 : ∀ g, ℓ g ≤ (p + 1) / (4 * K) := fun g => by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin J))) => mul_le_mul_of_nonneg_left (meetAt_mem (H i) g).2 (sq_nonneg (m i))
    rw [← sum_mul, ← hS] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 4 * K)]
  have top : ((p:ℝ) + 1) / (4 * K) - N ≤ 1 / 24 := by
    rw [hN, hK, sub_le_iff_le_add, div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos p0 p0]
  let a : Fin p → ℝ := fun g => 19 / 50 + (ℓ g - N) / (19 / 50)
  have ha0 : ∀ g, 0 ≤ a g := fun g => by
    have := ℓ0 g
    have : -(19 / 50) ≤ (ℓ g - N) / (19 / 50) := by rw [le_div_iff₀ (by norm_num)]; linarith
    simp only [a]; linarith
  have ha1 : ∀ g, a g ≤ 1 / 2 := fun g => by
    have := ℓ1 g
    have : (ℓ g - N) / (19 / 50) ≤ 3 / 25 := by rw [div_le_iff₀ (by norm_num)]; linarith
    simp only [a]; linarith
  have av : ∀ v : Fin p → ℝ, ∑ g, v g = 1 → ∑ g, v g * a g = 19 / 50 + ((∑ g, v g * ℓ g) - N) / (19 / 50) := fun v hv => by
    have : ∀ g, v g * a g = v g * (19 / 50 - N / (19 / 50)) + v g * ℓ g * (1 / (19 / 50)) := fun g => by simp only [a]; ring
    simp only [this, sum_add_distrib, ← sum_mul, hv]; ring
  let F : (Fin p → ℝ) → Fin J × Fin (2 * p + 1) → ℝ := fun v x => m x.1 * dev (2 * p) 2 (own x.1) v x.2
  have split : ∀ f : Fin J × Fin (2 * p + 1) → ℝ, ∑ x, f x = ∑ i, ∑ k, f (i, k) := fun f => Fintype.sum_prod_type f
  have lv : ∀ v : Fin p → ℝ, ∑ g, v g = 1 → ∑ g, v g * ℓ g = (∑ x, F v x * F (flatBlend p) x) / (S2 * K) := fun v hv => by
    rw [split]; simp only [ℓ, F, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]; congr 1
    refine sum_congr rfl fun i _ => ?_
    calc _ = m i ^ 2 * ∑ g, v g * meetAt (own i) g := by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
      _ = _ := by rw [meetAt_sum _ hv, mul_sum]; exact sum_congr rfl fun k _ => by ring
  have ew : (∑ x, F (flatBlend p) x ^ 2) / (S2 * K) = N := by
    rw [split]; simp only [F, mul_pow, ← mul_sum, flatBlend_energy, ← sum_mul, hN, hK]; rw [← hS]; field_simp
  have hw := flatBlend_blend (p := p)
  set A := scoreA a ha0 ha1 with hA
  let B : Fin J → Model (Fin p) (Fin (2 * p)) := fun i => (H i).score
  have rA : ∀ g, ∑ s, A.pos g s = 1 / 2 := rateA a ha0 ha1
  have rB : ∀ i g, ∑ s, (B i).pos g s = 1 / 2 := fun i => (H i).rate
  have mean : ∀ v, IsBlend v → (∑ i, m i ^ 2 * ((B i).auroc v - A.auroc v)) / S2 = 2 * ((∑ g, v g * a g) ^ 2 - (∑ x, F v x ^ 2) / (S2 * K)) := fun v hv => by
    have e : ∀ i, m i ^ 2 * ((B i).auroc v - A.auroc v) = m i ^ 2 * (2 * (∑ g, v g * a g) ^ 2) - 2 * ((∑ k, F v (i, k) ^ 2) / K) := fun i => by
      have : (B i).auroc v = 1 - 2 * ((∑ k, dev (2 * p) 2 (own i) v k ^ 2) / K) := by
        have := (H i).auroc_eq hv
        push_cast at this; exact this
      rw [this, hA, aurocA a ha0 ha1 hv]; simp only [F, mul_pow, ← mul_sum]; ring
    simp only [e, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_div]
    rw [split, ← hS]; field_simp
  have winw : (∑ i, m i ^ 2 * ((B i).auroc (flatBlend p) - A.auroc (flatBlend p))) / S2 = 2 * ((19 / 50) ^ 2 - N) := by
    have : ∑ g, flatBlend p g * ℓ g = N := by rw [lv _ hw.2, ← ew]; congr 1; exact sum_congr rfl fun x _ => by ring
    rw [mean _ hw, ew, av _ hw.2, this]; ring
  set δ : ℝ := 8 * ((P / S2) / (10 ^ 32 * (p:ℝ) ^ 2)) with hδ
  have δ0 : 0 ≤ δ := by positivity
  have far : ∀ v, IsBlend v → 2 * (supp v).card ≤ p → δ ≤ 2 * ((∑ x, (F v x - F (flatBlend p) x) ^ 2) / (S2 * K) * (1 / 4)) := fun v hv hs => by
    let z : Fin p → ℝ := fun g => v g - flatBlend p g
    have hz : ∑ g, z g = 0 := by simp only [z, sum_sub_distrib, hv.2, hw.2]; ring
    have key := hσ (fun g => p * z g) (fun g => by
        have : (p:ℝ) * z g = p * v g - 1 := by simp only [z, flatBlend]; field_simp
        rw [this]; linarith [mul_nonneg p0.le (hv.1 g)]) (by rw [← mul_sum, hz, mul_zero]) (by
        have sub : univ \ supp v ⊆ univ.filter fun g => (p:ℝ) * z g = -1 := fun g hg => by
          have : v g = 0 := by have := (mem_sdiff.1 hg).2; simpa [supp] using this
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          simp only [z, this, flatBlend]; field_simp; ring
        have := card_le_card sub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at this; omega)
    simp only [rest_smul, mul_pow, ← mul_sum] at key
    have low : ∀ i : Fin J, m i ^ 2 * (∑ r ∈ range p, tailSum (σ i) z r ^ 2) / 4 ≤ ∑ k, (F v (i, k) - F (flatBlend p) (i, k)) ^ 2 := fun i => by
      have e : ∀ k : Fin (2 * p + 1), (F v (i, k) - F (flatBlend p) (i, k)) ^ 2 = m i ^ 2 * (run (own i) z k ^ 2 / 4) := fun k => by
        have : run (own i) z k = run (own i) v k - run (own i) (flatBlend p) k := by simp only [run, z, sum_sub_distrib]
        simp only [F, dev, this]; push_cast; ring
      simp only [e, ← mul_sum, ← sum_div]
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (sq_nonneg _)
      rw [Fin.sum_univ_eq_sum_range (fun k => run (own i) z k ^ 2) (2 * p + 1)]
      refine le_trans (le_of_eq (sum_congr rfl fun r hr => ?_)) (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega : p ≤ 2 * p + 1)) fun _ _ _ => sq_nonneg _)
      rw [run_mirrored (σ i) z hz (mem_range.1 hr).le, neg_sq]
    have tot : (∑ i, m i ^ 2 * ∑ r ∈ range p, tailSum (σ i) z r ^ 2) / 4 ≤ ∑ x, (F v x - F (flatBlend p) x) ^ 2 := by
      rw [split, sum_div]; exact sum_le_sum fun i _ => low i
    set R := ∑ i, m i ^ 2 * ∑ r ∈ range p, tailSum (σ i) z r ^ 2 with hR
    have key2 : P / (10 ^ 29 * p) ≤ R := by
      have e : ∑ i, m i ^ 2 * ((p:ℝ) ^ 2 * ∑ r ∈ range p, tailSum (σ i) z r ^ 2) = p ^ 2 * R := by rw [hR, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e, div_le_iff₀ (by norm_num)] at key
      rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ p0
      calc _ ≤ _ := key
        _ = _ := by ring
    have c4 : P / (10 ^ 29 * p) / 4 / (S2 * K) ≤ (∑ x, (F v x - F (flatBlend p) x) ^ 2) / (S2 * K) :=
      div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right key2 (by norm_num)).trans tot) (by positivity)
    have c5 : δ ≤ 2 * (P / (10 ^ 29 * p) / 4 / (S2 * K) * (1 / 4)) := by
      have e : 2 * (P / (10 ^ 29 * p) / 4 / (S2 * K) * (1 / 4)) = (P / S2) * (1 / (8 * 10 ^ 29 * p * K)) := by field_simp; ring
      have e' : δ = (P / S2) * (8 / (10 ^ 32 * (p:ℝ) ^ 2)) := by rw [hδ]; ring
      rw [e, e']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos p0 p0]
    linarith
  have winv : ∀ v, IsBlend v → 2 * (supp v).card ≤ p → (∑ i, m i ^ 2 * ((B i).auroc v - A.auroc v)) / S2 ≤ 2 * ((19 / 50) ^ 2 - N) - δ := fun v hv hs => by
    have ga := gap_algebra (F v) (F (flatBlend p)) (by positivity : (0:ℝ) < S2 * K) (by norm_num : (0:ℝ) < 19 / 50)
    simp only at ga
    rw [ew, ← lv v hv.2, ← av v hv.2] at ga
    have f := far v hv hs
    have d0 : 0 ≤ (∑ x, (F v x - F (flatBlend p) x) ^ 2) / (S2 * K) := by positivity
    have g : (1 / 4 : ℝ) ≤ 1 - N / (19 / 50) ^ 2 := by
      have : N / (19 / 50) ^ 2 ≤ 1 - 1 / 4 := by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
      linarith
    have m := mul_le_mul_of_nonneg_left g d0
    rw [mean v hv]; linarith
  have small : δ ≤ 1 / 100 := by
    have a : P / S2 ≤ p := by rw [div_le_iff₀ S0']; exact cap
    have b : (P / S2) / (10 ^ 32 * (p:ℝ) ^ 2) ≤ 1 / 800 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [hδ]; linarith
  have hh := fun i => handicap A (B i) rA (rB i) (τ := 2 * ((19 / 50) ^ 2 - N) - δ) (by norm_num; linarith) (by norm_num; linarith)
  choose A' B' rA' rB' win using hh
  have diff : ∀ v, IsBlend v → pooled m B' v - pooled m A' v = ((∑ i, m i ^ 2 * ((B i).auroc v - A.auroc v)) / S2 - (2 * ((19 / 50) ^ 2 - N) - δ)) / 8 := fun v hv => by
    rw [pooled_weighted m B' rB' hv, pooled_weighted m A' rA' hv, ← sub_div, ← sum_sub_distrib, ← hS]
    simp only [← mul_sub]
    rw [sum_congr rfl fun i _ => by rw [win i v hv]]
    have : ∑ i, m i ^ 2 * (((B i).auroc v - A.auroc v - (2 * ((19 / 50) ^ 2 - N) - δ)) / 8) = (∑ i, m i ^ 2 * ((B i).auroc v - A.auroc v)) / 8 - S2 * ((2 * ((19 / 50) ^ 2 - N) - δ) / 8) := by
      rw [hS, sum_mul, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this]; field_simp
  refine ⟨A', B', O, rA', rB', fun v hv hs => ?_, flatBlend p, hw, ?_⟩
  · have := diff v hv; have := winv v hv hs; linarith
  · rw [diff _ hw, winw]
    have : (P / S2) / (10 ^ 32 * (p:ℝ) ^ 2) = δ / 8 := by rw [hδ]; ring
    rw [this]; linarith

omit [NeZero p] in
/-- **The lower bound for any shares.** For every `k ≥ 2` there are `2 k` groups with all event rates one half such that `B` wins on no blend of at most `k` groups, and on some blend by at least
a fixed part of `((∑ O m) ^ 2 + k ∑ outside O m ^ 2) / (∑ m ^ 2) / k ^ 2` for some set `O` of visits. -/
theorem shares_lower (k : ℕ) (hk : 2 ≤ k) {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (hm : ∃ j, m j ≠ 0) :
    ∃ (A : Fin J → Model (Fin (2 * k)) (Fin 3 ⊕ Fin 4)) (B : Fin J → Model (Fin (2 * k)) (Fin (2 * (2 * k)) ⊕ Fin 4)) (O : Finset (Fin J)),
      (∀ j g, ∑ s, (A j).pos g s = 1 / 2) ∧ (∀ j g, ∑ s, (B j).pos g s = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → pooled m B v ≤ pooled m A v) ∧
      ∃ w, IsBlend w ∧ (((∑ j ∈ O, m j) ^ 2 + k * ∑ j ∈ Oᶜ, m j ^ 2) / ∑ j, m j ^ 2) / (10 ^ 33 * (k:ℝ) ^ 2) ≤ pooled m B w - pooled m A w := by
  have : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨A, B, O, rA, rB, no, w, hw, win⟩ := shares_reversal (p := 2 * k) (by omega) m m0 hm
  refine ⟨A, B, O, rA, rB, fun v hv hs => no v hv (by omega), w, hw, le_trans ?_ win⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have s0 : 0 ≤ ∑ j ∈ Oᶜ, m j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have S0 : 0 ≤ ∑ j, m j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine div_le_div₀ (by unfold sharesCost; positivity) (div_le_div_of_nonneg_right ?_ S0) (by positivity) (by push_cast; nlinarith [mul_pos k0 k0])
  unfold sharesCost; push_cast; nlinarith

omit [NeZero p] in
/-- **The same with any event rates that are equal in all groups.** Visit `j` then counts with the share `m j * √(q j (1 - q j))`. -/
theorem shares_lower_rates (k : ℕ) (hk : 2 ≤ k) {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (hm : ∃ j, m j ≠ 0) (q : Fin J → ℝ) (q0 : ∀ j, 0 < q j) (q1 : ∀ j, q j < 1) :
    ∃ (A : Fin J → Model (Fin (2 * k)) (Fin 3 ⊕ Fin 4)) (B : Fin J → Model (Fin (2 * k)) (Fin (2 * (2 * k)) ⊕ Fin 4)) (O : Finset (Fin J)),
      (∀ j g, ∑ s, (A j).pos g s = q j) ∧ (∀ j g, ∑ s, (B j).pos g s = q j) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → pooled m B v ≤ pooled m A v) ∧
      ∃ w, IsBlend w ∧ (((∑ j ∈ O, m j * √(q j * (1 - q j))) ^ 2 + k * ∑ j ∈ Oᶜ, m j ^ 2 * (q j * (1 - q j))) / ∑ j, m j ^ 2 * (q j * (1 - q j))) / (10 ^ 33 * (k:ℝ) ^ 2) ≤ pooled m B w - pooled m A w := by
  have r0 : ∀ j, 0 < q j * (1 - q j) := fun j => mul_pos (q0 j) (by linarith [q1 j])
  have sq : ∀ j, (m j * √(q j * (1 - q j))) ^ 2 = m j ^ 2 * (q j * (1 - q j)) := fun j => by rw [mul_pow, Real.sq_sqrt (r0 j).le]
  obtain ⟨A, B, O, rA, rB, no, w, hw, win⟩ := shares_lower k hk (fun j => m j * √(q j * (1 - q j))) (fun j => mul_nonneg (m0 j) (Real.sqrt_nonneg _))
    (by obtain ⟨j, hj⟩ := hm; exact ⟨j, mul_ne_zero hj (Real.sqrt_pos.2 (r0 j)).ne'⟩)
  have c0 : ∀ j, 0 < q j / (1 - q j) := fun j => div_pos (q0 j) (by linarith [q1 j])
  -- weighting the events
  have wt : ∀ {S : Type} [Fintype S] (M : Model (Fin (2 * k)) S) (j : Fin J), (∀ g, ∑ s, M.pos g s = 1 / 2) → ∀ g, M.weigh (q j / (1 - q j)) g = 1 / (2 * (1 - q j)) := fun M j h g => by
    have : 1 - q j ≠ 0 := by linarith [q1 j]
    rw [M.weigh_eq, h]; field_simp; ring
  have bk : ∀ {S : Type} [Fintype S] (M : Model (Fin (2 * k)) S) (j : Fin J), (∀ g, ∑ s, M.pos g s = 1 / 2) → ∀ {v}, IsBlend v → M.back (q j / (1 - q j)) v = v := fun M j h v hv => by
    have : 1 - q j ≠ 0 := by linarith [q1 j]
    funext g
    unfold Model.back
    simp only [wt M j h, ← sum_div, hv.2]; field_simp
  have pv : ∀ {S : Type} [Fintype S] (M : Model (Fin (2 * k)) S) (j : Fin J), (∀ g, ∑ s, M.pos g s = 1 / 2) → ∀ {v}, IsBlend v → (M.tilt _ (c0 j)).prev v = q j := fun M j h v hv => by
    have : 1 - q j ≠ 0 := by linarith [q1 j]
    have e : M.prev v = 1 / 2 := by simp only [Model.prev, h, ← sum_mul, hv.2, one_mul]
    rw [Model.tilt_prev M (c0 j) hv, bk M j h hv, e]
    simp only [wt M j h, ← sum_div, hv.2]; field_simp
  have rate : ∀ {S : Type} [Fintype S] (M : Model (Fin (2 * k)) S) (j : Fin J), (∀ g, ∑ s, M.pos g s = 1 / 2) → ∀ g, ∑ s, (M.tilt _ (c0 j)).pos g s = q j := fun M j h g => by
    have := pv M j h (v := Pi.single g 1) ⟨fun g' => by by_cases c : g' = g <;> simp [Pi.single_apply, c], by simp⟩
    refine Eq.trans ?_ this
    simp [Model.prev, Pi.single_apply]
  have po : ∀ {S : Type} [Fintype S] (M : Fin J → Model (Fin (2 * k)) S), (∀ j g, ∑ s, (M j).pos g s = 1 / 2) → ∀ {v}, IsBlend v →
      pooled m (fun j => (M j).tilt _ (c0 j)) v = pooled (fun j => m j * √(q j * (1 - q j))) M v := fun M h v hv => by
    rw [pooled_weighted _ M h hv]
    have w1 : ∀ j, ((M j).tilt _ (c0 j)).won v = q j * (1 - q j) * (M j).auroc v := fun j => by
      have e : ((M j).tilt _ (c0 j)).auroc v = ((M j).tilt _ (c0 j)).won v / (((M j).tilt _ (c0 j)).prev v * (1 - ((M j).tilt _ (c0 j)).prev v)) := rfl
      rw [Model.tilt_auroc (M j) (c0 j) hv, bk (M j) j (h j) hv, pv (M j) j (h j) hv] at e
      rw [e, mul_div_cancel₀ _ (r0 j).ne']
    simp only [pooled, Model.pairs, w1, pv _ _ (h _) hv, sq]
    congr 1; exact sum_congr rfl fun j _ => by ring
  refine ⟨fun j => (A j).tilt _ (c0 j), fun j => (B j).tilt _ (c0 j), O, fun j => rate _ j (rA j), fun j => rate _ j (rB j), fun v hv hs => ?_, w, hw, ?_⟩
  · rw [po B rB hv, po A rA hv]; exact no v hv hs
  · rw [po B rB hw, po A rA hw]; simp only [sq] at win; exact win

end BlendAudit
