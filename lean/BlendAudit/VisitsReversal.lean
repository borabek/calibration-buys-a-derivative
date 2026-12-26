import BlendAudit.ExplicitOrders
import BlendAudit.OwnedPlaces
import BlendAudit.VisitsSharp
import BlendAudit.EqualPartsLaw

/-!
# Every visit costs: the reversals

`p` groups are seen in the order `r ↦ j * r mod p` at visit `j`. The winning score puts the groups at places in this order, the losing score has three values and is the same at every visit.
No blend of at most `k ≤ p / 2` groups shows a win in the pooled concordance, and the uniform blend shows one of order `min J k / k ^ 2`.
Together with `visits_sharp` this is the law for recurrent events in both directions.
-/

open Finset

namespace BlendAudit

variable {p : ℕ} [Fact p.Prime]

lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos

/-- The group at place `r` in order `j`. -/
def turn (j r : ℕ) : Fin p := ⟨(j * r) % p, Nat.mod_lt _ prime_pos⟩

/-- The order and its mirror image. -/
def circle (j m : ℕ) : Fin p := if m < p then turn j m else turn j (2 * p - 1 - m)

lemma turn_inj {j : ℕ} (h1 : 1 ≤ j) (h2 : j < p) {a b : ℕ} (ha : a < p) (hb : b < p) (e : (turn j a : Fin p) = turn j b) : a = b := by
  have c : Nat.Coprime p j := ((Fact.out : p.Prime).coprime_iff_not_dvd).2 fun d => by have := Nat.le_of_dvd h1 d; omega
  have : (j * a) % p = (j * b) % p := congrArg Fin.val e
  have m : a ≡ b [MOD p] := Nat.ModEq.cancel_left_of_coprime c this
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at m

lemma turn_bij {j : ℕ} (h1 : 1 ≤ j) (h2 : j < p) : Function.Bijective fun r : Fin p => (turn j r : Fin p) :=
  (Finite.injective_iff_bijective).1 fun a b e => Fin.ext (turn_inj h1 h2 a.2 b.2 e)

lemma sum_turn {j : ℕ} (h1 : 1 ≤ j) (h2 : j < p) (f : Fin p → ℝ) : ∑ r ∈ range p, f (turn j r) = ∑ g, f g := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => f (turn j r)) p]
  exact (turn_bij h1 h2).sum_comp f

lemma circle_fair {j : ℕ} (h1 : 1 ≤ j) (h2 : j < p) : Fair (2 * p) 2 (circle j : ℕ → Fin p) where
  pos := by norm_num
  count := fun g => by
    have h : ∑ m ∈ range (2 * p), (if (circle j m : Fin p) = g then (1:ℝ) else 0) = 2 := by
      rw [two_mul, sum_range_add]
      have a : ∑ m ∈ range p, (if (circle j m : Fin p) = g then (1:ℝ) else 0) = 1 := by
        rw [sum_congr rfl fun m hm => by rw [circle, ite_eq_left (mem_range.1 hm)], sum_turn h1 h2 fun x => if x = g then (1:ℝ) else 0]; simp
      have b : ∑ m ∈ range p, (if (circle j (p + m) : Fin p) = g then (1:ℝ) else 0) = 1 := by
        refine Eq.trans ?_ a
        rw [← sum_range_reflect]
        refine sum_congr rfl fun m hm => ?_
        have := mem_range.1 hm
        have e : (circle j (p + (p - 1 - m)) : Fin p) = circle j m := by
          rw [circle, circle, ite_eq_right (by omega : ¬ p + (p - 1 - m) < p), ite_eq_left this]; congr 1; omega
        rw [e]
      rw [a, b]; norm_num
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  mirror := fun m hm => by
    unfold circle
    by_cases h : m < p
    · rw [ite_eq_right (by omega), ite_eq_left h]; congr 1; omega
    · rw [ite_eq_left (by omega), ite_eq_right h]

/-- Partial sums along the order. -/
lemma run_circle (j : ℕ) (z : Fin p → ℝ) {k : ℕ} (hk : k ≤ p) : run (circle j) z k = ∑ r ∈ range k, z (turn j r) :=
  sum_congr rfl fun m hm => by rw [circle, ite_eq_left (by have := mem_range.1 hm; omega)]

/-- The orders `1, …, J` leave no weights balanced. -/
lemma runs_apart (z : Fin p → ℝ) (hz : ∑ g, z g = 0) {J : ℕ} (hJ : 1 ≤ J) (hp : J < p) :
    ((J:ℝ) + 1) ^ 2 / (4 * Real.pi ^ 2) * ∑ g, z g ^ 2 ≤ ∑ j ∈ Icc 1 J, ∑ r ∈ range p, run (circle j) z r ^ 2 := by
  have P := prime_pos (p := p)
  have : NeZero p := ⟨P.ne'⟩
  let y : ZMod p → ℝ := fun x => z ⟨x.val, ZMod.val_lt x⟩
  let f : ℕ → ZMod p → ℝ := fun j x => run (circle j) z ((j : ZMod p)⁻¹ * x).val
  have unit : ∀ j ∈ Icc 1 J, (j : ZMod p) ≠ 0 := fun j hj h => by
    have := mem_Icc.1 hj
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff j p).1 h); omega
  have H := steps_large y hJ f fun j hj x => by
    have j0 := unit j hj
    have hj' := mem_Icc.1 hj
    set r := ((j : ZMod p)⁻¹ * x) with hr
    have e : (j : ZMod p)⁻¹ * (x + j) = r + 1 := by rw [mul_add, inv_mul_cancel₀ j0]
    have xr : x = j * r := by rw [hr, ← mul_assoc, mul_inv_cancel₀ j0, one_mul]
    have own : z (turn j r.val) = y x := by
      simp only [y]; congr 1; apply Fin.ext
      show (j * r.val) % p = x.val
      rw [xr, ← ZMod.val_natCast]; congr 1; push_cast; rw [ZMod.natCast_zmod_val]
    have rl := ZMod.val_lt r
    show run (circle j) z ((j : ZMod p)⁻¹ * (x + j)).val - run (circle j) z r.val = y x
    rw [e, ← own]
    by_cases c : r.val + 1 < p
    · have v : (r + 1).val = r.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt c]
      rw [v, run_circle j z (by omega), run_circle j z (by omega), sum_range_succ]; ring
    · have v : (r + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one'' (by have := (Fact.out : p.Prime).two_le; omega), show r.val + 1 = p by omega, Nat.mod_self]
      have t := sum_turn (p := p) hj'.1 (by omega) z
      have q : range p = range (r.val + 1) := by congr 1; omega
      rw [q, sum_range_succ, hz] at t
      rw [v, run_circle j z (Nat.zero_le _), run_circle j z (by omega), sum_range_zero]; linarith
  have s1 : ∑ x, y x ^ 2 = ∑ g, z g ^ 2 := by
    refine Fintype.sum_bijective (fun x : ZMod p => (⟨x.val, ZMod.val_lt x⟩ : Fin p)) ?_ _ _ fun x => rfl
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ZMod.val_injective p (congrArg Fin.val e), by simp [ZMod.card]⟩
  have s2 : ∀ j ∈ Icc 1 J, ∑ x, f j x ^ 2 = ∑ r ∈ range p, run (circle j) z r ^ 2 := fun j hj => by
    rw [← Fin.sum_univ_eq_sum_range (fun r => run (circle j) z r ^ 2) p]
    refine Fintype.sum_bijective (fun x : ZMod p => (⟨((j : ZMod p)⁻¹ * x).val, ZMod.val_lt _⟩ : Fin p)) ?_ _ _ fun x => rfl
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => mul_left_cancel₀ (inv_ne_zero (unit j hj)) (ZMod.val_injective p (congrArg Fin.val e)), by simp [ZMod.card]⟩
  rwa [s1, sum_congr rfl s2] at H

/-! ### The two scores -/

/-- The uniform blend. -/
noncomputable def evenBlend (p : ℕ) : Fin p → ℝ := fun _ => 1 / (p:ℝ)

lemma evenBlend_blend : IsBlend (evenBlend p) := by
  have := prime_pos (p := p)
  exact ⟨fun _ => by unfold evenBlend; positivity, by simp [evenBlend, this.ne']⟩

lemma dev_evenBlend (j : ℕ) (k : Fin (2 * p + 1)) : dev (2 * p) 2 (circle j) (evenBlend p) k = ((k:ℝ) - p) / (2 * p) := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (prime_pos (p := p)).ne'
  simp only [dev, run, evenBlend, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp

lemma evenBlend_energy (j : ℕ) : ∑ k, dev (2 * p) 2 (circle j) (evenBlend p) k ^ 2 = ((p:ℝ) + 1) * (2 * p + 1) / (12 * p) := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (prime_pos (p := p)).ne'
  simp only [dev_evenBlend, div_pow, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k:ℝ) - p) ^ 2) (2 * p + 1), sum_sq_shift]
  push_cast; field_simp; ring

lemma evenBlend_abs (j : ℕ) : ∑ k, |dev (2 * p) 2 (circle j) (evenBlend p) k| = ((p:ℝ) + 1) / 2 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast prime_pos (p := p)
  have e : ∀ k : Fin (2 * p + 1), |dev (2 * p) 2 (circle j) (evenBlend p) k| = |(k:ℝ) - p| / (2 * p) := fun k => by rw [dev_evenBlend, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * p)]
  simp only [e, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => |(k:ℝ) - p|) (2 * p + 1), show 2 * p + 1 = p + (p + 1) by ring, sum_abs_shift]
  first | done | field_simp

/-- One group alone. -/
noncomputable def oneGroup (g : Fin p) : Fin p → ℝ := fun h => if h = g then 1 else 0

omit [Fact p.Prime] in
lemma oneGroup_sum (g : Fin p) : ∑ h, oneGroup g h = 1 := by simp [oneGroup]

/-- Correlation of a group with the uniform blend at visit `j`. -/
noncomputable def matchAt (j : ℕ) (g : Fin p) : ℝ := ∑ k, dev (2 * p) 2 (circle j) (oneGroup g) k * dev (2 * p) 2 (circle j) (evenBlend p) k

lemma matchAt_mem {j : ℕ} (h1 : 1 ≤ j) (h2 : j < p) (g : Fin p) : 0 ≤ matchAt j g ∧ matchAt j g ≤ ((p:ℝ) + 1) / 4 := by
  have p0 : (0:ℝ) < p := by exact_mod_cast prime_pos (p := p)
  have H := circle_fair h1 h2
  have e0 : ∀ h, 0 ≤ oneGroup g h := fun h => by unfold oneGroup; split_ifs <;> norm_num
  have mono : ∀ a b, a ≤ b → run (circle j) (oneGroup g) a ≤ run (circle j) (oneGroup g) b := fun a b hab =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hab) fun _ _ _ => e0 _
  have r0 : ∀ a, 0 ≤ run (circle j) (oneGroup g) a := fun a => sum_nonneg fun _ _ => e0 _
  have pt : ∀ k : Fin (2 * p + 1), 0 ≤ dev (2 * p) 2 (circle j) (oneGroup g) k * dev (2 * p) 2 (circle j) (evenBlend p) k ∧
      dev (2 * p) 2 (circle j) (oneGroup g) k * dev (2 * p) 2 (circle j) (evenBlend p) k ≤ |dev (2 * p) 2 (circle j) (evenBlend p) k| / 2 := fun k => by
    have hk : k.val ≤ 2 * p := by have := k.2; omega
    have m := H.run_mirror (oneGroup g) hk
    rw [oneGroup_sum] at m
    have a0 := r0 k; have a1 := r0 (2 * p - k)
    have de : dev (2 * p) 2 (circle j) (oneGroup g) k = run (circle j) (oneGroup g) k / 2 - 1 / 2 := by simp only [dev]; norm_num
    rcases le_total k.val p with c | c
    · have s := mono k (2 * p - k) (by omega)
      have c' : (k:ℝ) - p ≤ 0 := sub_nonpos.2 (by exact_mod_cast c)
      have w0 : dev (2 * p) 2 (circle j) (evenBlend p) k ≤ 0 := by rw [dev_evenBlend]; exact div_nonpos_of_nonpos_of_nonneg c' (by positivity)
      rw [abs_of_nonpos w0, de]; push_cast at m
      constructor <;> nlinarith
    · have s := mono (2 * p - k) k (by omega)
      have c' : 0 ≤ (k:ℝ) - p := sub_nonneg.2 (by exact_mod_cast c)
      have w0 : 0 ≤ dev (2 * p) 2 (circle j) (evenBlend p) k := by rw [dev_evenBlend]; exact div_nonneg c' (by positivity)
      rw [abs_of_nonneg w0, de]; push_cast at m
      constructor <;> nlinarith
  refine ⟨sum_nonneg fun k _ => (pt k).1, (sum_le_sum fun k _ => (pt k).2).trans (le_of_eq ?_)⟩
  rw [← sum_div, evenBlend_abs]; ring

lemma matchAt_sum (j : ℕ) {v : Fin p → ℝ} (hv : ∑ g, v g = 1) :
    ∑ g, v g * matchAt j g = ∑ k, dev (2 * p) 2 (circle j) v k * dev (2 * p) 2 (circle j) (evenBlend p) k := by
  have lin : ∀ k, run (circle j) v k = ∑ g, v g * run (circle j) (oneGroup g) k := fun k => by
    simp only [run, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun m _ => by simp [oneGroup]
  have l : ∀ k : Fin (2 * p + 1), dev (2 * p) 2 (circle j) v k = ∑ g, v g * dev (2 * p) 2 (circle j) (oneGroup g) k := fun k => by
    simp only [dev, mul_sub, sum_sub_distrib, ← sum_mul, hv]
    rw [lin, sum_div, one_mul]; congr 1; exact sum_congr rfl fun g _ => by ring
  simp only [matchAt, l, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun g _ => by ring

/-- At outcome rate one half the pooled concordance is the mean of the AUROCs. -/
lemma pooled_mean {ι S : Type*} [Fintype ι] [Fintype S] {J : ℕ} (hJ : 0 < J) (M : Fin J → Model ι S) (hM : ∀ j g, ∑ s, (M j).pos g s = 1 / 2) {v : ι → ℝ} (hv : IsBlend v) :
    pooled (fun _ => 1) M v = (∑ j, (M j).auroc v) / J := by
  have J0 : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have q : ∀ j, (M j).prev v = 1 / 2 := fun j => by simp only [Model.prev, hM, ← sum_mul, hv.2, one_mul]
  have w : ∀ j, (M j).won v = (M j).auroc v / 4 := fun j => by
    have : (M j).auroc v = (M j).won v / ((M j).prev v * (1 - (M j).prev v)) := rfl
    rw [this, q]; ring
  simp only [pooled, Model.pairs, q, w, one_pow, one_mul, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; norm_num

/-- Which order is used at visit `i`: the first `J'` in turn. -/
def pick (J' i : ℕ) : ℕ := i % J' + 1

/-- Every order is used in at least its fair share, up to a factor two. -/
lemma pick_sum {J J' : ℕ} (h0 : 1 ≤ J') (h1 : J' ≤ J) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) :
    (J:ℝ) / (2 * J') * ∑ j ∈ Icc 1 J', X j ≤ ∑ i : Fin J, X (pick J' i) := by
  have full : ∀ q, ∑ i ∈ range (q * J'), X (pick J' i) = q * ∑ j ∈ Icc 1 J', X j := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, sum_range_add, ih]
      have : ∑ i ∈ range J', X (pick J' (q * J' + i)) = ∑ j ∈ Icc 1 J', X j := by
        have q : Icc 1 J' = Ico 1 (J' + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
        rw [q, sum_Ico_eq_sum_range]
        refine sum_congr (by simp) fun i hi => ?_
        rw [pick, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by simpa using hi), add_comm]
      rw [this]; push_cast; ring
  have S0 : 0 ≤ ∑ j ∈ Icc 1 J', X j := sum_nonneg fun j _ => hX j
  rw [Fin.sum_univ_eq_sum_range (fun i => X (pick J' i)) J]
  have sub : ∑ i ∈ range (J / J' * J'), X (pick J' i) ≤ ∑ i ∈ range J, X (pick J' i) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.div_mul_le_self J J')) fun _ _ _ => hX _
  rw [full] at sub
  refine le_trans (mul_le_mul_of_nonneg_right ?_ S0) sub
  have j0 : (0:ℝ) < J' := by exact_mod_cast h0
  have a : J < 2 * (J / J') * J' := by
    have m := Nat.lt_div_mul_add (a := J) (b := J') (by omega)
    have o : 1 * J' ≤ J / J' * J' := Nat.mul_le_mul_right _ ((Nat.one_le_div_iff (by omega)).2 h1)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : (J:ℝ) ≤ 2 * ((J / J' : ℕ):ℝ) * J' := by exact_mod_cast a.le
  linarith

/-- **Every visit costs.** `p ≥ 5` groups, `p` a prime. In the pooled concordance over `J` visits with recurrent events and all event rates one half,
`B` wins on no blend of at most `p / 2` groups, and on the uniform blend it wins by at least `min J (p - 1) / (20000 p ^ 2)`. -/
theorem visits_reversal (hp : 5 ≤ p) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ (A : Fin J → Model (Fin p) (Fin 3 ⊕ Fin 4)) (B : Fin J → Model (Fin p) (Fin (2 * p) ⊕ Fin 4)),
      (∀ j g, ∑ s, (A j).pos g s = 1 / 2) ∧ (∀ j g, ∑ s, (B j).pos g s = 1 / 2) ∧
      (∀ v, IsBlend v → 2 * (supp v).card ≤ p → pooled (fun _ => 1) B v ≤ pooled (fun _ => 1) A v) ∧
      ∃ w, IsBlend w ∧ (min J (p - 1) : ℕ) / (20000 * (p:ℝ) ^ 2) ≤ pooled (fun _ => 1) B w - pooled (fun _ => 1) A w := by
  set J' := min J (p - 1) with hJ'
  have a1 : 1 ≤ J' := le_min hJ (by omega)
  have a2 : J' ≤ J := min_le_left _ _
  have a3 : J' < p := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have p0 : (0:ℝ) < p := by exact_mod_cast prime_pos (p := p)
  have p5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have b1 : ∀ i, 1 ≤ pick J' i := fun i => by unfold pick; omega
  have b2 : ∀ i, pick J' i < p := fun i => by have := Nat.mod_lt i (by omega : 0 < J'); unfold pick; omega
  let H := fun i : Fin J => circle_fair (p := p) (b1 i) (b2 i)
  let c : Fin J → ℕ := fun i => pick J' i
  set K : ℝ := 2 * p + 1 with hK
  have K0 : 0 < K := by positivity
  set N : ℝ := ((p:ℝ) + 1) / (12 * p) with hN
  have N1 : N ≤ 1 / 10 := by rw [hN, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have N0 : 1 / 12 ≤ N := by rw [hN, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  let ℓ : Fin p → ℝ := fun g => (∑ i, matchAt (c i) g) / (J * K)
  have ℓ0 : ∀ g, 0 ≤ ℓ g := fun g => div_nonneg (sum_nonneg fun i _ => (matchAt_mem (b1 i) (b2 i) g).1) (by positivity)
  have ℓ1 : ∀ g, ℓ g ≤ (p + 1) / (4 * K) := fun g => by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin J))) => (matchAt_mem (b1 i) (b2 i) g).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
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
  let F : (Fin p → ℝ) → Fin J × Fin (2 * p + 1) → ℝ := fun v x => dev (2 * p) 2 (circle (c x.1)) v x.2
  have split : ∀ f : Fin J × Fin (2 * p + 1) → ℝ, ∑ x, f x = ∑ i, ∑ k, f (i, k) := fun f => Fintype.sum_prod_type f
  have lv : ∀ v : Fin p → ℝ, ∑ g, v g = 1 → ∑ g, v g * ℓ g = (∑ x, F v x * F (evenBlend p) x) / (J * K) := fun v hv => by
    rw [split]; simp only [ℓ, F, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]; congr 1
    exact sum_congr rfl fun i _ => matchAt_sum _ hv
  have ew : (∑ x, F (evenBlend p) x ^ 2) / (J * K) = N := by
    rw [split]; simp only [F, evenBlend_energy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hN, hK]; field_simp
  have hw := evenBlend_blend (p := p)
  set A := scoreA a ha0 ha1 with hA
  let B : Fin J → Model (Fin p) (Fin (2 * p)) := fun i => (H i).score
  have rA : ∀ g, ∑ s, A.pos g s = 1 / 2 := rateA a ha0 ha1
  have rB : ∀ i g, ∑ s, (B i).pos g s = 1 / 2 := fun i => (H i).rate
  have mean : ∀ v, IsBlend v → (∑ i, ((B i).auroc v - A.auroc v)) / J = 2 * ((∑ g, v g * a g) ^ 2 - (∑ x, F v x ^ 2) / (J * K)) := fun v hv => by
    have e : ∀ i, (B i).auroc v - A.auroc v = 2 * (∑ g, v g * a g) ^ 2 - 2 * ((∑ k, F v (i, k) ^ 2) / K) := fun i => by
      have : (B i).auroc v = 1 - 2 * ((∑ k, F v (i, k) ^ 2) / K) := by
        have := (H i).auroc_eq hv
        push_cast at this; exact this
      rw [this, hA, aurocA a ha0 ha1 hv]; ring
    simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_div]
    rw [split]; field_simp
  have winw : (∑ i, ((B i).auroc (evenBlend p) - A.auroc (evenBlend p))) / J = 2 * ((19 / 50) ^ 2 - N) := by
    have : ∑ g, evenBlend p g * ℓ g = N := by rw [lv _ hw.2, ← ew]; congr 1; exact sum_congr rfl fun x _ => by ring
    rw [mean _ hw, ew, av _ hw.2, this]; ring
  set δ : ℝ := J' / (2500 * (p:ℝ) ^ 2) with hδ
  have j1 : (1:ℝ) ≤ J' := by exact_mod_cast a1
  have jp : (J':ℝ) ≤ p := by exact_mod_cast a3.le
  have δ0 : 0 ≤ δ := by positivity
  have far : ∀ v, IsBlend v → 2 * (supp v).card ≤ p → δ ≤ 2 * ((∑ x, (F v x - F (evenBlend p) x) ^ 2) / (J * K) * (3 / 10)) := fun v hv hs => by
    let z : Fin p → ℝ := fun g => v g - evenBlend p g
    have hz : ∑ g, z g = 0 := by simp only [z, sum_sub_distrib, hv.2, hw.2]; ring
    have sq : 1 / (2 * (p:ℝ)) ≤ ∑ g, z g ^ 2 := by
      have sub : ∑ g ∈ univ \ supp v, z g ^ 2 ≤ ∑ g, z g ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have val : ∑ g ∈ univ \ supp v, z g ^ 2 = (univ \ supp v).card * (1 / (p:ℝ) ^ 2) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun g hg => ?_
        have : v g = 0 := by have := (mem_sdiff.1 hg).2; simpa [supp] using this
        simp only [z, this, evenBlend]; ring
      have card : (p:ℝ) ≤ 2 * (univ \ supp v).card := by
        have : (univ \ supp v).card = p - (supp v).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        rw [this]; exact_mod_cast (by omega : p ≤ 2 * (p - (supp v).card))
      rw [val] at sub
      refine le_trans ?_ sub
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have ap := runs_apart z hz a1 a3
    let X : ℕ → ℝ := fun j => ∑ r ∈ range p, run (circle j : ℕ → Fin p) z r ^ 2
    have pk := pick_sum a1 a2 X fun j => sum_nonneg fun _ _ => sq_nonneg _
    have low : ∀ i : Fin J, X (c i) / 4 ≤ ∑ k, (F v (i, k) - F (evenBlend p) (i, k)) ^ 2 := fun i => by
      have e : ∀ k : Fin (2 * p + 1), (F v (i, k) - F (evenBlend p) (i, k)) ^ 2 = run (circle (c i)) z k ^ 2 / 4 := fun k => by
        have : run (circle (c i)) z k = run (circle (c i)) v k - run (circle (c i)) (evenBlend p) k := by simp only [run, z, sum_sub_distrib]
        simp only [F, dev, this]; push_cast; ring
      simp only [e, ← sum_div]
      rw [Fin.sum_univ_eq_sum_range (fun k => run (circle (c i)) z k ^ 2) (2 * p + 1)]
      exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => sq_nonneg _) (by norm_num)
    have tot : (∑ i, X (c i)) / 4 ≤ ∑ x, (F v x - F (evenBlend p) x) ^ 2 := by
      rw [split, sum_div]; exact sum_le_sum fun i _ => low i
    have pi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have c1 : ((J':ℝ) + 1) ^ 2 / 40 * (1 / (2 * p)) ≤ ∑ j ∈ Icc 1 J', X j := by
      refine le_trans ?_ ap
      refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) sq (by positivity) (by positivity)
    have c2 : (J:ℝ) * J' / (160 * p) ≤ ∑ i, X (c i) := by
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left c1 (by positivity)) pk)
      have : (J:ℝ) / (2 * J') * (((J':ℝ) + 1) ^ 2 / 40 * (1 / (2 * p))) = J * (((J':ℝ) + 1) ^ 2 / J') / (160 * p) := by field_simp; norm_num
      rw [this]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ J0.le) (by positivity)
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have c3 : (J:ℝ) * J' / (640 * p) ≤ ∑ x, (F v x - F (evenBlend p) x) ^ 2 := by
      refine le_trans ?_ tot
      have : (J:ℝ) * J' / (640 * p) = J * J' / (160 * p) / 4 := by field_simp; norm_num
      rw [this]; exact div_le_div_of_nonneg_right c2 (by norm_num)
    have c4 : (J':ℝ) / (640 * p * K) ≤ (∑ x, (F v x - F (evenBlend p) x) ^ 2) / (J * K) := by
      have : (J':ℝ) / (640 * p * K) = J * J' / (640 * p) / (J * K) := by field_simp
      rw [this]; exact div_le_div_of_nonneg_right c3 (by positivity)
    have c5 : δ ≤ 2 * ((J':ℝ) / (640 * p * K) * (3 / 10)) := by
      have : 2 * ((J':ℝ) / (640 * p * K) * (3 / 10)) = 6 * J' / (6400 * p * K) := by field_simp; norm_num
      rw [this, hδ, hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (J':ℝ) * p * (6400 * (2 * p + 1)) ≤ J' * p * (15000 * p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  have winv : ∀ v, IsBlend v → 2 * (supp v).card ≤ p → (∑ i, ((B i).auroc v - A.auroc v)) / J ≤ 2 * ((19 / 50) ^ 2 - N) - δ := fun v hv hs => by
    have ga := gap_algebra (F v) (F (evenBlend p)) (by positivity : (0:ℝ) < J * K) (by norm_num : (0:ℝ) < 19 / 50)
    simp only at ga
    rw [ew, ← lv v hv.2, ← av v hv.2] at ga
    have f := far v hv hs
    have d0 : 0 ≤ (∑ x, (F v x - F (evenBlend p) x) ^ 2) / (J * K) := by positivity
    have g : (3 / 10 : ℝ) ≤ 1 - N / (19 / 50) ^ 2 := by
      have : N / (19 / 50) ^ 2 ≤ 1 - 3 / 10 := by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
      linarith
    have m := mul_le_mul_of_nonneg_left g d0
    rw [mean v hv]; linarith
  have small : δ ≤ 1 / 100 := by rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hh := fun i => handicap A (B i) rA (rB i) (τ := 2 * ((19 / 50) ^ 2 - N) - δ) (by norm_num; linarith) (by norm_num; linarith)
  choose A' B' rA' rB' win using hh
  have diff : ∀ v, IsBlend v → pooled (fun _ => 1) B' v - pooled (fun _ => 1) A' v = ((∑ i, ((B i).auroc v - A.auroc v)) / J - (2 * ((19 / 50) ^ 2 - N) - δ)) / 8 := fun v hv => by
    rw [pooled_mean hJ B' rB' hv, pooled_mean hJ A' rA' hv, ← sub_div, ← sum_sub_distrib, sum_congr rfl fun i _ => win i v hv]
    simp only [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  refine ⟨A', B', rA', rB', fun v hv hs => ?_, evenBlend p, hw, ?_⟩
  · have := diff v hv; have := winv v hv hs; linarith
  · rw [diff _ hw, winw]
    have : (J':ℝ) / (20000 * (p:ℝ) ^ 2) = δ / 8 := by rw [hδ]; field_simp; norm_num
    rw [this]; linarith

/-- The same for every `k ≥ 2`: the hidden win is at least of order `min J k / k ^ 2`. -/
theorem visits_lower (k : ℕ) (hk : 2 ≤ k) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ (n : ℕ) (A : Fin J → Model (Fin n) (Fin 3 ⊕ Fin 4)) (B : Fin J → Model (Fin n) (Fin (2 * n) ⊕ Fin 4)),
      n ≤ 4 * k ∧ (∀ j g, ∑ s, (A j).pos g s = 1 / 2) ∧ (∀ j g, ∑ s, (B j).pos g s = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → pooled (fun _ => 1) B v ≤ pooled (fun _ => 1) A v) ∧
      ∃ w, IsBlend w ∧ (min J k : ℕ) / (320000 * (k:ℝ) ^ 2) ≤ pooled (fun _ => 1) B w - pooled (fun _ => 1) A w := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, B, rA, rB, no, w, hw, win⟩ := visits_reversal (p := p) (by omega) hJ
  refine ⟨p, A, B, by omega, rA, rB, fun v hv hs => no v hv (by omega), w, hw, le_trans ?_ win⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have p0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have a : ((min J k : ℕ) : ℝ) ≤ (min J (p - 1) : ℕ) := by exact_mod_cast min_le_min_left J (by omega)
  have b : (p:ℝ) ≤ 4 * k := by exact_mod_cast (by omega : p ≤ 4 * k)
  refine div_le_div₀ (Nat.cast_nonneg _) a (by positivity) ?_
  nlinarith

end BlendAudit
