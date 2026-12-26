import BlendAudit.Quantisation

/-!
# Fixed cells for the spread law

All groups are cut at the same points. Around the quantiles of the common law at every scale `a` the points are finer, and the closer to the quantile the finer they are. A group whose law rises by `x` on a cell
is away from the common law on one side of the cell, up to the next quantile of the scale `x`. So the cells where the points are not fine enough are paid by the spread.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {S : Type*} [Fintype S]

/-! ### A monotone list of points -/

section list
variable {x b : S → ℝ} (hb : ∀ s, 0 ≤ b s) {p : ℕ → ℝ} (hp : Monotone p)
include hb hp

/-- The rise strictly inside a cell. -/
lemma rise_nonneg {i : ℕ} (h : p i < p (i + 1)) : 0 ≤ lower x b (p (i + 1)) - upto x b (p i) := sub_nonneg.2 (upto_le_lower hb h)

lemma rises_lower {m n : ℕ} (h : m ≤ n) : ∑ i ∈ Ico m n, (lower x b (p (i + 1)) - upto x b (p i)) ≤ lower x b (p n) - lower x b (p m) := by
  calc _ ≤ ∑ i ∈ Ico m n, (lower x b (p (i + 1)) - lower x b (p i)) := sum_le_sum fun i _ => sub_le_sub_left (lower_le_upto hb _) _
    _ = _ := sum_Ico_sub (fun i => lower x b (p i)) h

lemma rises_upto {m n : ℕ} (h : m ≤ n) : ∑ i ∈ Ico m n, (lower x b (p (i + 1)) - upto x b (p i)) ≤ upto x b (p n) - upto x b (p m) := by
  calc _ ≤ ∑ i ∈ Ico m n, (upto x b (p (i + 1)) - upto x b (p i)) := sum_le_sum fun i _ => sub_le_sub_right (lower_le_upto hb _) _
    _ = _ := sum_Ico_sub (fun i => upto x b (p i)) h

omit hp in
/-- **Jumps to the left of a point.** Each jump `X i` leaves the group above the common law until `e i`. At a point `t` before all these ends the group is above it by a quarter of the sum. -/
lemma above_after {b' : S → ℝ} (hb' : ∀ s, 0 ≤ b' s) (hp : Monotone p) {t : ℝ} (J : Finset ℕ) (e : ℕ → ℝ) (inc : ∀ i ∈ J, p i < p (i + 1)) (h1 : ∀ i ∈ J, p (i + 1) ≤ t) (h2 : ∀ i ∈ J, t < e i)
    (common : ∀ i ∈ J, lower x b' (e i) - upto x b' (p i) ≤ (lower x b (p (i + 1)) - upto x b (p i)) / 32)
    (up : ∀ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) / 3 ≤ lower x b (p (i + 1)) - lower x b' (p (i + 1))) :
    ∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) ^ 2 ≤ 16 * (upto x b t - upto x b' t) ^ 2 := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp; positivity
  have X0 : ∀ i ∈ J, 0 ≤ lower x b (p (i + 1)) - upto x b (p i) := fun i hi => rise_nonneg hb hp (inc i hi)
  set j := J.min' hJ with hj
  have jJ : j ∈ J := J.min'_mem hJ
  set M := J.max' hJ with hM
  have MJ : M ∈ J := J.max'_mem hJ
  have jM : j ≤ M := J.min'_le _ MJ
  have tail : ∑ i ∈ J.erase j, (lower x b (p (i + 1)) - upto x b (p i)) ≤ upto x b t - lower x b (p (j + 1)) := by
    have mono : ∀ i ∈ Ico (j + 1) (M + 1), i ∉ J.erase j → 0 ≤ upto x b (p (i + 1)) - lower x b (p i) := fun i _ _ =>
      sub_nonneg.2 ((lower_mono hb (hp (Nat.le_succ i))).trans (lower_le_upto hb _))
    have sub : J.erase j ⊆ Ico (j + 1) (M + 1) := fun i hi => by
      obtain ⟨a, b⟩ := mem_erase.1 hi
      have := J.min'_le _ b; have := J.le_max' _ b
      rw [mem_Ico]; omega
    calc _ ≤ ∑ i ∈ J.erase j, (lower x b (p (i + 1)) - lower x b (p i)) := sum_le_sum fun i _ => sub_le_sub_left (lower_le_upto hb _) _
      _ ≤ ∑ i ∈ Ico (j + 1) (M + 1), (lower x b (p (i + 1)) - lower x b (p i)) := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sub_nonneg.2 (lower_mono hb (hp (Nat.le_succ i)))
      _ = lower x b (p (M + 1)) - lower x b (p (j + 1)) := sum_Ico_sub (fun i => lower x b (p i)) (by omega)
      _ ≤ _ := sub_le_sub_right ((lower_mono hb (h1 M MJ)).trans (lower_le_upto hb _)) _
  have G : upto x b' t ≤ lower x b' (p (j + 1)) + (lower x b (p (j + 1)) - upto x b (p j)) / 32 := by
    have a := upto_le_lower (x := x) hb' (h2 j jJ)
    have c := upto_le_lower (x := x) hb' (inc j jJ)
    linarith [common j jJ]
  have total := add_sum_erase J (fun i => lower x b (p (i + 1)) - upto x b (p i)) jJ
  have s0 : 0 ≤ ∑ i ∈ J.erase j, (lower x b (p (i + 1)) - upto x b (p i)) := sum_nonneg fun i hi => X0 i (mem_of_mem_erase hi)
  have big : ∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) ≤ 4 * (upto x b t - upto x b' t) := by
    rw [← total]; linarith [up j jJ, X0 j jJ]
  have sq : ∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) ^ 2 ≤ (∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i))) ^ 2 := sum_sq_le_sq_sum_of_nonneg X0
  have := pow_le_pow_left₀ (sum_nonneg X0) big 2
  linarith [this.trans_eq (by ring : (4 * (upto x b t - upto x b' t)) ^ 2 = 16 * (upto x b t - upto x b' t) ^ 2)]

omit hp in
/-- **Jumps to the right of a point.** The mirror image. -/
lemma below_before {b' : S → ℝ} (hb' : ∀ s, 0 ≤ b' s) (hp : Monotone p) {t : ℝ} (J : Finset ℕ) (e : ℕ → ℝ) (inc : ∀ i ∈ J, p i < p (i + 1)) (h1 : ∀ i ∈ J, t < p i) (h2 : ∀ i ∈ J, e i ≤ t)
    (common : ∀ i ∈ J, lower x b' (p (i + 1)) - upto x b' (e i) ≤ (lower x b (p (i + 1)) - upto x b (p i)) / 32)
    (dn : ∀ i ∈ J, upto x b (p i) - upto x b' (p i) ≤ -((lower x b (p (i + 1)) - upto x b (p i)) / 3)) :
    ∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) ^ 2 ≤ 16 * (upto x b t - upto x b' t) ^ 2 := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp; positivity
  have X0 : ∀ i ∈ J, 0 ≤ lower x b (p (i + 1)) - upto x b (p i) := fun i hi => rise_nonneg hb hp (inc i hi)
  set j := J.max' hJ with hj
  have jJ : j ∈ J := J.max'_mem hJ
  set M := J.min' hJ with hM
  have MJ : M ∈ J := J.min'_mem hJ
  have jM : M ≤ j := J.min'_le _ jJ
  have tail : ∑ i ∈ J.erase j, (lower x b (p (i + 1)) - upto x b (p i)) ≤ upto x b (p j) - upto x b t := by
    have sub : J.erase j ⊆ Ico M j := fun i hi => by
      obtain ⟨a, b⟩ := mem_erase.1 hi
      have := J.min'_le _ b; have := J.le_max' _ b
      rw [mem_Ico]; omega
    calc _ ≤ ∑ i ∈ J.erase j, (upto x b (p (i + 1)) - upto x b (p i)) := sum_le_sum fun i _ => sub_le_sub_right (lower_le_upto hb _) _
      _ ≤ ∑ i ∈ Ico M j, (upto x b (p (i + 1)) - upto x b (p i)) := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sub_nonneg.2 (upto_mono hb (hp (Nat.le_succ i)))
      _ = upto x b (p j) - upto x b (p M) := sum_Ico_sub (fun i => upto x b (p i)) jM
      _ ≤ _ := sub_le_sub_left (upto_mono hb (h1 M MJ).le) _
  have G : upto x b' (p j) - (lower x b (p (j + 1)) - upto x b (p j)) / 32 ≤ upto x b' t := by
    have a := upto_mono (x := x) hb' (h2 j jJ)
    have c := upto_le_lower (x := x) hb' (inc j jJ)
    linarith [common j jJ]
  have total := add_sum_erase J (fun i => lower x b (p (i + 1)) - upto x b (p i)) jJ
  have big : ∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) ≤ 4 * (upto x b' t - upto x b t) := by
    have s0 : 0 ≤ ∑ i ∈ J.erase j, (lower x b (p (i + 1)) - upto x b (p i)) := sum_nonneg fun i hi => X0 i (mem_of_mem_erase hi)
    rw [← total]; linarith [dn j jJ, X0 j jJ]
  have sq : ∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i)) ^ 2 ≤ (∑ i ∈ J, (lower x b (p (i + 1)) - upto x b (p i))) ^ 2 := sum_sq_le_sq_sum_of_nonneg X0
  have := pow_le_pow_left₀ (sum_nonneg X0) big 2
  linarith [this.trans_eq (by ring : (4 * (upto x b' t - upto x b t)) ^ 2 = 16 * (upto x b t - upto x b' t) ^ 2)]
end list

/-- The indicator of `[a, c)`. -/
lemma integral_ind {a c : ℝ} (a0 : 0 ≤ a) (ac : a ≤ c) (c1 : c ≤ 1) : ∫ t in (0:ℝ)..1, (step a t - step c t) = c - a := by
  rw [intervalIntegral.integral_sub (Nice.step a).integrable (Nice.step c).integrable, integral_step a0 (ac.trans c1), integral_step (a0.trans ac) c1]; ring

lemma ind_eq {a c : ℝ} (ac : a ≤ c) (t : ℝ) : step a t - step c t = if a ≤ t ∧ t < c then 1 else 0 := by
  unfold step
  by_cases h1 : a ≤ t <;> by_cases h2 : c ≤ t <;> simp [h1, h2, not_lt.2, not_le.1]
  · exact absurd (ac.trans h2) h1

/-- A sum of weighted indicators, bounded point by point. -/
lemma charge {n : ℕ} (I : Finset ℕ) (a c X : ℕ → ℝ) (f : ℝ → ℝ) (hf : Nice f) (hI : I ⊆ range n) (a0 : ∀ i ∈ I, 0 ≤ a i) (ac : ∀ i ∈ I, a i ≤ c i) (c1 : ∀ i ∈ I, c i ≤ 1)
    (H : ∀ t, ∑ i ∈ I.filter fun i => a i ≤ t ∧ t < c i, X i ≤ f t) : ∑ i ∈ I, X i * (c i - a i) ≤ ∫ t in (0:ℝ)..1, f t := by
  have nn : ∀ i ∈ I, Nice fun t => X i * (step (a i) t - step (c i) t) := fun i _ => (Nice.const _).mul ((Nice.step _).sub (Nice.step _))
  calc _ = ∑ i ∈ I, ∫ t in (0:ℝ)..1, X i * (step (a i) t - step (c i) t) := sum_congr rfl fun i hi => by
        rw [intervalIntegral.integral_const_mul, integral_ind (a0 i hi) (ac i hi) (c1 i hi)]
    _ = ∫ t in (0:ℝ)..1, ∑ i ∈ I, X i * (step (a i) t - step (c i) t) := (intervalIntegral.integral_finsetSum fun i hi => (nn i hi).integrable).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one (Nice.sum _ nn).integrable hf.integrable fun t _ => by
        refine le_trans (le_of_eq ?_) (H t)
        rw [sum_filter]
        exact sum_congr rfl fun i hi => by rw [ind_eq (ac i hi)]; split_ifs <;> simp

/-! ### One group on fine points -/

/-- What the points must satisfy at a jump of size `X` on the cell `[u, u')`: the common law `b'` rises by at most `X / 32` between two ends around the cell, and the cell is short if one of the ends is near. -/
def FineAt (x b' : S → ℝ) (N s X u u' : ℝ) : Prop :=
  ∃ e e', 0 ≤ e ∧ e ≤ u ∧ u' ≤ e' ∧ e' ≤ 1 ∧ lower x b' e' - upto x b' e ≤ X / 32 ∧ (u' - u) * N ≤ 2 * min (e' - u') s / s + 2 * s / X ∧ (u' - u) * N ≤ 2 * min (u - e) s / s + 2 * s / X

/-- **One group.** The squares of the rises, weighted by the lengths of the cells, are paid by the distance to the common law. -/
theorem group_cells {x b b' : S → ℝ} (hb : ∀ s, 0 ≤ b s) (hb' : ∀ s, 0 ≤ b' s) (b1 : ∑ s, b s = 1) {p : ℕ → ℝ} (hp : Monotone p) {n : ℕ} (inc : ∀ i < n, p i < p (i + 1)) (p0 : 0 ≤ p 0) (p1 : p n ≤ 1) {N s : ℝ} (hN : 0 < N) (hs : 0 < s)
    (short : ∀ i < n, (p (i + 1) - p i) * N ≤ 1) (fine : ∀ i < n, ∀ X, 64 * s ≤ X → X ≤ 1 → FineAt x b' N s X (p i) (p (i + 1))) :
    ∑ i ∈ range n, (p (i + 1) - p i) * (lower x b (p (i + 1)) - upto x b (p i)) ^ 2 ≤ (66 * s + 64 / s * ∫ t in (0:ℝ)..1, (upto x b t - upto x b' t) ^ 2) / N := by
  classical
  set X : ℕ → ℝ := fun i => lower x b (p (i + 1)) - upto x b (p i) with hX
  set W := ∫ t in (0:ℝ)..1, (upto x b t - upto x b' t) ^ 2 with hW
  have X0 : ∀ i < n, 0 ≤ X i := fun i hi => rise_nonneg hb hp (inc i hi)
  have pos : ∀ i, 0 ≤ p i := fun i => p0.trans (hp (Nat.zero_le i))
  have le1 : ∀ i ≤ n, p i ≤ 1 := fun i hi => (hp hi).trans p1
  have Xsum : ∑ i ∈ range n, X i ≤ 1 := by
    have := rises_upto (x := x) hb hp (Nat.zero_le n)
    rw [← Finset.range_eq_Ico] at this
    refine this.trans ?_
    linarith [upto_nonneg (x := x) hb (p 0), upto_le (x := x) hb (p n)]
  have X1 : ∀ i < n, X i ≤ 1 := fun i hi => (single_le_sum (f := X) (fun j hj => X0 j (mem_range.1 hj)) (mem_range.2 hi)).trans Xsum
  choose! e e' h0 h1 h2 h3 h4 h5 h6 using fun i (hi : i < n) (hx : 64 * s ≤ X i) => fine i hi (X i) hx (X1 i hi)
  let Lg := (range n).filter fun i => 64 * s ≤ X i
  let R := Lg.filter fun i => X i / 3 ≤ lower x b (p (i + 1)) - lower x b' (p (i + 1))
  let Q := Lg.filter fun i => ¬ X i / 3 ≤ lower x b (p (i + 1)) - lower x b' (p (i + 1))
  have mLg : ∀ i ∈ Lg, i < n ∧ 64 * s ≤ X i := fun i hi => ⟨mem_range.1 (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩
  have mR : ∀ i ∈ R, i < n ∧ 64 * s ≤ X i ∧ X i / 3 ≤ lower x b (p (i + 1)) - lower x b' (p (i + 1)) := fun i hi => ⟨(mLg i (mem_filter.1 hi).1).1, (mLg i (mem_filter.1 hi).1).2, (mem_filter.1 hi).2⟩
  have mQ : ∀ i ∈ Q, i < n ∧ 64 * s ≤ X i ∧ upto x b (p i) - upto x b' (p i) ≤ -(X i / 3) := fun i hi => by
    obtain ⟨a, c⟩ := mLg i (mem_filter.1 hi).1
    refine ⟨a, c, ?_⟩
    have d := not_le.1 (mem_filter.1 hi).2
    have f := h4 i a c
    have g := lower_mono (x := x) hb' (h2 i a c)
    have k := upto_mono (x := x) hb' (h1 i a c)
    have xi : X i = lower x b (p (i + 1)) - upto x b (p i) := rfl
    have := X0 i a
    linarith
  have nd : Nice fun t => 16 * (upto x b t - upto x b' t) ^ 2 := by
    have : Nice fun t => upto x b t - upto x b' t := (nice_upto _ _).sub (nice_upto _ _)
    simpa only [sq] using (Nice.const 16).mul (this.mul this)
  have intd : ∫ t in (0:ℝ)..1, 16 * (upto x b t - upto x b' t) ^ 2 = 16 * W := intervalIntegral.integral_const_mul _ _
  -- the large jumps, by the side on which the group is away from the common law
  have right : ∑ i ∈ R, X i ^ 2 * min (e' i - p (i + 1)) s ≤ 16 * W := by
    have := charge (n := n) R (fun i => p (i + 1)) (fun i => p (i + 1) + min (e' i - p (i + 1)) s) (fun i => X i ^ 2) _ nd (fun i hi => mem_range.2 (mR i hi).1) (fun i _ => pos _)
      (fun i hi => by obtain ⟨a, c, -⟩ := mR i hi; exact le_add_of_nonneg_right (le_min (sub_nonneg.2 (h2 i a c)) hs.le))
      (fun i hi => by obtain ⟨a, c, -⟩ := mR i hi; linarith [min_le_left (e' i - p (i + 1)) s, h3 i a c]) fun t => by
        refine above_after hb hb' hp _ e' (fun i hi => inc i (mR i (mem_filter.1 hi).1).1) (fun i hi => (mem_filter.1 hi).2.1) (fun i hi => ?_) (fun i hi => ?_) fun i hi => (mR i (mem_filter.1 hi).1).2.2
        · linarith [(mem_filter.1 hi).2.2, min_le_left (e' i - p (i + 1)) s]
        · obtain ⟨a, c, -⟩ := mR i (mem_filter.1 hi).1
          linarith [h4 i a c, upto_mono (x := x) hb' (h1 i a c)]
    simpa only [add_sub_cancel_left, intd] using this
  have left : ∑ i ∈ Q, X i ^ 2 * min (p i - e i) s ≤ 16 * W := by
    have := charge (n := n) Q (fun i => p i - min (p i - e i) s) (fun i => p i) (fun i => X i ^ 2) _ nd (fun i hi => mem_range.2 (mQ i hi).1)
      (fun i hi => by obtain ⟨a, c, -⟩ := mQ i hi; linarith [min_le_left (p i - e i) s, h0 i a c])
      (fun i hi => by obtain ⟨a, c, -⟩ := mQ i hi; exact sub_le_self _ (le_min (sub_nonneg.2 (h1 i a c)) hs.le))
      (fun i hi => le1 i (mQ i hi).1.le) fun t => by
        refine below_before hb hb' hp _ e (fun i hi => inc i (mQ i (mem_filter.1 hi).1).1) (fun i hi => (mem_filter.1 hi).2.2) (fun i hi => ?_) (fun i hi => ?_) fun i hi => (mQ i (mem_filter.1 hi).1).2.2
        · linarith [(mem_filter.1 hi).2.1, min_le_left (p i - e i) s]
        · obtain ⟨a, c, -⟩ := mQ i (mem_filter.1 hi).1
          linarith [h4 i a c, lower_mono (x := x) hb' (h2 i a c)]
    simpa only [sub_sub_cancel, intd] using this
  -- the length of a cell times the square of the rise
  have small : ∀ i ∈ (range n).filter (fun i => ¬ 64 * s ≤ X i), (p (i + 1) - p i) * X i ^ 2 * N ≤ 66 * s * X i := fun i hi => by
    have a := mem_range.1 (mem_filter.1 hi).1
    have c := not_le.1 (mem_filter.1 hi).2
    have := X0 i a
    calc _ = ((p (i + 1) - p i) * N) * X i ^ 2 := by ring
      _ ≤ 1 * X i ^ 2 := mul_le_mul_of_nonneg_right (short i a) (sq_nonneg _)
      _ ≤ _ := by nlinarith
  have big : ∀ i (q : ℝ), i < n → 64 * s ≤ X i → (p (i + 1) - p i) * N ≤ 2 * q / s + 2 * s / X i → (p (i + 1) - p i) * X i ^ 2 * N ≤ 2 / s * (X i ^ 2 * q) + 66 * s * X i := fun i q a c h => by
    have xp : 0 < X i := by linarith
    calc _ = ((p (i + 1) - p i) * N) * X i ^ 2 := by ring
      _ ≤ (2 * q / s + 2 * s / X i) * X i ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = 2 / s * (X i ^ 2 * q) + 2 * s * X i := by field_simp
      _ ≤ _ := by nlinarith
  rw [le_div_iff₀ hN, sum_mul, ← sum_filter_add_sum_filter_not (range n) fun i => 64 * s ≤ X i, ← sum_filter_add_sum_filter_not Lg fun i => X i / 3 ≤ lower x b (p (i + 1)) - lower x b' (p (i + 1))]
  have t1 : ∑ i ∈ R, (p (i + 1) - p i) * X i ^ 2 * N ≤ 2 / s * (16 * W) + ∑ i ∈ R, 66 * s * X i := by
    refine (sum_le_sum fun i hi => big i _ (mR i hi).1 (mR i hi).2.1 (h5 i (mR i hi).1 (mR i hi).2.1)).trans ?_
    rw [sum_add_distrib, ← mul_sum]; gcongr
  have t2 : ∑ i ∈ Q, (p (i + 1) - p i) * X i ^ 2 * N ≤ 2 / s * (16 * W) + ∑ i ∈ Q, 66 * s * X i := by
    refine (sum_le_sum fun i hi => big i _ (mQ i hi).1 (mQ i hi).2.1 (h6 i (mQ i hi).1 (mQ i hi).2.1)).trans ?_
    rw [sum_add_distrib, ← mul_sum]; gcongr
  have t3 := sum_le_sum small
  have whole : ∑ i ∈ R, 66 * s * X i + ∑ i ∈ Q, 66 * s * X i + ∑ i ∈ (range n).filter (fun i => ¬ 64 * s ≤ X i), 66 * s * X i ≤ 66 * s := by
    rw [sum_filter_add_sum_filter_not Lg, sum_filter_add_sum_filter_not (range n), ← mul_sum]
    exact mul_le_of_le_one_right (by positivity) Xsum
  have e1 : 64 / s * W = 2 / s * (16 * W) + 2 / s * (16 * W) := by ring
  rw [e1]
  change ∑ i ∈ R, (p (i + 1) - p i) * X i ^ 2 * N + ∑ i ∈ Q, (p (i + 1) - p i) * X i ^ 2 * N + ∑ i ∈ (range n).filter (fun i => ¬ 64 * s ≤ X i), (p (i + 1) - p i) * X i ^ 2 * N ≤ _
  linarith

end BlendAudit
