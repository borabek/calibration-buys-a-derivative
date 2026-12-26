import BlendAudit.GreedyOrders

/-!
# Orders that leave no weights balanced, for any shares

Visit `j` has the share `m j`. There are orders, one for each visit, such that for all weights `ζ ≥ -1` with sum zero and at least half of the entries `-1`
the squares of the partial sums, weighted by `m j ^ 2`, add up to a fixed part of `n Φ`, where `Φ` is the least of `(∑ over O of m) ^ 2 + n * ∑ outside O of m ^ 2`.
-/

open Finset

namespace BlendAudit

variable {n : ℕ}

/-- Sum of `z` over the places `a, …, b - 1` in the order `σ`. -/
def spanSum (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (a b : ℕ) : ℝ := ∑ p ∈ univ.filter fun p : Fin n => a ≤ p.val ∧ p.val < b, z (σ p)

/-- Sum of `z` over the places from `a` on. -/
def tailSum (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (a : ℕ) : ℝ := ∑ p ∈ univ.filter fun p : Fin n => a ≤ p.val, z (σ p)

/-- A window of length `t` from `a` on, minus what the later places give on average. -/
noncomputable def tilt (t : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (a : ℕ) : ℝ := spanSum σ z a (a + t) - t * (tailSum σ z a / (n - a : ℕ))

lemma rest_eq (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (a : ℕ) : tailSum σ z a = ∑ g, z g - ∑ p ∈ univ.filter fun p : Fin n => p.val < a, z (σ p) := by
  rw [← Equiv.sum_comp σ z, ← sum_filter_add_sum_filter_not univ (fun p : Fin n => p.val < a) fun p => z (σ p), add_sub_cancel_left]
  exact sum_congr (by ext p; simp) fun _ _ => rfl

lemma rest_past {σ τ : Equiv.Perm (Fin n)} (z : Fin n → ℝ) {a b : ℕ} (hb : a ≤ b) (h : ∀ p : Fin n, p.val < b → σ p = τ p) : tailSum σ z a = tailSum τ z a := by
  rw [rest_eq, rest_eq]; congr 1
  exact sum_congr rfl fun p hp => by rw [h p (by have := (mem_filter.1 hp).2; omega)]

lemma tilt_past {t : ℕ} {σ τ : Equiv.Perm (Fin n)} (z : Fin n → ℝ) {a b : ℕ} (hb : a + t ≤ b) (h : ∀ p : Fin n, p.val < b → σ p = τ p) : tilt t σ z a = tilt t τ z a := by
  unfold tilt; rw [rest_past z (by omega) h]; congr 1
  exact sum_congr rfl fun p hp => by rw [h p (by have := (mem_filter.1 hp).2; omega)]

lemma tilt_sub (t : ℕ) (σ : Equiv.Perm (Fin n)) (y z : Fin n → ℝ) (a : ℕ) : tilt t σ (fun g => y g - z g) a = tilt t σ y a - tilt t σ z a := by
  simp only [tilt, spanSum, tailSum, sum_sub_distrib]; ring

section window
variable {a t : ℕ}

/-- The window as a set of later places. -/
def windowSet (a t : ℕ) : Finset {p : Fin n // a ≤ p.val} := univ.filter fun p => p.1.val < a + t

lemma spot_card (h : a + t ≤ n) : (windowSet a t : Finset {p : Fin n // a ≤ p.val}).card = t := by
  have : (windowSet a t : Finset {p : Fin n // a ≤ p.val}).card = (Ico a (a + t)).card := by
    refine card_bij (fun p _ => p.1.val) (fun p hp => mem_Ico.2 ⟨p.2, (mem_filter.1 hp).2⟩) (fun p _ q _ e => Subtype.ext (Fin.ext e)) fun m hm => ?_
    have := mem_Ico.1 hm
    exact ⟨⟨⟨m, by omega⟩, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩, rfl⟩
  rw [this, Nat.card_Ico]; omega

lemma rest_later (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (π : Equiv.Perm {p : Fin n // a ≤ p.val}) : tailSum (σ * later a π) z a = tailSum σ z a :=
  rest_past z le_rfl fun p hp => by rw [Equiv.Perm.mul_apply, later_before π hp]

lemma rest_sub (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) : tailSum σ z a = ∑ p : {p : Fin n // a ≤ p.val}, z (σ p.1) := by
  rw [tailSum, ← sum_subtype_eq_sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl

lemma tilt_later (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (π : Equiv.Perm {p : Fin n // a ≤ p.val}) :
    tilt t (σ * later a π) z a = ∑ p ∈ windowSet a t, z (σ (π p).1) - t * (tailSum σ z a / (n - a : ℕ)) := by
  rw [tilt, rest_later]; congr 1
  refine (sum_bij (fun p _ => p.1) (fun p hp => mem_filter.2 ⟨mem_univ _, p.2, (mem_filter.1 hp).2⟩) (fun _ _ _ _ e => Subtype.ext e) (fun p hp => ?_) fun p hp => ?_).symm
  · have := (mem_filter.1 hp).2
    exact ⟨⟨p, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩, rfl⟩
  · rw [Equiv.Perm.mul_apply, later_after]

/-- The window is of its typical size, or the later places are nearly empty. -/
noncomputable def wide (t : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (a : ℕ) : ℝ :=
  open Classical in if tailSum σ z a < (n - a : ℕ) / 2 ∨ (t:ℝ) / 2048 ≤ tilt t σ z a ^ 2 then 1 else 0

lemma hit_mem (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) : 0 ≤ wide t σ z a ∧ wide t σ z a ≤ 1 := by
  unfold wide; split_ifs <;> norm_num

/-- **A random window is of its typical size with fixed probability.** -/
lemma hit_mean (ha : 4 * a ≤ n) (ht : 8 * t ≤ n) (n0 : 0 < n) {z : Fin n → ℝ} (z0 : ∀ g, 0 ≤ z g) (many : n ≤ 2 * (univ.filter fun g => z g = 0).card) (σ : Equiv.Perm (Fin n)) :
    (Fintype.card (Equiv.Perm {p : Fin n // a ≤ p.val}) : ℝ) / 300 ≤ ∑ π : Equiv.Perm {p : Fin n // a ≤ p.val}, wide t (σ * later a π) z a := by
  classical
  have N0 : (0:ℝ) ≤ Fintype.card (Equiv.Perm {p : Fin n // a ≤ p.val}) := Nat.cast_nonneg _
  have M0 : (0:ℝ) < (n - a : ℕ) := by exact_mod_cast (by omega : 0 < n - a)
  by_cases h : tailSum σ z a < (n - a : ℕ) / 2
  · have : ∀ π : Equiv.Perm {p : Fin n // a ≤ p.val}, wide t (σ * later a π) z a = 1 := fun π => if_pos (Or.inl (by rw [rest_later]; exact h))
    simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one]; linarith
  have hu : (t:ℝ) / 2 ≤ t * (tailSum σ z a / (n - a : ℕ)) := by
    have : 1 / 2 ≤ tailSum σ z a / (n - a : ℕ) := by rw [le_div_iff₀ M0]; push Not at h; linarith
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
  have zeros : (n:ℝ) / 4 ≤ (univ.filter fun p : {p : Fin n // a ≤ p.val} => z (σ p.1) = 0).card := by
    have c1 : (univ.filter fun g => z g = 0).card = (univ.filter fun p => z (σ p) = 0).card := (card_bij (fun p _ => σ p) (fun p hp => by simpa using hp) (fun _ _ _ _ e => σ.injective e) fun g hg => ⟨σ.symm g, by simpa using hg, by simp⟩).symm
    have c2 : (univ.filter fun p : {p : Fin n // a ≤ p.val} => z (σ p.1) = 0).card = (univ.filter fun p : Fin n => a ≤ p.val ∧ z (σ p) = 0).card := by
      refine card_bij (fun p _ => p.1) (fun p hp => mem_filter.2 ⟨mem_univ _, p.2, (mem_filter.1 hp).2⟩) (fun _ _ _ _ e => Subtype.ext e) fun p hp => ?_
      have := (mem_filter.1 hp).2
      exact ⟨⟨p, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩, rfl⟩
    have c3 : (univ.filter fun p : Fin n => p.val < a).card ≤ a := by rw [Fin.card_filter_val_lt]; exact min_le_right _ _
    have c4 : (univ.filter fun p => z (σ p) = 0).card ≤ (univ.filter fun p : Fin n => p.val < a).card + (univ.filter fun p : Fin n => a ≤ p.val ∧ z (σ p) = 0).card := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      have := (mem_filter.1 hp).2
      by_cases c : p.val < a
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, c⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_lt.1 c, this⟩)
    rw [c1] at many; rw [c2]
    have : (n:ℝ) ≤ 4 * ((univ.filter fun p : Fin n => a ≤ p.val ∧ z (σ p) = 0).card : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (univ.filter fun p : Fin n => a ≤ p.val ∧ z (σ p) = 0).card)
    linarith
  have key := drawn_spread_on (windowSet a t) (spot_card (by omega)) (by rw [card_later (by omega)]; omega) (fun p : {p : Fin n // a ≤ p.val} => z (σ p.1)) (fun p => z0 _) hu (by
    rw [card_later (by omega)]
    have a1 : ((n - a : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    have a2 : (8:ℝ) * t ≤ n := by exact_mod_cast ht
    linarith)
  refine key.trans (sum_le_sum fun π _ => ?_)
  unfold wide
  rw [rest_later, tilt_later]
  split_ifs with c d d
  · exact le_rfl
  · exact absurd (Or.inr c) d
  · norm_num
  · exact le_rfl

/-- **For signs a random window is not larger than typical, in exponential mean.** -/
lemma tilt_exp (ha : 4 * a ≤ n) (ht : 8 * t ≤ n) (t0 : 0 < t) {x : Fin n → ℝ} (hx : ∀ g, |x g| ≤ 1) (σ : Equiv.Perm (Fin n)) :
    ∑ π : Equiv.Perm {p : Fin n // a ≤ p.val}, Real.exp (|tilt t (σ * later a π) x a| / (4 * √t)) ≤ Fintype.card (Equiv.Perm {p : Fin n // a ≤ p.val}) * 3 := by
  have M0 : (0:ℝ) < (n - a : ℕ) := by exact_mod_cast (by omega : 0 < n - a)
  have cP := card_later (n := n) (s := a) (by omega)
  have : Nonempty {p : Fin n // a ≤ p.val} := ⟨⟨⟨a, by omega⟩, le_rfl⟩⟩
  have T0 : (0:ℝ) < t := by exact_mod_cast t0
  set r := tailSum σ x a / (n - a : ℕ) with hr
  have r1 : |r| ≤ 1 := by
    rw [hr, abs_div, abs_of_pos M0, div_le_one M0, rest_sub]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => hx _).trans ?_)
    rw [sum_const, card_univ, cP, nsmul_eq_mul, mul_one]
  let y : {p : Fin n // a ≤ p.val} → ℝ := fun p => x (σ p.1) - r
  have y0 : ∑ p, y p = 0 := by
    simp only [y, sum_sub_distrib, sum_const, card_univ, cP, nsmul_eq_mul]
    rw [← rest_sub, hr]; field_simp; ring
  have y2 : ∀ p, |y p| ≤ 2 := fun p => (abs_sub _ _).trans (by linarith [hx (σ p.1)])
  have e : ∀ π, tilt t (σ * later a π) x a = ∑ p ∈ windowSet a t, y (π p) := fun π => by
    rw [tilt_later]; simp only [y, sum_sub_distrib, sum_const, spot_card (show a + t ≤ n by omega), nsmul_eq_mul]; rw [hr]
  set μ : ℝ := 1 / (4 * √t) with hμ
  have m2 : (t:ℝ) * (μ ^ 2 * 2 ^ 2) = 1 / 4 := by
    rw [hμ, div_pow, mul_pow, Real.sq_sqrt T0.le]; field_simp; norm_num
  have h1 := exp_mean y y0 y2 (windowSet a t) μ
  have h2 := exp_mean y y0 y2 (windowSet a t) (-μ)
  rw [spot_card (show a + t ≤ n by omega)] at h1 h2
  rw [neg_sq] at h2; rw [m2] at h1 h2
  have q : Real.exp (1 / 4) ≤ 3 / 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num))).2; linarith
  have N0 : (0:ℝ) ≤ Fintype.card (Equiv.Perm {p : Fin n // a ≤ p.val}) := Nat.cast_nonneg _
  calc _ ≤ ∑ π : Equiv.Perm {p : Fin n // a ≤ p.val}, (Real.exp (μ * ∑ p ∈ windowSet a t, y (π p)) + Real.exp (-μ * ∑ p ∈ windowSet a t, y (π p))) := sum_le_sum fun π _ => by
        rw [e, div_eq_mul_one_div, ← hμ]
        rcases abs_cases (∑ p ∈ windowSet a t, y (π p)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        · rw [mul_comm]; linarith [Real.exp_pos (-μ * ∑ p ∈ windowSet a t, y (π p))]
        · rw [neg_mul_comm, mul_comm]; linarith [Real.exp_pos (μ * ∑ p ∈ windowSet a t, y (π p))]
    _ ≤ _ := by rw [sum_add_distrib]; nlinarith

end window

/-! ### Blocks -/

/-- Share of the windows of a block that are of typical size. -/
noncomputable def blockHit (h : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (s : ℕ) : ℝ := (∑ i ∈ range h, wide (2 * h) σ z (s + i)) / h

/-- Mean size of the windows of a block. -/
noncomputable def blockSize (h : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (s : ℕ) : ℝ := (∑ i ∈ range h, |tilt (2 * h) σ x (s + i)| / (4 * √(2 * h : ℕ))) / h

lemma blockHit_mem {h : ℕ} (h0 : 0 < h) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (s : ℕ) : 0 ≤ blockHit h σ z s ∧ blockHit h σ z s ≤ 1 := by
  have H : (0:ℝ) < h := by exact_mod_cast h0
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hit_mem _ _).1) H.le, ?_⟩
  rw [blockHit, div_le_one H]
  refine (sum_le_sum fun i _ => (hit_mem _ _).2).trans ?_
  simp

lemma blockHit_exp {h s : ℕ} (h0 : 0 < h) (hs : 4 * (s + 3 * h) ≤ n) (hh : 16 * h ≤ n) {z : Fin n → ℝ} (z0 : ∀ g, 0 ≤ z g) (many : n ≤ 2 * (univ.filter fun g => z g = 0).card)
    {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (σ : Equiv.Perm (Fin n)) :
    ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (κ / 600 - κ * blockHit h (σ * later s π) z s) ≤ Fintype.card (Equiv.Perm {p : Fin n // s ≤ p.val}) := by
  have H : (0:ℝ) < h := by exact_mod_cast h0
  set N : ℝ := (Fintype.card (Equiv.Perm {p : Fin n // s ≤ p.val}) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have mean : N / 300 ≤ ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, blockHit h (σ * later s π) z s := by
    simp only [blockHit, ← sum_div]
    rw [sum_comm, le_div_iff₀ H]
    have each : ∀ i ∈ range h, N / 300 ≤ ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, wide (2 * h) (σ * later s π) z (s + i) := fun i hi => by
      have hi := mem_range.1 hi
      have := mean_later (n := n) (show s ≤ s + i by omega) (fun σ => -wide (2 * h) σ z (s + i)) (c := -(1 / 300)) (fun σ => by
        have := hit_mean (t := 2 * h) (a := s + i) (by omega) (by omega) (by omega) z0 many σ
        simp only [sum_neg_distrib]; linarith) σ
      simp only [sum_neg_distrib] at this
      rw [← hN] at this; linarith
    have := sum_le_sum each
    rw [sum_const, card_range, nsmul_eq_mul] at this; linarith
  have ex : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp (-x) ≤ 1 - x / 2 := fun x x0 x1 => by
    have a := Real.add_one_le_exp x
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
    nlinarith
  calc _ = ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (κ / 600) * Real.exp (-(κ * blockHit h (σ * later s π) z s)) := sum_congr rfl fun π _ => by rw [← Real.exp_add]; congr 1
    _ ≤ ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (κ / 600) * (1 - κ * blockHit h (σ * later s π) z s / 2) := sum_le_sum fun π _ => by
        obtain ⟨b0, b1⟩ := blockHit_mem h0 (σ * later s π) z s
        exact mul_le_mul_of_nonneg_left (ex _ (mul_nonneg κ0 b0) (by nlinarith)) (Real.exp_pos _).le
    _ = Real.exp (κ / 600) * (N - κ / 2 * ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, blockHit h (σ * later s π) z s) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sum]; congr 2; exact sum_congr rfl fun π _ => by ring
    _ ≤ Real.exp (κ / 600) * (N * Real.exp (-(κ / 600))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have a := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ κ / 2)
        have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(κ / 600))) N0
        linarith
    _ = N := by rw [mul_left_comm, ← Real.exp_add]; simp

lemma blockSize_exp {h s : ℕ} (h0 : 0 < h) (hs : 4 * (s + 3 * h) ≤ n) (hh : 16 * h ≤ n) {x : Fin n → ℝ} (hx : ∀ g, |x g| ≤ 1)
    {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (σ : Equiv.Perm (Fin n)) :
    ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (κ * blockSize h (σ * later s π) x s - 2 * κ) ≤ Fintype.card (Equiv.Perm {p : Fin n // s ≤ p.val}) := by
  have H : (0:ℝ) < h := by exact_mod_cast h0
  set N : ℝ := (Fintype.card (Equiv.Perm {p : Fin n // s ≤ p.val}) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  let V := fun (σ : Equiv.Perm (Fin n)) i => |tilt (2 * h) σ x (s + i)| / (4 * √(2 * h : ℕ))
  have jen : ∀ σ : Equiv.Perm (Fin n), Real.exp (blockSize h σ x s) ≤ (∑ i ∈ range h, Real.exp (V σ i)) / h := fun σ => by
    have := convexOn_exp.map_sum_le (t := range h) (w := fun _ => 1 / (h:ℝ)) (p := V σ) (fun _ _ => by positivity) (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp) fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul, ← mul_sum] at this
    rw [blockSize, div_eq_inv_mul, div_eq_inv_mul, ← one_div]; exact this
  have mean : ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (blockSize h (σ * later s π) x s) ≤ N * 3 := by
    refine (sum_le_sum fun π _ => jen _).trans ?_
    rw [← sum_div, sum_comm, div_le_iff₀ H]
    have := sum_le_sum fun i (hi : i ∈ range h) => by
      have hi := mem_range.1 hi
      exact mean_later (n := n) (show s ≤ s + i by omega) (fun σ => Real.exp (V σ i)) (c := 3) (fun σ => tilt_exp (t := 2 * h) (a := s + i) (by omega) (by omega) (by omega) hx σ) σ
    rw [sum_const, card_range, nsmul_eq_mul] at this; linarith
  have cv : ∀ u : ℝ, Real.exp (κ * u) ≤ 1 - κ + κ * Real.exp u := fun u => by
    have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ u) (by linarith : 0 ≤ 1 - κ) κ0 (by ring)
    simpa using this
  calc _ = ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (-(2 * κ)) * Real.exp (κ * blockSize h (σ * later s π) x s) := sum_congr rfl fun π _ => by rw [← Real.exp_add]; congr 1; ring
    _ ≤ ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (-(2 * κ)) * (1 - κ + κ * Real.exp (blockSize h (σ * later s π) x s)) := sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (cv _) (Real.exp_pos _).le
    _ = Real.exp (-(2 * κ)) * (N * (1 - κ) + κ * ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, Real.exp (blockSize h (σ * later s π) x s)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    _ ≤ Real.exp (-(2 * κ)) * (N * Real.exp (2 * κ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have a := mul_le_mul_of_nonneg_left mean κ0
        have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * κ)) N0
        linarith
    _ = N := by rw [mul_left_comm, ← Real.exp_add]; simp

end BlendAudit
