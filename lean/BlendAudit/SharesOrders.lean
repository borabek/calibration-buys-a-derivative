import BlendAudit.SpreadOrders

/-!
# All weights at once

The orders of `SpreadOrders` are good for all rounded weights and all vectors of signs. Rounding down to multiples of `1 / 10 ^ 6` then gives the bound for all weights.
A choice of the lengths of the blocks turns this into the bound for any shares.
-/

open Finset

namespace BlendAudit

variable {n : ℕ}

lemma rest_const (σ : Equiv.Perm (Fin n)) (c : ℝ) {a : ℕ} (ha : a ≤ n) : tailSum σ (fun _ => c) a = (n - a : ℕ) * c := by
  rw [rest_sub, sum_const, card_univ, card_later ha, nsmul_eq_mul]

lemma spanSum_eq (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (a t : ℕ) : spanSum σ z a (a + t) = tailSum σ z a - tailSum σ z (a + t) := by
  rw [tailSum, tailSum, ← sum_filter_add_sum_filter_not (univ.filter fun p : Fin n => a ≤ p.val) (fun p : Fin n => p.val < a + t), filter_filter, filter_filter]
  have : (univ.filter fun p : Fin n => a ≤ p.val ∧ ¬ p.val < a + t) = univ.filter fun p : Fin n => a + t ≤ p.val := by ext p; simp only [mem_filter, mem_univ, true_and]; omega
  rw [this, add_sub_cancel_right]; rfl

lemma tilt_const (σ : Equiv.Perm (Fin n)) (c : ℝ) {a t : ℕ} (ha : a + t ≤ n) (h : a < n) : tilt t σ (fun _ => c) a = 0 := by
  have M0 : ((n - a : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : n - a ≠ 0)
  rw [tilt, spanSum_eq, rest_const σ c (by omega), rest_const σ c ha]
  have : ((n - a : ℕ):ℝ) = (n - (a + t) : ℕ) + t := by exact_mod_cast (by omega : n - a = n - (a + t) + t)
  rw [mul_div_cancel_left₀ _ M0, this]; ring

lemma tilt_comb (t : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) (α β : ℝ) (a : ℕ) : tilt t σ (α • x + β • y) a = α * tilt t σ x a + β * tilt t σ y a := by
  simp only [tilt, spanSum, tailSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]; ring

/-- A convex function on the cube is bounded by its values at the vectors of signs. -/
lemma cube_bound {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (cv : ConvexOn ℝ Set.univ φ) {B : ℝ} (h : ∀ ε : ι → Bool, φ (fun i => sig (ε i)) ≤ B) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) : φ x ≤ B := by
  have m : x ∈ convexHull ℝ (Set.pi Set.univ fun _ : ι => ({-1, 1} : Set ℝ)) := by
    rw [convexHull_pi]
    intro i _
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
    exact abs_le.1 (hx i)
  obtain ⟨y, hy, le⟩ := (cv.subset (Set.subset_univ _) (convex_convexHull ℝ _)).exists_ge_of_mem_convexHull (subset_convexHull ℝ _) m
  refine le.trans ?_
  have : y = fun i => sig (decide (y i = -1)) := by
    funext i
    rcases hy i (Set.mem_univ i) with c | c
    · rw [c]; simp [sig]
    · rw [Set.mem_singleton_iff.1 c]; norm_num [sig]
  rw [this]; exact h _

section total
variable {J : Type*} [Fintype J] (h q : J → ℕ) (κ : J → ℝ) (σ : J → Equiv.Perm (Fin n))

/-- Size of all windows. -/
noncomputable def allSize (x : Fin n → ℝ) : ℝ := ∑ j, ∑ l ∈ range (q j), κ j * blockSize (h j) (σ j) x (3 * h j * l)

lemma allSize_smul (c : ℝ) (hc : 0 ≤ c) (x : Fin n → ℝ) : allSize h q κ σ (c • x) = c * allSize h q κ σ x := by
  have t : ∀ t (τ : Equiv.Perm (Fin n)) a, |tilt t τ (c • x) a| = c * |tilt t τ x a| := fun t τ a => by
    have := tilt_comb t τ x 0 c 0 a
    simp only [zero_mul, add_zero, smul_zero] at this
    rw [this, abs_mul, abs_of_nonneg hc]
  simp only [allSize, blockSize, t, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [mul_div_assoc, ← mul_sum]; ring

lemma allSize_convex (κ0 : ∀ j, 0 ≤ κ j) : ConvexOn ℝ Set.univ (allSize h q κ σ) := by
  refine ⟨convex_univ, fun x _ y _ α β α0 β0 _ => ?_⟩
  have t : ∀ t (τ : Equiv.Perm (Fin n)) a, |tilt t τ (α • x + β • y) a| ≤ α * |tilt t τ x a| + β * |tilt t τ y a| := fun t τ a => by
    rw [tilt_comb]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg α0, abs_of_nonneg β0]
  simp only [allSize, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  have : blockSize (h j) (σ j) (α • x + β • y) (3 * h j * l) ≤ α * blockSize (h j) (σ j) x (3 * h j * l) + β * blockSize (h j) (σ j) y (3 * h j * l) := by
    simp only [blockSize, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (t _ _ _) (by positivity)
  have := mul_le_mul_of_nonneg_left this (κ0 j); linarith

end total

/-- What the squares of the sums over the later places contribute to one block. -/
noncomputable def blockSq (h : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (s : ℕ) : ℝ := ∑ i ∈ range h, (tilt (2 * h) σ z (s + i) ^ 2 + tailSum σ z (s + i) ^ 2)

/-- From rounded weights to all weights, in one block. -/
lemma blockHit_le {h s : ℕ} (h0 : 0 < h) (hs : 4 * (s + 3 * h) ≤ n) (σ : Equiv.Perm (Fin n)) (z e d : Fin n → ℝ) (hz : ∀ g, z g + 1 = e g + d g) (hd : ∀ g, d g ≤ 1 / 4) :
    blockHit h σ e s ≤ 1024 / (h:ℝ) ^ 2 * blockSq h σ z s + 410 * blockSize h σ d s := by
  have H : (0:ℝ) < h := by exact_mod_cast h0
  have each : ∀ i ∈ range h, wide (2 * h) σ e (s + i) ≤ 1024 / h * (tilt (2 * h) σ z (s + i) ^ 2 + tailSum σ z (s + i) ^ 2) + 410 * (|tilt (2 * h) σ d (s + i)| / (4 * √(2 * h : ℕ))) := fun i hi => by
    have hi := mem_range.1 hi
    set a := s + i with ha
    set t := 2 * h with ht
    have T : ((t:ℕ):ℝ) = 2 * h := by rw [ht]; push_cast; ring
    have T0 : (0:ℝ) < (t:ℕ) := by rw [T]; positivity
    have R0 := Real.sqrt_pos.2 T0
    have R2 := Real.sq_sqrt T0.le
    have M : (2 * h : ℝ) ≤ (n - a : ℕ) := by exact_mod_cast (by omega : 2 * h ≤ n - a)
    have H1 : (1:ℝ) ≤ h := by exact_mod_cast h0
    have V0 : 0 ≤ |tilt t σ d a| / (4 * √(t:ℕ)) := by positivity
    have ez : z = fun g => (e g + d g) - 1 := funext fun g => by linarith [hz g]
    unfold wide
    split_ifs with c
    · rcases c with c | c
      · have r1 : tailSum σ z a ≤ -((n - a : ℕ) / 4) := by
          have k : tailSum σ z a = tailSum σ e a + tailSum σ d a - (n - a : ℕ) * 1 := by
            rw [← rest_const σ 1 (by omega), ez]; simp only [tailSum, sum_sub_distrib, sum_add_distrib]
          have : tailSum σ d a ≤ (n - a : ℕ) * (1 / 4) := by
            rw [← rest_const σ (1 / 4) (by omega)]; exact sum_le_sum fun p _ => hd _
          linarith
        have r2 : (h:ℝ) / 1024 ≤ tailSum σ z a ^ 2 := by
          have : ((h:ℝ) / 2) ^ 2 ≤ (-tailSum σ z a) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          nlinarith
        have : 1024 / (h:ℝ) * (h / 1024) ≤ 1024 / h * (tilt t σ z a ^ 2 + tailSum σ z a ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (tilt t σ z a)]) (by positivity)
        have one : 1024 / (h:ℝ) * (h / 1024) = 1 := by field_simp
        linarith
      · have k : tilt t σ e a = tilt t σ z a - tilt t σ d a := by
          have c1 := tilt_const σ 1 (a := a) (t := t) (by omega) (by omega)
          have : tilt t σ z a = tilt t σ e a + tilt t σ d a - tilt t σ (fun _ => 1) a := by
            rw [ez]; simp only [tilt, spanSum, tailSum, sum_sub_distrib, sum_add_distrib]; ring
          linarith
        set V := |tilt t σ d a| / (4 * √(t:ℕ)) with hV
        have dV : |tilt t σ d a| = 4 * √(t:ℕ) * V := by rw [hV]; field_simp
        have e2 : (√(t:ℕ) / 46) ^ 2 ≤ tilt t σ e a ^ 2 := by rw [div_pow, R2]; refine le_trans ?_ c; exact div_le_div_of_nonneg_left T0.le (by norm_num) (by norm_num)
        have l1 : (t:ℝ) / 2048 - 2 * √(t:ℕ) / 45 * |tilt t σ d a| ≤ tilt t σ z a ^ 2 := by
          have hb : √((t:ℝ) / 2048) ≤ √(t:ℕ) / 45 := by
            rw [Real.sqrt_le_left (by positivity), div_pow, R2]; exact div_le_div_of_nonneg_left T0.le (by norm_num) (by norm_num)
          set α := √((t:ℝ) / 2048) with hα
          have α0 : 0 ≤ α := Real.sqrt_nonneg _
          have α2 : α ^ 2 = (t:ℝ) / 2048 := Real.sq_sqrt (by positivity)
          have up : α ≤ |tilt t σ z a| + |tilt t σ d a| := by
            have : α ≤ |tilt t σ e a| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt c
            rw [k] at this; exact this.trans (abs_sub _ _)
          have D0 := abs_nonneg (tilt t σ d a)
          have Z0 := abs_nonneg (tilt t σ z a)
          rw [← α2, ← sq_abs (tilt t σ z a)]
          have b1 := mul_le_mul_of_nonneg_right hb D0
          have : α ^ 2 - 2 * α * |tilt t σ d a| ≤ |tilt t σ z a| ^ 2 := by
            rcases le_total α |tilt t σ d a| with c | c
            · nlinarith [sq_nonneg |tilt t σ z a|]
            · nlinarith [mul_self_le_mul_self (sub_nonneg.2 c) (by linarith : α - |tilt t σ d a| ≤ |tilt t σ z a|)]
          linarith
        have l2 : 2 * √(t:ℕ) / 45 * |tilt t σ d a| = 16 / 45 * h * V := by
          rw [dV]; have : 2 * √(t:ℕ) / 45 * (4 * √(t:ℕ) * V) = 8 / 45 * √(t:ℕ) ^ 2 * V := by ring
          rw [this, R2, T]; ring
        rw [l2, T] at l1
        have := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (tailSum σ z a)] : (h:ℝ) / 1024 - 16 / 45 * h * V ≤ tilt t σ z a ^ 2 + tailSum σ z a ^ 2) (by positivity : 0 ≤ 1024 / (h:ℝ))
        have e3 : 1024 / (h:ℝ) * (h / 1024 - 16 / 45 * h * V) = 1 - 16384 / 45 * V := by field_simp; ring
        rw [e3] at this; linarith
    · positivity
  have := div_le_div_of_nonneg_right (sum_le_sum each) H.le
  rw [blockHit]; refine this.trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, blockSq, blockSize, add_div]; field_simp

/-- **Orders for all weights.** -/
theorem orders_all {J : Type*} [Fintype J] [DecidableEq J] (n0 : 0 < n) (h q : J → ℕ) (h0 : ∀ j, 0 < h j) (hh : ∀ j, 16 * h j ≤ n) (hq : ∀ j, 12 * h j * q j ≤ n) (κ : J → ℝ) (κ0 : ∀ j, 0 ≤ κ j) (κ1 : ∀ j, κ j ≤ 1) :
    ∃ σ : J → Equiv.Perm (Fin n), ∀ z : Fin n → ℝ, (∀ g, -1 ≤ z g) → ∑ g, z g = 0 → n ≤ 2 * (univ.filter fun g => z g = -1).card →
      (∑ j, κ j * q j) / 1200 - (10 ^ 6 + 3) * n ≤ ∑ j, ∑ l ∈ range (q j), κ j * (1024 / (h j:ℝ) ^ 2 * blockSq (h j) (σ j) z (3 * h j * l)) := by
  classical
  set M : ℕ := 10 ^ 6 with hM
  let val : (Fin n → Fin (M * n + 1)) → Fin n → ℝ := fun e g => (e g).val / M
  let E := {e : Fin n → Fin (M * n + 1) // n ≤ 2 * (univ.filter fun g => val e g = 0).card}
  let f : J → E ⊕ (Fin n → Bool) → ℕ → Equiv.Perm (Fin n) → ℝ := fun j y l σ => match y with
    | .inl e => κ j / 600 - κ j * blockHit (h j) σ (val e.1) (3 * h j * l)
    | .inr ε => κ j * blockSize (h j) σ (fun g => sig (ε g)) (3 * h j * l) - 2 * κ j
  let w : E ⊕ (Fin n → Bool) → ℝ := fun y => match y with
    | .inl e => ∏ g, (1 / 2 : ℝ) ^ ((e.1 g).val + 1)
    | .inr _ => (1 / 2 : ℝ) ^ n
  have w0 : ∀ y, 0 ≤ w y := fun y => by rcases y with e | ε <;> simp only [w] <;> positivity
  have fit : ∀ j, ∀ l < q j, 4 * (3 * h j * l + 3 * h j) ≤ n := fun j l hl => by
    have := Nat.mul_le_mul_left (12 * h j) (show l + 1 ≤ q j from hl)
    have := hq j
    calc _ = 12 * h j * (l + 1) := by ring
      _ ≤ _ := by omega
  obtain ⟨σ, hσ⟩ := orders_choice f (fun j l => 3 * h j * l) (fun j a b hab => Nat.mul_le_mul_left _ hab) (fun j y l σ τ past => by
      have p1 : ∀ i ∈ range (h j), 3 * h j * l + i + 2 * h j ≤ 3 * h j * (l + 1) := fun i hi => by have := mem_range.1 hi; rw [mul_add]; omega
      rcases y with e | ε
      · show κ j / 600 - κ j * blockHit _ σ _ _ = κ j / 600 - κ j * blockHit _ τ _ _
        congr 2; unfold blockHit; congr 1
        refine sum_congr rfl fun i hi => ?_
        unfold wide; rw [rest_past _ (by have := p1 i hi; omega) past, tilt_past _ (p1 i hi) past]
      · show κ j * blockSize _ σ _ _ - 2 * κ j = κ j * blockSize _ τ _ _ - 2 * κ j
        congr 2; unfold blockSize; congr 1
        exact sum_congr rfl fun i hi => by rw [tilt_past _ (p1 i hi) past]) q (fun j y l hl σ => by
      rcases y with e | ε
      · exact blockHit_exp (h0 j) (fit j l hl) (hh j) (fun g => by simp only [val]; positivity) e.2 (κ0 j) (κ1 j) σ
      · exact blockSize_exp (h0 j) (fit j l hl) (hh j) (fun g => by unfold sig; split_ifs <;> simp) (κ0 j) (κ1 j) σ) w w0
  have tot : ∑ y, w y ≤ 2 := by
    rw [Fintype.sum_sum_type]
    have a1 : ∑ ε : Fin n → Bool, w (.inr ε) = 1 := by
      simp only [w, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [← mul_pow]; norm_num
    have a2 : ∑ e : E, w (.inl e) ≤ 1 := by
      have b1 : ∑ e : E, w (.inl e) ≤ ∑ e : Fin n → Fin (M * n + 1), ∏ g, (1 / 2 : ℝ) ^ ((e g).val + 1) := by
        have := sum_subtype_eq_sum_filter (s := (univ : Finset (Fin n → Fin (M * n + 1)))) (p := fun e => n ≤ 2 * (univ.filter fun g => val e g = 0).card) (fun e => ∏ g, (1 / 2 : ℝ) ^ ((e g).val + 1))
        refine le_trans (le_of_eq ?_) (this.le.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
        exact sum_congr (by ext; simp) fun _ _ => rfl
      have b2 : ∑ e : Fin n → Fin (M * n + 1), ∏ g, (1 / 2 : ℝ) ^ ((e g).val + 1) = ∏ _g : Fin n, ∑ i : Fin (M * n + 1), (1 / 2 : ℝ) ^ (i.val + 1) := by
        rw [Finset.prod_univ_sum]; simp
      have b3 : ∑ i : Fin (M * n + 1), (1 / 2 : ℝ) ^ (i.val + 1) ≤ 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) (M * n + 1)]
        have : ∀ N, ∑ i ∈ range N, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ N := fun N => by
          induction N with
          | zero => simp
          | succ N ih => rw [sum_range_succ, ih]; ring
        rw [this]; linarith [show (0:ℝ) ≤ (1 / 2) ^ (M * n + 1) by positivity]
      rw [b2] at b1
      rw [prod_const] at b1
      exact b1.trans (pow_le_one₀ (sum_nonneg fun _ _ => by positivity) b3)
    linarith
  -- a weight `2 ^ (-N)` costs at most `N + 1`
  have price : ∀ y (N : ℕ), w y = (1 / 2) ^ N → ∑ j, ∑ l ∈ range (q j), f j y l (σ j) ≤ N + 1 := fun y N hy => by
    have a := (single_le_sum (fun y _ => mul_nonneg (w0 y) (Real.exp_pos _).le) (mem_univ y)).trans (hσ.trans tot)
    simp only [hy] at a
    have two : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    have b : Real.exp (∑ j, ∑ l ∈ range (q j), f j y l (σ j)) ≤ 2 ^ (N + 1) := by
      rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at a; rw [pow_succ]; exact a
    have c : (2:ℝ) ^ (N + 1) ≤ Real.exp (N + 1) := by
      calc _ ≤ Real.exp 1 ^ (N + 1) := pow_le_pow_left₀ (by norm_num) two _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    exact Real.exp_le_exp.1 (b.trans c)
  set Q := ∑ j, κ j * q j with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun j _ => mul_nonneg (κ0 j) (Nat.cast_nonneg _)
  have M0 : (0:ℝ) < M := by rw [hM]; norm_num
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  refine ⟨σ, fun z z1 zs zm => ?_⟩
  have signs : ∀ x : Fin n → ℝ, (∀ g, |x g| ≤ 1) → allSize h q κ σ x ≤ 2 * Q + n + 1 := fun x hx => by
    refine cube_bound _ (allSize_convex h q κ σ κ0) (fun ε => ?_) hx
    have := price (.inr ε) n rfl
    simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
    have e : ∑ j, (q j:ℝ) * (2 * κ j) = 2 * Q := by rw [hQ, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e] at this; unfold allSize; linarith
  have b0 : ∀ g, 0 ≤ z g + 1 := fun g => by linarith [z1 g]
  have bs : ∑ g, (z g + 1) = n := by rw [sum_add_distrib, zs]; simp
  have bl : ∀ g, z g + 1 ≤ n := fun g => bs ▸ single_le_sum (fun g _ => b0 g) (mem_univ g)
  let e : Fin n → Fin (M * n + 1) := fun g => ⟨⌊(M:ℝ) * (z g + 1)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by push_cast; exact mul_le_mul_of_nonneg_left (bl g) M0.le))⟩
  have ez : ∀ g, z g = -1 → val e g = 0 := fun g hg => by simp only [val, e, hg]; simp
  have em : n ≤ 2 * (univ.filter fun g => val e g = 0).card := zm.trans (Nat.mul_le_mul_left _ (card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, ez g (mem_filter.1 hg).2⟩))
  let d : Fin n → ℝ := fun g => z g + 1 - val e g
  have d0 : ∀ g, 0 ≤ d g ∧ d g ≤ 1 / M := fun g => by
    have l := Nat.floor_le (mul_nonneg M0.le (b0 g))
    have u := (Nat.lt_floor_add_one ((M:ℝ) * (z g + 1))).le
    have k : d g = ((M:ℝ) * (z g + 1) - ⌊(M:ℝ) * (z g + 1)⌋₊) / M := by simp only [d, val, e]; field_simp
    rw [k]; exact ⟨div_nonneg (by linarith) M0.le, div_le_div_of_nonneg_right (by linarith) M0.le⟩
  have p1 := price (.inl ⟨e, em⟩) (∑ g, ((e g).val + 1)) (by simp only [w]; rw [prod_pow_eq_pow_sum])
  have es : ((∑ g, ((e g).val + 1) : ℕ):ℝ) ≤ M * n + n := by
    push_cast; rw [sum_add_distrib]
    have : ∑ g, ((e g).val:ℝ) ≤ ∑ g, (M:ℝ) * (z g + 1) := sum_le_sum fun g _ => Nat.floor_le (mul_nonneg M0.le (b0 g))
    rw [← mul_sum, bs] at this; simp; exact this
  have sd : allSize h q κ σ d ≤ 1 / M * (2 * Q + n + 1) := by
    have : d = (1 / (M:ℝ)) • ((M:ℝ) • d) := by rw [smul_smul, one_div_mul_cancel M0.ne', one_smul]
    rw [this, allSize_smul h q κ σ _ (by positivity)]
    refine mul_le_mul_of_nonneg_left (signs _ fun g => ?_) (by positivity)
    obtain ⟨l, u⟩ := d0 g
    show |(M:ℝ) * d g| ≤ 1
    rw [abs_of_nonneg (mul_nonneg M0.le l)]
    rw [le_div_iff₀ M0] at u; linarith
  have blocks : ∑ j, ∑ l ∈ range (q j), κ j * blockHit (h j) (σ j) (val e) (3 * h j * l) ≤ ∑ j, ∑ l ∈ range (q j), κ j * (1024 / (h j:ℝ) ^ 2 * blockSq (h j) (σ j) z (3 * h j * l)) + 410 * allSize h q κ σ d := by
    rw [allSize, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have := blockHit_le (h0 j) (fit j l (mem_range.1 hl)) (σ j) z (val e) d (fun g => by simp only [d]; ring) (fun g => (d0 g).2.trans (by rw [hM]; norm_num))
    have := mul_le_mul_of_nonneg_left this (κ0 j); linarith
  have p2 : Q / 600 - ∑ j, ∑ l ∈ range (q j), κ j * blockHit (h j) (σ j) (val e) (3 * h j * l) ≤ M * n + n + 1 := by
    simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at p1
    have e' : ∑ j, (q j:ℝ) * (κ j / 600) = Q / 600 := by rw [hQ, sum_div]; exact sum_congr rfl fun j _ => by ring
    rw [e'] at p1
    exact p1.trans (by linarith)
  have M1 : (M:ℝ) = 10 ^ 6 := by rw [hM]; norm_num
  rw [M1] at sd p2
  linarith

/-! ### Any shares -/

lemma sum_block_range (F : ℕ → ℝ) (b : ℕ) (q : ℕ) : ∑ l ∈ range q, ∑ i ∈ range b, F (b * l + i) = ∑ r ∈ range (b * q), F r := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]

/-- The windows of one visit cost no more than all partial sums. -/
lemma blockSq_sum {h q : ℕ} (h0 : 0 < h) (hq : 12 * h * q ≤ n) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    ∑ l ∈ range q, blockSq h σ z (3 * h * l) ≤ 3 * ∑ r ∈ range n, tailSum σ z r ^ 2 := by
  have one : ∀ l ∈ range q, blockSq h σ z (3 * h * l) ≤ 3 * ∑ i ∈ range (3 * h), tailSum σ z (3 * h * l + i) ^ 2 := fun l hl => by
    have hl := mem_range.1 hl
    have fit : 12 * h * l + 12 * h ≤ n := by have := Nat.mul_le_mul_left (12 * h) (show l + 1 ≤ q from hl); rw [mul_add, mul_one] at this; omega
    have pt : ∀ i ∈ range h, tilt (2 * h) σ z (3 * h * l + i) ^ 2 + tailSum σ z (3 * h * l + i) ^ 2 ≤ 3 * tailSum σ z (3 * h * l + i) ^ 2 + 2 * tailSum σ z (3 * h * l + (2 * h + i)) ^ 2 := fun i hi => by
      have hi := mem_range.1 hi
      set a := 3 * h * l + i with ha
      have fa : 12 * h * l = 4 * (3 * h * l) := by ring
      have M0 : (0:ℝ) < (n - a : ℕ) := by exact_mod_cast (by omega : 0 < n - a)
      have c1 : ((2 * h : ℕ):ℝ) / (n - a : ℕ) ≤ 1 := by rw [div_le_one M0]; exact_mod_cast (by omega : 2 * h ≤ n - a)
      have c0 : 0 ≤ ((2 * h : ℕ):ℝ) / (n - a : ℕ) := by positivity
      set c := ((2 * h : ℕ):ℝ) / (n - a : ℕ)
      have e : tilt (2 * h) σ z a = (1 - c) * tailSum σ z a - tailSum σ z (a + 2 * h) := by rw [tilt, spanSum_eq]; simp only [c]; ring
      rw [e, show 3 * h * l + (2 * h + i) = a + 2 * h by omega]
      have : ((1 - c) * tailSum σ z a) ^ 2 ≤ tailSum σ z a ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
      nlinarith [sq_nonneg ((1 - c) * tailSum σ z a + tailSum σ z (a + 2 * h))]
    refine (sum_le_sum pt).trans ?_
    rw [show 3 * h = h + (h + h) by ring, sum_range_add, sum_range_add, sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [show h + (h + h) = 3 * h by ring]
    have a1 : 0 ≤ ∑ x ∈ range h, tailSum σ z (3 * h * l + (h + x)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have a2 : 0 ≤ ∑ x ∈ range h, tailSum σ z (3 * h * l + (2 * h + x)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have a3 : ∑ x ∈ range h, tailSum σ z (3 * h * l + (h + (h + x))) ^ 2 = ∑ x ∈ range h, tailSum σ z (3 * h * l + (2 * h + x)) ^ 2 := sum_congr rfl fun x _ => by congr 2; ring
    rw [a3]; linarith
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum, sum_block_range (fun r => tailSum σ z r ^ 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ?_) fun _ _ _ => sq_nonneg _) (by norm_num)
  have : 12 * h * q = 4 * (3 * h * q) := by ring
  omega

/-- For any order the empty places alone cost something. -/
lemma rest_trivial (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (zm : n ≤ 2 * (univ.filter fun g => z g = -1).card) : (n:ℝ) / 8 ≤ ∑ r ∈ range n, tailSum σ z r ^ 2 := by
  classical
  have last : tailSum σ z n = 0 := by
    rw [tailSum, filter_false_of_mem fun p _ => by have := p.2; omega, sum_empty]
  have step : ∀ p : Fin n, tailSum σ z p.val = z (σ p) + tailSum σ z (p.val + 1) := fun p => by
    have := spanSum_eq σ z p.val 1
    have one : spanSum σ z p.val (p.val + 1) = z (σ p) := by
      rw [spanSum, show (univ.filter fun p' : Fin n => p.val ≤ p'.val ∧ p'.val < p.val + 1) = {p} by ext p'; simp [Fin.ext_iff]; omega, sum_singleton]
    linarith
  have pt : ∀ p : Fin n, (if z (σ p) = -1 then (1:ℝ) / 2 else 0) ≤ tailSum σ z p.val ^ 2 + tailSum σ z (p.val + 1) ^ 2 := fun p => by
    split_ifs with c
    · have := step p; rw [c] at this; rw [this]; nlinarith [sq_nonneg (2 * tailSum σ z (p.val + 1) - 1)]
    · positivity
  have s := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin n))) => pt p
  rw [Equiv.sum_comp σ fun g => if z g = -1 then (1:ℝ) / 2 else 0, ← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun r => tailSum σ z r ^ 2) n, Fin.sum_univ_eq_sum_range (fun r => tailSum σ z (r + 1) ^ 2) n] at s
  have sh : ∑ r ∈ range n, tailSum σ z (r + 1) ^ 2 ≤ ∑ r ∈ range n, tailSum σ z r ^ 2 := by
    have a := sum_range_succ (fun r => tailSum σ z r ^ 2) n
    have b := sum_range_succ' (fun r => tailSum σ z r ^ 2) n
    simp only [last] at a; nlinarith [sq_nonneg (tailSum σ z 0)]
  have : (n:ℝ) ≤ 2 * ((univ.filter fun g => z g = -1).card : ℝ) := by exact_mod_cast zm
  linarith

/-- The number that decides: a set `O` of visits pays by the sum of its shares, the others by their squares. -/
noncomputable def sharesCost {J : Type*} [Fintype J] [DecidableEq J] (m : J → ℝ) (n : ℝ) (O : Finset J) : ℝ := (∑ j ∈ O, m j) ^ 2 + n * ∑ j ∈ Oᶜ, m j ^ 2

/-- **Orders for any shares.** -/
theorem orders_shares {J : Type*} [Fintype J] [DecidableEq J] (n0 : 0 < n) (m : J → ℝ) (m0 : ∀ j, 0 ≤ m j) :
    ∃ (σ : J → Equiv.Perm (Fin n)) (O : Finset J), sharesCost m n O ≤ n * ∑ j, m j ^ 2 ∧ ∀ z : Fin n → ℝ, (∀ g, -1 ≤ z g) → ∑ g, z g = 0 → n ≤ 2 * (univ.filter fun g => z g = -1).card →
      n * sharesCost m n O / 10 ^ 29 ≤ ∑ j, m j ^ 2 * ∑ r ∈ range n, tailSum (σ j) z r ^ 2 := by
  classical
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have npos : (0:ℝ) < n := by linarith
  obtain ⟨O, -, hO⟩ := exists_min_image (univ : Finset (Finset J)) (sharesCost m n) univ_nonempty
  set Φ := sharesCost m n O with hΦ
  have Φ0 : 0 ≤ Φ := by rw [hΦ, sharesCost]; have := sum_nonneg fun j (_ : j ∈ Oᶜ) => sq_nonneg (m j); positivity
  set S := ∑ j, m j ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have cap : sharesCost m n O ≤ n * ∑ j, m j ^ 2 := (hO ∅ (mem_univ _)).trans (by simp [sharesCost])
  -- the bound that holds for all orders
  have base : ∀ {A : ℝ}, 0 ≤ A → A ≤ 10 ^ 28 → Φ ≤ A * S → ∃ (σ : J → Equiv.Perm (Fin n)) (O : Finset J), sharesCost m n O ≤ n * ∑ j, m j ^ 2 ∧ ∀ z : Fin n → ℝ, (∀ g, -1 ≤ z g) → ∑ g, z g = 0 → n ≤ 2 * (univ.filter fun g => z g = -1).card →
      n * sharesCost m n O / 10 ^ 29 ≤ ∑ j, m j ^ 2 * ∑ r ∈ range n, tailSum (σ j) z r ^ 2 := fun {A} A0 A1 h => ⟨fun _ => 1, O, cap, fun z _ _ zm => by
    have t := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => mul_le_mul_of_nonneg_left (rest_trivial 1 z zm) (sq_nonneg (m j))
    rw [← sum_mul, ← hS] at t
    refine le_trans ?_ t
    rw [← hΦ, div_le_iff₀ (by norm_num)]
    have a := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right A1 S0)) npos.le
    nlinarith [mul_nonneg npos.le S0]⟩
  by_cases small : n < 16
  · refine base (A := 16) (by norm_num) (by norm_num) ((hO ∅ (mem_univ _)).trans ?_)
    have : (n:ℝ) ≤ 16 := by exact_mod_cast small.le
    simp only [sharesCost, sum_empty, compl_empty]
    have := mul_le_mul_of_nonneg_right this S0; rw [← hS]; linarith
  by_cases easy : Φ ≤ 4 * 10 ^ 12 * S
  · exact base (by norm_num) (by norm_num) easy
  push Not at small easy
  have Φp : 0 < Φ := lt_of_le_of_lt (by positivity) easy
  set s : ℝ := √(6 * 10 ^ 24 / Φ) with hs
  have s2 : s ^ 2 = 6 * 10 ^ 24 / Φ := Real.sq_sqrt (by positivity)
  have sp : 0 < s := Real.sqrt_pos.2 (by positivity)
  let u : J → ℝ := fun j => s * m j
  have u0 : ∀ j, 0 ≤ u j := fun j => mul_nonneg sp.le (m0 j)
  let g : J → ℝ := fun j => min 1 (min (u j) (n * u j ^ 2))
  have g0 : ∀ j, 0 ≤ g j := fun j => le_min (by norm_num) (le_min (u0 j) (by positivity))
  -- enough blocks
  have many : (10:ℝ) ^ 12 ≤ ∑ j, g j := by
    by_contra lt
    push Not at lt
    let H := univ.filter fun j => 1 ≤ u j
    let G := univ.filter fun j => u j < 1 ∧ u j ≤ n * u j ^ 2
    have part : ∀ T : Finset J, ∑ j ∈ T, g j ≤ 10 ^ 12 := fun T => (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun j _ _ => g0 j).trans lt.le
    have big : ∀ j, 1 ≤ u j → g j = 1 := fun j h => min_eq_left (le_min h (by nlinarith [mul_le_mul n1 (one_le_pow₀ h (n := 2)) (by norm_num) npos.le]))
    have h1 : (H.card : ℝ) ≤ 10 ^ 12 := by
      have := part H
      rw [sum_congr rfl fun j hj => big j (mem_filter.1 hj).2, sum_const, nsmul_eq_mul, mul_one] at this; exact this
    have h2 : s * ∑ j ∈ G, m j ≤ 10 ^ 12 := by
      rw [mul_sum]; refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (part G)
      have := (mem_filter.1 hj).2
      show u j = g j
      simp only [g]; rw [min_eq_left this.2, min_eq_right this.1.le]
    have dis : Disjoint H G := disjoint_left.2 fun j h h' => by have := (mem_filter.1 h).2; have := (mem_filter.1 h').2.1; linarith
    have h3 : s ^ 2 * (n * ∑ j ∈ (H ∪ G)ᶜ, m j ^ 2) ≤ 10 ^ 12 := by
      rw [mul_sum, mul_sum]; refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (part (H ∪ G)ᶜ)
      have hj := mem_compl.1 hj
      have a : u j < 1 := by by_contra c; exact hj (mem_union_left _ (mem_filter.2 ⟨mem_univ _, not_lt.1 c⟩))
      have b : n * u j ^ 2 < u j := by by_contra c; exact hj (mem_union_right _ (mem_filter.2 ⟨mem_univ _, a, not_lt.1 c⟩))
      have : g j = n * u j ^ 2 := by simp only [g]; rw [min_eq_right b.le, min_eq_right (by linarith)]
      rw [this]; simp only [u]; ring
    have h4 : (∑ j ∈ H, m j) ^ 2 ≤ 10 ^ 12 * S := by
      refine (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul h1 (sum_le_sum_of_subset_of_nonneg (subset_univ H) fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    have M0 : 0 ≤ ∑ j ∈ G, m j := sum_nonneg fun j _ => m0 j
    have h5 : s ^ 2 * (∑ j ∈ G, m j) ^ 2 ≤ 10 ^ 24 := by
      rw [← mul_pow]; refine (pow_le_pow_left₀ (mul_nonneg sp.le M0) h2 2).trans (by norm_num)
    have low := hO (H ∪ G) (mem_univ _)
    rw [sharesCost, sum_union dis] at low
    have k : s ^ 2 * Φ = 6 * 10 ^ 24 := by rw [s2]; field_simp
    have ab : (∑ j ∈ H, m j + ∑ j ∈ G, m j) ^ 2 ≤ 2 * (∑ j ∈ H, m j) ^ 2 + 2 * (∑ j ∈ G, m j) ^ 2 := by nlinarith [sq_nonneg (∑ j ∈ H, m j - ∑ j ∈ G, m j)]
    have l2 := mul_le_mul_of_nonneg_left (low.trans (add_le_add_left ab _)) (sq_nonneg s)
    have l3 := mul_le_mul_of_nonneg_left h4 (sq_nonneg s)
    have l4 := mul_lt_mul_of_pos_left easy (by positivity : 0 < s ^ 2)
    rw [k] at l4; rw [show s ^ 2 * sharesCost m n O = 6 * 10 ^ 24 from k] at l2
    nlinarith
  -- the lengths of the blocks
  let h : J → ℕ := fun j => max 1 (min ⌊1 / u j⌋₊ (n / 16))
  let κ : J → ℝ := fun j => min 1 ((u j * h j) ^ 2)
  let q : J → ℕ := fun j => n / (12 * h j)
  have h0 : ∀ j, 0 < h j := fun j => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hh : ∀ j, 16 * h j ≤ n := fun j => by
    have : h j ≤ n / 16 := max_le (by omega) (min_le_right _ _)
    omega
  have hq : ∀ j, 12 * h j * q j ≤ n := fun j => Nat.mul_div_le _ _
  have κ0 : ∀ j, 0 ≤ κ j := fun j => le_min (by norm_num) (sq_nonneg _)
  obtain ⟨σ, hσ⟩ := orders_all n0 h q h0 hh hq κ κ0 fun j => min_le_left _ _
  have rate : ∀ j, n / 768 * g j ≤ κ j * q j := fun j => by
    have hp : (0:ℝ) < h j := by exact_mod_cast h0 j
    have hp1 : (1:ℝ) ≤ h j := by exact_mod_cast h0 j
    have q1 : (n:ℝ) / (24 * h j) ≤ q j := by
      have a : n < 2 * (12 * h j * q j) := by
        have := Nat.lt_mul_div_succ n (show 0 < 12 * h j by have := h0 j; omega)
        have o : 1 ≤ q j := (Nat.one_le_div_iff (by have := h0 j; omega)).2 (by have := hh j; omega)
        have := Nat.mul_le_mul_left (12 * h j) o
        have e : 12 * h j * (n / (12 * h j) + 1) = 12 * h j * q j + 12 * h j := by simp only [q]; ring
        omega
      rw [div_le_iff₀ (by positivity)]
      have : (n:ℝ) ≤ 2 * (12 * h j * q j) := by exact_mod_cast a.le
      linarith
    have k1 : g j / 32 * h j ≤ κ j := by
      rcases le_or_gt 1 (u j) with c | c
      · have f : ⌊1 / u j⌋₊ ≤ 1 := Nat.floor_le_of_le (by rw [Nat.cast_one, div_le_one (by linarith)]; exact c)
        have : h j = 1 := le_antisymm (max_le le_rfl ((min_le_left _ _).trans f)) (h0 j)
        have k : κ j = 1 := by simp only [κ, this, Nat.cast_one, mul_one]; exact min_eq_left (one_le_pow₀ c)
        rw [k, this]; have : g j ≤ 1 := min_le_left _ _; push_cast; linarith
      rcases (u0 j).eq_or_lt with z | p
      · have : g j = 0 := le_antisymm ((min_le_right _ _).trans ((min_le_left _ _).trans z.ge)) (g0 j)
        rw [this]; simpa using κ0 j
      have F1 : 1 ≤ ⌊1 / u j⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ p]; linarith)
      have hm : h j = min ⌊1 / u j⌋₊ (n / 16) := max_eq_right (le_min F1 (by omega))
      have uh : u j * h j ≤ 1 := by
        have : (h j:ℝ) ≤ 1 / u j := le_trans (by exact_mod_cast hm ▸ min_le_left _ _) (Nat.floor_le (by positivity))
        rw [le_div_iff₀ p] at this; linarith
      have k : κ j = (u j * h j) ^ 2 := min_eq_right (pow_le_one₀ (by positivity) uh)
      have low : g j / 32 ≤ u j ^ 2 * h j := by
        rcases min_choice ⌊1 / u j⌋₊ (n / 16) with c' | c'
        · have a := (Nat.lt_floor_add_one (1 / u j)).le
          have b : (1:ℝ) ≤ ⌊1 / u j⌋₊ := by exact_mod_cast F1
          have : 1 / u j ≤ 2 * h j := by rw [hm, c']; linarith
          rw [div_le_iff₀ p] at this
          have : g j ≤ u j := (min_le_right _ _).trans (min_le_left _ _)
          nlinarith
        · have : n ≤ 32 * h j := by rw [hm, c']; omega
          have : (n:ℝ) ≤ 32 * h j := by exact_mod_cast this
          have a : g j ≤ n * u j ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
          have := mul_le_mul_of_nonneg_right this (sq_nonneg (u j)); linarith
      rw [k]; have := mul_le_mul_of_nonneg_right low hp.le
      calc _ ≤ _ := this
        _ = _ := by ring
    calc _ = g j / 32 * h j * (n / (24 * h j)) := by field_simp; ring
      _ ≤ _ := mul_le_mul k1 q1 (by positivity) (κ0 j)
  refine ⟨σ, O, cap, fun z z1 zs zm => ?_⟩
  have key := hσ z z1 zs zm
  have Q1 : (n:ℝ) / 768 * 10 ^ 12 ≤ ∑ j, κ j * q j := by
    refine (mul_le_mul_of_nonneg_left many (by positivity)).trans ?_
    rw [mul_sum]; exact sum_le_sum fun j _ => rate j
  have up : ∑ j, ∑ l ∈ range (q j), κ j * (1024 / (h j:ℝ) ^ 2 * blockSq (h j) (σ j) z (3 * h j * l)) ≤ 3072 * s ^ 2 * ∑ j, m j ^ 2 * ∑ r ∈ range n, tailSum (σ j) z r ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun j _ => ?_
    have hp : (0:ℝ) < h j := by exact_mod_cast h0 j
    have a := blockSq_sum (h0 j) (hq j) (σ j) z
    have b : κ j * (1024 / (h j:ℝ) ^ 2) ≤ 1024 * s ^ 2 * m j ^ 2 := by
      calc _ ≤ (u j * h j) ^ 2 * (1024 / (h j:ℝ) ^ 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = _ := by simp only [u]; field_simp
    have R0 : 0 ≤ ∑ r ∈ range n, tailSum (σ j) z r ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc _ = κ j * (1024 / (h j:ℝ) ^ 2) * ∑ l ∈ range (q j), blockSq (h j) (σ j) z (3 * h j * l) := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
      _ ≤ κ j * (1024 / (h j:ℝ) ^ 2) * (3 * ∑ r ∈ range n, tailSum (σ j) z r ^ 2) := mul_le_mul_of_nonneg_left a (mul_nonneg (κ0 j) (by positivity))
      _ ≤ 1024 * s ^ 2 * m j ^ 2 * (3 * ∑ r ∈ range n, tailSum (σ j) z r ^ 2) := mul_le_mul_of_nonneg_right b (by positivity)
      _ = _ := by ring
  set R := ∑ j, m j ^ 2 * ∑ r ∈ range n, tailSum (σ j) z r ^ 2
  have fin : (n:ℝ) ≤ 3072 * s ^ 2 * R := by linarith
  rw [s2] at fin
  have fin2 : n * Φ ≤ 3072 * (6 * 10 ^ 24) * R := by
    have := mul_le_mul_of_nonneg_right fin Φ0
    have e : 3072 * (6 * 10 ^ 24 / Φ) * R * Φ = 3072 * (6 * 10 ^ 24) * R := by field_simp
    linarith
  have Rn : 0 ≤ R := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hΦ, div_le_iff₀ (by norm_num)]
  linarith

end BlendAudit
