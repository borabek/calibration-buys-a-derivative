import BlendAudit.VisitsReversal
import BlendAudit.SpreadLaw
import BlendAudit.Shift

/-!
# The spread law, lower bound

The scores are cut into `2 m` cells. In every cell each of `p` groups has the share `1 / (2 m)` at one place, and the places follow the orders `r ↦ j r mod p` in turn. So all laws are within `1 / (2 m)` of each other, and still
no blend of at most `p / 2` groups imitates the uniform blend well.
-/

open Finset

namespace BlendAudit

section general
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The law of the diluted score. -/
lemma diluted_upto (M : Model ι S) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) (g : ι) (t : ℝ) :
    upto (diluted M h0 h1).x ((diluted M h0 h1).toScore.β g) t = upto M.x (M.toScore.β g) (2 * t - 1 / 2) / 2 + ∑ e, 1 / 8 * step (side τ e) t := by
  have b : ∀ s, (diluted M h0 h1).toScore.β g s = Sum.elim (fun s => M.β g s / 2) (fun _ => 1 / 8) s := fun s => by
    show Sum.elim (fun s => 1 / 4 + M.x s / 2) (side τ) s * _ + (1 - Sum.elim (fun s => 1 / 4 + M.x s / 2) (side τ) s) * _ = _
    ring
  have xl : ∀ s, (diluted M h0 h1).x (.inl s) = 1 / 4 + M.x s / 2 := fun _ => rfl
  have xr : ∀ e, (diluted M h0 h1).x (.inr e) = side τ e := fun _ => rfl
  unfold upto
  rw [Fintype.sum_sum_type, sum_div]
  simp only [b, xl, xr, Sum.elim_inl, Sum.elim_inr]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have : step (1 / 4 + M.x s / 2) t = step (M.x s) (2 * t - 1 / 2) := by
    unfold step; congr 1; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  rw [this]; show M.β g s / 2 * _ = M.β g s * _ / 2; ring

/-- Dilution halves the differences of the laws. -/
lemma diluted_near (M : Model ι S) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) {w : ι → ℝ} (hw : IsBlend w) {c : ℝ} {g : ι} (h : ∀ t, |upto M.x (M.toScore.β g) t - upto M.x (mix M.toScore.β w) t| ≤ c) :
    lawDist (diluted M h0 h1).x ((diluted M h0 h1).toScore.β g) (mix (diluted M h0 h1).toScore.β w) ≤ (c / 2) ^ 2 := by
  have e : ∀ t, upto (diluted M h0 h1).x ((diluted M h0 h1).toScore.β g) t - upto (diluted M h0 h1).x (mix (diluted M h0 h1).toScore.β w) t =
      (upto M.x (M.toScore.β g) (2 * t - 1 / 2) - upto M.x (mix M.toScore.β w) (2 * t - 1 / 2)) / 2 := fun t => by
    rw [upto_mix (diluted M h0 h1).x, upto_mix M.x]
    simp only [diluted_upto, mul_add, sum_add_distrib, ← sum_mul, hw.2]
    have : ∑ h, w h * (upto M.x (M.toScore.β h) (2 * t - 1 / 2) / 2) = (∑ h, w h * upto M.x (M.toScore.β h) (2 * t - 1 / 2)) / 2 := by rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  have n : Nice fun t => (upto (diluted M h0 h1).x ((diluted M h0 h1).toScore.β g) t - upto (diluted M h0 h1).x (mix (diluted M h0 h1).toScore.β w) t) :=
    (nice_upto _ _).sub (nice_upto _ _)
  calc _ ≤ ∫ _t in (0:ℝ)..1, (c / 2) ^ 2 := intervalIntegral.integral_mono_on zero_le_one (n.mul n).integrable (by simp) fun t _ => by
        rw [e]
        have := abs_le.1 (h (2 * t - 1 / 2))
        nlinarith
    _ = _ := by simp
end general

variable {p : ℕ} [Fact p.Prime]

lemma sum_owner_blocks (f : ℕ → ℝ) (m p : ℕ) : ∑ k ∈ range (m * p), f k = ∑ i ∈ range m, ∑ r ∈ range p, f (i * p + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]

/-- The owner of place `k`: in block `i` the order `pick J' i`, and behind the middle the mirror image. -/
def blocks (J' m k : ℕ) : Fin p := if k < m * p then turn (pick J' (k / p)) (k % p) else turn (pick J' ((2 * (m * p) - 1 - k) / p)) ((2 * (m * p) - 1 - k) % p)

lemma blocks_at {J' m i r : ℕ} (hi : i < m) (hr : r < p) : (blocks J' m (i * p + r) : Fin p) = turn (pick J' i) r := by
  have : i * p + r < m * p := by nlinarith
  rw [blocks, ite_eq_left this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, mul_comm i p, Nat.mul_add_div (prime_pos (p := p)), Nat.div_eq_of_lt hr, add_zero]

lemma blocks_mirror {J' m k : ℕ} (hk : k < 2 * (m * p)) : (blocks J' m (2 * (m * p) - 1 - k) : Fin p) = blocks J' m k := by
  unfold blocks
  by_cases h : k < m * p
  · rw [ite_eq_right (by omega : ¬ 2 * (m * p) - 1 - k < m * p), ite_eq_left h]
    have : 2 * (m * p) - 1 - (2 * (m * p) - 1 - k) = k := by omega
    rw [this]
  · rw [ite_eq_left (by omega : 2 * (m * p) - 1 - k < m * p), ite_eq_right h]

section family
variable {J' m : ℕ} (h1 : 1 ≤ J') (h2 : J' < p) (hm : 1 ≤ m)
include h1 h2 hm

omit hm in
lemma pick_range (i : ℕ) : 1 ≤ pick J' i ∧ pick J' i < p := by
  have := Nat.mod_lt i (by omega : 0 < J'); unfold pick; omega

omit hm in
lemma sum_half (f : Fin p → ℝ) : ∑ k ∈ range (m * p), f (blocks J' m k) = m * ∑ g, f g := by
  rw [sum_owner_blocks, ← nsmul_eq_mul, ← card_range m, ← sum_const, card_range]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_turn (pick_range h1 h2 i).1 (pick_range h1 h2 i).2 f]
  exact sum_congr rfl fun r hr => by rw [blocks_at (mem_range.1 hi) (mem_range.1 hr)]

lemma blocks_fair : Fair (2 * (m * p)) (2 * m) (blocks J' m : ℕ → Fin p) where
  pos := by omega
  count := fun g => by
    have h : ∑ k ∈ range (2 * (m * p)), (if (blocks J' m k : Fin p) = g then (1:ℝ) else 0) = 2 * m := by
      rw [two_mul, sum_range_add]
      have a : ∑ k ∈ range (m * p), (if (blocks J' m k : Fin p) = g then (1:ℝ) else 0) = m := by
        rw [sum_half h1 h2 fun x => if x = g then (1:ℝ) else 0]; simp
      have b : ∑ k ∈ range (m * p), (if (blocks J' m (m * p + k) : Fin p) = g then (1:ℝ) else 0) = m := by
        refine Eq.trans ?_ a
        rw [← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.1 hk
        have e := blocks_mirror (p := p) (J' := J') (m := m) (k := k) (by omega)
        rw [show m * p + (m * p - 1 - k) = 2 * (m * p) - 1 - k by omega, e]
      rw [a, b]; ring
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  mirror := fun k hk => blocks_mirror hk

omit hm in
/-- Weights with sum zero cancel over whole blocks. -/
lemma run_blocks {z : Fin p → ℝ} (hz : ∑ g, z g = 0) {i r : ℕ} (hi : i < m) (hr : r ≤ p) : run (blocks J' m) z (i * p + r) = run (circle (pick J' i)) z r := by
  rw [run_circle _ _ hr, run, sum_range_add, sum_owner_blocks]
  have a : ∑ i' ∈ range i, ∑ r ∈ range p, z (blocks J' m (i' * p + r)) = 0 := sum_eq_zero fun i' h => by
    rw [← hz, ← sum_turn (pick_range h1 h2 i').1 (pick_range h1 h2 i').2 z]
    exact sum_congr rfl fun r hr => by rw [blocks_at ((mem_range.1 h).trans hi) (mem_range.1 hr)]
  rw [a, zero_add]
  exact sum_congr rfl fun r' h => by rw [blocks_at hi (lt_of_lt_of_le (mem_range.1 h) hr)]

omit h1 h2 hm in
lemma dev_blocks (k : Fin (2 * (m * p) + 1)) (hm : 1 ≤ m) : dev (2 * (m * p)) (2 * m) (blocks J' m) (evenBlend p) k = ((k:ℝ) - (m * p : ℕ)) / (2 * (m * p : ℕ)) := by
  have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (prime_pos (p := p)).ne'
  have m0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [dev, run, evenBlend, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp

/-- **All laws are close to the common one.** -/
lemma blocks_near (g : Fin p) (t : ℝ) :
    |upto (blocks_fair h1 h2 hm).score.x ((blocks_fair h1 h2 hm).score.toScore.β g) t - upto (blocks_fair h1 h2 hm).score.x (mix (blocks_fair h1 h2 hm).score.toScore.β (evenBlend p)) t| ≤ 1 / (2 * m) := by
  classical
  set H := blocks_fair h1 h2 hm
  set K := 2 * (m * p) with hK
  have p0 : (0:ℝ) < p := by exact_mod_cast prime_pos (p := p)
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  let z : Fin p → ℝ := fun h => oneGroup g h - evenBlend p h
  have hz : ∑ h, z h = 0 := by simp only [z, sum_sub_distrib, oneGroup_sum, (evenBlend_blend (p := p)).2, sub_self]
  -- partial sums stay in [-1, 1]
  have first : ∀ k ≤ m * p, |run (blocks J' m) z k| ≤ 1 := fun k hk => by
    rcases hk.lt_or_eq with hk | rfl
    · have i0 : k / p < m := by rwa [Nat.div_lt_iff_lt_mul (prime_pos (p := p))]
      have r0 := Nat.mod_lt k (prime_pos (p := p))
      have e : k = k / p * p + k % p := by rw [mul_comm]; exact (Nat.div_add_mod k p).symm
      rw [e, run_blocks h1 h2 hz i0 r0.le, run_circle _ _ r0.le]
      have s : ∑ r ∈ range (k % p), z (turn (pick J' (k / p)) r) = ∑ r ∈ range (k % p), oneGroup g (turn (pick J' (k / p)) r) - (k % p : ℕ) * (1 / p) := by
        simp only [z, sum_sub_distrib, evenBlend, sum_const, card_range, nsmul_eq_mul]
      have o0 : ∀ h, 0 ≤ oneGroup g h := fun h => by unfold oneGroup; split_ifs <;> norm_num
      have a0 : 0 ≤ ∑ r ∈ range (k % p), oneGroup g (turn (pick J' (k / p)) r) := sum_nonneg fun _ _ => o0 _
      have a1 : ∑ r ∈ range (k % p), oneGroup g (turn (pick J' (k / p)) r) ≤ 1 := by
        rw [← oneGroup_sum g, ← sum_turn (pick_range h1 h2 _).1 (pick_range h1 h2 _).2]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 r0.le) fun _ _ _ => o0 _
      have b0 : 0 ≤ ((k % p : ℕ) : ℝ) * (1 / p) := by positivity
      have b1 : ((k % p : ℕ) : ℝ) * (1 / p) ≤ 1 := by rw [mul_one_div, div_le_one p0]; exact_mod_cast r0.le
      rw [s, abs_le]; constructor <;> linarith
    · rw [run, sum_half h1 h2, hz, mul_zero, abs_zero]; norm_num
  have all : ∀ k ≤ K, |run (blocks J' m) z k| ≤ 1 := fun k hk => by
    rcases le_total k (m * p) with h | h
    · exact first k h
    · have := H.run_mirror z hk
      rw [hz, mul_zero, zero_sub] at this
      rw [← abs_neg, ← this]; exact first _ (by omega)
  -- the law at t is a partial sum
  have b : ∀ h i, H.score.toScore.β h i = owned K (2 * m) (blocks J' m) h i := fun h i => by
    show grid K i * owned K (2 * m) (blocks J' m) h i + (1 - grid K i) * owned K (2 * m) (blocks J' m) h i = _; ring
  have diff : upto H.score.x (H.score.toScore.β g) t - upto H.score.x (mix H.score.toScore.β (evenBlend p)) t = ∑ i : Fin K, (if grid K i ≤ t then z (blocks J' m i) else 0) / (2 * m : ℕ) := by
    unfold upto; rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have m1 : mix H.score.toScore.β (evenBlend p) i = evenBlend p (blocks J' m i) / (2 * m : ℕ) := by
      simp only [mix, b, owned, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]; ring
    have m2 : H.score.toScore.β g i = oneGroup g (blocks J' m i) / (2 * m : ℕ) := by
      rw [b, owned, oneGroup]; split_ifs <;> simp
    rw [m1, m2]
    show _ * step (grid K i) t - _ * step (grid K i) t = _
    unfold step; split_ifs <;> simp [z, sub_div]
  obtain ⟨k, hk, hkt⟩ : ∃ k ≤ K, ∀ i : Fin K, grid K i ≤ t ↔ i.val < k := by
    refine ⟨min K ⌊t * (K + 1)⌋₊, min_le_left _ _, fun i => ?_⟩
    have K0 : (0:ℝ) < (K:ℝ) + 1 := by positivity
    rw [grid, div_le_iff₀ K0, lt_min_iff, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le (m := (i:ℕ)), Nat.le_floor_iff' (by omega)]
    push_cast
    exact ⟨fun h => ⟨i.2, h⟩, fun h => h.2⟩
  have sum : ∑ i : Fin K, (if grid K i ≤ t then z (blocks J' m i) else 0) = run (blocks J' m) z k := by
    simp only [hkt]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then z (blocks J' m i) else 0) K, ← sum_filter, run]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_range]; omega
  rw [diff, ← sum_div, sum, abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < 2 * m) : (0:ℝ) < (2 * m : ℕ))]
  push_cast
  exact div_le_div_of_nonneg_right (all k hk) (by positivity)

/-- Correlation of a group with the uniform blend. -/
lemma corr_blocks (g : Fin p) :
    0 ≤ ∑ k, dev (2 * (m * p)) (2 * m) (blocks J' m) (oneGroup g) k * dev (2 * (m * p)) (2 * m) (blocks J' m) (evenBlend p) k ∧
      ∑ k, dev (2 * (m * p)) (2 * m) (blocks J' m) (oneGroup g) k * dev (2 * (m * p)) (2 * m) (blocks J' m) (evenBlend p) k ≤ (((m * p : ℕ) : ℝ) + 1) / 4 := by
  have H := blocks_fair (p := p) h1 h2 hm
  set P := m * p with hP
  have P1 : 0 < P := Nat.mul_pos hm (prime_pos (p := p))
  have P0 : (0:ℝ) < P := by exact_mod_cast P1
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have e0 : ∀ h, 0 ≤ oneGroup g h := fun h => by unfold oneGroup; split_ifs <;> norm_num
  have mono : ∀ a b, a ≤ b → run (blocks J' m) (oneGroup g) a ≤ run (blocks J' m) (oneGroup g) b := fun a b hab => sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hab) fun _ _ _ => e0 _
  have r0 : ∀ a, 0 ≤ run (blocks J' m) (oneGroup g) a := fun a => sum_nonneg fun _ _ => e0 _
  have pt : ∀ k : Fin (2 * P + 1), 0 ≤ dev (2 * P) (2 * m) (blocks J' m) (oneGroup g) k * dev (2 * P) (2 * m) (blocks J' m) (evenBlend p) k ∧
      dev (2 * P) (2 * m) (blocks J' m) (oneGroup g) k * dev (2 * P) (2 * m) (blocks J' m) (evenBlend p) k ≤ |(k:ℝ) - P| / (4 * P) := fun k => by
    have hk : k.val ≤ 2 * P := by have := k.2; omega
    have mir := H.run_mirror (oneGroup g) hk
    rw [oneGroup_sum, mul_one] at mir
    have a0 := r0 k; have a1 := r0 (2 * P - k)
    push_cast at mir
    have q : dev (2 * P) (2 * m) (blocks J' m) (evenBlend p) k = ((k:ℝ) - P) / (2 * P) := dev_blocks k hm
    have d : dev (2 * P) (2 * m) (blocks J' m) (oneGroup g) k = (run (blocks J' m) (oneGroup g) k - m) / (2 * m) := by simp only [dev]; push_cast; field_simp
    rw [q, d]
    rcases le_total k.val P with c | c
    · have s := mono k (2 * P - k) (by omega)
      have c' : (k:ℝ) - P ≤ 0 := sub_nonpos.2 (by exact_mod_cast c)
      have u0 : (run (blocks J' m) (oneGroup g) k - m) / (2 * m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have u1 : -(1 / 2) ≤ (run (blocks J' m) (oneGroup g) k - m) / (2 * m) := by rw [le_div_iff₀ (by positivity)]; linarith
      have w0 : ((k:ℝ) - P) / (2 * P) ≤ 0 := div_nonpos_of_nonpos_of_nonneg c' (by positivity)
      have e : |(k:ℝ) - P| / (4 * P) = -(((k:ℝ) - P) / (2 * P)) / 2 := by rw [abs_of_nonpos c']; field_simp; norm_num
      rw [e]; constructor <;> nlinarith
    · have s := mono (2 * P - k) k (by omega)
      have c' : 0 ≤ (k:ℝ) - P := sub_nonneg.2 (by exact_mod_cast c)
      have u0 : 0 ≤ (run (blocks J' m) (oneGroup g) k - m) / (2 * m) := div_nonneg (by linarith) (by positivity)
      have u1 : (run (blocks J' m) (oneGroup g) k - m) / (2 * m) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have w0 : 0 ≤ ((k:ℝ) - P) / (2 * P) := div_nonneg c' (by positivity)
      have e : |(k:ℝ) - P| / (4 * P) = ((k:ℝ) - P) / (2 * P) / 2 := by rw [abs_of_nonneg c']; field_simp; norm_num
      rw [e]; constructor <;> nlinarith
  refine ⟨sum_nonneg fun k _ => (pt k).1, (sum_le_sum fun k _ => (pt k).2).trans (le_of_eq ?_)⟩
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun k => |(k:ℝ) - P|) (2 * P + 1), show 2 * P + 1 = P + (P + 1) by ring, sum_abs_shift]
  field_simp

end family

omit [Fact p.Prime] in
lemma corr_owned {K c : ℕ} (own : ℕ → Fin p) (w : Fin p → ℝ) {v : Fin p → ℝ} (hv : ∑ g, v g = 1) :
    ∑ g, v g * ∑ k, dev K c own (oneGroup g) k * dev K c own w k = ∑ k, dev K c own v k * dev K c own w k := by
  have lin : ∀ k, run own v k = ∑ g, v g * run own (oneGroup g) k := fun k => by
    simp only [run, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun m _ => by simp [oneGroup]
  have l : ∀ k : Fin (K + 1), dev K c own v k = ∑ g, v g * dev K c own (oneGroup g) k := fun k => by
    simp only [dev, mul_sub, sum_sub_distrib, ← sum_mul, hv]
    rw [lin, sum_div, one_mul]; congr 1; exact sum_congr rfl fun g _ => by ring
  simp only [l, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun g _ => by ring

/-- **Few groups are far from the uniform blend.** -/
lemma blocks_far {J' m : ℕ} (a1 : 1 ≤ J') (a2 : J' ≤ m) (a3 : J' < p) {v : Fin p → ℝ} (hv : IsBlend v) (hs : 2 * (supp v).card ≤ p) :
    (J':ℝ) / (640 * p * m * (2 * (m * p : ℕ) + 1)) ≤ (∑ x, (dev (2 * (m * p)) (2 * m) (blocks J' m) v x - dev (2 * (m * p)) (2 * m) (blocks J' m) (evenBlend p) x) ^ 2) / (2 * (m * p : ℕ) + 1) := by
  have hm : 1 ≤ m := a1.trans a2
  have hw := evenBlend_blend (p := p)
  have p0 : (0:ℝ) < p := by exact_mod_cast prime_pos (p := p)
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have j1 : (1:ℝ) ≤ J' := by exact_mod_cast a1
  set P := m * p with hP
  set K : ℝ := 2 * P + 1 with hK
  have K0 : 0 < K := by positivity
  let F : (Fin p → ℝ) → Fin (2 * P + 1) → ℝ := fun v => dev (2 * P) (2 * m) (blocks J' m) v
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
  have tot : (∑ i : Fin m, X (pick J' i)) / (4 * (m:ℝ) ^ 2) ≤ ∑ x, (F v x - F (evenBlend p) x) ^ 2 := by
    have e : ∀ k : Fin (2 * P + 1), (F v k - F (evenBlend p) k) ^ 2 = run (blocks J' m) z k ^ 2 / (4 * (m:ℝ) ^ 2) := fun k => by
      have : run (blocks J' m) z k = run (blocks J' m) v k - run (blocks J' m) (evenBlend p) k := by simp only [run, z, sum_sub_distrib]
      simp only [F, dev, this]; push_cast; field_simp; ring
    simp only [e, ← sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun k => run (blocks J' m) z k ^ 2) (2 * P + 1)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ = ∑ k ∈ range P, run (blocks J' m) z k ^ 2 := by
          rw [hP, sum_owner_blocks, Fin.sum_univ_eq_sum_range (fun i => X (pick J' i)) m]
          exact sum_congr rfl fun i hi => sum_congr rfl fun r hr => by rw [run_blocks a1 a3 hz (mem_range.1 hi) (mem_range.1 hr).le]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => sq_nonneg _
  have pi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have c1 : ((J':ℝ) + 1) ^ 2 / 40 * (1 / (2 * p)) ≤ ∑ j ∈ Icc 1 J', X j := by
    refine le_trans ?_ ap
    refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) sq (by positivity) (by positivity)
  have c2 : (m:ℝ) * J' / (160 * p) ≤ ∑ i : Fin m, X (pick J' i) := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left c1 (by positivity)) pk)
    have : (m:ℝ) / (2 * J') * (((J':ℝ) + 1) ^ 2 / 40 * (1 / (2 * p))) = m * (((J':ℝ) + 1) ^ 2 / J') / (160 * p) := by field_simp; norm_num
    rw [this]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have : (J':ℝ) / (640 * p * m * K) = m * J' / (160 * p) / (4 * (m:ℝ) ^ 2) / K := by field_simp; norm_num
  rw [this]; exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right c2 (by positivity)).trans tot) K0.le

/-- **Close laws can still hide a win.** `p ≥ 5` groups, `p` a prime, all with outcome rate one half, and all laws of `B` within `1 / (4 m)` of the law on the uniform blend. `B` wins on no blend of at most `p / 2` groups,
and on the uniform blend it wins by at least `min m (p - 1) / (40000 m² p²)`. -/
theorem spread_reversal (hp : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n : ℕ) (A : Model (Fin p) (Fin 3 ⊕ Fin 4)) (B : Model (Fin p) (Fin n ⊕ Fin 4)), (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      lawSpread B.x B.toScore.β (evenBlend p) ≤ (1 / (4 * m)) ^ 2 ∧ (∀ v, IsBlend v → 2 * (supp v).card ≤ p → B.auroc v ≤ A.auroc v) ∧
      ((min m (p - 1) : ℕ) : ℝ) / (40000 * (m:ℝ) ^ 2 * p ^ 2) ≤ B.auroc (evenBlend p) - A.auroc (evenBlend p) := by
  set J' := min m (p - 1) with hJ'
  have a1 : 1 ≤ J' := le_min hm (by omega)
  have a2 : J' ≤ m := min_le_left _ _
  have a3 : J' < p := lt_of_le_of_lt (min_le_right _ _) (by omega)
  let H := blocks_fair (p := p) a1 a3 hm
  have p0 : (0:ℝ) < p := by exact_mod_cast prime_pos (p := p)
  have p5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  set P := m * p with hP
  have Pr : (P:ℝ) = m * p := by rw [hP]; push_cast; ring
  have P5 : (5:ℝ) ≤ P := by rw [Pr]; nlinarith
  set K : ℝ := 2 * P + 1 with hK
  have K0 : 0 < K := by positivity
  set N : ℝ := ((P:ℝ) + 1) / (12 * P) with hN
  have N1 : N ≤ 1 / 10 := by rw [hN, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have N0 : 1 / 12 ≤ N := by rw [hN, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  let F : (Fin p → ℝ) → Fin (2 * P + 1) → ℝ := fun v => dev (2 * P) (2 * m) (blocks J' m) v
  let ℓ : Fin p → ℝ := fun g => (∑ k, F (oneGroup g) k * F (evenBlend p) k) / K
  have ℓ0 : ∀ g, 0 ≤ ℓ g := fun g => div_nonneg (corr_blocks a1 a3 hm g).1 K0.le
  have ℓ1 : ∀ g, ℓ g ≤ (P + 1) / (4 * K) := fun g => by
    have := (corr_blocks a1 a3 hm g).2
    rw [← div_div]; exact div_le_div_of_nonneg_right this K0.le
  have top : ((P:ℝ) + 1) / (4 * K) - N ≤ 1 / 24 := by
    rw [hN, hK, sub_le_iff_le_add, div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < P) (by linarith : (0:ℝ) < P)]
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
  have lv : ∀ v : Fin p → ℝ, ∑ g, v g = 1 → ∑ g, v g * ℓ g = (∑ x, F v x * F (evenBlend p) x) / K := fun v hv => by
    simp only [ℓ, ← mul_div_assoc, ← sum_div]; congr 1; exact corr_owned _ _ hv
  have ew : (∑ x, F (evenBlend p) x ^ 2) / K = N := by
    have : ∀ k, F (evenBlend p) k ^ 2 = ((k:ℝ) - P) ^ 2 / (2 * P) ^ 2 := fun k => by simp only [F]; rw [dev_blocks k hm, div_pow]
    simp only [this, ← sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((k:ℝ) - P) ^ 2) (2 * P + 1), sum_sq_shift, hN, hK]
    push_cast; field_simp; ring
  have hw := evenBlend_blend (p := p)
  set A := scoreA a ha0 ha1 with hA
  have rA : ∀ g, ∑ s, A.pos g s = 1 / 2 := rateA a ha0 ha1
  have win : ∀ v, IsBlend v → H.score.auroc v - A.auroc v = 2 * ((∑ g, v g * a g) ^ 2 - (∑ x, F v x ^ 2) / K) := fun v hv => by
    have : H.score.auroc v = 1 - 2 * ((∑ k, F v k ^ 2) / K) := by
      have := H.auroc_eq hv
      rw [this, hK]; push_cast; rfl
    rw [this, hA, aurocA a ha0 ha1 hv]; ring
  have winw : H.score.auroc (evenBlend p) - A.auroc (evenBlend p) = 2 * ((19 / 50) ^ 2 - N) := by
    have : ∑ g, evenBlend p g * ℓ g = N := by rw [lv _ hw.2, ← ew]; congr 1; exact sum_congr rfl fun x _ => by ring
    rw [win _ hw, ew, av _ hw.2, this]; ring
  set δ : ℝ := J' / (5000 * (m:ℝ) ^ 2 * p ^ 2) with hδ
  have j1 : (1:ℝ) ≤ J' := by exact_mod_cast a1
  have jp : (J':ℝ) ≤ p := by exact_mod_cast a3.le
  have δ0 : 0 ≤ δ := by positivity
  have far : ∀ v, IsBlend v → 2 * (supp v).card ≤ p → δ ≤ 2 * ((∑ x, (F v x - F (evenBlend p) x) ^ 2) / K * (3 / 10)) := fun v hv hs => by
    have c4 : (J':ℝ) / (640 * p * m * K) ≤ (∑ x, (F v x - F (evenBlend p) x) ^ 2) / K := blocks_far a1 a2 a3 hv hs
    have c5 : δ ≤ 2 * ((J':ℝ) / (640 * p * m * K) * (3 / 10)) := by
      have e : 2 * ((J':ℝ) / (640 * p * m * K) * (3 / 10)) = 6 * J' / (6400 * p * m * K) := by field_simp; norm_num
      have k3 : K ≤ 11 / 5 * (m * p) := by rw [hK, Pr]; rw [Pr] at P5; linarith
      rw [e, hδ, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (J':ℝ) * (6400 * p * m * K) ≤ J' * (6400 * p * m * (11 / 5 * (m * p))) := by gcongr
      nlinarith [mul_nonneg (by positivity : 0 ≤ (J':ℝ)) (by positivity : 0 ≤ (m:ℝ) ^ 2 * p ^ 2)]
    linarith
  have winv : ∀ v, IsBlend v → 2 * (supp v).card ≤ p → H.score.auroc v - A.auroc v ≤ 2 * ((19 / 50) ^ 2 - N) - δ := fun v hv hs => by
    have ga := gap_algebra (F v) (F (evenBlend p)) K0 (by norm_num : (0:ℝ) < 19 / 50)
    simp only at ga
    rw [ew, ← lv v hv.2, ← av v hv.2] at ga
    have f := far v hv hs
    have d0 : 0 ≤ (∑ x, (F v x - F (evenBlend p) x) ^ 2) / K := by positivity
    have g : (3 / 10 : ℝ) ≤ 1 - N / (19 / 50) ^ 2 := by
      have : N / (19 / 50) ^ 2 ≤ 1 - 3 / 10 := by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
      linarith
    have m := mul_le_mul_of_nonneg_left g d0
    rw [win v hv]; linarith
  have small : δ ≤ 1 / 100 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (p:ℝ) ^ 2 ≤ (m:ℝ) ^ 2 * p ^ 2 := le_mul_of_one_le_left (by positivity) (by nlinarith)
    nlinarith
  set τ := 2 * ((19 / 50) ^ 2 - N) - δ with hτ
  have t0 : 0 ≤ τ := by rw [hτ]; norm_num; linarith
  have t1 : τ ≤ 1 / 8 := by rw [hτ]; norm_num; linarith
  have z : (0:ℝ) ≤ 0 := le_rfl
  have z1 : (0:ℝ) ≤ 1 / 8 := by norm_num
  have rB : ∀ g, ∑ s, H.score.pos g s = 1 / 2 := H.rate
  have diff : ∀ v, IsBlend v → (diluted H.score z z1).auroc v - (diluted A t0 t1).auroc v = (H.score.auroc v - A.auroc v - τ) / 8 := fun v hv => by
    rw [win_half _ (diluted_rate A t0 t1 rA) hv, win_half _ (diluted_rate H.score z z1 rB) hv, win_half A rA hv, win_half H.score rB hv, diluted_gini A t0 t1 hv, diluted_gini H.score z z1 hv]
    ring
  refine ⟨_, diluted A t0 t1, diluted H.score z z1, diluted_rate A t0 t1 rA, diluted_rate H.score z z1 rB, ?_, fun v hv hs => ?_, ?_⟩
  · calc _ ≤ ∑ g, evenBlend p g * (1 / (4 * (m:ℝ))) ^ 2 := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ((diluted_near H.score z z1 hw fun t => blocks_near a1 a3 hm g t).trans (le_of_eq (by field_simp; norm_num))) (hw.1 g)
      _ = _ := by rw [← sum_mul, hw.2, one_mul]
  · have := diff v hv; have := winv v hv hs; linarith
  · rw [diff _ hw, winw]
    have : (J':ℝ) / (40000 * (m:ℝ) ^ 2 * p ^ 2) = δ / 8 := by rw [hδ]; field_simp; norm_num
    rw [this, hτ]; linarith

/-- **The spread law, lower bound.** For all `k ≥ 2` and `m ≥ 1` there are at most `4 k` groups with outcome rate one half such that the laws of `B` have a spread of at most `s²`, `s = 1 / (4 m)`, on the uniform blend.
`B` wins on no blend of at most `k` groups, but by at least `min(s² / k, s / k²) / 160000` on the uniform blend. -/
theorem spread_lower {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (q n : ℕ) (A : Model (Fin q) (Fin 3 ⊕ Fin 4)) (B : Model (Fin q) (Fin n ⊕ Fin 4)) (w : Fin q → ℝ), q ≤ 4 * k ∧ (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧ IsBlend w ∧
      lawSpread B.x B.toScore.β w ≤ (1 / (4 * m)) ^ 2 ∧ (∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v ≤ A.auroc v) ∧
      min ((1 / (4 * (m:ℝ))) ^ 2 / (k:ℝ)) (1 / (4 * (m:ℝ)) / (k:ℝ) ^ 2) / 160000 ≤ B.auroc w - A.auroc w := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, A, B, rA, rB, sp, no, win⟩ := spread_reversal (p := p) (by omega) hm
  refine ⟨p, n, A, B, evenBlend p, by omega, rA, rB, evenBlend_blend, sp, fun v hv hs => no v hv (by omega), le_trans ?_ win⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have p0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have pk : (p:ℝ) ≤ 4 * k := by exact_mod_cast (by omega : p ≤ 4 * k)
  have pp : (p:ℝ) ^ 2 ≤ 16 * k ^ 2 := by nlinarith
  rcases le_total m (p - 1) with h | h
  · rw [min_eq_left h]
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans ?_
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left pp (by positivity : 0 ≤ (m:ℝ) ^ 2)]
  · rw [min_eq_right h]
    refine (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans ?_
    have q : 2 * (k:ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast (by omega : 2 * k ≤ p - 1)
    rw [div_pow, one_pow, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left pp (by positivity : 0 ≤ (m:ℝ) ^ 2), mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (m:ℝ) ^ 2 * k)]

end BlendAudit
