import BlendAudit.FreeLaw

/-!
# Scores that are updated at visits

People are seen at `J` visits. At every visit a calibrated score is given and the event may follow. The concordance pools the comparisons over the visits.
The share of people seen at a visit is the same in all groups. The hidden win is bounded for any split of the `k - 1` available equations among the visits.
Two cases are worked out: the same number of levels at every visit, and events that end the follow-up, where late visits carry little weight.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Share of pairs, a positive and a negative person of the blend, that the score puts in the right order. Ties count one half. -/
noncomputable def Model.won (M : Model ι S) (v : ι → ℝ) : ℝ := ∑ s, ∑ t, (∑ g, v g * M.pos g s) * (∑ g, v g * M.neg g t) * credit (M.x s) (M.x t)

/-- Share of pairs of a positive and a negative person. -/
def Model.pairs (M : Model ι S) (v : ι → ℝ) : ℝ := M.prev v * (1 - M.prev v)

/-- Concordance pooled over visits. `m j` is the share of people seen at visit `j`, and `M j` describes the scores and outcomes of those people. -/
noncomputable def pooled {J : ℕ} (m : Fin J → ℝ) (M : Fin J → Model ι S) (v : ι → ℝ) : ℝ := (∑ j, m j ^ 2 * (M j).won v) / ∑ j, m j ^ 2 * (M j).pairs v

lemma Model.prev_mem (M : Model ι S) {v : ι → ℝ} (hv : IsBlend v) : 0 ≤ M.prev v ∧ M.prev v ≤ 1 := by
  refine ⟨sum_nonneg fun g _ => mul_nonneg (hv.1 g) (M.rate_nonneg g), ?_⟩
  rw [← sub_nonneg, M.one_sub_prev hv]
  exact sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sum_nonneg fun s _ => M.neg_nonneg g s)

lemma Model.won_zero (M : Model ι S) {v : ι → ℝ} (hv : IsBlend v) (h : M.pairs v = 0) : M.won v = 0 := by
  have a : ∑ s, ∑ g, v g * M.pos g s = M.prev v := by rw [sum_comm]; exact sum_congr rfl fun g _ => by rw [mul_sum]
  have b : ∑ s, ∑ g, v g * M.neg g s = 1 - M.prev v := by rw [M.one_sub_prev hv, sum_comm]; exact sum_congr rfl fun g _ => by rw [mul_sum]
  have na : ∀ s ∈ univ, 0 ≤ ∑ g, v g * M.pos g s := fun s _ => sum_nonneg fun g _ => mul_nonneg (hv.1 g) (M.pos_nonneg g s)
  have nb : ∀ s ∈ univ, 0 ≤ ∑ g, v g * M.neg g s := fun s _ => sum_nonneg fun g _ => mul_nonneg (hv.1 g) (M.neg_nonneg g s)
  rcases mul_eq_zero.1 h with z | z
  · have := (sum_eq_zero_iff_of_nonneg na).1 (by rw [a, z])
    exact sum_eq_zero fun s hs => sum_eq_zero fun t _ => by rw [this s hs, zero_mul, zero_mul]
  · have := (sum_eq_zero_iff_of_nonneg nb).1 (by rw [b, z])
    exact sum_eq_zero fun s _ => sum_eq_zero fun t ht => by rw [this t ht, mul_zero, zero_mul]

/-- The difference of the pairs won is half the difference of the energies, on every blend. -/
lemma won_energy (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {v : ι → ℝ} (hv : IsBlend v) :
    2 * (B.won v - A.won v) = energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) := by
  have hprev : A.prev v = B.prev v := sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨r0, r1⟩ := B.prev_mem hv
  obtain ⟨a0, a1, a2⟩ := energy_le_rate A hv
  obtain ⟨b0, b1, b2⟩ := energy_le_rate B hv
  rw [hprev] at a1 a2
  by_cases h : 0 < B.prev v ∧ B.prev v < 1
  · obtain ⟨p0, p1⟩ := h
    have e := win_energy A B hv hprev rfl p0 p1
    have hP : B.prev v * (1 - B.prev v) ≠ 0 := (mul_pos p0 (sub_pos.2 p1)).ne'
    have eB : B.auroc v = B.won v / (B.prev v * (1 - B.prev v)) := rfl
    have eA : A.auroc v = A.won v / (B.prev v * (1 - B.prev v)) := by rw [← hprev]; rfl
    rw [eB, eA] at e
    field_simp at e; linarith
  · have z : B.pairs v = 0 := by
      rw [Model.pairs]
      rcases r0.eq_or_lt with q | q
      · rw [← q, zero_mul]
      · have : B.prev v = 1 := le_antisymm r1 (not_lt.1 fun c => h ⟨q, c⟩)
        rw [this, sub_self, mul_zero]
    have z' : A.pairs v = 0 := by rw [Model.pairs, hprev]; exact z
    rw [B.won_zero hv z, A.won_zero hv z']
    rcases mul_eq_zero.1 z with q | q <;> [rw [q] at a1 b1; rw [q] at a2 b2] <;> linarith

/-- Convexity at one visit, with the outcome rate taken into account. -/
lemma convex_visit (A : Model ι S) (B : Model ι T) (w : ι → ℝ) {r : ℕ} {C D : ℝ} (hD : -(1 / 2) ≤ D) (h : Cheap A.toScore B.toScore w r C) :
    ∃ (R : Fin r → ι → ℝ) (F : (ι → ℝ) → ℝ), ConvexOn ℝ Set.univ F ∧
      (∀ v, IsBlend v → (∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g) → F v ≤ energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) - 2 * D * A.pairs v) ∧
      (IsBlend w → energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) - C - 2 * D * A.pairs w ≤ F w) := by
  obtain ⟨R, G, -, g1, g2, g3⟩ := h
  let M := fun v : ι → ℝ => ∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β v) t
  have nH := fun v : ι → ℝ => nice_upto A.toScore.x (mix A.toScore.β v)
  have linM : ∀ (a b : ℝ) (x y : ι → ℝ), M (a • x + b • y) = a * M x + b * M y := fun a b x y => by
    simp only [M]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((Nice.const a).mul (nH x)).integrable ((Nice.const b).mul (nH y)).integrable]
    exact intervalIntegral.integral_congr fun t _ => upto_comb ..
  have eM : ∀ v, IsBlend v → M v = 1 - A.prev v := fun v hv => mean_upto A hv
  refine ⟨R, fun v => G v - 2 * D * (M v - M v * M v), ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun v hv row => ?_, fun hw => ?_⟩
  · have g := g3 x y a b ha hb hab
    simp only [smul_eq_mul]
    rw [linM]
    change G (a • x + b • y) + a * b * (M x - M y) ^ 2 ≤ _ at g
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg (by linarith : 0 ≤ 1 + 2 * D) (sq_nonneg (M x - M y)))]
  · have := g2 v hv row
    simp only [eM v hv, Model.pairs]; nlinarith
  · simp only [eM w hw, Model.pairs]; nlinarith

lemma pooled_diff {J : ℕ} (m : Fin J → ℝ) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s) (u : ι → ℝ) :
    pooled m B u - pooled m A u = (∑ j, m j ^ 2 * (B j).won u - ∑ j, m j ^ 2 * (A j).won u) / ∑ j, m j ^ 2 * (B j).pairs u := by
  have hpairs : ∀ j v, (A j).pairs v = (B j).pairs v := fun j v => by
    have : (A j).prev v = (B j).prev v := sum_congr rfl fun g _ => by rw [hAB j g]
    rw [Model.pairs, Model.pairs, this]
  simp only [pooled, hpairs]; rw [sub_div]

/-- If `B` wins by at most `D`, the numerator is not positive, also when there are no pairs at all. -/
lemma pooled_nonpos {J : ℕ} (m : Fin J → ℝ) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s) {v : ι → ℝ} (hv : IsBlend v) {D : ℝ}
    (H : 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D) :
    2 * (∑ j, m j ^ 2 * (B j).won v - ∑ j, m j ^ 2 * (A j).won v) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs v ≤ 0 := by
  have hpairs : ∀ j v, (A j).pairs v = (B j).pairs v := fun j v => by
    have : (A j).prev v = (B j).prev v := sum_congr rfl fun g _ => by rw [hAB j g]
    rw [Model.pairs, Model.pairs, this]
  have nonneg : ∀ j, 0 ≤ m j ^ 2 * (B j).pairs v := fun j => mul_nonneg (sq_nonneg _) (by obtain ⟨a, b⟩ := (B j).prev_mem hv; exact mul_nonneg a (sub_nonneg.2 b))
  rcases (sum_nonneg fun j _ => nonneg j).eq_or_lt with z | p
  · have each := (sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).1 z.symm
    have wz : ∀ j, m j ^ 2 * (B j).won v = 0 ∧ m j ^ 2 * (A j).won v = 0 := fun j => by
      rcases mul_eq_zero.1 (each j (mem_univ j)) with q | q
      · simp [q]
      · rw [(B j).won_zero hv q, (A j).won_zero hv (by rw [hpairs]; exact q)]; simp
    simp only [fun j => (wz j).1, fun j => (wz j).2, ← z]; simp
  · have := H p
    rw [pooled_diff m A B hAB, div_le_iff₀ p] at this; linarith

/-- **The hidden win over visits.** `r j` equations are spent at visit `j`, and visit `j` costs `m² / (4 (r + 1)²)`. -/
theorem pooled_bound {J : ℕ} (m : Fin J → ℝ) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (r : Fin J → ℕ) (k : ℕ) (hr : ∑ j, r j + 1 ≤ k) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w) :
    pooled m B w - pooled m A w ≤ D + (∑ j, m j ^ 2 * (1 / (4 * ((r j : ℝ) + 1) ^ 2))) / (2 * ∑ j, m j ^ 2 * (B j).pairs w) := by
  have hpairs : ∀ j v, (A j).pairs v = (B j).pairs v := fun j v => by
    have : (A j).prev v = (B j).prev v := sum_congr rfl fun g _ => by rw [hAB j g]
    rw [Model.pairs, Model.pairs, this]
  choose R F cv up dn using fun j => convex_visit (A j) (B j) w hD (equal_energy (A j).toScore (B j).toScore w hw (r j))
  let W : (ι → ℝ) → ℝ := fun v => ∑ j, m j ^ 2 * F j v
  have hW : ConvexOn ℝ Set.univ W := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [W, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := (cv j).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (m j))]
  obtain ⟨v, hv, hc, row, le⟩ := exists_sparse_rows' (J := Σ j, Fin (r j)) (fun i => R i.1 i.2) W hW w hw
  have card : (supp v).card ≤ k := hc.trans (by simpa using hr)
  have diff : ∀ u, IsBlend u → ∑ j, m j ^ 2 * (energy (B j).toScore.x (mix (B j).toScore.β u) - energy (A j).toScore.x (mix (A j).toScore.β u)) =
      2 * (∑ j, m j ^ 2 * (B j).won u - ∑ j, m j ^ 2 * (A j).won u) := fun u hu => by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← won_energy (A j) (B j) (hAB j) hu]; ring
  have upper : W v ≤ 2 * (∑ j, m j ^ 2 * (B j).won v - ∑ j, m j ^ 2 * (A j).won v) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs v := by
    rw [← diff v hv, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (up j v hv fun i => row ⟨j, i⟩) (sq_nonneg (m j))
    rw [hpairs] at this; linarith
  have lower : 2 * (∑ j, m j ^ 2 * (B j).won w - ∑ j, m j ^ 2 * (A j).won w) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs w - ∑ j, m j ^ 2 * (1 / (4 * ((r j : ℝ) + 1) ^ 2)) ≤ W w := by
    rw [← diff w hw, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (dn j hw) (sq_nonneg (m j))
    rw [hpairs] at this; linarith
  have zero : W v ≤ 0 := upper.trans (pooled_nonpos m A B hAB hv (H v hv card))
  have key := lower.trans (le.trans zero)
  rw [pooled_diff m A B hAB, div_le_iff₀ h0]
  have e : ∀ x P : ℝ, 0 < P → (D + x / (2 * P)) * P = D * P + x / 2 := fun x P hP => by field_simp
  rw [e _ _ h0]; linarith

lemma Model.pairs_ge (M : Model ι S) {v : ι → ℝ} {ρ : ℝ} (h0 : ρ ≤ M.prev v) (h1 : M.prev v ≤ 1 - ρ) : ρ * (1 - ρ) ≤ M.pairs v := by
  rw [Model.pairs]; nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

/-- **Recurrent events.** With `J` visits the hidden win is at most `J² / (8 ρ (1 - ρ) k²)`. -/
theorem visits_square {J : ℕ} (hJ : 0 < J) (m : Fin J → ℝ) (hm : ∃ j, m j ≠ 0) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D ρ : ℝ} (hD : -(1 / 2) ≤ D) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, ρ ≤ (B j).prev w ∧ (B j).prev w ≤ 1 - ρ) :
    pooled m B w - pooled m A w ≤ D + (J:ℝ) ^ 2 / (8 * (ρ * (1 - ρ)) * (k:ℝ) ^ 2) := by
  set q := ∑ j, m j ^ 2 with hq
  have q0 : 0 < q := by obtain ⟨j, hj⟩ := hm; exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by positivity⟩
  have s0 : 0 < ρ * (1 - ρ) := mul_pos ρ0 (sub_pos.2 ρ1)
  have N : ρ * (1 - ρ) * q ≤ ∑ j, m j ^ 2 * (B j).pairs w := by
    rw [hq, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((B j).pairs_ge (rate j).1 (rate j).2) (sq_nonneg _)
  have N0 := (mul_pos s0 q0).trans_le N
  have main := pooled_bound m A B hAB (fun _ => (k - 1) / J) k (by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have := Nat.mul_div_le (k - 1) J; omega) hD H w hw N0
  refine main.trans (add_le_add le_rfl ?_)
  have kJ : (k:ℝ) ≤ J * (((k - 1) / J : ℕ) + 1 : ℝ) := by
    have := Nat.lt_div_mul_add (a := k - 1) hJ
    have : k ≤ J * ((k - 1) / J + 1) := by rw [mul_add, mul_comm J]; omega
    exact_mod_cast this
  rw [← sum_mul, ← hq]
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  set y : ℝ := (((k - 1) / J : ℕ) : ℝ) + 1 with hy
  have y0 : 0 < y := by rw [hy]; positivity
  have k2 : (k:ℝ) ^ 2 ≤ (J:ℝ) ^ 2 * y ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ k0.le kJ 2
  calc q * (1 / (4 * y ^ 2)) / (2 * ∑ j, m j ^ 2 * (B j).pairs w) ≤ q * (1 / (4 * y ^ 2)) / (2 * (ρ * (1 - ρ) * q)) := by gcongr
    _ = 1 / (8 * (ρ * (1 - ρ)) * y ^ 2) := by field_simp; norm_num
    _ ≤ (J:ℝ) ^ 2 / (8 * (ρ * (1 - ρ)) * (k:ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left k2 s0.le]

/-- **Final events.** If an event ends the follow-up, the number of visits does not enter. -/
theorem visits_final {J : ℕ} (m : Fin (J + 1) → ℝ) (m0 : m 0 = 1) (mn : ∀ j, 0 ≤ m j) (A : Fin (J + 1) → Model ι S) (B : Fin (J + 1) → Model ι T)
    (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s) (k : ℕ) (hk : 2 ≤ k) {D ρ : ℝ} (hD : -(1 / 2) ≤ D) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, ρ ≤ (B j).prev w ∧ (B j).prev w ≤ 1 - ρ)
    (leave : ∀ j : Fin J, m j.succ ≤ m j.castSucc * (1 - (B j.castSucc).prev w)) :
    pooled m B w - pooled m A w ≤ D + 27 / (64 * ρ ^ 4 * (1 - ρ) * ((k:ℝ) - 1) ^ 2) := by
  have s0 : 0 < 1 - ρ := sub_pos.2 ρ1
  have small : ∀ j, m j ≤ (1 - ρ) ^ (j:ℕ) := fun j => by
    induction j using Fin.induction with
    | zero => simp [m0]
    | succ j ih =>
      refine (leave j).trans ?_
      rw [Fin.val_succ, pow_succ]
      exact mul_le_mul ih (by linarith [(rate j.castSucc).1]) (by linarith [(rate j.castSucc).2]) (by positivity)
  let q : Fin (J + 1) → ℝ := fun j => m j ^ (2 / 3 : ℝ)
  have qn : ∀ j, 0 ≤ q j := fun j => Real.rpow_nonneg (mn j) _
  have q3 : ∀ j, q j ^ 3 = m j ^ 2 := fun j => by
    simp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mn j)]; norm_num
  set Q := ∑ j, q j with hS
  have S0 : 0 < Q := sum_pos' (fun j _ => qn j) ⟨0, mem_univ _, by simp [q, m0]⟩
  have S1 : Q ≤ 3 / (2 * ρ) := by
    set t : ℝ := 1 - 2 / 3 * ρ with ht
    have t0 : 0 ≤ t := by rw [ht]; linarith
    have t1 : t < 1 := by rw [ht]; linarith
    have root : (1 - ρ) ^ (2 / 3 : ℝ) ≤ t := by
      have := rpow_one_add_le_one_add_mul_self (s := -ρ) (p := 2 / 3) (by linarith) (by norm_num) (by norm_num)
      rw [ht]; convert this using 1 <;> ring_nf
    have each : ∀ j, q j ≤ t ^ (j:ℕ) := fun j => by
      refine (Real.rpow_le_rpow (mn j) (small j) (by norm_num)).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le, mul_comm, Real.rpow_mul s0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg s0.le _) root _
    calc Q ≤ ∑ j : Fin (J + 1), t ^ (j:ℕ) := sum_le_sum fun j _ => each j
      _ = ∑ j ∈ range (J + 1), t ^ j := Fin.sum_univ_eq_sum_range (fun j => t ^ j) _
      _ ≤ (1 - t)⁻¹ := by
        have g := mul_neg_geom_sum t (J + 1)
        rw [← one_div, le_div_iff₀ (by linarith)]
        nlinarith [pow_nonneg t0 (J + 1)]
      _ = 3 / (2 * ρ) := by rw [ht]; field_simp; ring
  have two : (2:ℝ) ≤ k := by exact_mod_cast hk
  have K0 : (0:ℝ) < (k:ℝ) - 1 := by linarith
  let r : Fin (J + 1) → ℕ := fun j => ⌊((k:ℝ) - 1) * q j / Q⌋₊
  have count : ∑ j, r j + 1 ≤ k := by
    have : ((∑ j, r j : ℕ) : ℝ) ≤ (k:ℝ) - 1 := by
      push_cast
      calc ∑ j, (r j : ℝ) ≤ ∑ j, ((k:ℝ) - 1) * q j / Q := sum_le_sum fun j _ => Nat.floor_le (by have := qn j; positivity)
        _ = (k:ℝ) - 1 := by rw [← sum_div, ← mul_sum, ← hS]; field_simp
    have : ((∑ j, r j + 1 : ℕ) : ℝ) ≤ k := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have N : ρ * (1 - ρ) ≤ ∑ j, m j ^ 2 * (B j).pairs w := by
    have nn : ∀ j ∈ univ, 0 ≤ m j ^ 2 * (B j).pairs w := fun j _ => mul_nonneg (sq_nonneg _) ((mul_pos ρ0 s0).le.trans ((B j).pairs_ge (rate j).1 (rate j).2))
    refine le_trans ?_ (single_le_sum nn (mem_univ 0))
    rw [m0, one_pow, one_mul]; exact (B 0).pairs_ge (rate 0).1 (rate 0).2
  have N0 := (mul_pos ρ0 s0).trans_le N
  refine (pooled_bound m A B hAB r k count hD H w hw N0).trans (add_le_add le_rfl ?_)
  have cost : ∑ j, m j ^ 2 * (1 / (4 * ((r j : ℝ) + 1) ^ 2)) ≤ Q ^ 3 / (4 * ((k:ℝ) - 1) ^ 2) := by
    calc _ ≤ ∑ j, q j * (Q ^ 2 / (4 * ((k:ℝ) - 1) ^ 2)) := sum_le_sum fun j _ => by
          have fl : ((k:ℝ) - 1) * q j ≤ ((r j : ℝ) + 1) * Q := by
            have := (Nat.lt_floor_add_one (((k:ℝ) - 1) * q j / Q)).le
            rwa [div_le_iff₀ S0] at this
          have sq := pow_le_pow_left₀ (mul_nonneg K0.le (qn j)) fl 2
          rw [← q3 j, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left sq (qn j)]
      _ = _ := by rw [← sum_mul, ← hS]; ring
  have cube : Q ^ 3 ≤ (3 / (2 * ρ)) ^ 3 := pow_le_pow_left₀ S0.le S1 3
  calc _ ≤ (3 / (2 * ρ)) ^ 3 / (4 * ((k:ℝ) - 1) ^ 2) / (2 * (ρ * (1 - ρ))) := by gcongr; exact cost.trans (by gcongr)
    _ = _ := by field_simp; norm_num

end BlendAudit
