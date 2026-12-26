import Mathlib

/-!
# The game behind the loss for single points

One player names a height `u` in `[0, 1]`, the other names `k - 1` levels and may also use `0` and `1`. The payoff is the squared distance from `u` to the nearest level. Against uniform `u` every choice of levels pays at least `1 / (12 k²)`. A randomly shifted lattice pays at most `1 / (12 (k - 1)²)` against every `u`. Without levels the value is `1 / 4`.
-/

open Finset MeasureTheory intervalIntegral

namespace BlendAudit

/-- Squared distance from `u` to the nearest of `0`, `1` and the given levels. -/
noncomputable def levelPay (L : Finset ℝ) (u : ℝ) : ℝ := (insert 0 (insert 1 L)).inf' ⟨0, mem_insert_self _ _⟩ fun l => (u - l) ^ 2

lemma levelPay_le {L : Finset ℝ} {u l : ℝ} (hl : l ∈ insert 0 (insert 1 L)) : levelPay L u ≤ (u - l) ^ 2 := inf'_le _ hl

lemma levelPay_nonneg (L : Finset ℝ) (u : ℝ) : 0 ≤ levelPay L u := le_inf' _ _ fun _ _ => sq_nonneg _

lemma levelPay_cont (L : Finset ℝ) : Continuous (levelPay L) := by
  unfold levelPay
  exact Continuous.finset_inf'_apply _ fun l _ => by fun_prop

/-- The lump `(c² - (u - p)²)₊`. -/
noncomputable def lump (c p u : ℝ) : ℝ := max (c ^ 2 - (u - p) ^ 2) 0

lemma lump_cont (c p : ℝ) : Continuous (lump c p) := by unfold lump; fun_prop

lemma lump_nonneg (c p u : ℝ) : 0 ≤ lump c p u := le_max_right _ _

/-- Mass of a lump on an interval that ends at `p`. -/
lemma lump_side {c : ℝ} (c0 : 0 ≤ c) (p b : ℝ) (hb : p ≤ b) : ∫ u in p..b, lump c p u ≤ 2 / 3 * c ^ 3 := by
  have ii : ∀ x y, IntervalIntegrable (lump c p) volume x y := fun x y => (lump_cont c p).intervalIntegrable x y
  have M : ∫ u in p..b, lump c p u ≤ ∫ u in p..(max b (p + c)), lump c p u := by
    rw [← integral_add_adjacent_intervals (ii p b) (ii b (max b (p + c)))]
    exact le_add_of_nonneg_right (integral_nonneg (le_max_left _ _) fun u _ => lump_nonneg _ _ _)
  refine M.trans ?_
  rw [← integral_add_adjacent_intervals (ii p (p + c)) (ii _ _)]
  have z : ∫ u in (p + c)..(max b (p + c)), lump c p u = 0 := by
    rw [integral_congr (g := fun _ => 0) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le (le_max_right _ _)] at hu
      exact max_eq_right (by nlinarith [hu.1])
  have e : ∫ u in p..(p + c), lump c p u = ∫ u in p..(p + c), (c ^ 2 - (u - p) ^ 2) := integral_congr fun u hu => by
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact max_eq_left (by nlinarith [hu.1, hu.2])
  rw [z, e, integral_comp_sub_right (fun u => c ^ 2 - u ^ 2) p, intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const, integral_pow]
  refine le_of_eq ?_
  simp only [smul_eq_mul]; norm_num; ring

lemma lump_flip (c p u : ℝ) : lump c (-p) (-u) = lump c p u := by unfold lump; congr 2; ring

lemma lump_left {c : ℝ} (c0 : 0 ≤ c) (p a : ℝ) (ha : a ≤ p) : ∫ u in a..p, lump c p u ≤ 2 / 3 * c ^ 3 := by
  have := lump_side c0 (-p) (-a) (by linarith)
  rwa [← integral_comp_neg fun u => lump c (-p) u, integral_congr fun u _ => lump_flip c p u] at this

lemma lump_all {c : ℝ} (c0 : 0 ≤ c) (p : ℝ) : ∫ u in (0:ℝ)..1, lump c p u ≤ 4 / 3 * c ^ 3 := by
  have ii : ∀ x y, IntervalIntegrable (lump c p) volume x y := fun x y => (lump_cont c p).intervalIntegrable x y
  have big : ∫ u in (0:ℝ)..1, lump c p u ≤ ∫ u in (min 0 p)..(max 1 p), lump c p u :=
    integral_mono_interval (min_le_left _ _) zero_le_one (le_max_left _ _) (Filter.Eventually.of_forall fun u => lump_nonneg _ _ _) (ii _ _)
  rw [← integral_add_adjacent_intervals (ii (min 0 p) p) (ii p (max 1 p))] at big
  linarith [lump_left c0 p _ (min_le_right 0 p), lump_side c0 p _ (le_max_right 1 p)]

/-- **Lower bound.** Against a uniform height, `k - 1` levels pay at least `1 / (12 k²)`. -/
theorem level_game_lower (L : Finset ℝ) {k : ℕ} (hk : 1 ≤ k) (hL : L.card ≤ k - 1) : 1 / (12 * (k:ℝ) ^ 2) ≤ ∫ u in (0:ℝ)..1, levelPay L u := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set c : ℝ := 1 / (2 * k) with hc
  have c0 : 0 ≤ c := by positivity
  have pt : ∀ u, c ^ 2 - (lump c 0 u + lump c 1 u + ∑ l ∈ L, lump c l u) ≤ levelPay L u := fun u => by
    refine le_inf' _ _ fun l hl => ?_
    have s : ∀ l ∈ L, lump c l u ≤ ∑ l ∈ L, lump c l u := fun l hl => single_le_sum (fun l _ => lump_nonneg c l u) hl
    have s0 : 0 ≤ ∑ l ∈ L, lump c l u := sum_nonneg fun l _ => lump_nonneg c l u
    have b : c ^ 2 - (u - l) ^ 2 ≤ lump c l u := le_max_left _ _
    have := lump_nonneg c 0 u; have := lump_nonneg c 1 u
    rcases mem_insert.1 hl with rfl | hl
    · linarith
    rcases mem_insert.1 hl with rfl | hl
    · linarith
    · linarith [s l hl]
  have ib : ∀ p, IntervalIntegrable (lump c p) volume 0 1 := fun p => (lump_cont c p).intervalIntegrable _ _
  have isum : IntervalIntegrable (fun u => ∑ l ∈ L, lump c l u) volume 0 1 := (continuous_finsetSum _ fun l _ => lump_cont c l).intervalIntegrable _ _
  have I : ∫ u in (0:ℝ)..1, (c ^ 2 - (lump c 0 u + lump c 1 u + ∑ l ∈ L, lump c l u)) = c ^ 2 - ((∫ u in (0:ℝ)..1, lump c 0 u) + (∫ u in (0:ℝ)..1, lump c 1 u) + ∑ l ∈ L, ∫ u in (0:ℝ)..1, lump c l u) := by
    rw [intervalIntegral.integral_sub (by simp) (((ib 0).add (ib 1)).add isum), intervalIntegral.integral_add ((ib 0).add (ib 1)) isum, intervalIntegral.integral_add (ib 0) (ib 1), intervalIntegral.integral_finsetSum fun l _ => ib l]
    simp
  have m := integral_mono_on zero_le_one ((((continuous_const.sub (((lump_cont c 0).add (lump_cont c 1)).add (continuous_finsetSum L fun l _ => lump_cont c l)))).intervalIntegrable (μ := volume) 0 1)) ((levelPay_cont L).intervalIntegrable 0 1) fun u _ => pt u
  have m' := I ▸ m
  have h0 := lump_side c0 0 1 zero_le_one
  have h1 := lump_left c0 1 0 zero_le_one
  have hs : ∑ l ∈ L, ∫ u in (0:ℝ)..1, lump c l u ≤ (k - 1) * (4 / 3 * c ^ 3) := by
    refine (sum_le_card_nsmul _ _ _ fun l _ => lump_all c0 l).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((L.card : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hL
    rwa [Nat.cast_sub hk, Nat.cast_one] at this
  have fin : 1 / (12 * (k:ℝ) ^ 2) = c ^ 2 - k * (4 / 3 * c ^ 3) := by rw [hc]; field_simp; norm_num
  rw [fin]; linarith

/-- The levels `(j + θ) / m` for `j < m`. -/
noncomputable def shiftedLevels (m : ℕ) (θ : ℝ) : Finset ℝ := (range m).image fun j : ℕ => ((j:ℝ) + θ) / m

lemma shiftedLevels_card (m : ℕ) (θ : ℝ) : (shiftedLevels m θ).card ≤ m := card_image_le.trans (card_range m).le

/-- The whole lattice is no closer. -/
lemma pay_lattice {m : ℕ} (hm : 1 ≤ m) {θ u : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) : levelPay (shiftedLevels m θ) u ≤ ((m * u - θ) - round (m * u - θ)) ^ 2 / (m:ℝ) ^ 2 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set z := round (m * u - θ) with hz
  have e : ((m * u - θ) - z) ^ 2 / (m:ℝ) ^ 2 = (u - (z + θ) / m) ^ 2 := by field_simp; ring
  rw [e]
  by_cases h0 : z < 0
  · have : (z:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    have a : ((z:ℝ) + θ) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) m0.le
    exact (levelPay_le (mem_insert_self _ _)).trans (by nlinarith)
  by_cases h1 : (m:ℤ) ≤ z
  · have : (m:ℝ) ≤ z := by exact_mod_cast h1
    have a : 1 ≤ ((z:ℝ) + θ) / m := by rw [le_div_iff₀ m0]; linarith
    exact (levelPay_le (mem_insert_of_mem (mem_insert_self _ _))).trans (by nlinarith)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
    have : j < m := by omega
    refine levelPay_le (mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨j, mem_range.2 this, ?_⟩)))
    rw [hj]; simp

lemma lattice_mean (y : ℝ) : ∫ θ in (0:ℝ)..1, ((y - θ) - round (y - θ)) ^ 2 = 1 / 12 := by
  let f : ℝ → ℝ := fun x => (x - round x) ^ 2
  have per : Function.Periodic f 1 := fun x => by
    show (x + 1 - round (x + 1)) ^ 2 = _
    rw [round_add_one]; push_cast; simp only [f]; ring
  have a : ∫ θ in (0:ℝ)..1, f (y - θ) = ∫ x in (y - 1)..y, f x := by rw [integral_comp_sub_left f y]; simp
  have b := per.intervalIntegral_add_eq (y - 1) (-(1 / 2))
  have c : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), x ^ 2 := by
    refine integral_congr_ae ?_
    have : ∀ᵐ x : ℝ, x ≠ 1 / 2 := by simp [ae_iff]
    filter_upwards [this] with x hx hm
    rw [Set.uIoc_of_le (by norm_num)] at hm
    have r : round x = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      exact ⟨by linarith [hm.1], by have := lt_of_le_of_ne hm.2 hx; linarith⟩
    simp [f, r]
  show ∫ θ in (0:ℝ)..1, f (y - θ) = _
  rw [a]
  rw [show y - 1 + 1 = y by ring, show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at b
  rw [b, c, integral_pow]; norm_num

/-- **Upper bound.** The randomly shifted lattice of `m = k - 1` levels pays at most `1 / (12 m²)` at every height. The average over the shift is written with the bound on the payoff, which is what is integrated. -/
theorem level_game_upper {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : ∃ b : ℝ → ℝ, (∀ θ, 0 ≤ θ → θ < 1 → levelPay (shiftedLevels m θ) u ≤ b θ) ∧ ∫ θ in (0:ℝ)..1, b θ = 1 / (12 * (m:ℝ) ^ 2) :=
  ⟨_, fun _ t0 t1 => pay_lattice hm t0 t1 u0 u1, by rw [intervalIntegral.integral_div, lattice_mean]; ring⟩

/-- **Without levels** the largest payoff is `1 / 4`, at `u = 1 / 2`. -/
theorem level_game_one : levelPay ∅ (1 / 2) = 1 / 4 ∧ ∀ u, 0 ≤ u → u ≤ 1 → levelPay ∅ u ≤ 1 / 4 := by
  refine ⟨?_, fun u u0 u1 => ?_⟩
  · unfold levelPay; simp [inf'_insert]; norm_num
  · rcases le_total u (1 / 2) with h | h
    · exact (levelPay_le (mem_insert_self _ _)).trans (by nlinarith)
    · exact (levelPay_le (mem_insert_of_mem (mem_insert_self _ _))).trans (by nlinarith)

end BlendAudit
