import BlendAudit.SpreadGrid
import BlendAudit.SpreadRound
import BlendAudit.BestSingle
import BlendAudit.OrderedGroups

/-!
# The spread law, upper bound

If the laws of the groups have the spread `s² = ∑ w_g ‖F_g - F_w‖²`, some blend of at most `k` groups has a law within squared distance `C min(s² / k, s / k²)` of the law of `w`. So the hidden win is at most
`(C / ρ) min(s² / k, s / k²)`.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

lemma Nice.on {f : ℝ → ℝ} (hf : Nice f) (a c : ℝ) : IntervalIntegrable f volume a c := by
  obtain ⟨hm, C, hC⟩ := hf
  exact (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => (hC t).trans (le_abs_self C))

/-- The mean is the best constant. -/
lemma mean_best {f : ℝ → ℝ} (hf : Nice f) {a c : ℝ} (ac : a < c) (z : ℝ) :
    ∫ t in a..c, (f t - (∫ u in a..c, f u) / (c - a)) * (f t - (∫ u in a..c, f u) / (c - a)) ≤ ∫ t in a..c, (f t - z) * (f t - z) := by
  set M := ∫ u in a..c, f u with hM
  have l := sub_pos.2 ac
  have e : ∀ y : ℝ, ∫ t in a..c, (f t - y) * (f t - y) = (∫ t in a..c, f t * f t) - 2 * y * M + y ^ 2 * (c - a) := fun y => by
    have : ∀ t, (f t - y) * (f t - y) = f t * f t - 2 * y * f t + y ^ 2 := fun t => by ring
    simp only [this]
    rw [intervalIntegral.integral_add (((hf.mul hf).sub ((Nice.const (2 * y)).mul hf)).on a c) ((Nice.const _).on a c), intervalIntegral.integral_sub ((hf.mul hf).on a c) (((Nice.const (2 * y)).mul hf).on a c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, e]
  have : 0 ≤ (z * (c - a) - M) ^ 2 / (c - a) := by positivity
  have q : (z * (c - a) - M) ^ 2 / (c - a) = (-(2 * z * M) + z ^ 2 * (c - a)) - (-(2 * (M / (c - a)) * M) + (M / (c - a)) ^ 2 * (c - a)) := by field_simp; ring
  linarith

/-- On a cell the difference of two laws varies by at most the two rises. -/
lemma cell_var {x b b' : S → ℝ} (hb : ∀ s, 0 ≤ b s) (hb' : ∀ s, 0 ≤ b' s) {a c : ℝ} (ac : a < c) :
    ∫ t in a..c, ((upto x b t - upto x b' t) - (∫ u in a..c, (upto x b u - upto x b' u)) / (c - a)) * ((upto x b t - upto x b' t) - (∫ u in a..c, (upto x b u - upto x b' u)) / (c - a)) ≤
      (c - a) * (lower x b c - upto x b a) ^ 2 + (c - a) * (lower x b' c - upto x b' a) ^ 2 := by
  have nd : Nice fun t => upto x b t - upto x b' t := (nice_upto _ _).sub (nice_upto _ _)
  refine (mean_best nd ac (upto x b a - upto x b' a)).trans ?_
  calc _ ≤ ∫ _t in a..c, ((lower x b c - upto x b a) ^ 2 + (lower x b' c - upto x b' a) ^ 2) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo ac.le (((nd.sub (Nice.const _)).mul (nd.sub (Nice.const _))).on a c) ((Nice.const _).on a c) fun t ht => ?_
        have h1 := upto_mono (x := x) hb ht.1.le; have h2 := upto_mono (x := x) hb' ht.1.le
        have h3 := upto_le_lower (x := x) hb ht.2; have h4 := upto_le_lower (x := x) hb' ht.2
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h3) (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h1.trans h3))), mul_nonneg (sub_nonneg.2 h4) (add_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (h2.trans h4)))]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A finite set of points as a list. -/
lemma sorted_points {P : Finset ℝ} (h01 : ∀ e ∈ P, 0 ≤ e ∧ e ≤ 1) (h0 : (0:ℝ) ∈ P) (h1 : (1:ℝ) ∈ P) :
    ∃ (n : ℕ) (p : ℕ → ℝ), n + 1 = P.card ∧ Monotone p ∧ p 0 = 0 ∧ p n = 1 ∧ (∀ i < n, p i < p (i + 1)) ∧ ∀ i < n, ∀ e ∈ P, ¬ (p i < e ∧ e < p (i + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, P.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem h0)
  let f := P.orderEmbOfFin hn
  let p : ℕ → ℝ := fun i => f ⟨min i n, by omega⟩
  have mem : ∀ i, p i ∈ P := fun i => P.orderEmbOfFin_mem hn _
  have mono : Monotone p := fun a b h => f.monotone (by rw [Fin.mk_le_mk]; omega)
  have hit : ∀ e ∈ P, ∃ j ≤ n, p j = e := fun e he => by
    have : e ∈ Set.range f := by rw [P.range_orderEmbOfFin hn]; exact he
    obtain ⟨j, rfl⟩ := this
    refine ⟨j, Nat.lt_succ_iff.1 j.2, ?_⟩
    simp only [p]; congr 1; ext; simp; omega
  refine ⟨n, p, hn.symm, mono, ?_, ?_, fun i hi => f.strictMono (by rw [Fin.mk_lt_mk]; omega), fun i hi e he h => ?_⟩
  · obtain ⟨j, -, hj⟩ := hit 0 h0
    exact le_antisymm (hj ▸ mono (Nat.zero_le j)) (h01 _ (mem 0)).1
  · obtain ⟨j, jn, hj⟩ := hit 1 h1
    exact le_antisymm (h01 _ (mem n)).2 (hj ▸ mono jn)
  · obtain ⟨j, -, rfl⟩ := hit e he
    have a : i < j := by by_contra c; exact absurd (mono (not_lt.1 c)) (not_le.2 h.1)
    have b : j < i + 1 := by by_contra c; exact absurd (mono (not_lt.1 c)) (not_le.2 h.2)
    omega

/-- The spread of the laws on `w`. -/
noncomputable def lawSpread (x : S → ℝ) (β : ι → S → ℝ) (w : ι → ℝ) : ℝ := ∑ g, w g * lawDist x (β g) (mix β w)

lemma lawSpread_nonneg (x : S → ℝ) (β : ι → S → ℝ) {w : ι → ℝ} (hw : IsBlend w) : 0 ≤ lawSpread x β w :=
  sum_nonneg fun g _ => mul_nonneg (hw.1 g) (intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _)

section laws
variable {x : S → ℝ} {β : ι → S → ℝ}

/-- The square of a sum of functions, integrated. -/
lemma square_sum {m : ℕ} (f : Fin m ⊕ ι → ℝ → ℝ) (y : ι → ℝ) (hf : ∀ g, Nice (f (.inr g))) (a c : ℝ) :
    ∑ g, ∑ h, y g * y h * ∫ t in a..c, f (.inr g) t * f (.inr h) t = ∫ t in a..c, (∑ g, y g * f (.inr g) t) * (∑ g, y g * f (.inr g) t) := by
  have e : ∀ t, (∑ g, y g * f (.inr g) t) * (∑ g, y g * f (.inr g) t) = ∑ g, ∑ h, y g * y h * (f (.inr g) t * f (.inr h) t) := fun t => by
    rw [sum_mul_sum]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  simp only [e]
  have n : ∀ g h, Nice fun t => y g * y h * (f (.inr g) t * f (.inr h) t) := fun g h => (Nice.const _).mul ((hf g).mul (hf h))
  rw [intervalIntegral.integral_finsetSum fun g _ => (Nice.sum _ fun h _ => n g h).on a c]
  refine sum_congr rfl fun g _ => ?_
  rw [intervalIntegral.integral_finsetSum fun h _ => (n g h).on a c]
  exact sum_congr rfl fun h _ => (intervalIntegral.integral_const_mul _ _).symm

/-- The distance from the common law, by the centred laws. -/
lemma dist_centred {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w) :
    lawDist x (mix β v) (mix β w) = ∫ t in (0:ℝ)..1, (∑ g, (v g - w g) * (upto x (β g) t - upto x (mix β w) t)) * ∑ g, (v g - w g) * (upto x (β g) t - upto x (mix β w) t) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : upto x (mix β v) t - upto x (mix β w) t = ∑ g, (v g - w g) * (upto x (β g) t - upto x (mix β w) t) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hv.2, hw.2]
    rw [upto_mix x β v, upto_mix x β w]; ring
  simp only [this]

/-- **Independent draws.** -/
lemma spread_draws {w : ι → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) : ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawDist x (mix β v) (mix β w) ≤ lawSpread x β w / k := by
  let f : Fin 0 ⊕ ι → ℝ → ℝ := Sum.elim (fun _ _ => 0) fun g t => upto x (β g) t - upto x (mix β w) t
  have nf : ∀ g, Nice (f (.inr g)) := fun g => (nice_upto _ _).sub (nice_upto _ _)
  obtain ⟨m, r, r1, r2⟩ := gram_vectors (fun g h => ∫ t in (0:ℝ)..1, f (.inr g) t * f (.inr h) t) (fun g h => by simp only [mul_comm]) fun y => by
    rw [square_sum f y nf]; exact intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _
  have r3 : ∀ y, ‖blendVec r y‖ ^ 2 = ∫ t in (0:ℝ)..1, (∑ g, y g * f (.inr g) t) * (∑ g, y g * f (.inr g) t) := fun y => by rw [r2, square_sum f y nf]
  have rw0 : blendVec r w = 0 := by
    have : ‖blendVec r w‖ ^ 2 = 0 := by
      rw [r3]
      have : ∀ t, ∑ g, w g * f (.inr g) t = 0 := fun t => by simp only [f, Sum.elim_inr, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]; rw [upto_mix, sub_self]
      simp [this]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  obtain ⟨v, hv, hc, h⟩ := draw_blend hw (fun v => -‖blendVec r v‖ ^ 2) (V := lawSpread x β w) (fun y t => by
    simp only [mul_neg, sum_neg_distrib]
    rw [nudge_mean hw, rw0]
    have : ∑ g, w g * ‖r g - 0‖ ^ 2 = lawSpread x β w := sum_congr rfl fun g _ => by rw [sub_zero, r1]; rfl
    rw [this]; linarith) hk
  refine ⟨v, hv, hc, ?_⟩
  have e : lawDist x (mix β v) (mix β w) = ‖blendVec r v‖ ^ 2 := by
    rw [dist_centred hv hw, r3]
    have : ∀ t, ∑ g, (v g - w g) * (upto x (β g) t - upto x (mix β w) t) = ∑ g, v g * f (.inr g) t := fun t => by
      have z : ∑ g, w g * f (.inr g) t = 0 := by simp only [f, Sum.elim_inr, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]; rw [upto_mix, sub_self]
      have : ∑ g, (v g - w g) * f (.inr g) t = ∑ g, v g * f (.inr g) t := by simp only [sub_mul, sum_sub_distrib]; rw [z, sub_zero]
      exact this
    simp only [this]
  rw [e]; simp only [rw0, norm_zero] at h
  linarith

/-- **Matched cells.** With `s` the spread and `s N ≥ 1`, at least `9296 N` groups are enough for the squared distance `536576 s / (N k)`. -/
lemma spread_cells (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (hβ : ∀ g s, 0 ≤ β g s) (β1 : ∀ g, ∑ s, β g s = 1) {w : ι → ℝ} (hw : IsBlend w) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (hs : lawSpread x β w = s ^ 2)
    {N k : ℕ} (hN : 1 ≤ s * N) (hk : 9296 * N ≤ k) : ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawDist x (mix β v) (mix β w) ≤ 536576 * s / (N * k) := by
  have N1 : (1:ℝ) ≤ N := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have N0 : (0:ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast N1
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set b' := mix β w with hb'
  have b0 : ∀ s, 0 ≤ b' s := mix_nonneg hβ hw.1
  have bs : ∑ s, b' s = 1 := by
    have := sum_mix β (fun _ => 1) w
    simpa [β1, hw.2] using this
  obtain ⟨P, Pc, P01, z0, z1, fine⟩ := fine_points hx b0 bs s0 s1 hN
  obtain ⟨n, p, nP, mono, p0, p1, inc, gap⟩ := sorted_points P01 z0 z1
  have pos : ∀ i, 0 ≤ p i := fun i => p0.ge.trans (mono (Nat.zero_le i))
  have le1 : ∀ i ≤ n, p i ≤ 1 := fun i hi => (mono hi).trans p1.le
  have ok := fun i (hi : i < n) => fine (p i) (p (i + 1)) (pos i) (inc i hi) (le1 _ hi) (gap i hi)
  let d : ι → ℝ → ℝ := fun g t => upto x (β g) t - upto x b' t
  have nd : ∀ g, Nice (d g) := fun g => (nice_upto _ _).sub (nice_upto _ _)
  let c : Fin n → ι → ℝ := fun i g => ∫ t in p i..p (i + 1), d g t
  let f : Fin n → Fin 0 ⊕ ι → ℝ → ℝ := fun i => Sum.elim (fun _ _ => 0) fun g t => d g t - c i g / (p (i + 1) - p i)
  have nf : ∀ i g, Nice (f i (.inr g)) := fun i g => (nd g).sub (Nice.const _)
  let K : ι → ι → ℝ := fun g h => ∑ i : Fin n, ∫ t in p i..p (i + 1), f i (.inr g) t * f i (.inr h) t
  have Ksum : ∀ y : ι → ℝ, ∑ g, ∑ h, y g * y h * K g h = ∑ i : Fin n, ∫ t in p i..p (i + 1), (∑ g, y g * f i (.inr g) t) * (∑ g, y g * f i (.inr g) t) := fun y => by
    have e : ∀ g h, y g * y h * K g h = ∑ i : Fin n, y g * y h * ∫ t in p i..p (i + 1), f i (.inr g) t * f i (.inr h) t := fun g h => mul_sum _ _ _
    simp only [e]
    calc _ = ∑ g, ∑ i : Fin n, ∑ h, y g * y h * ∫ t in p i..p (i + 1), f i (.inr g) t * f i (.inr h) t := sum_congr rfl fun g _ => sum_comm
      _ = ∑ i : Fin n, ∑ g, ∑ h, y g * y h * ∫ t in p i..p (i + 1), f i (.inr g) t * f i (.inr h) t := sum_comm
      _ = _ := sum_congr rfl fun i _ => square_sum (f i) y (nf i) _ _
  obtain ⟨m, r, r1, r2⟩ := gram_vectors K (fun g h => by simp only [K, mul_comm]) fun y => by
    rw [Ksum]; exact sum_nonneg fun i _ => intervalIntegral.integral_nonneg (inc i i.2).le fun t _ => mul_self_nonneg _
  -- the mean of the squared lengths
  have each : ∀ g, ‖r g‖ ^ 2 ≤ (66 * s + 64 / s * lawDist x (β g) b') / N + 1 / N ^ 2 := fun g => by
    have a := group_cells (hβ g) b0 (β1 g) mono inc p0.ge p1.le N0 s0 (fun i hi => (ok i hi).1) fun i hi => (ok i hi).2.2
    have e : ∫ t in (0:ℝ)..1, (upto x (β g) t - upto x b' t) ^ 2 = lawDist x (β g) b' := by simp only [sq]; rfl
    rw [e] at a
    have b : ∑ i ∈ range n, (p (i + 1) - p i) * (lower x b' (p (i + 1)) - upto x b' (p i)) ^ 2 ≤ 1 / (N:ℝ) ^ 2 := by
      calc _ ≤ ∑ i ∈ range n, (p (i + 1) - p i) * (1 / (N:ℝ) ^ 2) := sum_le_sum fun i hi => by
            have hi := mem_range.1 hi
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (inc i hi).le)
            have := pow_le_pow_left₀ (sub_nonneg.2 (upto_le_lower (x := x) b0 (inc i hi))) (ok i hi).2.1 2
            rwa [div_pow, one_pow] at this
        _ = 1 / (N:ℝ) ^ 2 := by rw [← sum_mul, sum_range_sub, p0, p1]; ring
    rw [r1]
    calc K g g ≤ ∑ i : Fin n, ((p (i + 1) - p i) * (lower x (β g) (p (i + 1)) - upto x (β g) (p i)) ^ 2 + (p (i + 1) - p i) * (lower x b' (p (i + 1)) - upto x b' (p i)) ^ 2) :=
          sum_le_sum fun i _ => cell_var (hβ g) b0 (inc i i.2)
      _ = ∑ i ∈ range n, (p (i + 1) - p i) * (lower x (β g) (p (i + 1)) - upto x (β g) (p i)) ^ 2 + ∑ i ∈ range n, (p (i + 1) - p i) * (lower x b' (p (i + 1)) - upto x b' (p i)) ^ 2 := by
          rw [sum_add_distrib, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      _ ≤ _ := add_le_add a b
  have trace : ∑ g, w g * ‖r g‖ ^ 2 ≤ 131 * s / N := by
    calc _ ≤ ∑ g, w g * ((66 * s + 64 / s * lawDist x (β g) b') / N + 1 / N ^ 2) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (each g) (hw.1 g)
      _ = (66 * s + 64 / s * lawSpread x β w) / N + 1 / N ^ 2 := by
          have : ∀ g, w g * ((66 * s + 64 / s * lawDist x (β g) b') / N + 1 / N ^ 2) = w g * (66 * s / N + 1 / N ^ 2) + 64 / s / N * (w g * lawDist x (β g) b') := fun g => by ring
          simp only [this, sum_add_distrib, ← sum_mul, ← mul_sum, hw.2]; rw [lawSpread]; ring
      _ = 130 * s / N + 1 / N ^ 2 := by rw [hs]; field_simp; ring
      _ ≤ _ := by
          have : 1 / (N:ℝ) ^ 2 ≤ s / N := by rw [div_le_div_iff₀ (by positivity) N0]; nlinarith
          have e : 131 * s / N = 130 * s / N + s / N := by ring
          linarith
  obtain ⟨v, hv, vk, rows, near⟩ := spread_rounds r c (k := k) (T := 131 * s / N) (by positivity) (by omega) w hw trace
  refine ⟨v, hv, vk, ?_⟩
  have rows' : ∀ i : Fin n, ∑ g, (v g - w g) * c i g = 0 := fun i => by simp only [sub_mul, sum_sub_distrib]; rw [rows i, sub_self]
  have gap' : blendVec r v - blendVec r w = blendVec r fun g => v g - w g := by simp only [blendVec, sub_smul, sum_sub_distrib]
  have key : lawDist x (mix β v) b' = ‖blendVec r v - blendVec r w‖ ^ 2 := by
    rw [gap', r2, Ksum, dist_centred hv hw]
    have cell : ∀ i : Fin n, ∫ t in p i..p (i + 1), (∑ g, (v g - w g) * f i (.inr g) t) * (∑ g, (v g - w g) * f i (.inr g) t) = ∫ t in p i..p (i + 1), (∑ g, (v g - w g) * d g t) * ∑ g, (v g - w g) * d g t := fun i => by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have : ∑ g, (v g - w g) * f i (.inr g) t = ∑ g, (v g - w g) * d g t := by
        have z : ∑ g, (v g - w g) * (c i g / (p (i + 1) - p i)) = 0 := by
          simp only [mul_div_assoc', ← sum_div]; rw [rows' i, zero_div]
        simp only [f, Sum.elim_inr, mul_sub, sum_sub_distrib]
        rw [z, sub_zero]
      simp only [this]
    simp only [cell]
    have n2 : Nice fun t => (∑ g, (v g - w g) * d g t) * ∑ g, (v g - w g) * d g t := by
      have : Nice fun t => ∑ g, (v g - w g) * d g t := Nice.sum _ fun g _ => (Nice.const _).mul (nd g)
      exact this.mul this
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ t in p i..p (i + 1), (∑ g, (v g - w g) * d g t) * ∑ g, (v g - w g) * d g t) n, intervalIntegral.sum_integral_adjacent_intervals fun i _ => n2.on _ _, p0, p1]
  rw [key]
  refine near.trans (le_of_eq ?_)
  field_simp; norm_num

/-- **The spread law for laws.** -/
theorem spread_quantise (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (hβ : ∀ g s, 0 ≤ β g s) (β1 : ∀ g, ∑ s, β g s = 1) {w : ι → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (∀ g, w g = 0 → v g = 0) ∧ lawDist x (mix β v) (mix β w) ≤ 10 ^ 10 * min (lawSpread x β w / k) (√(lawSpread x β w) / k ^ 2) := by
  classical
  -- groups without weight are left out
  let ι' := {g // w g ≠ 0}
  have ext : ∀ F : ι' → ℝ, ∑ g : ι', F g = ∑ g, if h : w g ≠ 0 then F ⟨g, h⟩ else 0 := fun F => by
    have a : ∑ g ∈ univ.filter fun g => w g ≠ 0, (if h : w g ≠ 0 then F ⟨g, h⟩ else 0) = ∑ g : ι', if h : w g.1 ≠ 0 then F ⟨g.1, h⟩ else 0 := sum_subtype _ (by simp) _
    rw [sum_filter] at a
    calc _ = ∑ g : ι', (if h : w g.1 ≠ 0 then F ⟨g.1, h⟩ else 0) := sum_congr rfl fun g _ => by rw [dif_pos g.2]
      _ = _ := a.symm
      _ = _ := sum_congr rfl fun g _ => by split_ifs <;> rfl
  let w' : ι' → ℝ := fun g => w g
  have hw' : IsBlend w' := ⟨fun g => hw.1 g, by
    rw [ext, ← hw.2]; exact sum_congr rfl fun g _ => by by_cases h : w g = 0 <;> simp [h, w']⟩
  let β' : ι' → S → ℝ := fun g => β g
  have mw : mix β' w' = mix β w := funext fun s => by
    show ∑ g : ι', _ = _
    rw [ext]; exact sum_congr rfl fun g _ => by by_cases h : w g = 0 <;> simp [h, w', β']
  have sp : lawSpread x β' w' = lawSpread x β w := by
    unfold lawSpread; rw [mw, ext]; exact sum_congr rfl fun g _ => by by_cases h : w g = 0 <;> simp [h, w', β']
  suffices H : ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawDist x (mix β' v) (mix β' w') ≤ 10 ^ 10 * min (lawSpread x β' w' / k) (√(lawSpread x β' w') / k ^ 2) by
    obtain ⟨v, hv, hc, h⟩ := H
    refine ⟨fun g => if h : w g ≠ 0 then v ⟨g, h⟩ else 0, ⟨fun g => ?_, ?_⟩, ?_, fun g hg => by simp [hg], ?_⟩
    · dsimp only; split_ifs; exacts [hv.1 _, le_rfl]
    · rw [← ext]; exact hv.2
    · refine le_trans ?_ hc
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun g hg => ?_
      have gn := (mem_filter.1 hg).2
      by_cases h : w g ≠ 0
      · simp only [h, dite_true, ne_eq, not_false_eq_true] at gn
        exact mem_map.2 ⟨⟨g, h⟩, by simpa [supp] using gn, rfl⟩
      · simp [h] at gn
    · have mv : mix β (fun g => if h : w g ≠ 0 then v ⟨g, h⟩ else 0) = mix β' v := funext fun s => by
        show _ = ∑ g : ι', _
        rw [ext]; exact sum_congr rfl fun g _ => by by_cases h : w g = 0 <;> simp [h, β']
      rw [mv, ← mw, ← sp]; exact h
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have V0 := lawSpread_nonneg x β' hw'
  set V := lawSpread x β' w' with hV
  have hβ' : ∀ (g : ι') s, 0 ≤ β' g s := fun g => hβ g
  have V1 : V ≤ 1 := by
    have b0 : ∀ s, 0 ≤ mix β' w' s := mix_nonneg hβ' hw'.1
    have bs : ∑ s, mix β' w' s = 1 := by
      have := sum_mix β' (fun _ => 1) w'
      have b1 : ∀ g, ∑ s, β' g s = 1 := fun g => β1 g
      simpa [b1, hw'.2] using this
    calc V ≤ ∑ g, w' g * 1 := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by
          calc lawDist x (β' g) (mix β' w') ≤ ∫ _t in (0:ℝ)..1, (1:ℝ) := intervalIntegral.integral_mono_on zero_le_one ((((nice_upto _ _).sub (nice_upto _ _)).mul ((nice_upto _ _).sub (nice_upto _ _))).integrable) (by simp) fun t _ => by
                have a1 := upto_nonneg (x := x) (hβ' g) t; have a2 := (upto_le (x := x) (hβ' g) t).trans (β1 g).le
                have a3 := upto_nonneg (x := x) b0 t; have a4 := (upto_le (x := x) b0 t).trans bs.le
                nlinarith
            _ = 1 := by simp) (hw'.1 g)
      _ = 1 := by simpa using hw'.2
  set s := √V with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : s ≤ 1 := Real.sqrt_le_one.2 V1
  have sV : V = s ^ 2 := (Real.sq_sqrt V0).symm
  set N := k / 9296 with hN
  have kN : (k:ℝ) < 9296 * (N + 1) := by exact_mod_cast (by omega : k < 9296 * (N + 1))
  by_cases h : 1 ≤ s * N
  · have N0 : (0:ℝ) < N := by
      rcases Nat.eq_zero_or_pos N with e | e
      · rw [e] at h; norm_num at h
      · exact_mod_cast e
    have N1 : (1:ℝ) ≤ N := by exact_mod_cast (by exact_mod_cast N0 : 0 < N)
    have sp : 0 < s := by
      by_contra c; have : s = 0 := le_antisymm (not_lt.1 c) s0
      rw [this, zero_mul] at h; norm_num at h
    obtain ⟨v, hv, hc, near⟩ := spread_cells hx hβ' (fun g => β1 g) hw' sp s1 sV h (k := k) (by omega)
    refine ⟨v, hv, hc, near.trans ?_⟩
    have a : 536576 * s / (N * k) ≤ 10 ^ 10 * (s / k ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (k:ℝ) ≤ 18592 * N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ s * k)]
    have sk : 1 ≤ s * k := by
      have : (N:ℝ) ≤ k := by exact_mod_cast (Nat.div_le_self k 9296)
      nlinarith
    have b : s / k ^ 2 ≤ V / k := by
      rw [sV, div_le_div_iff₀ (by positivity) k0]; nlinarith [mul_le_mul_of_nonneg_left sk (by positivity : 0 ≤ s * k)]
    rw [min_eq_right b]; exact a
  · push Not at h
    obtain ⟨v, hv, hc, near⟩ := spread_draws (x := x) (β := β') hw' hk
    refine ⟨v, hv, hc, near.trans ?_⟩
    rw [← hV, mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (le_mul_of_one_le_left (div_nonneg V0 k0.le) (by norm_num)) ?_
    have sk : s * k ≤ 18592 := by nlinarith
    rw [sV, mul_div_assoc', div_le_div_iff₀ k0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left sk (by positivity : 0 ≤ s * k)]

end laws

/-- **The spread law.** Let `w` be a best blend and let all outcome rates lie in `[ρ, 1 - ρ]`. If the laws of `B` have the spread `s²` on `w`, some blend of at most `k` groups loses at most `(10¹⁰ / ρ) min(s² / k, s / k²)`. -/
theorem spread_law (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ : ℝ} (ρ0 : 0 < ρ) (rate : ∀ g, ρ ≤ ∑ s, B.pos g s ∧ ∑ s, B.pos g s ≤ 1 - ρ) {w : ι → ℝ} (hw : IsBlend w)
    (H : ∀ v, IsBlend v → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (B.auroc w - A.auroc w) - (B.auroc v - A.auroc v) ≤ 10 ^ 10 / ρ * min (lawSpread B.x B.toScore.β w / k) (√(lawSpread B.x B.toScore.β w) / k ^ 2) := by
  obtain ⟨v, hv, hc, hs, near⟩ := spread_quantise (x := B.x) (β := B.toScore.β) (fun s => ⟨B.x_nonneg s, B.x_le_one s⟩) B.toScore.β_nonneg B.mass hw hk
  refine ⟨v, hv, hc, ?_⟩
  have rt : ∀ u, IsBlend u → ρ ≤ B.prev u ∧ B.prev u ≤ 1 - ρ := fun u hu => by
    constructor
    · calc ρ = ∑ g, u g * ρ := by rw [← sum_mul, hu.2, one_mul]
        _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (rate g).1 (hu.1 g)
    · calc B.prev u ≤ ∑ g, u g * (1 - ρ) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (rate g).2 (hu.1 g)
        _ = _ := by rw [← sum_mul, hu.2, one_mul]
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have rv := rt v hv; have rw' := rt w hw
  have w0 : 0 < B.prev w := by linarith
  have w1 : B.prev w < 1 := by linarith
  have id := quantisation_identity A B hAB hw w0 w1 (fun v hv _ _ => H v hv) hv hs (by linarith) (by linarith)
  have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  have low : -(1 / 2) ≤ B.auroc w - A.auroc w := by
    have we := win_energy A B hw (hprev w) rfl w0 w1
    have eA := energy_le_prod A hw; rw [hprev] at eA
    have eB := (energy_le_rate B hw).1
    have P : 0 < B.prev w * (1 - B.prev w) := mul_pos w0 (sub_pos.2 w1)
    rw [we, le_div_iff₀ (by linarith)]; linarith
  set t := B.auroc w - A.auroc w
  set L := t - (B.auroc v - A.auroc v)
  set d := lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w)
  have up : 2 * (B.prev v * (1 - B.prev v)) * L ≤ d := by
    rw [id]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * t) (sq_nonneg (B.prev v - B.prev w))]
  have L0 : 0 ≤ L := sub_nonneg.2 (H v hv)
  have P : ρ / 2 ≤ B.prev v * (1 - B.prev v) := by nlinarith [mul_nonneg (sub_nonneg.2 rv.1) (sub_nonneg.2 rv.2)]
  have main : ρ * L ≤ d := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ ρ0]
  linarith [near]

end BlendAudit
