import BlendAudit.NearUnbiasedLaws

/-!
# Blends that match evenly spaced levels

A blend `v` matches the levels `(j + θ) / k` if its distribution function rises by the same amounts as that of `w` between the places where the latter has these levels. If a level falls into a jump,
the mass at that place is thought of as spread evenly over a short arc. This file bounds the squared distance, up to a constant, of the matched blends from below, for a whole interval of shifts `θ`
at once.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- Height of a distribution function inside the jump at the value `x s`, after the share `a` of the jump. -/
noncomputable def heightIn {S : Type*} [Fintype S] (x b : S → ℝ) (s : S) (a : ℝ) : ℝ := (1 - a) * lower x b (x s) + a * upto x b (x s)

/-- The blend `v` matches the `k` evenly spaced levels with shift `θ`, up to a constant. -/
def MatchesLevels {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (w v : ι → ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  ∃ (s : Fin k → S) (a : Fin k → ℝ) (c : ℝ), ∀ j, 0 ≤ a j ∧ a j ≤ 1 ∧ heightIn x (mix β w) (s j) (a j) = (j + θ) / k ∧ heightIn x (mix β v) (s j) (a j) = (j + θ) / k + c

section places
variable {P : ℕ}

/-- Sum over the places before `s`, and up to `s`. -/
def below (b : Fin P → ℝ) (s : Fin P) : ℝ := ∑ i, if i < s then b i else 0
def through (b : Fin P → ℝ) (s : Fin P) : ℝ := ∑ i, if i ≤ s then b i else 0

lemma through_eq (b : Fin P → ℝ) (s : Fin P) : through b s = below b s + b s := by
  have : b s = ∑ i, if i = s then b i else 0 := by simp
  rw [through, below, this, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i s with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_lt.2 h.le, not_le.2 h, h.ne']

lemma below_gap (b : Fin P → ℝ) {s q : Fin P} (h : s < q) : below b q = below b s + b s + ∑ i, if s < i ∧ i < q then b i else 0 := by
  rw [← through_eq, below, through, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt i s with a | a
  · simp [a, a.trans_lt h, not_lt.2 a]
  · simp [a, not_le.2 a]

lemma gap_nonneg {ω : Fin P → ℝ} (pos : ∀ i, 0 < ω i) (s q : Fin P) : 0 ≤ ∑ i, if s < i ∧ i < q then ω i else 0 :=
  sum_nonneg fun i _ => by split_ifs; exacts [(pos i).le, le_rfl]

lemma gap_zero {ω : Fin P → ℝ} (pos : ∀ i, 0 < ω i) {s q : Fin P} (h : ∑ i, (if s < i ∧ i < q then ω i else 0) = 0) (b : Fin P → ℝ) :
    ∑ i, (if s < i ∧ i < q then b i else 0) = 0 := by
  have := (sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs; exacts [(pos i).le, le_rfl]).1 h
  refine sum_eq_zero fun i hi => ?_
  have e := this i hi
  split_ifs with c
  · rw [if_pos c] at e; exact absurd e (pos i).ne'
  · rfl

/-- The height of `b` at the place where `ω` has the level `l` does not depend on how the place is described. -/
lemma cross {ω : Fin P → ℝ} (pos : ∀ i, 0 < ω i) {s q : Fin P} {a l : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (h : below ω s + a * ω s = l) (h1 : below ω q ≤ l) (h2 : l ≤ below ω q + ω q)
    (b : Fin P → ℝ) : below b s + a * b s = below b q + (l - below ω q) / ω q * b q := by
  have ps := pos s; have pq := pos q
  rcases lt_trichotomy s q with c | rfl | c
  · have g := gap_nonneg pos s q; have e := below_gap ω c
    have : a * ω s ≤ ω s := by nlinarith
    have a' : a = 1 := by
      have : ω s ≤ a * ω s := by linarith
      nlinarith
    subst a'
    have z : ∑ i, (if s < i ∧ i < q then ω i else 0) = 0 := by linarith
    have l' : l - below ω q = 0 := by linarith
    rw [below_gap b c, gap_zero pos z b, l']; ring
  · have : (l - below ω s) / ω s = a := by rw [← h]; field_simp; ring
    rw [this]
  · have g := gap_nonneg pos q s; have e := below_gap ω c
    have : 0 ≤ a * ω s := mul_nonneg a0 ps.le
    have a' : a = 0 := by
      have : a * ω s = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right ps.ne'
    subst a'
    have z : ∑ i, (if q < i ∧ i < s then ω i else 0) = 0 := by linarith
    have l' : (l - below ω q) / ω q = 1 := by rw [div_eq_one_iff_eq pq.ne']; linarith
    rw [below_gap b c, gap_zero pos z b, l']; ring

/-! ### The squared distance as a sum over the places -/

variable {len : Fin P → ℝ}

lemma below_strict (pos : ∀ i, 0 < len i) : StrictMono (below len) := fun s q h => by
  have := below_gap len h; have := gap_nonneg pos s q; have := pos s; linarith

lemma lower_below (pos : ∀ i, 0 < len i) (b : Fin P → ℝ) (s : Fin P) : lower (below len) b (below len s) = below b s :=
  sum_congr rfl fun i _ => by simp [(below_strict pos).lt_iff_lt]

lemma upto_below (pos : ∀ i, 0 < len i) (b : Fin P → ℝ) (s : Fin P) : upto (below len) b (below len s) = through b s :=
  sum_congr rfl fun i _ => by simp [step, (below_strict pos).le_iff_le]

lemma heightIn_below (pos : ∀ i, 0 < len i) (b : Fin P → ℝ) (s : Fin P) (a : ℝ) : heightIn (below len) b s a = below b s + a * b s := by
  rw [heightIn, lower_below pos, upto_below pos, through_eq]; ring

lemma below_mem (pos : ∀ i, 0 < len i) (one : ∑ i, len i = 1) (s : Fin P) : 0 ≤ below len s ∧ below len s ≤ 1 :=
  ⟨sum_nonneg fun i _ => by split_ifs; exacts [(pos i).le, le_rfl], one ▸ sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, (pos i).le]⟩

lemma rest_len (one : ∑ i, len i = 1) (i : Fin P) : 1 - below len i = ∑ s, if i ≤ s then len s else 0 := by
  rw [← one, below, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases lt_or_ge s i with h | h
  · simp [h, not_le.2 h]
  · simp [h, not_lt.2 h]

lemma integral_upto (pos : ∀ i, 0 < len i) (one : ∑ i, len i = 1) (b : Fin P → ℝ) : ∫ t in (0:ℝ)..1, upto (below len) b t = ∑ s, len s * through b s := by
  unfold upto
  rw [intervalIntegral.integral_finsetSum fun i _ => ((Nice.const _).mul (Nice.step _)).integrable]
  simp only [intervalIntegral.integral_const_mul, integral_step (below_mem pos one _).1 (below_mem pos one _).2, rest_len one, through, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by split_ifs <;> ring

lemma integral_upto_sq (pos : ∀ i, 0 < len i) (one : ∑ i, len i = 1) (b : Fin P → ℝ) : ∫ t in (0:ℝ)..1, upto (below len) b t ^ 2 = ∑ s, len s * through b s ^ 2 := by
  have e : ∀ t, upto (below len) b t ^ 2 = ∑ i, ∑ j, b i * b j * step (below len (max i j)) t := fun t => by
    rw [sq, upto, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [(below_strict pos).monotone.map_max, ← step_mul]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => (Nice.sum _ fun j _ => (Nice.const _).mul (Nice.step _)).integrable]
  have f : ∀ i, ∫ t in (0:ℝ)..1, ∑ j, b i * b j * step (below len (max i j)) t = ∑ j, ∑ s, if i ≤ s ∧ j ≤ s then len s * (b i * b j) else 0 := fun i => by
    rw [intervalIntegral.integral_finsetSum fun j _ => ((Nice.const _).mul (Nice.step _)).integrable]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_step (below_mem pos one _).1 (below_mem pos one _).2, rest_len one, mul_sum]
    exact sum_congr rfl fun s _ => by simp only [max_le_iff]; split_ifs <;> ring
  simp only [f]
  have g : ∀ i, ∑ j, ∑ s, (if i ≤ s ∧ j ≤ s then len s * (b i * b j) else 0) = ∑ s, ∑ j, if i ≤ s ∧ j ≤ s then len s * (b i * b j) else 0 := fun i => sum_comm
  simp only [g]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sq, through, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : i ≤ s <;> by_cases h2 : j ≤ s <;> simp [h1, h2]

lemma lawVar_below (pos : ∀ i, 0 < len i) (one : ∑ i, len i = 1) (b c : Fin P → ℝ) :
    lawVar (below len) b c = (∑ s, len s * (through b s - through c s) ^ 2) - (∑ s, len s * (through b s - through c s)) ^ 2 := by
  have e : ∀ t, upto (below len) b t - upto (below len) c t = upto (below len) (fun i => b i - c i) t := fun t => by
    unfold upto; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have f : ∀ s, through (fun i => b i - c i) s = through b s - through c s := fun s => by
    unfold through; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
  unfold lawVar
  simp only [e, integral_upto pos one, integral_upto_sq pos one, f]

/-! ### The bound from a certificate -/

variable {ι : Type*} [Fintype ι]

lemma through_mix (β : ι → Fin P → ℝ) (v : ι → ℝ) (s : Fin P) : through (mix β v) s = ∑ g, v g * through (β g) s := by
  simp only [through, mix, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
lemma below_mix (β : ι → Fin P → ℝ) (v : ι → ℝ) (s : Fin P) : below (mix β v) s = ∑ g, v g * below (β g) s := by
  simp only [below, mix, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- Height of a group at the level `l`, if the level of the blend falls into the jump at `q`. -/
noncomputable def riseAt (ω b : Fin P → ℝ) (q : Fin P) (l : ℝ) : ℝ := below b q + (l - below ω q) / ω q * b q

/-- **The bound on an interval of shifts.** The levels stay in the jumps at the places `q j`. The function `e` and the multipliers `lam` give the value `γ` for every group that `v` uses, at both ends
of the interval. Then every matched blend keeps the squared distance `γ`, up to a constant. -/
theorem interval_bound (pos : ∀ i, 0 < len i) (one : ∑ i, len i = 1) (β : ι → Fin P → ℝ) (w : ι → ℝ) (full : ∀ i, 0 < mix β w i) {k : ℕ} {p r : ℝ} (hpr : p < r)
    (q : Fin k → Fin P) (hq : ∀ j, below (mix β w) (q j) ≤ (j + p) / k ∧ (j + r) / k ≤ below (mix β w) (q j) + mix β w (q j))
    (e : Fin P → ℝ) (lam : Fin k → ℝ) (he : ∑ s, len s * e s = 0) (hl : ∑ j, lam j = 0) {γ : ℝ} {v : ι → ℝ} (hv : IsBlend v)
    (hp : ∀ g, v g ≠ 0 → γ ≤ 2 * ∑ s, len s * e s * (through (β g) s - through (mix β w) s) - ∑ s, len s * e s ^ 2 + ∑ j, lam j * (riseAt (mix β w) (β g) (q j) ((j + p) / k) - (j + p) / k))
    (hr : ∀ g, v g ≠ 0 → γ ≤ 2 * ∑ s, len s * e s * (through (β g) s - through (mix β w) s) - ∑ s, len s * e s ^ 2 + ∑ j, lam j * (riseAt (mix β w) (β g) (q j) ((j + r) / k) - (j + r) / k))
    {θ : ℝ} (t0 : p ≤ θ) (t1 : θ ≤ r) (hm : MatchesLevels (below len) β w v k θ) : γ ≤ lawVar (below len) (mix β v) (mix β w) := by
  obtain ⟨s, a, c, hs⟩ := hm
  set ω := mix β w with hω
  -- the heights of `v` at the levels
  have key : ∀ j, ∑ g, v g * riseAt ω (β g) (q j) ((j + θ) / k) = (j + θ) / k + c := fun j => by
    obtain ⟨a0, a1, h1, h2⟩ := hs j
    rw [heightIn_below pos] at h1 h2
    have k0 : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le _).trans_lt j.2
    have u1 : ((j:ℝ) + p) / k ≤ (j + θ) / k := by gcongr
    have u2 : ((j:ℝ) + θ) / k ≤ (j + r) / k := by gcongr
    have := cross full a0 a1 h1 ((hq j).1.trans u1) (u2.trans (hq j).2) (mix β v)
    rw [h2, below_mix] at this
    rw [this]; unfold riseAt mix
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
  -- the certificate holds at the shift itself, for every group of `v`
  set K : ι → ℝ := fun g => 2 * ∑ s, len s * e s * (through (β g) s - through ω s) - ∑ s, len s * e s ^ 2 with hK
  have mid : ∀ g, v g ≠ 0 → γ ≤ K g + ∑ j, lam j * (riseAt ω (β g) (q j) ((j + θ) / k) - (j + θ) / k) := fun g hg => by
    have d : 0 < r - p := sub_pos.2 hpr
    have lin : ∑ j, lam j * (riseAt ω (β g) (q j) ((j + θ) / k) - (j + θ) / k) = (r - θ) / (r - p) * ∑ j, lam j * (riseAt ω (β g) (q j) ((j + p) / k) - (j + p) / k) +
        (θ - p) / (r - p) * ∑ j, lam j * (riseAt ω (β g) (q j) ((j + r) / k) - (j + r) / k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have k0 : (k:ℝ) ≠ 0 := by exact_mod_cast ((Nat.zero_le _).trans_lt j.2).ne'
      have := (full (q j)).ne'
      unfold riseAt; field_simp; ring
    have x1 := mul_le_mul_of_nonneg_left (hp g hg) (div_nonneg (sub_nonneg.2 t1) d.le)
    have x2 := mul_le_mul_of_nonneg_left (hr g hg) (div_nonneg (sub_nonneg.2 t0) d.le)
    have s1 : (r - θ) / (r - p) + (θ - p) / (r - p) = 1 := by field_simp; ring
    rw [lin]
    have : γ = (r - θ) / (r - p) * γ + (θ - p) / (r - p) * γ := by rw [← add_mul, s1, one_mul]
    have : K g = (r - θ) / (r - p) * K g + (θ - p) / (r - p) * K g := by rw [← add_mul, s1, one_mul]
    change _ ≤ _ * (K g + _) at x1 x2
    rw [mul_add] at x1 x2
    linarith
  have sum1 : γ ≤ ∑ g, v g * (K g + ∑ j, lam j * (riseAt ω (β g) (q j) ((j + θ) / k) - (j + θ) / k)) := by
    calc γ = ∑ g, v g * γ := by rw [← sum_mul, hv.2, one_mul]
      _ ≤ _ := sum_le_sum fun g _ => by
        by_cases h : v g = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (mid g h) (hv.1 g)
  have sum2 : ∑ g, v g * ∑ j, lam j * (riseAt ω (β g) (q j) ((j + θ) / k) - (j + θ) / k) = 0 := by
    calc _ = ∑ j, lam j * (∑ g, v g * riseAt ω (β g) (q j) ((j + θ) / k) - (∑ g, v g) * ((j + θ) / k)) := by
          simp only [mul_sum, sum_mul, mul_sub, sum_sub_distrib]
          congr 1 <;> · rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun g _ => by ring
      _ = ∑ j, lam j * c := sum_congr rfl fun j _ => by rw [key, hv.2]; ring
      _ = 0 := by rw [← sum_mul, hl, zero_mul]
  set d : Fin P → ℝ := fun s => through (mix β v) s - through ω s with hd
  have sum3 : ∑ g, v g * K g = 2 * ∑ s, len s * e s * d s - ∑ s, len s * e s ^ 2 := by
    have ds : ∀ s, d s = ∑ g, v g * (through (β g) s - through ω s) := fun s => by
      simp only [hd, through_mix β v, mul_sub, sum_sub_distrib, ← sum_mul, hv.2, one_mul]
    have e1 : ∑ g, v g * K g = 2 * ∑ g, v g * ∑ s, len s * e s * (through (β g) s - through ω s) - (∑ g, v g) * ∑ s, len s * e s ^ 2 := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => by simp only [hK]; ring
    rw [e1, hv.2, one_mul]
    congr 2
    simp only [ds, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun g _ => by ring
  simp only [mul_add, sum_add_distrib] at sum1
  rw [sum2, add_zero, sum3] at sum1
  rw [lawVar_below pos one]
  refine sum1.trans ?_
  set m := ∑ s, len s * d s with hm
  have sq : 0 ≤ ∑ s, len s * (d s - m - e s) ^ 2 := sum_nonneg fun s _ => mul_nonneg (pos s).le (sq_nonneg _)
  have ex : ∑ s, len s * (d s - m - e s) ^ 2 = ∑ s, len s * d s ^ 2 - 2 * m * ∑ s, len s * d s + m ^ 2 * ∑ s, len s - 2 * ∑ s, len s * e s * d s + 2 * m * ∑ s, len s * e s + ∑ s, len s * e s ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [ex, he, one, ← hm] at sq
  nlinarith

end places

end BlendAudit
