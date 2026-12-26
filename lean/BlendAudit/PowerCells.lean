import BlendAudit.SpreadLaw
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Matching on cells for power kernels

A signed measure without mass and first moment on short cells has a small potential for `sign t |t| ^ γ` and a small energy for `|t| ^ (1 + γ)`. The errors on the cells telescope.
-/

open Finset

namespace BlendAudit

/-- `sign t |t| ^ γ`. For `γ = 0` this is the sign. -/
noncomputable def signPower (γ t : ℝ) : ℝ := if 0 < t then t ^ γ else if t < 0 then -(-t) ^ γ else 0

section signPower
variable {γ : ℝ}

lemma signPower_pos {t : ℝ} (h : 0 < t) : signPower γ t = t ^ γ := ite_eq_left h
lemma signPower_of_neg {t : ℝ} (h : t < 0) : signPower γ t = -(-t) ^ γ := by unfold signPower; rw [ite_eq_right (by linarith), ite_eq_left h]
lemma signPower_zero : signPower γ 0 = 0 := by simp [signPower]

lemma signPower_of_nonneg (h : 0 < γ) {t : ℝ} (ht : 0 ≤ t) : signPower γ t = t ^ γ := by
  rcases ht.eq_or_lt with rfl | c
  · rw [signPower_zero, Real.zero_rpow h.ne']
  · exact signPower_pos c

lemma signPower_neg (t : ℝ) : signPower γ (-t) = -signPower γ t := by
  rcases lt_trichotomy t 0 with c | rfl | c
  · rw [signPower_pos (by linarith), signPower_of_neg c, neg_neg]
  · simp [signPower_zero]
  · rw [signPower_of_neg (by linarith), signPower_pos c, neg_neg]

lemma signPower_mono (h : 0 ≤ γ) : Monotone (signPower γ) := fun a b ab => by
  have pos : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ signPower γ t := fun {t} ht => by
    rcases ht.eq_or_lt with rfl | c
    · rw [signPower_zero]
    · rw [signPower_pos c]; positivity
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → signPower γ a ≤ signPower γ b := fun {a b} a0 ab => by
    rcases a0.eq_or_lt with rfl | c
    · rw [signPower_zero]; exact pos ab
    · rw [signPower_pos c, signPower_pos (c.trans_le ab)]; exact Real.rpow_le_rpow c.le ab h
  rcases le_total 0 a with ha | ha
  · exact key ha ab
  · rcases le_total 0 b with hb | hb
    · have := pos (neg_nonneg.2 ha); rw [signPower_neg] at this; linarith [pos hb]
    · have := key (neg_nonneg.2 hb) (neg_le_neg ab); rw [signPower_neg, signPower_neg] at this; linarith

lemma signPower_abs (h : 0 ≤ γ) {t : ℝ} (ht : |t| ≤ 1) : |signPower γ t| ≤ 1 := by
  have a := abs_le.1 ht
  have u := signPower_mono h a.2; have l := signPower_mono h a.1
  rw [signPower_neg] at l
  have : signPower γ 1 = 1 := by rw [signPower_pos one_pos, Real.one_rpow]
  rw [this] at u l; exact abs_le.2 ⟨l, u⟩

lemma mul_signPower (h : 0 ≤ γ) (t : ℝ) : t * signPower γ t = |t| ^ (1 + γ) := by
  rcases lt_trichotomy t 0 with c | rfl | c
  · rw [signPower_of_neg c, abs_of_neg c, Real.rpow_add (by linarith), Real.rpow_one]; ring
  · simp [Real.zero_rpow (by linarith : (1:ℝ) + γ ≠ 0)]
  · rw [signPower_pos c, abs_of_pos c, Real.rpow_add c, Real.rpow_one]

lemma deriv_power (h : 0 < γ) (t : ℝ) : HasDerivAt (fun t : ℝ => |t| ^ (1 + γ)) ((1 + γ) * signPower γ t) t := by
  have a := hasDerivAt_abs_rpow t (by linarith : 1 < 1 + γ)
  have : (1 + γ) * |t| ^ (1 + γ - 2) * t = (1 + γ) * signPower γ t := by
    rw [mul_assoc]; congr 1
    rcases lt_trichotomy t 0 with c | rfl | c
    · rw [signPower_of_neg c, abs_of_neg c]
      have : (-t) ^ γ = (-t) ^ (1 + γ - 2) * (-t) := by
        nth_rw 3 [← Real.rpow_one (-t)]; rw [← Real.rpow_add (by linarith)]; congr 1; ring
      rw [this]; ring
    · simp [signPower_zero]
    · rw [signPower_pos c, abs_of_pos c]
      nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add c]; congr 1; ring
  rwa [this] at a

/-- A concave power lies below its tangents. -/
lemma power_tangent (h0 : 0 < γ) (h1 : γ < 1) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : t ^ γ ≤ a ^ γ + γ * a ^ (γ - 1) * (t - a) := by
  have q : -1 ≤ t / a - 1 := by linarith [div_nonneg ht ha.le]
  have b := rpow_one_add_le_one_add_mul_self q h0.le h1.le
  have e : 1 + (t / a - 1) = t / a := by ring
  rw [e, Real.div_rpow ht ha.le, div_le_iff₀ (Real.rpow_pos_of_pos ha γ)] at b
  refine b.trans (le_of_eq ?_)
  rw [Real.rpow_sub ha, Real.rpow_one]; field_simp

/-- The increasing function whose rise on a cell bounds the distance of `signPower` from a line. -/
noncomputable def riseOf (γ ℓ t : ℝ) : ℝ := signPower γ (max (-(2 * ℓ)) (min t (2 * ℓ))) + ℓ * γ * (max (-t) ℓ ^ (γ - 1) - max t ℓ ^ (γ - 1))

lemma riseOf_neg (h0 : 0 < γ) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : riseOf γ ℓ (-t) = -riseOf γ ℓ t := by
  have : max (-(2 * ℓ)) (min (-t) (2 * ℓ)) = -max (-(2 * ℓ)) (min t (2 * ℓ)) := by
    rcases le_total t (2 * ℓ) with a | a <;> rcases le_total (-(2 * ℓ)) t with b | b
    · rw [min_eq_left a, max_eq_right b, min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_left a, max_eq_left b, min_eq_right (by linarith), max_eq_right (by linarith), neg_neg]
    · rw [min_eq_right a, max_eq_right (by linarith : -(2 * ℓ) ≤ 2 * ℓ), min_eq_left (by linarith : -t ≤ 2 * ℓ), max_eq_left (by linarith : -t ≤ -(2 * ℓ))]
    · linarith
  unfold riseOf
  rw [this, signPower_neg, neg_neg]; ring

lemma outer_mono (h1 : γ < 1) {ℓ : ℝ} (hℓ : 0 < ℓ) {a b : ℝ} (ab : a ≤ b) : max b ℓ ^ (γ - 1) ≤ max a ℓ ^ (γ - 1) :=
  Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right hℓ) (max_le_max_right _ ab) (by linarith)

lemma riseOf_bound (h0 : 0 < γ) (h1 : γ < 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : |riseOf γ ℓ t| ≤ 3 * ℓ ^ γ := by
  have pt : ∀ t, riseOf γ ℓ t ≤ 3 * ℓ ^ γ := fun t => by
    have a : signPower γ (max (-(2 * ℓ)) (min t (2 * ℓ))) ≤ 2 * ℓ ^ γ := by
      refine (signPower_mono h0.le (max_le (by linarith) (min_le_right _ _) : _ ≤ 2 * ℓ)).trans ?_
      rw [signPower_of_nonneg h0 (by linarith), Real.mul_rpow zero_le_two hℓ.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2:ℝ) ^ γ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h1.le
        _ = 2 := Real.rpow_one 2
    have b : max (-t) ℓ ^ (γ - 1) ≤ ℓ ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos hℓ (le_max_right _ _) (by linarith)
    have c : 0 ≤ max t ℓ ^ (γ - 1) := Real.rpow_nonneg (hℓ.le.trans (le_max_right _ _)) _
    have e : ℓ * ℓ ^ (γ - 1) = ℓ ^ γ := by rw [Real.rpow_sub hℓ, Real.rpow_one]; field_simp
    have p : 0 < ℓ ^ γ := by positivity
    have d : ℓ * γ * (max (-t) ℓ ^ (γ - 1) - max t ℓ ^ (γ - 1)) ≤ ℓ * γ * ℓ ^ (γ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f : ℓ * γ * ℓ ^ (γ - 1) = γ * ℓ ^ γ := by rw [← e]; ring
    unfold riseOf; nlinarith
  rw [abs_le]
  have := pt (-t); rw [riseOf_neg h0 hℓ] at this
  exact ⟨by linarith, pt t⟩

/-- **On a short cell `signPower` is close to a line.** -/
lemma near_line (h0 : 0 < γ) (h1 : γ < 1) {ℓ : ℝ} (hℓ : 0 < ℓ) {a b : ℝ} (ab : a ≤ b) (ba : b - a ≤ ℓ) :
    ∃ c l, ∀ t, a ≤ t → t ≤ b → |signPower γ t - (c + l * t)| ≤ riseOf γ ℓ b - riseOf γ ℓ a := by
  have far : ∀ a b : ℝ, ℓ ≤ a → a ≤ b → b - a ≤ ℓ → ∃ c l, ∀ t, a ≤ t → t ≤ b → |signPower γ t - (c + l * t)| ≤ riseOf γ ℓ b - riseOf γ ℓ a := fun a b la ab ba => by
    have a0 : 0 < a := hℓ.trans_le la
    refine ⟨a ^ γ - γ * b ^ (γ - 1) * a, γ * b ^ (γ - 1), fun t at' tb => ?_⟩
    have t0 : 0 < t := a0.trans_le at'
    have u := power_tangent h0 h1 a0 t0.le
    have l := power_tangent h0 h1 t0 a0.le
    have m : b ^ (γ - 1) ≤ t ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos t0 tb (by linarith)
    have m' : b ^ (γ - 1) ≤ a ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos a0 ab (by linarith)
    have clip : signPower γ (max (-(2 * ℓ)) (min a (2 * ℓ))) ≤ signPower γ (max (-(2 * ℓ)) (min b (2 * ℓ))) := signPower_mono h0.le (max_le_max_left _ (min_le_min_right _ ab))
    have r : ℓ * γ * (a ^ (γ - 1) - b ^ (γ - 1)) ≤ riseOf γ ℓ b - riseOf γ ℓ a := by
      unfold riseOf
      rw [max_eq_left la, max_eq_left (la.trans ab), max_eq_right (by linarith : -a ≤ ℓ), max_eq_right (by linarith : -b ≤ ℓ)]; linarith
    rw [signPower_of_nonneg h0 t0.le]
    have x1 := mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 m)) (sub_nonneg.2 at')
    have x2 := mul_le_mul_of_nonneg_left (by linarith : t - a ≤ ℓ) (mul_nonneg h0.le (sub_nonneg.2 m'))
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) r
    · have := mul_nonneg (mul_nonneg hℓ.le h0.le) (sub_nonneg.2 m'); nlinarith
    · nlinarith
  by_cases p : ℓ ≤ a
  · exact far a b p ab ba
  by_cases n : b ≤ -ℓ
  · obtain ⟨c, l, h⟩ := far (-b) (-a) (by linarith) (by linarith) (by linarith)
    refine ⟨-c, l, fun t h1 h2 => ?_⟩
    have := h (-t) (by linarith) (by linarith)
    rw [signPower_neg, riseOf_neg h0 hℓ, riseOf_neg h0 hℓ] at this
    have e : signPower γ t - (-c + l * t) = -(-signPower γ t - (c + l * -t)) := by ring
    rw [e, abs_neg]; linarith
  · push Not at p n
    refine ⟨signPower γ a, 0, fun t h1' h2 => ?_⟩
    have s1 := signPower_mono h0.le h1'; have s2 := signPower_mono h0.le h2
    rw [zero_mul, add_zero, abs_of_nonneg (by linarith)]
    unfold riseOf
    rw [min_eq_left (by linarith : a ≤ 2 * ℓ), min_eq_left (by linarith : b ≤ 2 * ℓ), max_eq_right (by linarith : -(2 * ℓ) ≤ a), max_eq_right (by linarith : -(2 * ℓ) ≤ b)]
    have o1 := outer_mono h1 hℓ ab; have o2 := outer_mono h1 hℓ (neg_le_neg ab)
    have := mul_nonneg (mul_nonneg hℓ.le h0.le) (by linarith : 0 ≤ max (-b) ℓ ^ (γ - 1) - max (-a) ℓ ^ (γ - 1) + (max a ℓ ^ (γ - 1) - max b ℓ ^ (γ - 1)))
    linarith
end signPower

/-! ### Sums over cells -/

section cells
variable {S : Type*} [Fintype S] {x ν : S → ℝ} {y : ℕ → ℝ}

lemma one_cell (mono : StrictMono fun i => y i) (u : ℝ) (h : y 0 ≤ u) (n : ℕ) :
    ∑ i ∈ range (n + 1), (if u = y i then (1:ℝ) else 0) + ∑ i ∈ range n, (if y i < u ∧ u < y (i + 1) then (1:ℝ) else 0) = if u ≤ y n then 1 else 0 := by
  induction n with
  | zero => simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, add_zero]; congr 1; exact propext ⟨fun e => e.le, fun e => le_antisymm e h⟩
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun i => if y i < u ∧ u < y (i + 1) then (1:ℝ) else 0)]
    have m : y n < y (n + 1) := mono (Nat.lt_succ_self n)
    have : ∀ a b c d : ℝ, a + b + (c + d) = (a + c) + (b + d) := fun a b c d => by ring
    rw [this, ih]
    rcases le_or_gt u (y n) with a | a
    · rw [ite_eq_left a, ite_eq_right (by linarith), ite_eq_right (by intro c; linarith [c.1]), ite_eq_left (by linarith)]; ring
    · rw [ite_eq_right (not_le.2 a)]
      rcases lt_trichotomy u (y (n + 1)) with b | b | b
      · rw [ite_eq_right b.ne, ite_eq_left ⟨a, b⟩, ite_eq_left b.le]; ring
      · rw [ite_eq_left b, ite_eq_right (by intro c; linarith [c.2]), ite_eq_left b.le]; ring
      · rw [ite_eq_right b.ne', ite_eq_right (by intro c; linarith [c.2]), ite_eq_right (not_le.2 b)]; ring

/-- The part of a measure in the open cell `i`. -/
noncomputable def inCell (x : S → ℝ) (y : ℕ → ℝ) (i : ℕ) (ν : S → ℝ) (s : S) : ℝ := ν s * if y i < x s ∧ x s < y (i + 1) then 1 else 0

/-- **A sum over cells.** The measure has no mass at the cut points, and on every open cell the integral of `f` is at most `c` times the rise of `e`. -/
lemma sum_cells (mono : StrictMono fun i => y i) {n : ℕ} (hx : ∀ s, y 0 ≤ x s ∧ x s ≤ y n) (pts : ∀ i ≤ n, ∑ s, ν s * (if x s = y i then 1 else 0) = 0) (f e : ℝ → ℝ) (c : ℝ)
    (cell : ∀ i < n, |∑ s, inCell x y i ν s * f (x s)| ≤ c * (e (y (i + 1)) - e (y i))) : |∑ s, ν s * f (x s)| ≤ c * (e (y n) - e (y 0)) := by
  have split : ∑ s, ν s * f (x s) = ∑ i ∈ range (n + 1), f (y i) * ∑ s, ν s * (if x s = y i then 1 else 0) + ∑ i ∈ range n, ∑ s, inCell x y i ν s * f (x s) := by
    have a : ∀ s, ν s * f (x s) = ∑ i ∈ range (n + 1), f (y i) * (ν s * (if x s = y i then 1 else 0)) + ∑ i ∈ range n, inCell x y i ν s * f (x s) := fun s => by
      have o := one_cell mono (x s) (hx s).1 n
      rw [ite_eq_left (hx s).2] at o
      calc ν s * f (x s) = ν s * f (x s) * (∑ i ∈ range (n + 1), (if x s = y i then (1:ℝ) else 0) + ∑ i ∈ range n, (if y i < x s ∧ x s < y (i + 1) then (1:ℝ) else 0)) := by rw [o, mul_one]
        _ = _ := by
          rw [mul_add, mul_sum, mul_sum]; congr 1
          · refine sum_congr rfl fun i _ => ?_
            split_ifs with h
            · rw [h]; ring
            · ring
          · exact sum_congr rfl fun i _ => by unfold inCell; ring
    rw [sum_congr rfl fun s _ => a s, sum_add_distrib, sum_comm, sum_comm (s := univ) (t := range n)]
    congr 1; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  rw [split, sum_eq_zero (s := range (n + 1)) fun i hi => by rw [pts i (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_zero], zero_add]
  calc _ ≤ ∑ i ∈ range n, |∑ s, inCell x y i ν s * f (x s)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, c * (e (y (i + 1)) - e (y i)) := sum_le_sum fun i hi => cell i (mem_range.1 hi)
    _ = _ := by rw [← mul_sum, sum_range_sub fun i => e (y i)]

/-- What it means that a signed measure vanishes on the cells, up to second moments, and has at most the mass `M` on each. -/
structure Matched (x : S → ℝ) (y : ℕ → ℝ) (n : ℕ) (M ℓ : ℝ) (ν : S → ℝ) : Prop where
  pts : ∀ i ≤ n, ∑ s, ν s * (if x s = y i then 1 else 0) = 0
  mass : ∀ i < n, ∑ s, inCell x y i ν s = 0
  mean : ∀ i < n, ∑ s, inCell x y i ν s * x s = 0
  size : ∀ i < n, ∑ s, |inCell x y i ν s| ≤ M
  short : ∀ i < n, y (i + 1) - y i ≤ ℓ

variable {n : ℕ} {M ℓ γ : ℝ}

/-- **The potential is small.** -/
lemma Matched.potential (h : Matched x y n M ℓ ν) (mono : StrictMono fun i => y i) (hx : ∀ s, y 0 ≤ x s ∧ x s ≤ y n) (M0 : 0 ≤ M) (hℓ : 0 < ℓ) (h0 : 0 < γ) (h1 : γ < 1) (r : ℝ) :
    |∑ s, ν s * signPower γ (r - x s)| ≤ 6 * M * ℓ ^ γ := by
  refine (sum_cells mono hx h.pts (fun u => signPower γ (r - u)) (fun u => -riseOf γ ℓ (r - u)) M fun i hi => ?_).trans ?_
  · have m : y i < y (i + 1) := mono (Nat.lt_succ_self i)
    obtain ⟨c, l, hl⟩ := near_line h0 h1 hℓ (by linarith : r - y (i + 1) ≤ r - y i) (by linarith [h.short i hi])
    have z : ∑ s, inCell x y i ν s * signPower γ (r - x s) = ∑ s, inCell x y i ν s * (signPower γ (r - x s) - (c + l * (r - x s))) := by
      have : ∀ s, inCell x y i ν s * (signPower γ (r - x s) - (c + l * (r - x s))) = inCell x y i ν s * signPower γ (r - x s) - (inCell x y i ν s * (c + l * r) - l * (inCell x y i ν s * x s)) := fun s => by ring
      simp only [this, sum_sub_distrib, ← sum_mul, ← mul_sum, h.mass i hi, h.mean i hi]; ring
    rw [z]
    have d0 : 0 ≤ riseOf γ ℓ (r - y i) - riseOf γ ℓ (r - y (i + 1)) := (abs_nonneg _).trans (hl (r - y i) (by linarith) le_rfl)
    calc _ ≤ ∑ s, |inCell x y i ν s| * (riseOf γ ℓ (r - y i) - riseOf γ ℓ (r - y (i + 1))) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
          rw [abs_mul]
          by_cases c : y i < x s ∧ x s < y (i + 1)
          · exact mul_le_mul_of_nonneg_left (hl _ (by linarith [c.2]) (by linarith [c.1])) (abs_nonneg _)
          · simp [inCell, c])
      _ ≤ M * (riseOf γ ℓ (r - y i) - riseOf γ ℓ (r - y (i + 1))) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.size i hi) d0
      _ = _ := by ring
  · have a := abs_le.1 (riseOf_bound h0 h1 hℓ (r - y n)); have b := abs_le.1 (riseOf_bound h0 h1 hℓ (r - y 0))
    calc _ ≤ M * (6 * ℓ ^ γ) := mul_le_mul_of_nonneg_left (by linarith [a.1, b.2]) M0
      _ = _ := by ring

/-- **The energy is small.** -/
lemma Matched.energy (h : Matched x y n M ℓ ν) (mono : StrictMono fun i => y i) (hx : ∀ s, y 0 ≤ x s ∧ x s ≤ y n) (M0 : 0 ≤ M) (hℓ : 0 < ℓ) (h0 : 0 < γ) (h1 : γ < 1) :
    |∑ s, ν s * ∑ t, ν t * |x s - x t| ^ (1 + γ)| ≤ 12 * M ^ 2 * ℓ ^ γ * (y n - y 0) := by
  let u : ℝ → ℝ := fun r => ∑ t, ν t * |r - x t| ^ (1 + γ)
  have d : ∀ r, HasDerivAt u (∑ t, ν t * ((1 + γ) * signPower γ (r - x t))) r := fun r => by
    refine HasDerivAt.fun_sum fun t _ => HasDerivAt.const_mul _ ?_
    simpa using (deriv_power h0 (r - x t)).comp_sub_const r (x t)
  have lip : ∀ r r', |u r - u r'| ≤ 12 * M * ℓ ^ γ * |r - r'| := fun r r' => by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (fun z _ => (d z).hasDerivWithinAt) (fun z _ => ?_) convex_univ (Set.mem_univ r') (Set.mem_univ r)
    have e : ∑ t, ν t * ((1 + γ) * signPower γ (z - x t)) = (1 + γ) * ∑ t, ν t * signPower γ (z - x t) := by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    have p := h.potential mono hx M0 hℓ h0 h1 z
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 + γ)]
    have q : 0 ≤ 6 * M * ℓ ^ γ := by positivity
    nlinarith [abs_nonneg (∑ t, ν t * signPower γ (z - x t))]
  have q : 0 ≤ 12 * M * ℓ ^ γ := by positivity
  refine (sum_cells mono hx h.pts u id (M * (12 * M * ℓ ^ γ)) fun i hi => ?_).trans (le_of_eq (by simp only [id]; ring))
  have m : y i < y (i + 1) := mono (Nat.lt_succ_self i)
  have z : ∑ s, inCell x y i ν s * u (x s) = ∑ s, inCell x y i ν s * (u (x s) - u (y i)) := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.mass i hi]; ring
  rw [z]; simp only [id]
  calc _ ≤ ∑ s, |inCell x y i ν s| * (12 * M * ℓ ^ γ * (y (i + 1) - y i)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
        rw [abs_mul]
        by_cases c : y i < x s ∧ x s < y (i + 1)
        · refine mul_le_mul_of_nonneg_left ((lip _ _).trans (mul_le_mul_of_nonneg_left ?_ q)) (abs_nonneg _)
          rw [abs_of_pos (by linarith [c.1])]; linarith [c.2]
        · simp [inCell, c])
    _ ≤ M * (12 * M * ℓ ^ γ * (y (i + 1) - y i)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.size i hi) (mul_nonneg q (by linarith))
    _ = _ := by ring
end cells

end BlendAudit
