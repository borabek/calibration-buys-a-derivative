import BlendAudit.SquareLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# A net of the monotone functions

`3 ^ (12 m)` functions are enough to come within `5 / m` in `L²` of every monotone function from `[0, 1]` to `[0, 1]`.
An interval of length `ℓ` on which the function grows by `j` is cut in two halves while `m³ ℓ j² > 1`. This leaves `O(m)` intervals. The result is written as a word in three letters:
raise the level by `1 / m`, cut the present interval, and close it at the present level.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- The letters. -/
inductive Letter
  | up | cut | close
  deriving DecidableEq, Fintype

/-- The function of a word. The stack holds the intervals that are still open, with start and length. -/
noncomputable def decode (m : ℕ) : List Letter → List (ℝ × ℝ) → ℕ → ℝ → ℝ
  | [], _, _ => fun _ => 0
  | _ :: _, [], _ => fun _ => 0
  | .up :: w, I :: st, c => decode m w (I :: st) (c + 1)
  | .cut :: w, I :: st, c => decode m w ((I.1, I.2 / 2) :: (I.1 + I.2 / 2, I.2 / 2) :: st) c
  | .close :: w, I :: st, c => fun t => if I.1 ≤ t ∧ t < I.1 + I.2 then (c:ℝ) / m else decode m w st c t

lemma decode_empty (m : ℕ) (w : List Letter) (c : ℕ) : decode m w [] c = fun _ => 0 := by cases w <;> rfl

lemma nice_ite {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (a b : ℝ) : Nice fun t => if a ≤ t ∧ t < b then f t else g t := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨Measurable.ite (measurableSet_Ico (a := a) (b := b)) hf hg, max C D, fun t => ?_⟩
  dsimp only; split_ifs
  · exact (hC t).trans (le_max_left _ _)
  · exact (hD t).trans (le_max_right _ _)

lemma decode_nice (m : ℕ) : ∀ (w : List Letter) (st : List (ℝ × ℝ)) (c : ℕ), Nice (decode m w st c)
  | [], _, _ => Nice.const 0
  | _ :: _, [], _ => Nice.const 0
  | .up :: w, I :: st, c => decode_nice m w (I :: st) (c + 1)
  | .cut :: w, I :: st, c => decode_nice m w ((I.1, I.2 / 2) :: (I.1 + I.2 / 2, I.2 / 2) :: st) c
  | .close :: w, I :: st, c => nice_ite (Nice.const _) (decode_nice m w st c) _ _

lemma decode_ups (m : ℕ) (w : List Letter) (I : ℝ × ℝ) (st : List (ℝ × ℝ)) : ∀ n c, decode m (List.replicate n .up ++ w) (I :: st) c = decode m w (I :: st) (c + n)
  | 0, _ => rfl
  | n + 1, c => by
    change decode m (List.replicate n .up ++ w) (I :: st) (c + 1) = _
    rw [decode_ups m w I st n (c + 1)]; congr 1; ring

/-! ### The count of the intervals -/

/-- The size of an interval. -/
noncomputable def cellSize (m : ℕ) (ℓ j : ℝ) : ℝ := (m * ℓ ^ (1 / 3 : ℝ)) * j ^ (2 / 3 : ℝ)

lemma cell_cube (m : ℕ) {ℓ j : ℝ} (hℓ : 0 ≤ ℓ) (hj : 0 ≤ j) : cellSize m ℓ j ^ 3 = m ^ 3 * ℓ * j ^ 2 := by
  have a : (ℓ ^ (1 / 3 : ℝ)) ^ 3 = ℓ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ]; norm_num
  have b : (j ^ (2 / 3 : ℝ)) ^ 3 = j ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hj, ← Real.rpow_natCast]; norm_num
  unfold cellSize; rw [mul_pow, mul_pow, a, b]

lemma cell_nonneg (m : ℕ) {ℓ j : ℝ} (hℓ : 0 ≤ ℓ) (hj : 0 ≤ j) : 0 ≤ cellSize m ℓ j := by unfold cellSize; positivity

lemma cell_half (m : ℕ) {ℓ i j : ℝ} (hℓ : 0 ≤ ℓ) (hi : 0 ≤ i) (h : i ≤ j) : cellSize m (ℓ / 2) i ≤ 4 / 5 * cellSize m ℓ j := by
  have hj := hi.trans h
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (mul_nonneg (by norm_num) (cell_nonneg m hℓ hj)) ?_
  rw [mul_pow, cell_cube m (by linarith) hi, cell_cube m hℓ hj]
  have : (m:ℝ) ^ 3 * ℓ * i ^ 2 ≤ m ^ 3 * ℓ * j ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi h 2) (by positivity)
  have : 0 ≤ (m:ℝ) ^ 3 * ℓ * j ^ 2 := by positivity
  nlinarith

lemma cell_add (m : ℕ) {ℓ i j : ℝ} (hℓ : 0 ≤ ℓ) (hi : 0 ≤ i) (hj : 0 ≤ j) : cellSize m (ℓ / 2) i + cellSize m (ℓ / 2) j ≤ cellSize m ℓ (i + j) := by
  have c := (Real.concaveOn_rpow (p := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).2 (Set.mem_Ici.2 hi) (Set.mem_Ici.2 hj) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at c
  rw [← mul_add, ← mul_add, Real.mul_rpow (by norm_num) (by linarith)] at c
  have h2 : (0:ℝ) < 2 ^ (1 / 3 : ℝ) := by positivity
  have k : (1 / 2 : ℝ) ^ (2 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) / 2 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, div_eq_div_iff (by positivity) (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
  rw [k] at c
  have c' : i ^ (2 / 3 : ℝ) + j ^ (2 / 3 : ℝ) ≤ 2 ^ (1 / 3 : ℝ) * (i + j) ^ (2 / 3 : ℝ) := by linarith
  unfold cellSize
  rw [Real.div_rpow hℓ (by norm_num), ← mul_add]
  calc (m:ℝ) * (ℓ ^ (1 / 3 : ℝ) / 2 ^ (1 / 3 : ℝ)) * (i ^ (2 / 3 : ℝ) + j ^ (2 / 3 : ℝ)) ≤ (m:ℝ) * (ℓ ^ (1 / 3 : ℝ) / 2 ^ (1 / 3 : ℝ)) * (2 ^ (1 / 3 : ℝ) * (i + j) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left c' (by positivity)
    _ = _ := by field_simp

/-- A bound for the number of intervals and cuts. -/
noncomputable def nodes (x : ℝ) : ℝ := if x ≤ 1 then 1 else 10 * x - 1

lemma nodes_split {x a b : ℝ} (hx : 1 < x) (h : a + b ≤ x) (ha : a ≤ 4 / 5 * x) (hb : b ≤ 4 / 5 * x) : 1 + nodes a + nodes b ≤ nodes x := by
  unfold nodes; rw [if_neg (not_le.2 hx)]
  split_ifs <;> linarith

lemma nodes_le {x n : ℝ} (hx : x ≤ n) (hn : 1 ≤ n) : nodes x ≤ 10 * n := by unfold nodes; split_ifs <;> linarith

/-! ### The word of a monotone function -/

lemma net_step {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ} (mono : Monotone F) (F0 : ∀ t, 0 ≤ F t) : ∀ (d : ℕ) (a ℓ : ℝ) (c : ℕ), 0 ≤ ℓ → (m:ℝ) ^ 3 * ℓ * (F (a + ℓ) - F a) ^ 2 ≤ 2 ^ d → (c:ℝ) ≤ m * F a →
    ∃ (W : List Letter) (c' : ℕ) (g : ℝ → ℝ), Nice g ∧ (c':ℝ) ≤ m * F (a + ℓ) ∧ (W.length:ℝ) + c ≤ nodes (cellSize m ℓ (F (a + ℓ) - F a)) + c' ∧
      ∫ t in a..(a + ℓ), (F t - g t) ^ 2 ≤ 2 * nodes (cellSize m ℓ (F (a + ℓ) - F a)) / m ^ 3 + 2 * ℓ / m ^ 2 ∧
      ∀ w st, decode m (W ++ w) ((a, ℓ) :: st) c = fun t => if a ≤ t ∧ t < a + ℓ then g t else decode m w st c' t := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have m3 : (0:ℝ) < (m:ℝ) ^ 3 := by positivity
  -- an interval that is not cut
  have leaf : ∀ (a ℓ : ℝ) (c : ℕ), 0 ≤ ℓ → cellSize m ℓ (F (a + ℓ) - F a) ≤ 1 → (c:ℝ) ≤ m * F a →
      ∃ (W : List Letter) (c' : ℕ) (g : ℝ → ℝ), Nice g ∧ (c':ℝ) ≤ m * F (a + ℓ) ∧ (W.length:ℝ) + c ≤ nodes (cellSize m ℓ (F (a + ℓ) - F a)) + c' ∧
        ∫ t in a..(a + ℓ), (F t - g t) ^ 2 ≤ 2 * nodes (cellSize m ℓ (F (a + ℓ) - F a)) / m ^ 3 + 2 * ℓ / m ^ 2 ∧
        ∀ w st, decode m (W ++ w) ((a, ℓ) :: st) c = fun t => if a ≤ t ∧ t < a + ℓ then g t else decode m w st c' t := by
    intro a ℓ c hℓ small hc
    have j0 : 0 ≤ F (a + ℓ) - F a := sub_nonneg.2 (mono (by linarith))
    have cube := cell_cube m hℓ j0
    have c1 : (m:ℝ) ^ 3 * ℓ * (F (a + ℓ) - F a) ^ 2 ≤ 1 := by rw [← cube]; exact pow_le_one₀ (cell_nonneg m hℓ j0) small
    have fl : (⌊(m:ℝ) * F a⌋₊ : ℝ) ≤ m * F a := Nat.floor_le (mul_nonneg m0.le (F0 a))
    have fu := Nat.lt_floor_add_one ((m:ℝ) * F a)
    have cc : c ≤ ⌊(m:ℝ) * F a⌋₊ := Nat.le_floor hc
    set e := ⌊(m:ℝ) * F a⌋₊ with he
    have n1 : nodes (cellSize m ℓ (F (a + ℓ) - F a)) = 1 := by unfold nodes; rw [if_pos small]
    refine ⟨List.replicate (e - c) .up ++ [.close], e, fun _ => (e:ℝ) / m, Nice.const _, fl.trans (mul_le_mul_of_nonneg_left (mono (by linarith)) m0.le), ?_, ?_, fun w st => ?_⟩
    · rw [n1]; simp only [List.length_append, List.length_replicate, List.length_singleton]; push_cast [Nat.cast_sub cc]; linarith
    · have g1 : (e:ℝ) / m ≤ F a := by rw [div_le_iff₀ m0]; linarith
      have g2 : F a - 1 / m ≤ (e:ℝ) / m := by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ m0]; linarith
      have bd : ∀ t ∈ Set.Icc a (a + ℓ), (F t - (e:ℝ) / m) ^ 2 ≤ 2 * (F (a + ℓ) - F a) ^ 2 + 2 / m ^ 2 := fun t ht => by
        have u := mono ht.1; have v := mono ht.2
        have w : (F t - (e:ℝ) / m) ^ 2 ≤ ((F (a + ℓ) - F a) + 1 / m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have s : (2:ℝ) / m ^ 2 = 2 * (1 / m) ^ 2 := by ring
        rw [s]; nlinarith [sq_nonneg ((F (a + ℓ) - F a) - 1 / (m:ℝ))]
      have I1 : IntervalIntegrable (fun t => (F t - (e:ℝ) / m) ^ 2) volume a (a + ℓ) := by
        have m1 : Measurable fun t => (F t - (e:ℝ) / m) ^ 2 := (mono.measurable.sub_const _).pow_const 2
        refine (intervalIntegrable_const (c := 2 * (F (a + ℓ) - F a) ^ 2 + 2 / m ^ 2)).mono_fun' m1.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun t ht => ?_)
        rw [Set.uIoc_of_le (by linarith)] at ht
        beta_reduce; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bd t ⟨ht.1.le, ht.2⟩
      refine (intervalIntegral.integral_mono_on (by linarith) I1 intervalIntegrable_const bd).trans ?_
      rw [intervalIntegral.integral_const, n1, smul_eq_mul, add_sub_cancel_left, mul_add]
      have : ℓ * (2 * (F (a + ℓ) - F a) ^ 2) ≤ 2 * 1 / (m:ℝ) ^ 3 := by rw [le_div_iff₀ m3]; linarith
      have : ℓ * (2 / (m:ℝ) ^ 2) = 2 * ℓ / m ^ 2 := by ring
      linarith
    · rw [List.append_assoc, decode_ups]
      have : c + (e - c) = e := by omega
      rw [this]; rfl
  intro d
  induction d with
  | zero =>
    intro a ℓ c hℓ h hc
    refine leaf a ℓ c hℓ ?_ hc
    have j0 : 0 ≤ F (a + ℓ) - F a := sub_nonneg.2 (mono (by linarith))
    by_contra hcon
    have := one_lt_pow₀ (not_le.1 hcon) (n := 3) (by norm_num)
    rw [cell_cube m hℓ j0] at this; linarith [h, pow_zero (2:ℝ)]
  | succ d ih =>
    intro a ℓ c hℓ h hc
    by_cases small : cellSize m ℓ (F (a + ℓ) - F a) ≤ 1
    · exact leaf a ℓ c hℓ small hc
    have e1 : a + ℓ / 2 + ℓ / 2 = a + ℓ := by ring
    have i0 : 0 ≤ F (a + ℓ / 2) - F a := sub_nonneg.2 (mono (by linarith))
    have j0 : 0 ≤ F (a + ℓ) - F (a + ℓ / 2) := sub_nonneg.2 (mono (by linarith))
    rw [pow_succ (2:ℝ) d] at h
    have half : ∀ i, 0 ≤ i → i ≤ F (a + ℓ) - F a → (m:ℝ) ^ 3 * (ℓ / 2) * i ^ 2 ≤ 2 ^ d := fun i i0 hi => by
      have : (m:ℝ) ^ 3 * ℓ * i ^ 2 ≤ m ^ 3 * ℓ * (F (a + ℓ) - F a) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i0 hi 2) (by positivity)
      linarith
    obtain ⟨W₁, c₁, g₁, n₁, l₁, len₁, err₁, dec₁⟩ := ih a (ℓ / 2) c (by linarith) (half _ i0 (by linarith)) hc
    obtain ⟨W₂, c₂, g₂, n₂, l₂, len₂, err₂, dec₂⟩ := ih (a + ℓ / 2) (ℓ / 2) c₁ (by linarith) (by rw [e1]; exact half _ j0 (by linarith)) l₁
    rw [e1] at l₂ len₂ err₂ dec₂
    have N := nodes_split (not_le.1 small)
      (by have := cell_add m hℓ i0 j0; rwa [show F (a + ℓ / 2) - F a + (F (a + ℓ) - F (a + ℓ / 2)) = F (a + ℓ) - F a by ring] at this)
      (cell_half m hℓ i0 (by linarith : F (a + ℓ / 2) - F a ≤ F (a + ℓ) - F a)) (cell_half m hℓ j0 (by linarith : F (a + ℓ) - F (a + ℓ / 2) ≤ F (a + ℓ) - F a))
    refine ⟨.cut :: (W₁ ++ W₂), c₂, fun t => if a ≤ t ∧ t < a + ℓ / 2 then g₁ t else g₂ t, nice_ite n₁ n₂ _ _, l₂, ?_, ?_, fun w st => ?_⟩
    · simp only [List.length_cons, List.length_append]; push_cast; linarith
    · set g : ℝ → ℝ := fun t => if a ≤ t ∧ t < a + ℓ / 2 then g₁ t else g₂ t with hg
      have int : ∀ {h : ℝ → ℝ} {x y : ℝ}, Nice h → IntervalIntegrable (fun t => (F t - h t) ^ 2) volume x y := fun {h x y} hh => by
        obtain ⟨mh, C, hC⟩ := hh
        have m1 : Measurable fun t => (F t - h t) ^ 2 := (mono.measurable.sub mh).pow_const 2
        refine (intervalIntegrable_const (c := (F (max x y) + C) ^ 2)).mono_fun' m1.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun t ht => ?_)
        beta_reduce; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have : |F t| ≤ F (max x y) := by rw [abs_of_nonneg (F0 t)]; exact mono ht.2
        exact (abs_sub _ _).trans (add_le_add this (hC t))
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + ℓ / 2) (int (nice_ite n₁ n₂ _ _)) (int (nice_ite n₁ n₂ _ _))]
      have E1 : ∫ t in a..(a + ℓ / 2), (F t - g t) ^ 2 = ∫ t in a..(a + ℓ / 2), (F t - g₁ t) ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        have : ∀ᵐ t : ℝ, t ≠ a + ℓ / 2 := by simp [ae_iff, measure_singleton]
        filter_upwards [this] with t ht hmem
        rw [Set.uIoc_of_le (by linarith)] at hmem
        have : a ≤ t ∧ t < a + ℓ / 2 := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
        simp only [hg, if_pos this]
      have E2 : ∫ t in (a + ℓ / 2)..(a + ℓ), (F t - g t) ^ 2 = ∫ t in (a + ℓ / 2)..(a + ℓ), (F t - g₂ t) ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have : ¬ (a ≤ t ∧ t < a + ℓ / 2) := fun h => by linarith [h.2, ht.1]
        simp only [hg, if_neg this]
      rw [E1, E2]
      have : 2 * (nodes (cellSize m (ℓ / 2) (F (a + ℓ / 2) - F a)) + nodes (cellSize m (ℓ / 2) (F (a + ℓ) - F (a + ℓ / 2)))) / (m:ℝ) ^ 3 ≤ 2 * nodes (cellSize m ℓ (F (a + ℓ) - F a)) / m ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) m3.le
      have e2 : 2 * (nodes (cellSize m (ℓ / 2) (F (a + ℓ / 2) - F a)) + nodes (cellSize m (ℓ / 2) (F (a + ℓ) - F (a + ℓ / 2)))) / (m:ℝ) ^ 3 =
        2 * nodes (cellSize m (ℓ / 2) (F (a + ℓ / 2) - F a)) / (m:ℝ) ^ 3 + 2 * nodes (cellSize m (ℓ / 2) (F (a + ℓ) - F (a + ℓ / 2))) / (m:ℝ) ^ 3 := by ring
      have e3 : 2 * (ℓ / 2) / (m:ℝ) ^ 2 + 2 * (ℓ / 2) / (m:ℝ) ^ 2 = 2 * ℓ / m ^ 2 := by ring
      linarith
    · change decode m ((W₁ ++ W₂) ++ w) ((a, ℓ / 2) :: (a + ℓ / 2, ℓ / 2) :: st) c = _
      rw [List.append_assoc, dec₁, dec₂]
      funext t
      by_cases h1 : a ≤ t ∧ t < a + ℓ / 2
      · have : a ≤ t ∧ t < a + ℓ := ⟨h1.1, by linarith [h1.2]⟩
        simp only [if_pos h1, if_pos this]
      · by_cases h2 : a + ℓ / 2 ≤ t ∧ t < a + ℓ
        · have : a ≤ t ∧ t < a + ℓ := ⟨by linarith [h2.1], h2.2⟩
          simp only [if_neg h1, if_pos h2, if_pos this]
        · have : ¬ (a ≤ t ∧ t < a + ℓ) := fun h => by
            rcases lt_or_ge t (a + ℓ / 2) with k | k
            · exact h1 ⟨h.1, k⟩
            · exact h2 ⟨k, h.2⟩
          simp only [if_neg h1, if_neg h2, if_neg this]

/-- **The net.** For every `m` there are at most `3 ^ (12 m)` functions such that every monotone function into `[0, 1]` has one of them within `5 / m` in `L²` of the unit interval. -/
theorem monotone_net (m : ℕ) (hm : 1 ≤ m) : ∃ N : Finset (ℝ → ℝ), N.card ≤ 3 ^ (12 * m) ∧ (∀ f ∈ N, Nice f) ∧
    ∀ F : ℝ → ℝ, Monotone F → (∀ t, 0 ≤ F t ∧ F t ≤ 1) → ∃ f ∈ N, ∫ t in (0:ℝ)..1, (F t - f t) ^ 2 ≤ 25 / (m:ℝ) ^ 2 := by
  classical
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  refine ⟨univ.image fun W : Fin (12 * m) → Letter => decode m (List.ofFn W) [(0, 1)] 0, ?_, fun f hf => ?_, fun F mono hF => ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact le_of_eq rfl
  · obtain ⟨W, -, rfl⟩ := mem_image.1 hf; exact decode_nice _ _ _ _
  · have j0 : 0 ≤ F (0 + 1) - F 0 := sub_nonneg.2 (mono (by norm_num))
    have j1 : F (0 + 1) - F 0 ≤ 1 := by linarith [(hF (0 + 1)).2, (hF 0).1]
    have big : (m:ℝ) ^ 3 * 1 * (F (0 + 1) - F 0) ^ 2 ≤ 2 ^ (m ^ 3) := by
      have a : (m:ℝ) ^ 3 ≤ 2 ^ (m ^ 3) := by exact_mod_cast (Nat.lt_two_pow_self (n := m ^ 3)).le
      have b : (F (0 + 1) - F 0) ^ 2 ≤ 1 := pow_le_one₀ j0 j1
      have c : (0:ℝ) < (m:ℝ) ^ 3 := by positivity
      nlinarith
    obtain ⟨W, c', g, ng, lc, len, err, dec⟩ := net_step hm mono (fun t => (hF t).1) (m ^ 3) 0 1 0 zero_le_one big (by simpa using mul_nonneg m0.le (hF 0).1)
    have cm : cellSize m 1 (F (0 + 1) - F 0) ≤ m := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) m0.le ?_
      rw [cell_cube m zero_le_one j0]
      have b : (F (0 + 1) - F 0) ^ 2 ≤ 1 := pow_le_one₀ j0 j1
      have c : (0:ℝ) < (m:ℝ) ^ 3 := by positivity
      nlinarith
    have nd := nodes_le cm m1
    have c1 : (c':ℝ) ≤ m := lc.trans (by have := (hF (0 + 1)).2; nlinarith)
    have wl : W.length ≤ 12 * m := by
      have : (W.length:ℝ) ≤ 12 * m := by push_cast at len; linarith
      exact_mod_cast this
    let V : List Letter := W ++ List.replicate (12 * m - W.length) .up
    have vl : V.length = 12 * m := by simp only [V, List.length_append, List.length_replicate]; omega
    refine ⟨decode m V [(0, 1)] 0, mem_image.2 ⟨fun i => V.get (i.cast vl.symm), mem_univ _, ?_⟩, ?_⟩
    · congr 1
      refine List.ext_get (by simp [vl]) fun n h1 h2 => by simp
    · have : ∫ t in (0:ℝ)..1, (F t - decode m V [(0, 1)] 0 t) ^ 2 = ∫ t in (0:ℝ)..(0 + 1), (F t - g t) ^ 2 := by
        rw [zero_add]
        refine intervalIntegral.integral_congr_ae ?_
        have : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
        filter_upwards [this] with t ht hmem
        rw [Set.uIoc_of_le zero_le_one] at hmem
        have : (0:ℝ) ≤ t ∧ t < 0 + 1 := ⟨hmem.1.le, by rw [zero_add]; exact lt_of_le_of_ne hmem.2 ht⟩
        simp only [V, dec, if_pos this]
      rw [this]
      refine err.trans ?_
      have : 2 * nodes (cellSize m 1 (F (0 + 1) - F 0)) / (m:ℝ) ^ 3 ≤ 2 * (10 * m) / m ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e : 2 * (10 * (m:ℝ)) / m ^ 3 + 2 * 1 / m ^ 2 = 22 / m ^ 2 := by field_simp; norm_num
      have : (22:ℝ) / m ^ 2 ≤ 25 / m ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith

end BlendAudit
