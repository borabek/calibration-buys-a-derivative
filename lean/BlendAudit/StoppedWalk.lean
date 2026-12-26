import BlendAudit.LowerCalibrated

/-!
# A random walk that is stopped at a random time

The walk starts at `x` in `{0, …, n}`, is stopped at `0` and `n`, and otherwise at a random time. The law `p` of its place at the end solves `p - T Δp = δ_x`. If `v` is a blend of starting places,
`b` its distribution function and `u` the one of the places at the end, then

  `∑ (b² - u²) = ∑ (b - u)² + 2 T ∑ p²`.
-/

open Finset

namespace BlendAudit

/-! ### The solution for one starting place -/

/-- `walkRun c j = sinh (j θ) / sinh θ` with `c = 2 cosh θ`. -/
def walkRun (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => c * walkRun c (j + 1) - walkRun c j

lemma walkRun_step (c : ℝ) (j : ℕ) : walkRun c (j + 2) = c * walkRun c (j + 1) - walkRun c j := rfl

lemma walkRun_grow {c : ℝ} (hc : 2 ≤ c) (j : ℕ) : 0 ≤ walkRun c j ∧ walkRun c j + 1 ≤ walkRun c (j + 1) := by
  induction j with
  | zero => simp [walkRun]
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by linarith, ?_⟩
    rw [walkRun_step]; nlinarith

lemma walkRun_pos {c : ℝ} (hc : 2 ≤ c) {j : ℕ} (hj : 1 ≤ j) : 0 < walkRun c j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  linarith [(walkRun_grow hc i).1, (walkRun_grow hc i).2]

/-- Normalisation of the solution. -/
noncomputable def wron (c : ℝ) (n x : ℕ) : ℝ := walkRun c (x + 1) * walkRun c (n - x) - walkRun c x * walkRun c (n - x - 1)

lemma wron_pos {c : ℝ} (hc : 2 ≤ c) {n x : ℕ} (hx : x < n) : 0 < wron c n x := by
  obtain ⟨m, hm⟩ : ∃ m, n - x = m + 1 := ⟨n - x - 1, by omega⟩
  have a := walkRun_grow hc x
  have b := walkRun_grow hc m
  rw [wron, hm, Nat.add_sub_cancel]
  nlinarith [mul_nonneg a.1 b.1]

/-- The law of the walk from `x` at the places `1, …, n - 1`. -/
noncomputable def walkStay (T : ℝ) (n x j : ℕ) : ℝ := walkRun (2 + 1 / T) (min j x) * walkRun (2 + 1 / T) (n - max j x) / (T * wron (2 + 1 / T) n x)

section stays
variable {T : ℝ} {n x : ℕ}

lemma two_le (hT : 0 < T) : 2 ≤ 2 + 1 / T := by have := one_div_pos.2 hT; linarith

lemma walkStay_nonneg (hT : 0 < T) (hx : x < n) (j : ℕ) : 0 ≤ walkStay T n x j :=
  div_nonneg (mul_nonneg (walkRun_grow (two_le hT) _).1 (walkRun_grow (two_le hT) _).1) (mul_nonneg hT.le (wron_pos (two_le hT) hx).le)

lemma walkStay_zero : walkStay T n x 0 = 0 := by simp [walkStay, walkRun]
lemma walkStay_end : walkStay T n x n = 0 := by
  have : n - max n x = 0 := by omega
  simp [walkStay, walkRun, this]

/-- The equation `p - T Δp = δ_x`. -/
lemma walkStay_eq (hT : 0 < T) (hx : x < n) (j : ℕ) (hj : j + 1 < n) :
    walkStay T n x (j + 1) - T * (walkStay T n x (j + 2) - 2 * walkStay T n x (j + 1) + walkStay T n x j) = if j + 1 = x then 1 else 0 := by
  have W := (wron_pos (two_le hT) hx).ne'
  have hT' := hT.ne'
  rcases lt_trichotomy (j + 1) x with h | h | h
  · rw [if_neg h.ne]
    simp only [walkStay, min_eq_left h.le, max_eq_right h.le, min_eq_left (show j + 2 ≤ x by omega), max_eq_right (show j + 2 ≤ x by omega), min_eq_left (show j ≤ x by omega), max_eq_right (show j ≤ x by omega), walkRun_step]
    field_simp; ring
  · subst h
    rw [if_pos rfl]
    obtain ⟨m, hm⟩ : ∃ m, n - (j + 1) = m + 1 := ⟨n - (j + 1) - 1, by omega⟩
    have e1 : n - (j + 2) = m := by omega
    have : wron (2 + 1 / T) n (j + 1) = walkRun (2 + 1 / T) (j + 2) * walkRun (2 + 1 / T) (m + 1) - walkRun (2 + 1 / T) (j + 1) * walkRun (2 + 1 / T) m := by
      rw [wron, hm, Nat.add_sub_cancel]
    simp only [walkStay, min_self, max_self, min_eq_right (show j + 1 ≤ j + 2 by omega), max_eq_left (show j + 1 ≤ j + 2 by omega), min_eq_left (show j ≤ j + 1 by omega), max_eq_right (show j ≤ j + 1 by omega), hm, e1]
    rw [this] at W ⊢
    have num : walkRun (2 + 1 / T) (j + 1) * walkRun (2 + 1 / T) (m + 1) - T * (walkRun (2 + 1 / T) (j + 1) * walkRun (2 + 1 / T) m - 2 * (walkRun (2 + 1 / T) (j + 1) * walkRun (2 + 1 / T) (m + 1)) + walkRun (2 + 1 / T) j * walkRun (2 + 1 / T) (m + 1))
        = T * (walkRun (2 + 1 / T) (j + 2) * walkRun (2 + 1 / T) (m + 1) - walkRun (2 + 1 / T) (j + 1) * walkRun (2 + 1 / T) m) := by
      rw [walkRun_step]
      have : T * (1 / T) = 1 := mul_one_div_cancel hT'
      linear_combination (-(walkRun (2 + 1 / T) (j + 1) * walkRun (2 + 1 / T) (m + 1))) * this
    refine Eq.trans ?_ (div_self (mul_ne_zero hT' W))
    rw [← num]
    ring
  · rw [if_neg h.ne']
    obtain ⟨m, hm⟩ : ∃ m, n = j + m + 2 := ⟨n - j - 2, by omega⟩
    simp only [walkStay, min_eq_right h.le, max_eq_left h.le, min_eq_right (show x ≤ j + 2 by omega), max_eq_left (show x ≤ j + 2 by omega), min_eq_right (show x ≤ j by omega), max_eq_left (show x ≤ j by omega)]
    rw [show n - (j + 1) = m + 1 by omega, show n - (j + 2) = m by omega, show n - j = m + 2 by omega, walkRun_step]
    field_simp; ring

end stays

/-! ### Sums over the places -/

section sums
variable {T : ℝ} {n : ℕ} {p v : ℕ → ℝ}

/-- `p` is the law at the end for the law `v` of starting places. -/
structure Stops (T : ℝ) (n : ℕ) (v p : ℕ → ℝ) : Prop where
  zero : p 0 = 0
  last : p n = 0
  eq : ∀ j, j + 1 < n → p (j + 1) - T * (p (j + 2) - 2 * p (j + 1) + p j) = v (j + 1)

/-- Distribution function of the starting place. -/
def startCdf (v : ℕ → ℝ) (l : ℕ) : ℝ := ∑ j ∈ range l, v (j + 1)
/-- Distribution function of the place at the end. -/
def endCdf (T : ℝ) (p : ℕ → ℝ) (l : ℕ) : ℝ := T * p 1 + ∑ j ∈ range l, p (j + 1)

lemma Stops.gap (h : Stops T n v p) {l : ℕ} (hl : l < n) : startCdf v l - endCdf T p l = T * (p l - p (l + 1)) := by
  induction l with
  | zero => simp [startCdf, endCdf, h.zero]
  | succ l ih =>
    have a := ih (by omega)
    have b := h.eq l hl
    simp only [startCdf, endCdf, sum_range_succ] at a ⊢
    rw [← b]; linarith

/-- Summation by parts for the walk. -/
lemma Stops.parts (h : Stops T n v p) (f : ℕ → ℝ) (hn : 1 ≤ n) :
    ∑ j ∈ range (n - 1), v (j + 1) * f (j + 1) = ∑ j ∈ range (n - 1), p (j + 1) * (f (j + 1) - T * (f (j + 2) - 2 * f (j + 1) + f j)) + T * (p 1 * f 0 + p (n - 1) * f n) := by
  have key : ∀ N, N + 1 ≤ n → ∑ j ∈ range N, v (j + 1) * f (j + 1) = ∑ j ∈ range N, p (j + 1) * (f (j + 1) - T * (f (j + 2) - 2 * f (j + 1) + f j)) + T * (p 1 * f 0 + p N * f (N + 1) - p (N + 1) * f N) := fun N => by
    induction N with
    | zero => intro _; simp [h.zero]
    | succ N ih =>
      intro hN
      rw [sum_range_succ, sum_range_succ, ih (by omega), ← h.eq N (by omega)]; ring
  have := key (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, h.last] at this
  rw [this]; ring

lemma Stops.squares (h : Stops T n v p) : ∑ l ∈ range n, endCdf T p l * (p l - p (l + 1)) = ∑ l ∈ range n, p l ^ 2 := by
  rcases n with _ | n
  · simp
  have key : ∀ N, ∑ l ∈ range (N + 1), endCdf T p l * (p l - p (l + 1)) = ∑ l ∈ range (N + 1), p l ^ 2 - endCdf T p N * p (N + 1) := fun N => by
    induction N with
    | zero => simp [h.zero]
    | succ N ih =>
      rw [sum_range_succ, ih, sum_range_succ _ (N + 1)]
      have : endCdf T p (N + 1) = endCdf T p N + p (N + 1) := by simp only [endCdf, sum_range_succ]; ring
      rw [this]; ring
  rw [key n, h.last]; ring

/-- **The identity.** -/
theorem Stops.energy (h : Stops T n v p) :
    ∑ l ∈ range n, (startCdf v l ^ 2 - endCdf T p l ^ 2) = ∑ l ∈ range n, (startCdf v l - endCdf T p l) ^ 2 + 2 * T * ∑ l ∈ range n, p l ^ 2 := by
  rw [← h.squares, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have := h.gap (mem_range.1 hl)
  linear_combination (2 * endCdf T p l) * this

lemma Stops.level (h : Stops T n v p) : ∑ l ∈ range n, startCdf v l = ∑ l ∈ range n, endCdf T p l := by
  have : ∑ l ∈ range n, (startCdf v l - endCdf T p l) = 0 := by
    rw [sum_congr rfl fun l hl => h.gap (mem_range.1 hl), ← mul_sum, sum_range_sub', h.zero, h.last]; ring
  rw [sum_sub_distrib] at this; linarith

/-- The energy from the overlap of the two laws. -/
lemma Stops.overlap (h : Stops T n v p) (hn : 1 ≤ n) :
    ∑ l ∈ range n, (startCdf v l ^ 2 - endCdf T p l ^ 2) = T * ∑ j ∈ range (n - 1), p (j + 1) * (p (j + 1) + v (j + 1)) := by
  have sq : ∑ l ∈ range n, p l ^ 2 = ∑ j ∈ range (n - 1), p (j + 1) ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [sum_range_succ', h.zero]; simp
  have dp : ∑ l ∈ range n, (p l - p (l + 1)) ^ 2 = -∑ j ∈ range (n - 1), p (j + 1) * (p (j + 2) - 2 * p (j + 1) + p j) := by
    have key : ∀ N, ∑ l ∈ range (N + 1), (p l - p (l + 1)) ^ 2 = -∑ j ∈ range N, p (j + 1) * (p (j + 2) - 2 * p (j + 1) + p j) + p (N + 1) * (p (N + 1) - p N) := fun N => by
      induction N with
      | zero => simp [h.zero]; ring
      | succ N ih => rw [sum_range_succ, ih, sum_range_succ _ N]; ring
    have := key (n - 1)
    rw [show n - 1 + 1 = n by omega, h.last] at this
    rw [this]; ring
  rw [h.energy, sum_congr rfl fun l hl => by rw [h.gap (mem_range.1 hl), mul_pow], ← mul_sum, sq, dp]
  have : ∀ j ∈ range (n - 1), p (j + 1) * (p (j + 1) + v (j + 1)) = 2 * p (j + 1) ^ 2 - T * (p (j + 1) * (p (j + 2) - 2 * p (j + 1) + p j)) := fun j hj => by
    rw [← h.eq j (by have := mem_range.1 hj; omega)]; ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring

/-- All mass is counted. -/
lemma Stops.total (h : Stops T n v p) (hn : 1 ≤ n) : ∑ j ∈ range (n - 1), p (j + 1) + T * (p 1 + p (n - 1)) = ∑ j ∈ range (n - 1), v (j + 1) := by
  have := h.parts (fun _ => 1) hn
  simp only [mul_one] at this
  rw [this]; congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The law at the end is at most the largest starting weight. -/
lemma Stops.le_max (h : Stops T n v p) (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j, v j ≤ M) : ∀ j ≤ n, p j ≤ M := by
  obtain ⟨i, hi, top⟩ := exists_max_image (range (n + 1)) p ⟨0, by simp⟩
  have hin := mem_range.1 hi
  suffices p i ≤ M from fun j hj => (top j (mem_range.2 (by omega))).trans this
  rcases i with _ | i
  · rw [h.zero]; exact hM
  rcases (show i + 1 ≤ n by omega).eq_or_lt with e | e
  · rw [e, h.last]; exact hM
  have := h.eq i e
  have a := top (i + 2) (mem_range.2 (by omega))
  have b := top i (mem_range.2 (by omega))
  nlinarith [hv (i + 1)]

end sums

end BlendAudit
