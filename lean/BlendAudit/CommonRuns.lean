import BlendAudit.FittedPoints

/-!
# Runs between used points

Points at equal distances on a circle, on the integers with period `n`. A blend uses at most `k` of them. Between two used points the difference of the distribution functions falls in steps of one. This
gives an exact formula for the squared distance, and a small distance forces nearly even runs and weights.
-/

open Finset

namespace BlendAudit
namespace Common

/-! ### Periodic sequences -/

section extend
variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The sequence with `k` members on each turn of length `n` that starts with `e`. -/
def turn {k : ℕ} (hk : 0 < k) (n : α) (e : Fin k → α) (j : ℤ) : α :=
  ((j / k : ℤ) : α) * n + e ⟨(j % k).toNat, by have := Int.emod_nonneg j (by omega : (k:ℤ) ≠ 0); have := Int.emod_lt_of_pos j (by omega : (0:ℤ) < k); omega⟩

lemma turn_add {k : ℕ} (hk : 0 < k) (n : α) (e : Fin k → α) (j : ℤ) : turn hk n e (j + k) = turn hk n e j + n := by
  unfold turn
  have h1 : (j + k) / (k:ℤ) = j / k + 1 := by rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
  simp only [h1, Int.add_emod_right]; push_cast; rw [add_mul, one_mul]; abel

lemma turn_fin {k : ℕ} (hk : 0 < k) (n : α) (e : Fin k → α) (j : Fin k) : turn hk n e ((j:ℕ):ℤ) = e j := by
  have := j.2
  unfold turn
  have h1 : ((j:ℕ):ℤ) / (k:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h2 : ((j:ℕ):ℤ) % (k:ℤ) = (j:ℕ) := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [h1, h2]; simp

lemma turn_mono {k : ℕ} (hk : 0 < k) {n : α} {e : Fin k → α} (he : StrictMono e) (hn : ∀ i j, e i < e j + n) : StrictMono (turn hk n e) := by
  refine strictMono_int_of_lt_succ fun j => ?_
  have k0 : (k:ℤ) ≠ 0 := by omega
  have p0 := Int.emod_nonneg j k0
  have p1 := Int.emod_lt_of_pos j (by omega : (0:ℤ) < k)
  have dm := Int.emod_add_mul_ediv j k
  unfold turn
  by_cases c : j % k + 1 < k
  · have h : (j + 1) / (k:ℤ) = j / k ∧ (j + 1) % (k:ℤ) = j % k + 1 := by
      rw [Int.ediv_emod_unique (by omega)]; refine ⟨by linarith, by omega, c⟩
    simp only [h.1, h.2]
    refine add_lt_add_of_le_of_lt le_rfl (he ?_)
    rw [Fin.lt_def]; show (j % k).toNat < (j % k + 1).toNat; omega
  · have h : (j + 1) / (k:ℤ) = j / k + 1 ∧ (j + 1) % (k:ℤ) = 0 := by
      rw [Int.ediv_emod_unique (by omega)]; refine ⟨?_, by omega, by omega⟩
      have : j % k = k - 1 := by omega
      rw [mul_add]; linarith
    simp only [h.1, h.2]
    push_cast; rw [add_mul, one_mul, add_assoc]
    refine add_lt_add_of_le_of_lt le_rfl ?_
    rw [add_comm]; exact hn _ _

end extend

/-! ### A blend on the integers -/

/-- `u` are the weights of the points, times `n`, and `G` counts them. `g` runs through `k` points on each turn, among them all points with a weight. -/
structure Blend (k n : ℕ) (u G : ℤ → ℝ) (g : ℤ → ℤ) : Prop where
  pos : ∀ p, 0 ≤ u p
  step : ∀ p, G (p + 1) = G p + u p
  period : ∀ p, G (p + n) = G p + n
  mono : StrictMono g
  turn : ∀ j, g (j + k) = g j + n
  used : ∀ p, u p ≠ 0 → ∃ j, g j = p

/-- The length of a run. -/
def run (g : ℤ → ℤ) (j : ℤ) : ℝ := g (j + 1) - g j
/-- The mean height on a run. -/
noncomputable def mid (G : ℤ → ℝ) (g : ℤ → ℤ) (j : ℤ) : ℝ := G (g j + 1) - g j - 1 - (run g j - 1) / 2
/-- The excess of the squared distance over the least one for real positions. -/
noncomputable def excess (k : ℕ) (r t : ℝ) (G : ℤ → ℝ) (g : ℤ → ℤ) : ℝ := ∑ j ∈ range k, ((run g j - r) ^ 2 * (run g j + 2 * r) / 12 + run g j * (mid G g j - t) ^ 2)

namespace Blend
variable {k n : ℕ} {u G : ℤ → ℝ} {g : ℤ → ℤ}

lemma run_pos (B : Blend k n u G g) (j : ℤ) : 1 ≤ run g j := by
  have := B.mono (show j < j + 1 by omega); unfold run
  have : (g j : ℝ) + 1 ≤ g (j + 1) := by exact_mod_cast this
  linarith

/-- No weight strictly between two neighbours. -/
lemma flat (B : Blend k n u G g) (j : ℤ) (i : ℕ) (hi : g j + 1 + i ≤ g (j + 1)) : G (g j + 1 + i) = G (g j + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast at hi ⊢
    rw [show g j + 1 + ((i:ℤ) + 1) = g j + 1 + i + 1 by ring, B.step, ih (by omega)]
    have : u (g j + 1 + i) = 0 := by
      by_contra c
      obtain ⟨m, hm⟩ := B.used _ c
      have h1 : g j < g m := by omega
      have h2 : g m < g (j + 1) := by omega
      have := B.mono.lt_iff_lt.1 h1; have := B.mono.lt_iff_lt.1 h2; omega
    rw [this, add_zero]

lemma flat' (B : Blend k n u G g) (j p : ℤ) (h1 : g j + 1 ≤ p) (h2 : p ≤ g (j + 1)) : G p = G (g j + 1) := by
  obtain ⟨i, rfl⟩ := Int.le.dest h1
  exact B.flat j i h2

lemma weight (B : Blend k n u G g) (j : ℤ) : u (g (j + 1)) = mid G g (j + 1) - mid G g j + (run g j + run g (j + 1)) / 2 := by
  have h := B.step (g (j + 1))
  have h' := B.flat' j (g (j + 1)) (B.mono (show j < j + 1 by omega)) le_rfl
  unfold mid
  have : run g j = g (j + 1) - g j := rfl
  rw [h, h']; linarith

end Blend

lemma run_sum (h t : ℝ) (s : ℕ) : ∑ i ∈ range s, (h - i - t) ^ 2 = ((s:ℝ) ^ 3 - s) / 12 + s * (h - (s - 1) / 2 - t) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_runs (F : ℤ → ℝ) {g : ℤ → ℤ} (hg : StrictMono g) (m : ℕ) : ∑ p ∈ Ico (g 0) (g m), F p = ∑ j ∈ range m, ∑ i ∈ range (g (j + 1) - g j).toNat, F (g j + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hg.monotone (show (0:ℤ) ≤ m by omega)
    have h2 := hg (show (m:ℤ) < m + 1 by omega)
    push_cast
    have cut : ∑ p ∈ Ico (g 0) (g (m + 1)), F p = ∑ p ∈ Ico (g 0) (g m), F p + ∑ p ∈ Ico (g m) (g (m + 1)), F p := by
      rw [← sum_union (Ico_disjoint_Ico_consecutive _ _ _), Ico_union_Ico_eq_Ico h1 h2.le]
    rw [sum_range_succ, ← ih, cut]
    congr 1
    refine (sum_bij (fun (i : ℕ) _ => g m + i) (fun i hi => ?_) (fun i _ i' _ h => by simpa using h) (fun p hp => ?_) fun i _ => rfl).symm
    · rw [mem_range] at hi; rw [mem_Ico]; omega
    · rw [mem_Ico] at hp
      exact ⟨(p - g m).toNat, by rw [mem_range]; omega, by omega⟩

/-- The squared distance over one turn. -/
theorem excess_eq {k n : ℕ} {u G : ℤ → ℝ} {g : ℤ → ℤ} (B : Blend k n u G g) {r : ℝ} (hr : (n:ℝ) = k * r) (t : ℝ) :
    ∑ p ∈ Ico (g 0) (g 0 + n), (G (p + 1) - (p + 1) - t) ^ 2 = n * (r ^ 2 - 1) / 12 + excess k r t G g := by
  have e : g 0 + n = g (k:ℕ) := by rw [← B.turn 0]; congr 1; ring
  have tot : ∑ j ∈ range k, run g j = n := by
    have : ∀ m : ℕ, ∑ j ∈ range m, run g j = g m - g 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; unfold run; push_cast; ring
    rw [this, ← e]; push_cast; ring
  rw [e, sum_runs _ B.mono]
  have each : ∀ j ∈ range k, ∑ i ∈ range (g ((j:ℤ) + 1) - g j).toNat, (G (g j + i + 1) - ((g j + i : ℤ) + 1) - t) ^ 2 =
      ((run g j - r) ^ 2 * (run g j + 2 * r) / 12 + run g j * (mid G g j - t) ^ 2) + (3 * r ^ 2 * run g j - 2 * r ^ 3 - run g j) / 12 := fun j _ => by
    have lt := B.mono (show (j:ℤ) < j + 1 by omega)
    have cs : (((g ((j:ℤ) + 1) - g j).toNat : ℕ) : ℝ) = run g j := by
      have : (((g ((j:ℤ) + 1) - g j).toNat : ℕ) : ℤ) = g ((j:ℤ) + 1) - g j := Int.toNat_of_nonneg (by omega)
      unfold run; exact_mod_cast this
    have : ∀ i ∈ range (g ((j:ℤ) + 1) - g j).toNat, (G (g j + i + 1) - ((g j + i : ℤ) + 1) - t) ^ 2 = (G (g j + 1) - g j - 1 - i - t) ^ 2 := fun i hi => by
      rw [mem_range] at hi
      rw [show g j + (i:ℤ) + 1 = g j + 1 + i by ring, B.flat j i (by omega)]; push_cast; ring
    rw [sum_congr rfl this, run_sum, cs]; unfold mid; ring
  push_cast at each ⊢
  rw [sum_congr rfl each, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_sub_distrib, ← mul_sum, tot]
  simp only [sum_const, card_range, nsmul_eq_mul]
  unfold excess; rw [hr]; ring

/-- A small excess forces nearly even runs and weights. -/
lemma tame {k n : ℕ} {u G : ℤ → ℝ} {g : ℤ → ℤ} (B : Blend k n u G g) {r t e : ℝ} (r0 : 0 < r) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2) (hX : excess k r t G g ≤ e ^ 2 * r ^ 3 / 6) (hk : 0 < k) :
    ∀ j, |run g j - r| ≤ e * r ∧ |u (g j) - r| ≤ 3 * e * r := by
  have pr : ∀ j, run g (j + k) = run g j := fun j => by
    unfold run; rw [show j + (k:ℤ) + 1 = j + 1 + k by ring, B.turn, B.turn]; push_cast; ring
  have pm : ∀ j, mid G g (j + k) = mid G g j := fun j => by
    unfold mid; rw [pr, B.turn, show g j + (n:ℤ) + 1 = g j + 1 + n by ring, B.period]; push_cast; ring
  have key : ∀ j : ℕ, j < k → |run g j - r| ≤ e * r ∧ |mid G g j - t| ≤ e * r := fun j hj => by
    have R := B.run_pos j
    have a0 : ∀ i ∈ range k, 0 ≤ (run g i - r) ^ 2 * (run g i + 2 * r) / 12 + run g i * (mid G g i - t) ^ 2 := fun i _ => by
      have := B.run_pos i; positivity
    have le := (single_le_sum a0 (mem_range.2 hj)).trans hX
    have x1 : 0 ≤ run g j * (mid G g j - t) ^ 2 := by positivity
    have x2 : 0 ≤ (run g j - r) ^ 2 * (run g j + 2 * r) / 12 := by positivity
    have x3 : 0 ≤ (run g j - r) ^ 2 * run g j := by positivity
    have s : (run g j - r) ^ 2 ≤ (e * r) ^ 2 := by
      have : (run g j - r) ^ 2 * r ≤ (e * r) ^ 2 * r := by nlinarith
      exact le_of_mul_le_mul_right this r0
    have s' := abs_le.1 (abs_le_of_sq_le_sq s (by positivity))
    refine ⟨abs_le.2 s', ?_⟩
    have half : r / 2 ≤ run g j := by nlinarith [s'.1]
    have : (mid G g j - t) ^ 2 ≤ (e * r) ^ 2 := by
      have h1 : r / 2 * (mid G g j - t) ^ 2 ≤ e ^ 2 * r ^ 3 / 6 := (mul_le_mul_of_nonneg_right half (sq_nonneg _)).trans (by linarith)
      have : (mid G g j - t) ^ 2 * r ≤ (e * r) ^ 2 * r := by nlinarith [mul_nonneg (sq_nonneg e) (pow_pos r0 3).le]
      exact le_of_mul_le_mul_right this r0
    exact abs_le_of_sq_le_sq this (by positivity)
  have all : ∀ j : ℤ, |run g j - r| ≤ e * r ∧ |mid G g j - t| ≤ e * r := fun j => by
    have per : ∀ (m : ℤ) (i : ℤ), run g (i + m * k) = run g i ∧ mid G g (i + m * k) = mid G g i := fun m i => by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [show i + ((m:ℤ) + 1) * k = i + m * k + k by ring, pr, pm]; exact ih
      | pred m ih => rw [← pr, ← pm, show i + (-(m:ℤ) - 1) * k + k = i + -(m:ℤ) * k by ring]; exact ih
    have p0 := Int.emod_nonneg j (by omega : (k:ℤ) ≠ 0)
    have p1 := Int.emod_lt_of_pos j (by omega : (0:ℤ) < k)
    have h := key (j % k).toNat (by omega)
    have c : (((j % k).toNat : ℕ) : ℤ) = j % k := Int.toNat_of_nonneg p0
    rw [c] at h
    have d : j = j % k + j / k * k := by have := Int.emod_add_mul_ediv j k; linarith
    rw [d, (per _ _).1, (per _ _).2]; exact h
  intro j
  refine ⟨(all j).1, ?_⟩
  have w := B.weight (j - 1)
  rw [show j - 1 + 1 = j by ring] at w
  have a := abs_le.1 (all j).1; have b := abs_le.1 (all j).2; have a' := abs_le.1 (all (j - 1)).1; have b' := abs_le.1 (all (j - 1)).2
  rw [w, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, a'.1, a'.2, b'.1, b'.2]

/-- **Parity.** Integers `x` with the sum `b` and integers `m` with `m + x` odd: around any centre the squares add up to `2 k f (1 - f)`, where `f = b / k ≤ 1`. -/
theorem parity_bound {k : ℕ} (hk : 0 < k) (x m : ℕ → ℤ) {b : ℝ} (hb : ∑ j ∈ range k, (x j : ℝ) = b) (b0 : 0 ≤ b) (b1 : b ≤ k) (odd : ∀ j ∈ range k, Odd (m j + x j)) (T : ℝ) :
    2 * k * (b / k) * (1 - b / k) ≤ ∑ j ∈ range k, (((x j : ℝ) - b / k) ^ 2 + (m j - T) ^ 2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set f := b / k with hf
  have f0 : 0 ≤ f := by positivity
  have f1 : f ≤ 1 := (div_le_one k0).2 b1
  -- an odd integer near the centre
  obtain ⟨o, ho, a, a0, a1, sgn⟩ : ∃ o : ℤ, Odd o ∧ ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (T = o + a ∨ T = o - a) := by
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊T / 2⌋ := ⟨_, rfl⟩
    have h1 := Int.floor_le (T / 2); have h2 := Int.lt_floor_add_one (T / 2)
    rw [← hz] at h1 h2
    refine ⟨2 * z + 1, ⟨z, rfl⟩, |T - (2 * z + 1)|, abs_nonneg _, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · push_cast; rcases abs_choice (T - (2 * z + 1)) with h | h <;> rw [h]
      · left; ring
      · right; ring
  have oddfar : ∀ z : ℤ, Odd z → a ^ 2 ≤ (z - T) ^ 2 := fun z hz => by
    obtain ⟨y, hy⟩ := hz.sub_odd ho
    have e : (z:ℝ) = o + 2 * y := by have : z = o + 2 * y := by omega
                                     rw [this]; push_cast; ring
    rcases le_or_gt y (-1) with h | h
    · have : (y:ℝ) ≤ -1 := by exact_mod_cast h
      rcases sgn with s | s <;> rw [e, s] <;> nlinarith
    rcases (show 0 ≤ y by omega).eq_or_lt with h' | h'
    · rw [← h'] at e; rcases sgn with s | s <;> rw [e, s] <;> push_cast <;> nlinarith
    · have : (1:ℝ) ≤ y := by exact_mod_cast h'
      rcases sgn with s | s <;> rw [e, s] <;> nlinarith
  have evenfar : ∀ z : ℤ, Even z → (1 - a) ^ 2 ≤ (z - T) ^ 2 := fun z hz => by
    obtain ⟨y, hy⟩ := hz.sub_odd ho
    have e : (z:ℝ) = o + 2 * y + 1 := by have : z = o + 2 * y + 1 := by omega
                                         rw [this]; push_cast; ring
    rcases le_or_gt y (-1) with h | h
    · have : (y:ℝ) ≤ -1 := by exact_mod_cast h
      rcases sgn with s | s <;> rw [e, s] <;> nlinarith
    · have : (0:ℝ) ≤ y := by exact_mod_cast (show 0 ≤ y by omega)
      rcases sgn with s | s <;> rw [e, s] <;> nlinarith
  have low : 2 * f * (1 - f) ≤ f * (1 - f) + (1 - f) * a ^ 2 + f * (1 - a) ^ 2 := by nlinarith [sq_nonneg (a - f)]
  have each : ∀ j ∈ range k, 2 * f * (1 - f) - (2 * a + 2 * f - 2) * (x j - f) ≤ ((x j : ℝ) - f) ^ 2 + (m j - T) ^ 2 := fun j hj => by
    have oj := odd j hj
    rcases Int.even_or_odd (x j) with c | c
    · have far := oddfar (m j) (by rw [Int.odd_add] at oj; exact oj.2 c)
      obtain ⟨y, hy⟩ := c
      have e : (x j : ℝ) = 2 * y := by rw [hy]; push_cast; ring
      rw [e]
      rcases le_or_gt y (-1) with h | h
      · have : (y:ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith
      rcases (show 0 ≤ y by omega).eq_or_lt with h' | h'
      · rw [← h']; push_cast; nlinarith
      · have : (1:ℝ) ≤ y := by exact_mod_cast h'
        nlinarith
    · have far := evenfar (m j) (by rw [Int.odd_add'] at oj; exact oj.1 c)
      obtain ⟨y, hy⟩ := c
      have e : (x j : ℝ) = 2 * y + 1 := by rw [hy]; push_cast; ring
      rw [e]
      rcases le_or_gt y (-1) with h | h
      · have : (y:ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith
      rcases (show 0 ≤ y by omega).eq_or_lt with h' | h'
      · rw [← h']; push_cast; nlinarith
      · have : (1:ℝ) ≤ y := by exact_mod_cast h'
        nlinarith
  refine le_trans (le_of_eq ?_) (sum_le_sum each)
  have kf : (k:ℝ) * f = b := by rw [hf]; field_simp
  have z : ∑ j ∈ range k, ((x j : ℝ) - f) = 0 := by rw [sum_sub_distrib, hb]; simp [kf]
  have z' : ∑ j ∈ range k, (2 * a + 2 * f - 2) * ((x j : ℝ) - f) = 0 := by rw [← mul_sum, z, mul_zero]
  rw [sum_sub_distrib, z']
  simp only [sum_const, card_range, nsmul_eq_mul]; ring

end Common
end BlendAudit
