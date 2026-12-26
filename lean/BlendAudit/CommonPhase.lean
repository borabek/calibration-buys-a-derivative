import BlendAudit.CommonRuns

/-!
# Common levels have one phase

If a blend uses a point with a level inside, away from the ends of the point, and has a small excess, then all levels lie at nearly the same share of their points. A blend that uses no point with a level
inside has one level in every gap. With one phase, parity bounds its excess.
-/

open Finset

namespace BlendAudit
namespace Common

/-- The count at a real height: the weight of a point is spread evenly over its unit. -/
noncomputable def count (u G : ℤ → ℝ) (y : ℝ) : ℝ := G ⌊y⌋ + Int.fract y * u ⌊y⌋

lemma count_int (u G : ℤ → ℝ) (p : ℤ) : count u G p = G p := by simp [count]

/-- `k` levels on each turn, at heights `l`. -/
structure Levels (k n : ℕ) (l : ℤ → ℝ) : Prop where
  mono : StrictMono l
  turn : ∀ j, l (j + k) = l j + n

/-- The difference to even weights is the same at all levels. -/
def Match (u G : ℤ → ℝ) (l : ℤ → ℝ) (c : ℝ) : Prop := ∀ j, count u G (l j) = l j + c

/-- No point with a level strictly inside has a weight. -/
def Clean (u : ℤ → ℝ) (l : ℤ → ℝ) : Prop := ∀ j, Int.fract (l j) ≠ 0 → u ⌊l j⌋ = 0

namespace Blend
variable {k n : ℕ} {u G : ℤ → ℝ} {g : ℤ → ℤ}

lemma shift (B : Blend k n u G g) (i : ℤ) : Blend k n u G (fun j => g (j + i)) :=
  ⟨B.pos, B.step, B.period, fun a b h => B.mono (by omega), fun j => by show g (j + k + i) = _; rw [show j + (k:ℤ) + i = j + i + k by ring, B.turn], fun p hp => by
    obtain ⟨j, hj⟩ := B.used p hp; exact ⟨j - i, by simpa using hj⟩⟩

lemma G_mono (B : Blend k n u G g) : Monotone G := monotone_int_of_le_succ fun p => by rw [B.step]; linarith [B.pos p]

lemma count_between (B : Blend k n u G g) (y : ℝ) : G ⌊y⌋ ≤ count u G y ∧ count u G y ≤ G (⌊y⌋ + 1) := by
  have a := Int.fract_nonneg y; have b := (Int.fract_lt_one y).le; have c := B.pos ⌊y⌋
  rw [B.step]; unfold count; constructor <;> nlinarith

lemma count_mono_int (B : Blend k n u G g) {p : ℤ} {y : ℝ} (h : (p:ℝ) ≤ y) : G p ≤ count u G y := (B.G_mono (Int.le_floor.2 h)).trans (B.count_between y).1
lemma count_le_int (B : Blend k n u G g) {p : ℤ} {y : ℝ} (h : y ≤ p) : count u G y ≤ G p := by
  rcases h.eq_or_lt with h | h
  · rw [h, count_int]
  · exact (B.count_between y).2.trans (B.G_mono (Int.floor_lt.2 h))

/-- The mass between two used points. -/
lemma mass (B : Blend k n u G g) (m : ℕ) : G (g m + 1) - G (g 0 + 1) = ∑ i ∈ range m, u (g (i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]; push_cast
    rw [B.step, B.flat' m (g (m + 1)) (B.mono (show (m:ℤ) < m + 1 by omega)) le_rfl]; ring

/-- In a clean blend every cell between neighbouring levels contains exactly one point of the list, and its weight is the length of the cell. -/
lemma cells (B : Blend k n u G g) (hk : 0 < k) {l : ℤ → ℝ} (L : Levels k n l) {c : ℝ} (M : Match u G l c) (C : Clean u l) :
    ∃ i : ℤ, ∀ j, l j ≤ g (j + i) ∧ (g (j + i) : ℝ) + 1 ≤ l (j + 1) ∧ u (g (j + i)) = l (j + 1) - l j := by
  have cc : ∀ j, count u G (l j) = G ⌈l j⌉ := fun j => by
    by_cases f : Int.fract (l j) = 0
    · have e : l j = ⌊l j⌋ := by have := Int.floor_add_fract (l j); linarith
      have : ⌈l j⌉ = ⌊l j⌋ := by conv_lhs => rw [e, Int.ceil_intCast]
      rw [this]; simp [count, f]
    · have e : ⌈l j⌉ = ⌊l j⌋ + 1 := by
        rw [Int.ceil_eq_iff]; push_cast
        have := Int.floor_add_fract (l j); have := Int.fract_lt_one (l j); have := lt_of_le_of_ne (Int.fract_nonneg (l j)) (Ne.symm f)
        constructor <;> linarith
      rw [e, B.step, C j f]; simp [count, C j f]
  have cf : ∀ j, count u G (l j) = G ⌊l j⌋ := fun j => by
    by_cases f : Int.fract (l j) = 0
    · simp [count, f]
    · simp [count, C j f]
  have ex : ∀ j, ∃ i, l j ≤ g i ∧ (g i : ℝ) + 1 ≤ l (j + 1) := fun j => by
    have lt : G ⌈l j⌉ < G ⌊l (j + 1)⌋ := by rw [← cc, ← cf, M, M]; linarith [L.mono (show j < j + 1 by omega)]
    by_contra no
    push Not at no
    have : ∀ m : ℕ, ⌈l j⌉ + m ≤ ⌊l (j + 1)⌋ → G (⌈l j⌉ + m) = G ⌈l j⌉ := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        intro h; push_cast at h ⊢
        rw [← add_assoc, B.step, ih (by omega)]
        have : u (⌈l j⌉ + m) = 0 := by
          by_contra q
          obtain ⟨i, hi⟩ := B.used _ q
          have h1 : l j ≤ g i := by rw [hi]; push_cast; have := Int.le_ceil (l j); have : (0:ℝ) ≤ m := by positivity
                                    linarith
          have h2 := no i h1
          have h3 : ((⌈l j⌉ + m + 1 : ℤ) : ℝ) ≤ l (j + 1) := Int.le_floor.1 (by omega)
          rw [hi] at h2; push_cast at h2 h3; linarith
        rw [this, add_zero]
    have le : ⌈l j⌉ ≤ ⌊l (j + 1)⌋ := by by_contra h; push Not at h; exact absurd (B.G_mono h.le) (not_le.2 lt)
    obtain ⟨m, hm⟩ := Int.le.dest le
    have := this m hm.le
    rw [hm] at this; linarith
  choose φ h1 h2 using ex
  have up : ∀ j, φ j < φ (j + 1) := fun j => by
    rw [← B.mono.lt_iff_lt]
    have : (g (φ j) : ℝ) < g (φ (j + 1)) := by linarith [h2 j, h1 (j + 1)]
    exact_mod_cast this
  have upm : ∀ (j : ℤ) (m : ℕ), φ j + m ≤ φ (j + m) := fun j m => by
    induction m with
    | zero => simp
    | succ m ih => have := up (j + m); push_cast; rw [← add_assoc, ← add_assoc]; omega
  have top : ∀ j, φ (j + k - 1) < φ j + k := fun j => by
    rw [← B.mono.lt_iff_lt, B.turn]
    have a := h2 (j + k - 1); have b := h1 j
    rw [show j + (k:ℤ) - 1 + 1 = j + k by ring, L.turn] at a
    have : (g (φ (j + k - 1)) : ℝ) < g (φ j) + n := by linarith
    exact_mod_cast this
  -- the next cell holds the next point
  have one : ∀ j, φ (j + 1) = φ j + 1 := fun j => by
    by_cases k1 : k = 1
    · -- one level: the next cell is one turn further
      have a := h1 (j + 1); have b := h2 (j + 1); have a' := h1 j; have b' := h2 j
      have t := L.turn j; have t' := L.turn (j + 1); have w := B.turn (φ j)
      subst k1; push_cast at *
      have x1 := up j
      by_contra q
      have x2 : φ j + 1 < φ (j + 1) := by omega
      have := B.mono x2
      rw [w] at this
      have x3 : (g (φ j) : ℝ) + n < g (φ (j + 1)) := by exact_mod_cast this
      -- two members in one cell would exceed the length of one turn
      have y := B.turn (φ (j + 1) - 1)
      push_cast at y; rw [sub_add_cancel] at y
      have z := B.mono (show φ j < φ (j + 1) - 1 by omega)
      have y' : (g (φ (j + 1)) : ℝ) = g (φ (j + 1) - 1) + n := by exact_mod_cast y
      have z' := B.mono.monotone (show φ j + 1 ≤ φ (j + 1) - 1 by omega)
      rw [w] at z'
      have z'' : (g (φ j) : ℝ) + n ≤ g (φ (j + 1) - 1) := by exact_mod_cast z'
      linarith
    · have := top j; have := up j
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
      have q := upm (j + 1) m
      have e : j + 1 + (m:ℤ) = j + k - 1 := by rw [hm]; push_cast; ring
      rw [e] at q; omega
  have all : ∀ j, φ j = φ 0 + j := fun j => by
    induction j using Int.induction_on with
    | zero => simp
    | succ m ih => rw [one, ih]; ring
    | pred m ih => have := one (-(m:ℤ) - 1); rw [sub_add_cancel, ih] at this; omega
  refine ⟨φ 0, fun j => ?_⟩
  have e : j + φ 0 = φ j := by rw [all j]; ring
  rw [e]
  refine ⟨h1 j, h2 j, ?_⟩
  have e1 : G ⌈l j⌉ = G (g (φ j)) := by
    have a : ⌈l j⌉ ≤ g (φ j) := Int.ceil_le.2 (h1 j)
    have b := B.flat' (φ j - 1)
    rw [sub_add_cancel] at b
    have c : g (φ j - 1) + 1 ≤ ⌈l j⌉ := by
      have := h2 (j - 1); rw [sub_add_cancel, show φ (j - 1) = φ j - 1 by have := one (j - 1); rw [sub_add_cancel] at this; omega] at this
      have : ((g (φ j - 1) + 1 : ℤ) : ℝ) ≤ ⌈l j⌉ := by push_cast; exact this.trans (Int.le_ceil _)
      exact_mod_cast this
    rw [b _ c a, b _ (c.trans a) le_rfl]
  have e2 : G ⌊l (j + 1)⌋ = G (g (φ j) + 1) := by
    refine B.flat' (φ j) _ (Int.le_floor.2 (by push_cast; exact h2 j)) ?_
    rw [← one]; have : (⌊l (j + 1)⌋ : ℝ) ≤ g (φ (j + 1)) := (Int.floor_le _).trans (h1 (j + 1))
    exact_mod_cast this
  have := B.step (g (φ j))
  rw [← e1, ← e2, ← cc, ← cf, M, M] at this; linarith

/-- **One phase.** A blend with nearly even runs and weights that uses a point with a level inside. If the levels are nearly even and this level is at least `η` away from both ends, then every level lies
inside a point, at nearly the same share. -/
lemma phase (B : Blend k n u G g) {l : ℤ → ℝ} {c : ℝ} (M : Match u G l c) {r e η : ℝ} (r0 : 0 < r) (e0 : 0 ≤ e) (η0 : 0 < η) (he : 10 * (k + 1) * e ≤ η) 
    (T : ∀ j, |run g j - r| ≤ e * r ∧ |u (g j) - r| ≤ 3 * e * r) (ev : ∀ j, |l (j + 1) - l j - r| ≤ 3 * e * r) (h : g 0 = ⌊l 0⌋) (lo : η ≤ Int.fract (l 0)) (hi : Int.fract (l 0) ≤ 1 - η)
    (m : ℕ) (hm : m < k) : |Int.fract (l m) - Int.fract (l 0)| ≤ η := by
  have mk : (m:ℝ) + 1 ≤ k := by exact_mod_cast hm
  have m0 : (0:ℝ) ≤ m := by positivity
  have k0 : (0:ℝ) ≤ k := by positivity
  set τ := Int.fract (l 0) with hτ
  have lm : ∀ m : ℕ, |l m - l 0 - m * r| ≤ m * (3 * e * r) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := abs_le.1 ih; have b := abs_le.1 (ev m)
      push_cast; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have gm : ∀ m : ℕ, |(g m : ℝ) - g 0 - m * r| ≤ m * (e * r) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := abs_le.1 ih; have b := abs_le.1 (T m).1
      unfold run at b
      push_cast; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have um : ∀ m : ℕ, |G (g m + 1) - G (g 0 + 1) - m * r| ≤ m * (3 * e * r) := fun m => by
    rw [B.mass]
    have : ∑ i ∈ range m, u (g (i + 1)) - m * r = ∑ i ∈ range m, (u (g (i + 1)) - r) := by simp [sum_sub_distrib]
    rw [this]
    have le : ∑ i ∈ range m, |u (g ((i:ℤ) + 1)) - r| ≤ ∑ _i ∈ range m, 3 * e * r := sum_le_sum fun i _ => (T ((i:ℤ) + 1)).2
    rw [sum_const, card_range, nsmul_eq_mul] at le
    exact (abs_sum_le_sum_abs _ _).trans le
  have er : 0 ≤ e * r := by positivity
  have small : (k + 1) * (e * r) * 10 ≤ η * r := by have := mul_le_mul_of_nonneg_right he r0.le; linarith
  have mer : (m + 1) * (e * r) ≤ k * (e * r) := mul_le_mul_of_nonneg_right mk er
  have c0 : count u G (l 0) = G (g 0) + τ * u (g 0) := by rw [h]; rfl
  have fl0 : l 0 = g 0 + τ := by rw [h]; exact (Int.floor_add_fract _).symm
  have s0 := B.step (g 0)
  have w0 := abs_le.1 (T 0).2
  have wm := abs_le.1 (T m).2
  have L1 := abs_le.1 (lm m); have G1 := abs_le.1 (gm m); have U1 := abs_le.1 (um m)
  have M0 := M 0; have Mm := M m
  have R1 := abs_le.1 (T m).1
  unfold run at R1
  have sm := B.step (g m)
  have t0 : 0 ≤ τ := Int.fract_nonneg _
  have t1 : τ < 1 := Int.fract_lt_one _
  have tw : |τ * (u (g 0) - r)| ≤ 3 * e * r := by
    rw [abs_mul, abs_of_nonneg t0]; nlinarith [(T 0).2, abs_nonneg (u (g 0) - r)]
  have tw := abs_le.1 tw
  have ηr : 0 < η * r := mul_pos η0 r0
  have lor : η * r ≤ τ * r := mul_le_mul_of_nonneg_right lo r0.le
  have hir : τ * r ≤ (1 - η) * r := mul_le_mul_of_nonneg_right hi r0.le
  have ker : 0 ≤ k * (e * r) := mul_nonneg k0 er
  rw [c0] at M0
  -- the level is not after the point
  have A : l m < g m + 1 := by
    by_contra q; push Not at q
    have f1 := B.count_mono_int (p := g m + 1) (y := l m) (by push_cast; exact q)
    have : (1 - τ) * r ≤ 6 * ((m + 1) * (e * r)) := by linarith [tw.1, tw.2, w0.1, w0.2, U1.1, L1.2]
    linarith
  have A' : (g m : ℝ) < l m := by
    by_contra q; push Not at q
    have f1 := B.count_le_int (p := g m) (y := l m) q
    have : τ * r ≤ 6 * ((m + 1) * (e * r)) + 3 * (e * r) := by linarith [tw.1, tw.2, w0.1, w0.2, U1.2, L1.1, wm.1]
    linarith
  have fm : ⌊l m⌋ = g m := Int.floor_eq_iff.2 ⟨A'.le, A⟩
  set σ := Int.fract (l m) with hσ
  have cm : count u G (l m) = G (g m) + σ * u (g m) := by rw [← fm]; rfl
  have q0 : 0 ≤ σ := Int.fract_nonneg _
  have q1 : σ < 1 := Int.fract_lt_one _
  have sw : |σ * (u (g m) - r)| ≤ 3 * e * r := by
    rw [abs_mul, abs_of_nonneg q0]; nlinarith [(T m).2, abs_nonneg (u (g m) - r)]
  have sw := abs_le.1 sw
  have main : |(σ - τ) * r| ≤ η * r := by
    have e1 : (σ - τ) * r = (l m - l 0 - m * r) - (G (g m + 1) - G (g 0 + 1) - m * r) + (u (g m) - r) - (u (g 0) - r) - σ * (u (g m) - r) + τ * (u (g 0) - r) := by linarith
    rw [e1, abs_le]
    constructor <;> linarith [tw.1, tw.2, sw.1, sw.2, w0.1, w0.2, wm.1, wm.2, U1.1, U1.2, L1.1, L1.2]
  rw [abs_mul, abs_of_pos r0] at main
  exact le_of_mul_le_mul_right main r0

/-- **The bound for a clean blend.** All levels are within `η` of integers plus `α`. -/
lemma clean_bound (B : Blend k n u G g) (hk : 0 < k) {l : ℤ → ℝ} (L : Levels k n l) {c : ℝ} (M : Match u G l c) (C : Clean u l) {q b : ℕ} (hn : n = k * q + b) (hb : b ≤ k) {r t e η α : ℝ} (hr : (n:ℝ) = k * r)
    (r0 : 0 < r) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2) (η0 : 0 < η) (η1 : η ≤ 1) (z : ℤ → ℤ) (hz : ∀ j, |l j - α - z j| ≤ η) (hX : ∀ i, excess k r t G (fun j => g (j + i)) ≤ e ^ 2 * r ^ 3 / 6) :
    ∃ i : ℤ, (1 - e) * (r / 4) * ((1 - η) * (2 * k * (b / k) * (1 - b / k)) - 4 * k * η) ≤ excess k r t G (fun j => g (j + i)) := by
  obtain ⟨i, hi⟩ := B.cells hk L M C
  refine ⟨i, ?_⟩
  have B' := B.shift i
  have T := tame B' r0 e0 e1 (hX i) hk
  set g' : ℤ → ℤ := fun j => g (j + i) with hg'
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have rq : r = q + b / k := by
    have : (k:ℝ) * r = k * q + b := by rw [← hr, hn]; push_cast; ring
    field_simp; linarith
  let x : ℕ → ℤ := fun j => g' (j + 1) - g' j - q
  let m : ℕ → ℤ := fun j => 2 * z (j + 1) - g' j - g' (j + 1) - 1 + q
  have xr : ∀ j : ℕ, (x j : ℝ) - b / k = run g' j - r := fun j => by simp only [x, run]; push_cast; rw [rq]; ring
  have sx : ∑ j ∈ range k, (x j : ℝ) = b := by
    have : ∀ m : ℕ, ∑ j ∈ range m, (x j : ℝ) = g' m - g' 0 - m * q := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; simp only [x]; push_cast; ring
    rw [this]
    have h := B'.turn 0
    rw [zero_add] at h
    have h : (g' k : ℝ) = g' 0 + n := by exact_mod_cast h
    rw [h, hn]; push_cast; ring
  have mids : ∀ j : ℕ, |2 * (mid G g' j - t) - ((m j : ℝ) - (2 * t - 2 * c - 2 * α + q))| ≤ 2 * η := fun j => by
    obtain ⟨h1, h2, h3⟩ := hi j
    have h4 := (hi (j + 1)).1
    have cl : G (g' j + 1) = l (j + 1) + c := by
      rw [← M (j + 1)]
      have a := B.flat' (j + i)
      rw [show (j:ℤ) + i + 1 = j + 1 + i by ring] at a
      refine le_antisymm (B.count_mono_int (by push_cast; exact h2)) ?_
      exact (B.count_le_int h4).trans (a _ (B.mono (show (j:ℤ) + i < j + 1 + i by omega)) le_rfl).le
    have hz := abs_le.1 (hz (j + 1))
    have e2 : 2 * (mid G g' j - t) - ((m j : ℝ) - (2 * t - 2 * c - 2 * α + q)) = 2 * (l (j + 1) - α - z (j + 1)) := by
      unfold mid run; rw [cl]; simp only [m]; push_cast; ring
    rw [e2, abs_le]; constructor <;> linarith [hz.1, hz.2]
  have par := parity_bound hk x m sx (by positivity) (by exact_mod_cast hb) (fun j _ => ⟨z (j + 1) - g' j - 1, by simp only [x, m]; ring⟩) (2 * t - 2 * c - 2 * α + q)
  have each : ∀ j ∈ range k, (1 - e) * (r / 4) * ((1 - η) * (((x j : ℝ) - b / k) ^ 2 + (m j - (2 * t - 2 * c - 2 * α + q)) ^ 2) - 4 * η) ≤
      (run g' j - r) ^ 2 * (run g' j + 2 * r) / 12 + run g' j * (mid G g' j - t) ^ 2 := fun j _ => by
    have R := abs_le.1 (T j).1
    have R' := B'.run_pos j
    rw [xr]
    have D := abs_le.1 (mids j)
    set y := (m j : ℝ) - (2 * t - 2 * c - 2 * α + q)
    set d := mid G g' j - t
    set s := run g' j
    have sq : (1 - η) * y ^ 2 - 4 * η ≤ 4 * d ^ 2 := by
      have a : (2 * d - y) ^ 2 ≤ (2 * η) ^ 2 := sq_le_sq' (by linarith [D.1]) D.2
      have b : η * ((1 - η) * y ^ 2) ≤ η * (4 * d ^ 2 + 4 * η) := by nlinarith [sq_nonneg (η * y + (2 * d - y)), mul_nonneg (sub_nonneg.2 η1) (sub_nonneg.2 a)]
      have := le_of_mul_le_mul_left b η0
      linarith
    have f0 : 0 ≤ (1 - e) * (r / 4) := mul_nonneg (by linarith) (by linarith)
    have lo : (1 - e) * r ≤ s := by linarith [R.1]
    calc _ ≤ (1 - e) * (r / 4) * ((s - r) ^ 2 + 4 * d ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - r)]) f0
      _ = (1 - e) * r / 4 * (s - r) ^ 2 + (1 - e) * r * d ^ 2 := by ring
      _ ≤ (s - r) ^ 2 * (s + 2 * r) / 12 + s * d ^ 2 := by
        have a1 := mul_le_mul_of_nonneg_right lo (sq_nonneg d)
        have a2 : (1 - e) * r / 4 * (s - r) ^ 2 ≤ (s + 2 * r) / 12 * (s - r) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        linarith
  unfold excess
  refine le_trans ?_ (sum_le_sum each)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))
  have := mul_le_mul_of_nonneg_left par (sub_nonneg.2 η1)
  simp only [sum_const, card_range, nsmul_eq_mul]
  linarith

end Blend
end Common
end BlendAudit
