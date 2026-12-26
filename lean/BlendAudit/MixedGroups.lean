import BlendAudit.PrivateVariation

/-!
# Groups with two values can be worse than points

Let a family of groups be laws on a line, `F` their distribution functions and `w` a blend. How close does a blend of three groups come to `w`, in the squared `L²` distance?
If every group is one point, some blend of three is within the value of a game: one side picks a law of a number `u`, the other two levels, and the payoff is the squared distance from `u`
to the levels, `0` and `1`. This file gives a family of ten groups, nine points and one law on two points, for which every blend of three groups stays further away than that value.
So points are not the worst case, and the exact constant for `k = 3` is larger than the value of the game.
-/

open Finset

namespace BlendAudit.MixedGroups

/-! ### The family -/

/-- masses of the ten groups on twelve places, in hundredths -/
def mass : List (List ℤ) :=
  [[100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0],
   [0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 71, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100]]
/-- weights of the blend, in units of 1/999 -/
def weight : List ℤ := [188, 24, 214, 21, 33, 27, 82, 27, 202, 181]
/-- distances between neighbouring places, in units of 1/1000 -/
def width : List ℤ := [24, 143, 88, 82, 69, 69, 63, 62, 59, 140, 201]

def p (g : Fin 10) (i : Fin 12) : ℤ := (mass.getD g []).getD i 0
def wt (g : Fin 10) : ℤ := weight.getD g 0
def len (j : Fin 11) : ℤ := width.getD j 0
/-- distribution function of a group between the places `j` and `j + 1`, in hundredths -/
def cdf (g : Fin 10) (j : Fin 11) : ℤ := ∑ i : Fin 12, if i.val ≤ j.val then p g i else 0
/-- distance of a group from the blend, in units of 1/(999 · 100) -/
def dev (g : Fin 10) (j : Fin 11) : ℤ := 999 * cdf g j - ∑ h, wt h * cdf h j

theorem family_ok : (∀ g i, 0 ≤ p g i) ∧ (∀ g, ∑ i, p g i = 100) ∧ (∀ g, 0 < wt g) ∧ ∑ g, wt g = 999 ∧ (∀ j, 0 < len j) ∧ ∑ j, len j = 1000 := by
  decide +kernel

/-- For each three groups the direction of the best blend, rounded. -/
def table : List (Fin 10 × Fin 10 × Fin 10 × ℤ × ℤ × ℤ) :=
  [(0, 1, 2, 2, 0, 8), (0, 1, 3, 2, 1, 7), (0, 1, 4, 2, 2, 6), (0, 1, 5, 2, 2, 6), (0, 1, 6, 4, 6, 20),
   (0, 1, 7, 2, 2, 6), (0, 1, 8, 2, 3, 6), (0, 1, 9, 2, 4, 4), (0, 2, 3, 2, 2, 5), (0, 2, 4, 2, 3, 5),
   (0, 2, 5, 2, 3, 5), (0, 2, 6, 1214, 3002, 5784), (0, 2, 7, 2, 3, 5), (0, 2, 8, 618, 884, 1498), (0, 2, 9, 206, 446, 348),
   (0, 3, 4, 2, 2, 5), (0, 3, 5, 2, 2, 5), (0, 3, 6, 460, 884, 1655), (0, 3, 7, 7, 8, 15), (0, 3, 8, 25, 27, 49),
   (0, 3, 9, 74, 128, 97), (0, 4, 5, 3, 2, 5), (0, 4, 6, 547, 895, 1558), (0, 4, 7, 3, 2, 5), (0, 4, 8, 3, 3, 5),
   (0, 4, 9, 28004, 42227, 29769), (0, 5, 6, 63, 91, 146), (0, 5, 7, 3, 2, 5), (0, 5, 8, 9, 7, 14), (0, 5, 9, 3063, 4230, 2707),
   (0, 6, 7, 24, 44, 32), (0, 6, 8, 27, 39, 34), (0, 6, 9, 28, 57, 15), (0, 7, 8, 3, 2, 4), (0, 7, 9, 32955, 43045, 24000),
   (0, 8, 9, 35003, 44486, 20511), (1, 2, 3, 2, 2, 5), (1, 2, 4, 2, 2, 5), (1, 2, 5, 2, 2, 5), (1, 2, 6, 1, 3, 6),
   (1, 2, 7, 2, 3, 5), (1, 2, 8, 2, 3, 5), (1, 2, 9, 7, 12, 10), (1, 3, 4, 3, 1, 5), (1, 3, 5, 3, 2, 5),
   (1, 3, 6, 2, 3, 6), (1, 3, 7, 3, 2, 5), (1, 3, 8, 3, 2, 5), (1, 3, 9, 3, 3, 3), (1, 4, 5, 4, 1, 5),
   (1, 4, 6, 7, 7, 16), (1, 4, 7, 4, 1, 5), (1, 4, 8, 4, 2, 5), (1, 4, 9, 4, 3, 3), (1, 5, 6, 8, 7, 15),
   (1, 5, 7, 4, 1, 5), (1, 5, 8, 4, 1, 5), (1, 5, 9, 12, 10, 8), (1, 6, 7, 9, 13, 8), (1, 6, 8, 10, 11, 9),
   (1, 6, 9, 4, 4, 2), (1, 7, 8, 4, 1, 4), (1, 7, 9, 43, 33, 24), (1, 8, 9, 4470, 3479, 2051), (2, 3, 4, 5, 0, 5),
   (2, 3, 5, 5, 0, 5), (2, 3, 6, 9, 4, 17), (2, 3, 7, 5, 1, 5), (2, 3, 8, 5, 1, 5), (2, 3, 9, 14, 7, 10),
   (2, 4, 5, 5, 0, 5), (2, 4, 6, 9, 5, 16), (2, 4, 7, 5, 1, 5), (2, 4, 8, 5, 1, 5), (2, 4, 9, 5, 2, 3),
   (2, 5, 6, 10, 5, 15), (2, 5, 7, 5, 1, 5), (2, 5, 8, 5, 1, 5), (2, 5, 9, 5, 3, 3), (2, 6, 7, 106, 140, 55),
   (2, 6, 8, 382, 410, 208), (2, 6, 9, 1334, 1231, 435), (2, 7, 8, 5, 1, 4), (2, 7, 9, 49, 27, 24), (2, 8, 9, 5007, 2942, 2051),
   (3, 4, 5, 5, 0, 5), (3, 4, 6, 3, 1, 6), (3, 4, 7, 5, 0, 5), (3, 4, 8, 5, 1, 5), (3, 4, 9, 5, 2, 3),
   (3, 5, 6, 3, 1, 5), (3, 5, 7, 5, 0, 5), (3, 5, 8, 5, 1, 5), (3, 5, 9, 5, 2, 3), (3, 6, 7, 4, 5, 1),
   (3, 6, 8, 11, 15, 4), (3, 6, 9, 13, 14, 3), (3, 7, 8, 5, 1, 4), (3, 7, 9, 15, 8, 7), (3, 8, 9, 5, 3, 2),
   (4, 5, 6, 3, 1, 6), (4, 5, 7, 5, 0, 5), (4, 5, 8, 5, 0, 5), (4, 5, 9, 5, 2, 3), (4, 6, 7, 4, 6, 1),
   (4, 6, 8, 4, 6, 1), (4, 6, 9, 4, 5, 1), (4, 7, 8, 5, 0, 4), (4, 7, 9, 5, 2, 2), (4, 8, 9, 5, 3, 2),
   (5, 6, 7, 4, 6, 0), (5, 6, 8, 4, 6, 0), (5, 6, 9, 4, 6, 0), (5, 7, 8, 5, 0, 4), (5, 7, 9, 5, 2, 2),
   (5, 8, 9, 5, 3, 2), (6, 7, 8, 7, 3, 0), (6, 7, 9, 7, 3, 0), (6, 8, 9, 7, 3, 0), (7, 8, 9, 6, 2, 2)]

def dir (e : Fin 10 × Fin 10 × Fin 10 × ℤ × ℤ × ℤ) (j : Fin 11) : ℤ := e.2.2.2.1 * dev e.1 j + e.2.2.2.2.1 * dev e.2.1 j + e.2.2.2.2.2 * dev e.2.2.1 j
def along (z : Fin 11 → ℤ) (g : Fin 10) : ℤ := ∑ j, len j * z j * dev g j
/-- The direction meets all three groups at height `c`, and `c² ≥ B |z|²`. -/
def good (z : Fin 11 → ℤ) (a b c : Fin 10) : Bool :=
  let m := min (along z a) (min (along z b) (along z c))
  decide (0 < m) && decide (151609913899 * ∑ j, len j * z j ^ 2 ≤ m ^ 2)

theorem table_ok : ∀ a b c : Fin 10, a < b → b < c → table.any (fun e => decide (e.1 = a) && decide (e.2.1 = b) && decide (e.2.2.1 = c) && good (dir e) a b c) = true := by
  decide +kernel

theorem exists_dir {a b c : Fin 10} (hab : a < b) (hbc : b < c) :
    ∃ (z : Fin 11 → ℤ) (m : ℤ), 0 < m ∧ m ≤ along z a ∧ m ≤ along z b ∧ m ≤ along z c ∧ 151609913899 * ∑ j, len j * z j ^ 2 ≤ m ^ 2 := by
  obtain ⟨e, -, he⟩ := List.any_eq_true.mp (table_ok a b c hab hbc)
  simp only [Bool.and_eq_true, decide_eq_true_eq, good] at he
  exact ⟨dir e, _, he.2.1, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), he.2.2⟩

/-- Three groups stay away from the blend, in whole numbers. -/
theorem three_far {v : Fin 10 → ℝ} (hv : IsBlend v) (h3 : (univ.filter fun g => v g ≠ 0).card ≤ 3) :
    (151609913899 : ℝ) ≤ ∑ j, (len j : ℝ) * (∑ g, v g * (dev g j : ℝ)) ^ 2 := by
  obtain ⟨s, hs, hc⟩ := exists_superset_card_eq h3 (by simp : 3 ≤ Fintype.card (Fin 10))
  let o := s.orderEmbOfFin hc
  obtain ⟨z, m, hm, ha, hb, hcc, hz⟩ := exists_dir (o.strictMono (show (0 : Fin 3) < 1 by decide)) (o.strictMono (show (1 : Fin 3) < 2 by decide))
  have hmem : ∀ g ∈ s, m ≤ along z g := by
    intro g hg
    have : g ∈ Set.range o := by rw [range_orderEmbOfFin]; exact hg
    obtain ⟨i, rfl⟩ := this
    fin_cases i
    · exact ha
    · exact hb
    · exact hcc
  have hlen : ∀ j, (0 : ℝ) ≤ len j := fun j => by exact_mod_cast (family_ok.2.2.2.2.1 j).le
  set y : Fin 11 → ℝ := fun j => ∑ g, v g * (dev g j : ℝ) with hy
  have h1 : (m : ℝ) ≤ ∑ j, (len j : ℝ) * z j * y j := by
    have e1 : ∑ j, (len j : ℝ) * z j * y j = ∑ g, v g * (along z g : ℝ) := by
      simp only [hy, along, Int.cast_sum, Int.cast_mul, mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun j _ => by ring
    rw [e1]
    calc (m : ℝ) = ∑ g, v g * m := by rw [← sum_mul, hv.2, one_mul]
      _ ≤ _ := sum_le_sum fun g _ => by
        by_cases hg : v g = 0
        · simp [hg]
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmem g (hs (by simp [hg]))) (hv.1 g)
  have h2 : (∑ j, (len j : ℝ) * z j * y j) ^ 2 ≤ (∑ j, (len j : ℝ) * (z j : ℝ) ^ 2) * ∑ j, (len j : ℝ) * y j ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _ => mul_nonneg (hlen j) (sq_nonneg _)) (fun j _ => mul_nonneg (hlen j) (sq_nonneg _)) fun j _ => le_of_eq (by ring)
  have hz' : (151609913899 : ℝ) * ∑ j, (len j : ℝ) * (z j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hz
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ : 0 ≤ ∑ j, (len j : ℝ) * (z j : ℝ) ^ 2 := sum_nonneg fun j _ => mul_nonneg (hlen j) (sq_nonneg _)
  have h3' : (m : ℝ) ^ 2 ≤ (∑ j, (len j : ℝ) * (z j : ℝ) ^ 2) * ∑ j, (len j : ℝ) * y j ^ 2 := (pow_le_pow_left₀ hm'.le h1 2).trans h2
  have hZp : 0 < ∑ j, (len j : ℝ) * (z j : ℝ) ^ 2 := by
    rcases hZ.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h3'; nlinarith [pow_pos hm' 2]
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hZp]

/-! ### The game -/

/-- Levels in sixtieths, with their shares: a mixed strategy for the side that picks two levels. -/
def mix : List (ℤ × ℤ × ℤ) :=
  [(12, 30, 1274), (12, 31, 172), (12, 32, 179), (12, 33, 185), (12, 34, 192), (12, 35, 200), (12, 36, 208), (12, 37, 217), (12, 38, 227),
   (12, 39, 479), (13, 39, 192), (14, 39, 200), (14, 40, 192), (15, 40, 200), (15, 41, 192), (16, 41, 200), (16, 42, 192), (17, 42, 200),
   (17, 43, 190), (18, 42, 3), (18, 43, 200), (18, 44, 192), (19, 44, 200), (19, 45, 192), (20, 45, 200), (20, 46, 192), (21, 46, 200),
   (21, 47, 192), (21, 48, 479), (22, 48, 227), (23, 48, 217), (24, 48, 208), (25, 48, 200), (26, 48, 192), (27, 48, 185), (28, 48, 179),
   (29, 48, 172), (30, 48, 1274)]
def levels (e : ℤ × ℤ × ℤ) : List ℤ := [0, 2 * e.1, 2 * e.2.1, 120]
def near (e : ℤ × ℤ × ℤ) (m : ℤ) : ℤ := min (min (m ^ 2) ((m - 120) ^ 2)) (min ((m - 2 * e.1) ^ 2) ((m - 2 * e.2.1) ^ 2))

theorem mix_total : (mix.map fun e => e.2.2).sum = 9995 := by decide +kernel
theorem mix_nonneg : ∀ e ∈ mix, 0 ≤ e.2.2 := by decide +kernel
theorem mix_value : ∀ m : Fin 121, (mix.map fun e => e.2.2 * near e m.val).sum ≤ 2185744 := by decide +kernel
/-- Between two neighbouring multiples of 1/120 one level is the nearest. -/
theorem mix_level : ∀ e ∈ mix, ∀ m : Fin 120, ∃ L ∈ levels e, ((m.val : ℤ) - L) ^ 2 = near e m.val ∧ ((m.val : ℤ) + 1 - L) ^ 2 = near e (m.val + 1) := by decide +kernel

/-- squared distance from `u` to the levels `a`, `b`, `0` and `1` -/
noncomputable def pay (a b u : ℝ) : ℝ := min (min (u ^ 2) ((u - 1) ^ 2)) (min ((u - a) ^ 2) ((u - b) ^ 2))

theorem near_le {e : ℤ × ℤ × ℤ} {L : ℤ} (hL : L ∈ levels e) (u : ℝ) : pay (e.1 / 60) (e.2.1 / 60) u ≤ (u - L / 120) ^ 2 := by
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hL
  unfold pay
  rcases hL with rfl | rfl | rfl | rfl
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (le_of_eq (by push_cast; ring))
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (le_of_eq (by push_cast; ring))
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq (by push_cast; ring))
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (le_of_eq (by push_cast; ring))

/-- Against the mixed strategy no `u` in `[0,1]` pays more than the value. -/
theorem mix_bound {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (mix.map fun e => (e.2.2 : ℝ) * pay (e.1 / 60) (e.2.1 / 60) u).sum ≤ 2185744 / 14400 := by
  obtain ⟨m, t, ht0, ht1, hu⟩ : ∃ (m : Fin 120) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ u = ((m.val : ℝ) + t) / 120 := by
    rcases h1.lt_or_eq with h | rfl
    · have hf : ⌊120 * u⌋₊ < 120 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
      have a1 := Nat.floor_le (show 0 ≤ 120 * u by positivity)
      have a2 := Nat.lt_floor_add_one (120 * u)
      exact ⟨⟨_, hf⟩, 120 * u - ⌊120 * u⌋₊, by linarith, by linarith, by simp⟩
    · exact ⟨⟨119, by norm_num⟩, 1, by norm_num, le_rfl, by norm_num⟩
  have key : ∀ e ∈ mix, (e.2.2 : ℝ) * pay (e.1 / 60) (e.2.1 / 60) u
      ≤ (1 - t) / 14400 * ((e.2.2 * near e m.val : ℤ) : ℝ) + t / 14400 * ((e.2.2 * near e (m.val + 1) : ℤ) : ℝ) := by
    intro e he
    obtain ⟨L, hL, e1, e2⟩ := mix_level e he m
    have hq : (0 : ℝ) ≤ e.2.2 := by exact_mod_cast mix_nonneg e he
    have e1' : ((m.val : ℝ) - L) ^ 2 = near e m.val := by exact_mod_cast e1
    have e2' : ((m.val : ℝ) + 1 - L) ^ 2 = near e (m.val + 1) := by exact_mod_cast e2
    have h : pay (e.1 / 60) (e.2.1 / 60) u ≤ (1 - t) / 14400 * near e m.val + t / 14400 * near e (m.val + 1) := by
      refine (near_le hL u).trans ?_
      rw [← e1', ← e2', hu]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hq]
  refine (List.sum_le_sum key).trans ?_
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  have c1 : ((mix.map fun e => ((e.2.2 * near e m.val : ℤ) : ℝ)).sum) ≤ 2185744 := by
    have := mix_value ⟨m.val, by omega⟩
    have h : (((mix.map fun e => e.2.2 * near e m.val).sum : ℤ) : ℝ) ≤ 2185744 := by exact_mod_cast this
    simpa [Int.cast_list_sum, List.map_map, Function.comp_def] using h
  have c2 : ((mix.map fun e => ((e.2.2 * near e (m.val + 1) : ℤ) : ℝ)).sum) ≤ 2185744 := by
    have := mix_value ⟨m.val + 1, by omega⟩
    have h : (((mix.map fun e => e.2.2 * near e (m.val + 1)).sum : ℤ) : ℝ) ≤ 2185744 := by exact_mod_cast this
    simpa [Int.cast_list_sum, List.map_map, Function.comp_def] using h
  nlinarith [mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left c2 ht0]

/-- **The value for three groups, from above.** For every law of `u` on finitely many points of `[0,1]` two levels pay at most this much on average. -/
theorem game_upper {κ : Type*} [Fintype κ] (r u : κ → ℝ) (hr : IsBlend r) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∃ a b : ℝ, ∑ i, r i * pay a b (u i) ≤ 2185744 / (14400 * 9995) := by
  by_contra hcon
  push Not at hcon
  have h1 : (mix.map fun e => (e.2.2 : ℝ) * ∑ i, r i * pay (e.1 / 60) (e.2.1 / 60) (u i)).sum ≤ 2185744 / 14400 := by
    have e1 : (mix.map fun e => (e.2.2 : ℝ) * ∑ i, r i * pay (e.1 / 60) (e.2.1 / 60) (u i)).sum
        = ∑ i, r i * (mix.map fun e => (e.2.2 : ℝ) * pay (e.1 / 60) (e.2.1 / 60) (u i)).sum := by
      induction mix with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]
        congr 1; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e1]
    calc _ ≤ ∑ i, r i * (2185744 / 14400 : ℝ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mix_bound (hu i).1 (hu i).2) (hr.1 i)
      _ = _ := by rw [← sum_mul, hr.2, one_mul]
  have h3 : ∀ L : List (ℤ × ℤ × ℤ), (∀ e ∈ L, 0 ≤ e.2.2) → (((L.map fun e => e.2.2).sum : ℤ) : ℝ) * (2185744 / (14400 * 9995)) ≤ (L.map fun e => (e.2.2 : ℝ) * ∑ i, r i * pay (e.1 / 60) (e.2.1 / 60) (u i)).sum
      ∧ (0 < (L.map fun e => e.2.2).sum → (((L.map fun e => e.2.2).sum : ℤ) : ℝ) * (2185744 / (14400 * 9995)) < (L.map fun e => (e.2.2 : ℝ) * ∑ i, r i * pay (e.1 / 60) (e.2.1 / 60) (u i)).sum) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons e L ih =>
      intro hL
      obtain ⟨i1, i2⟩ := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      have he : (0 : ℝ) ≤ e.2.2 := by exact_mod_cast hL e List.mem_cons_self
      have hc := hcon (e.1 / 60) (e.2.1 / 60)
      have h4 := mul_le_mul_of_nonneg_left hc.le he
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      refine ⟨add_le_add h4 i1, fun hpos => ?_⟩
      rcases he.lt_or_eq with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc h) i1
      · have h0 : e.2.2 = 0 := by exact_mod_cast h.symm
        exact add_lt_add_of_le_of_lt h4 (i2 (by omega))
  have h5 := (h3 mix mix_nonneg).2 (by rw [mix_total]; norm_num)
  rw [mix_total] at h5
  have h6 := h5.trans_le h1
  norm_num at h6

/-- **Points are not the worst case.** For `k = 3` the number `54671/3600000` lies between the value of the game and the distance that every blend of three of the ten groups keeps.
The sum in the second part is the integral of `(F_v - F_w)²` over `[0,1]`: `len j / 1000` are the widths of the cells, `cdf g j / 100` the distribution functions and `wt g / 999` the weights. -/
theorem points_not_worst :
    (∀ (n : ℕ) (r u : Fin n → ℝ), IsBlend r → (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∃ a b : ℝ, ∑ i, r i * pay a b (u i) ≤ 54671 / 3600000)
    ∧ ∀ v : Fin 10 → ℝ, IsBlend v → (univ.filter fun g => v g ≠ 0).card ≤ 3 →
      (54671 / 3600000 : ℝ) < ∑ j, (len j / 1000 : ℝ) * (∑ g, v g * (cdf g j / 100 : ℝ) - ∑ g, (wt g / 999 : ℝ) * (cdf g j / 100 : ℝ)) ^ 2 := by
  refine ⟨fun n r u hr hu => ?_, fun v hv h3 => ?_⟩
  · obtain ⟨a, b, h⟩ := game_upper r u hr hu
    exact ⟨a, b, h.trans (by norm_num)⟩
  · have h := three_far hv h3
    have e : ∑ j, (len j / 1000 : ℝ) * (∑ g, v g * (cdf g j / 100 : ℝ) - ∑ g, (wt g / 999 : ℝ) * (cdf g j / 100 : ℝ)) ^ 2
        = (∑ j, (len j : ℝ) * (∑ g, v g * (dev g j : ℝ)) ^ 2) / 9980010000000 := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      have e1 : ∑ g, v g * (dev g j : ℝ) = 999 * ∑ g, v g * (cdf g j : ℝ) - ∑ g, (wt g : ℝ) * cdf g j := by
        simp only [dev, Int.cast_sub, Int.cast_mul, Int.cast_sum, mul_sub, sum_sub_distrib, ← sum_mul, hv.2, one_mul]
        congr 1; rw [mul_sum]; exact sum_congr rfl fun g _ => by push_cast; ring
      have e2 : ∑ g, v g * (cdf g j / 100 : ℝ) = (∑ g, v g * (cdf g j : ℝ)) / 100 := by rw [sum_div]; exact sum_congr rfl fun g _ => by ring
      have e3 : ∑ g, (wt g / 999 : ℝ) * (cdf g j / 100 : ℝ) = (∑ g, (wt g : ℝ) * cdf g j) / 99900 := by rw [sum_div]; exact sum_congr rfl fun g _ => by ring
      rw [e1, e2, e3]; ring
    rw [e, lt_div_iff₀ (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) h

end BlendAudit.MixedGroups
