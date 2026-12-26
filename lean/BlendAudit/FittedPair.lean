import BlendAudit.LevelPlaces

/-!
# The linear cost sees the wrong blend

The linear cost of a matched blend is an upper bound for its squared distance. A rule for the choice of levels and blend is to make it least. Here are two groups, one of them `w` itself, for which this
rule takes the other one, although `w` is exact. All levels on the circle are allowed.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- Levels on the circle: `k` of them on each turn. -/
def TurnLevels (k : ℕ) (L : ℤ → ℝ) : Prop := StrictMono L ∧ ∀ i, L (i + k) = L i + 1

section defs
variable {P : ℕ}

/-- The heights of `b` at the places where `ω` has the levels `L` are `L + z`. The number `n` counts the turns. -/
def MatchesTurns (x ω b : Fin P → ℝ) (L : ℤ → ℝ) (z : ℝ) : Prop :=
  ∀ i, ∃ (n : ℤ) (s : Fin P) (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ n + heightIn x ω s a = L i ∧ n + heightIn x b s a = L i + z

/-- `j s` is the number of the level just below the height of `ω` after the place `s`. -/
def CellsAt (ω : Fin P → ℝ) (L : ℤ → ℝ) (j : Fin P → ℤ) : Prop := ∀ s, L (j s) ≤ through ω s ∧ through ω s < L (j s + 1)

/-- The linear cost, for arcs of length `len` after the places. -/
noncomputable def linearCost (len ω b : Fin P → ℝ) (L : ℤ → ℝ) (j : Fin P → ℤ) (z : ℝ) : ℝ :=
  ∑ s, len s * ((through ω s - L (j s)) ^ 2 + (through b s - z - L (j s)) * (L (j s) + L (j s + 1) - 2 * through ω s))

end defs

/-! ### Counting gaps -/

lemma min_slack {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b - δ * (min a δ + min b δ - δ) := by
  rcases le_total a δ with h | h <;> rcases le_total b δ with h' | h' <;> simp only [min_eq_left, min_eq_right, h, h'] <;> nlinarith [mul_nonneg ha hb, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- Heights on a cycle with gaps of at least `δ`, distances `a` and `b` to the levels below and above, and `t n` levels in the gap after the height `n`. The sum of the products `a b` is at least `δ²`
times the number of heights less that of levels. In the case of equality no two neighbouring gaps are free of levels, and a gap without a level is not larger than `δ`. -/
lemma gap_count (N : ℕ) (a b g : ℕ → ℝ) (t : ℕ → ℤ) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ n ≤ N, 0 ≤ a n) (hb : ∀ n ≤ N, 0 < b n) (hg : ∀ n < N, δ ≤ g n) (ht : ∀ n < N, 0 ≤ t n)
    (h0 : ∀ n < N, t n = 0 → b n = g n + b (n + 1) ∧ a (n + 1) = a n + g n) (h1 : ∀ n < N, t n = 1 → b n + a (n + 1) = g n) (ca : a N = a 0)
    (le : ∑ n ∈ range N, a n * b n ≤ δ ^ 2 * (N - ∑ n ∈ range N, (t n : ℝ))) :
    ∀ n, n + 1 < N → t n = 0 → t (n + 1) ≠ 0 ∧ g n = δ := by
  have s1 : ∀ n ∈ range N, 0 ≤ a n * b n - δ * (min (a n) δ + min (b n) δ - δ) := fun n hn => by
    have := (mem_range.1 hn).le; exact min_slack hδ (ha n this) (hb n this).le
  have s2 : ∀ n ∈ range N, 0 ≤ min (b n) δ + min (a (n + 1)) δ - δ * (2 - t n) := fun n hn => by
    have hn := mem_range.1 hn
    have A := ha (n + 1) hn; have B := hb n hn.le; have G := hg n hn
    rcases (ht n hn).lt_or_eq with h | h
    · rcases (show 1 ≤ t n from h).lt_or_eq with h' | h'
      · have : (2:ℝ) ≤ t n := by exact_mod_cast h'
        have : 0 ≤ min (b n) δ := le_min B.le hδ.le
        have : 0 ≤ min (a (n + 1)) δ := le_min A hδ.le
        nlinarith
      · have e := h1 n hn h'.symm
        rw [← h']; push_cast
        rcases le_total (b n) δ with c | c <;> rcases le_total (a (n + 1)) δ with c' | c' <;> simp only [min_eq_left, min_eq_right, c, c'] <;> linarith
    · obtain ⟨e, e'⟩ := h0 n hn h.symm
      have := hb (n + 1) hn; have := ha n hn.le
      rw [← h, min_eq_right (by linarith), min_eq_right (by linarith)]; push_cast; linarith
  have shift : ∑ n ∈ range N, min (a (n + 1)) δ = ∑ n ∈ range N, min (a n) δ := by
    have := (sum_range_succ (fun n => min (a n) δ) N).symm.trans (sum_range_succ' (fun n => min (a n) δ) N)
    simp only [ca] at this; linarith
  have tot : ∑ n ∈ range N, (a n * b n - δ * (min (a n) δ + min (b n) δ - δ)) + δ * ∑ n ∈ range N, (min (b n) δ + min (a (n + 1)) δ - δ * (2 - t n)) =
      ∑ n ∈ range N, a n * b n - δ ^ 2 * (N - ∑ n ∈ range N, (t n : ℝ)) := by
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, shift, sum_const, card_range, nsmul_eq_mul]; ring
  have z1 := sum_nonneg s1; have z2 := mul_nonneg hδ.le (sum_nonneg s2)
  have e1 := (sum_eq_zero_iff_of_nonneg s1).1 (by linarith)
  intro n hn tn
  have hn' : n < N := by omega
  obtain ⟨e, e'⟩ := h0 n hn' tn
  have A := ha n hn'.le; have B := hb (n + 1) hn.le; have G := hg n hn'
  -- the height before a gap without a level is itself a level
  have start : ∀ m < N, t m = 0 → a m = 0 := fun m hm tm => by
    obtain ⟨u, -⟩ := h0 m hm tm
    have A := ha m hm.le; have B := hb (m + 1) hm; have G := hg m hm
    have q := e1 m (mem_range.2 hm)
    rw [min_eq_right (by linarith : δ ≤ b m)] at q
    have : min (a m) δ ≤ a m := min_le_left _ _
    by_contra c
    have c : 0 < a m := lt_of_le_of_ne A (Ne.symm c)
    nlinarith
  refine ⟨fun c => ?_, le_antisymm ?_ G⟩
  · have := start (n + 1) hn c; linarith
  · have q := e1 (n + 1) (mem_range.2 hn)
    rw [e', start n hn' tn, zero_add, min_eq_right G] at q
    have : min (b (n + 1)) δ ≤ b (n + 1) := min_le_left _ _
    by_contra c; push Not at c
    nlinarith

namespace Pair

/-- Masses `1 - c, 1 + c, 1 + c, 1 - c`, repeated. -/
noncomputable def mass (m : ℕ) (c : ℝ) (i : ℕ) : ℝ := (if i % 4 = 1 ∨ i % 4 = 2 then 1 + c else 1 - c) / (4 * m)
def r (i : ℕ) : ℝ := if i % 4 = 0 then -1 else if i % 4 = 2 then 1 else 0
/-- The height after the place `i`, for all turns. -/
noncomputable def hgt (m : ℕ) (c : ℝ) (i : ℕ) : ℝ := (i + 1 + c * r i) / (4 * m)

lemma cases4 (i : ℕ) : ∃ q, i = 4 * q ∨ i = 4 * q + 1 ∨ i = 4 * q + 2 ∨ i = 4 * q + 3 := ⟨i / 4, by omega⟩
lemma m0 (q : ℕ) : (4 * q) % 4 = 0 := by omega
lemma m1 (q : ℕ) : (4 * q + 1) % 4 = 1 := by omega
lemma m2 (q : ℕ) : (4 * q + 2) % 4 = 2 := by omega
lemma m3 (q : ℕ) : (4 * q + 3) % 4 = 3 := by omega
lemma m4 (q : ℕ) : (4 * q + 3 + 1) % 4 = 0 := by omega

lemma hgt_step (m : ℕ) (c : ℝ) (i : ℕ) : hgt m c (i + 1) = hgt m c i + mass m c (i + 1) := by
  unfold hgt mass
  rw [← add_div]; congr 1
  obtain ⟨q, rfl | rfl | rfl | rfl⟩ := cases4 i
  · simp [r, m0, m1]; ring
  · simp [r, m1, m2]; ring
  · simp [r, m2, m3]
  · simp [r, m3, m4]; ring

lemma hgt_sum (m : ℕ) (c : ℝ) (i : ℕ) : ∑ n ∈ range (i + 1), mass m c n = hgt m c i := by
  induction i with
  | zero => simp [mass, hgt, r]; ring
  | succ i ih => rw [sum_range_succ, ih, hgt_step]

lemma hgt_turn {m : ℕ} (hm : 0 < m) (c : ℝ) (i : ℕ) : hgt m c (i + 4 * m) = hgt m c i + 1 := by
  have : (m:ℝ) ≠ 0 := by positivity
  have e : r (i + 4 * m) = r i := by unfold r; rw [show (i + 4 * m) % 4 = i % 4 by omega]
  unfold hgt; rw [e]; push_cast; field_simp; ring

lemma through_mass {m : ℕ} (c : ℝ) (s : Fin (4 * m)) : through (fun i : Fin (4 * m) => mass m c i) s = hgt m c s := by
  rw [← hgt_sum, through]
  simp only [Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ (s:ℕ) then mass m c i else 0) (4 * m), ← sum_filter]
  congr 1; ext i; have := s.2; simp only [mem_filter, mem_range]; omega

lemma mass_sum {m : ℕ} (hm : 0 < m) (c : ℝ) : ∑ i : Fin (4 * m), mass m c i = 1 := by
  have : (m:ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range (mass m c) (4 * m), show 4 * m = (4 * (m - 1) + 3) + 1 by omega, hgt_sum]
  unfold hgt; simp only [r, m3]; push_cast [Nat.cast_sub hm]; norm_num; field_simp; ring

lemma sum_fours (f : ℕ → ℝ) (m : ℕ) : ∑ i ∈ range (4 * m), f i = ∑ q ∈ range m, (f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- A sum over the places whose terms vanish at the odd ones. -/
lemma sum_halves {m : ℕ} (f : ℕ → ℝ) (u : ℝ) (h0 : ∀ q, f (4 * q) = u) (h1 : ∀ q, f (4 * q + 1) = 0) (h2 : ∀ q, f (4 * q + 2) = u) (h3 : ∀ q, f (4 * q + 3) = 0) :
    ∑ s : Fin (4 * m), f s = 2 * m * u := by
  rw [Fin.sum_univ_eq_sum_range f (4 * m), sum_fours]
  simp only [h0, h1, h2, h3, sum_const, card_range, nsmul_eq_mul]; ring

variable {m : ℕ} (hm : 0 < m) {e : ℝ} (e0 : 0 < e) (e1 : e < 1)

noncomputable def fam (m : ℕ) (e : ℝ) : Fin 2 → Fin (4 * m) → ℝ := ![fun i => mass m e i, fun i => mass m 1 i]
noncomputable def len (m : ℕ) (_ : Fin (4 * m)) : ℝ := 1 / (4 * m)
/-- The value of the linear cost of the second group. -/
noncomputable def val (m : ℕ) (e : ℝ) : ℝ := 3 / 2 * (1 - e) ^ 2 * (1 / (12 * (2 * m) ^ 2))

include hm in
lemma len_pos (i : Fin (4 * m)) : 0 < len m i := by unfold len; positivity
include hm in
lemma len_one : ∑ i, len m i = 1 := by
  have : (m:ℝ) ≠ 0 := by positivity
  simp [len]; field_simp

include hm e0 e1 in
lemma fam_blend : ∀ g, IsBlend (fam m e g) := by
  have m' : (0:ℝ) < m := by exact_mod_cast hm
  intro g; fin_cases g
  · exact ⟨fun i => div_nonneg (by split_ifs <;> linarith) (by positivity), mass_sum hm e⟩
  · exact ⟨fun i => div_nonneg (by split_ifs <;> linarith) (by positivity), mass_sum hm 1⟩
include hm e0 e1 in
lemma fam_pos (i : Fin (4 * m)) : 0 < fam m e 0 i := by
  have m' : (0:ℝ) < m := by exact_mod_cast hm
  exact div_pos (by split_ifs <;> linarith) (by positivity)
lemma thr0 (s : Fin (4 * m)) : through (fam m e 0) s = hgt m e s := through_mass e s
lemma thr1 (s : Fin (4 * m)) : through (fam m e 1) s = hgt m 1 s := through_mass 1 s

include hm in
lemma dist_eq : lawVar (below (len m)) (fam m e 1) (fam m e 0) = val m e := by
  have m' : (m:ℝ) ≠ 0 := by positivity
  rw [lawVar_below (len_pos hm) (len_one hm)]
  simp only [thr0, thr1, len, ← mul_sum]
  have d : ∀ i : ℕ, hgt m 1 i - hgt m e i = (1 - e) * r i / (4 * m) := fun i => by unfold hgt; ring
  simp only [d]
  have a := sum_halves (m := m) (fun i => ((1 - e) * r i / (4 * m)) ^ 2) (((1 - e) / (4 * m)) ^ 2) (fun q => by simp [r, m0]; ring) (fun q => by simp [r, m1]) (fun q => by simp [r, m2]) (fun q => by simp [r, m3])
  have b : ∑ s : Fin (4 * m), (1 - e) * r s / (4 * m) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 - e) * r i / (4 * m)) (4 * m), sum_fours]
    refine sum_eq_zero fun q _ => ?_
    simp [r, m0, m1, m2, m3]; ring
  rw [a, b]; unfold val; field_simp; ring

/-! ### The levels of the second group -/

noncomputable def lev (m : ℕ) (i : ℤ) : ℝ := (i + 1) / (2 * m)
def cel (s : ℕ) : ℤ := ((s + 1) / 2 : ℕ) - 1

include hm in
lemma lev_turn : TurnLevels (2 * m) (lev m) := by
  have m' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · have : (i:ℝ) < j := by exact_mod_cast h
    unfold lev; gcongr
  · unfold lev; push_cast; field_simp; ring

include hm in
lemma lev_match : MatchesTurns (below (len m)) (fam m e 0) (fam m e 1) (lev m) 0 := fun i => by
  have m' : (0:ℝ) < m := by exact_mod_cast hm
  have M : (0:ℤ) < 2 * m := by exact_mod_cast (by omega : 0 < 2 * m)
  have a := Int.emod_nonneg i M.ne'; have b := Int.emod_lt_of_pos i M
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le a
  have qm : q < 2 * m := by exact_mod_cast hq ▸ b
  have ie : i = 2 * m * (i / (2 * m)) + q := by
    have x := Int.mul_ediv_add_emod i (2 * m)
    rw [hq] at x; exact x.symm
  set n := i / (2 * (m:ℤ)) with hn
  have h : ∀ c, hgt m c (2 * q + 1) = (q + 1) / (2 * m) := fun c => by
    have : r (2 * q + 1) = 0 := by unfold r; rw [if_neg (by omega), if_neg (by omega)]
    unfold hgt; rw [this]; push_cast; field_simp; ring
  have l : lev m i = n + (q + 1) / (2 * m) := by
    unfold lev; rw [ie]; push_cast; field_simp; ring
  refine ⟨n, ⟨2 * q + 1, by omega⟩, 1, zero_le_one, le_rfl, ?_, ?_⟩
  · rw [heightIn_below (len_pos hm), one_mul, ← through_eq, thr0, l]; simp only [h]
  · rw [heightIn_below (len_pos hm), one_mul, ← through_eq, thr1, l, add_zero]; simp only [h]

lemma r0 (q : ℕ) : r (4 * q) = -1 := by simp [r, m0]
lemma r1 (q : ℕ) : r (4 * q + 1) = 0 := by simp [r, m1]
lemma r2 (q : ℕ) : r (4 * q + 2) = 1 := by simp [r, m2]
lemma r3 (q : ℕ) : r (4 * q + 3) = 0 := by simp [r, m3]
lemma c0 (q : ℕ) : cel (4 * q) = 2 * q - 1 := by unfold cel; rw [show (4 * q + 1) / 2 = 2 * q by omega]; push_cast; rfl
lemma c1 (q : ℕ) : cel (4 * q + 1) = 2 * q := by unfold cel; rw [show (4 * q + 1 + 1) / 2 = 2 * q + 1 by omega]; push_cast; ring
lemma c2 (q : ℕ) : cel (4 * q + 2) = 2 * q := by unfold cel; rw [show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega]; push_cast; ring
lemma c3 (q : ℕ) : cel (4 * q + 3) = 2 * q + 1 := by unfold cel; rw [show (4 * q + 3 + 1) / 2 = 2 * q + 2 by omega]; push_cast; ring

include hm e0 e1 in
lemma lev_cells : CellsAt (fam m e 0) (lev m) fun s => cel s := fun s => by
  have m' : (0:ℝ) < m := by exact_mod_cast hm
  rw [thr0]
  have l : ∀ i : ℤ, lev m i = (2 * i + 2) / (4 * m) := fun i => by unfold lev; field_simp; ring
  simp only [l]; unfold hgt
  obtain ⟨q, h | h | h | h⟩ := cases4 s <;> rw [h]
  · rw [r0, c0]; push_cast; exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  · rw [r1, c1]; push_cast; exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  · rw [r2, c2]; push_cast; exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  · rw [r3, c3]; push_cast; exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith) (by positivity)⟩

include hm in
lemma lev_cost : linearCost (len m) (fam m e 0) (fam m e 1) (lev m) (fun s => cel s) 0 = val m e := by
  have m' : (m:ℝ) ≠ 0 := by positivity
  unfold linearCost
  simp only [thr0, thr1, len, ← mul_sum]
  have l : ∀ i : ℤ, lev m i = (2 * i + 2) / (4 * m) := fun i => by unfold lev; field_simp; ring
  simp only [l]
  rw [sum_halves (m := m) (fun s => (hgt m e s - (2 * (cel s : ℤ) + 2) / (4 * m)) ^ 2 + (hgt m 1 s - 0 - (2 * (cel s : ℤ) + 2) / (4 * m)) * ((2 * (cel s : ℤ) + 2) / (4 * m) + (2 * ((cel s + 1 : ℤ) : ℝ) + 2) / (4 * m) - 2 * hgt m e s))
    (((1 - e) / (4 * m)) ^ 2)]
  · unfold val; field_simp; ring
  · intro q; simp only [hgt, r0, c0]; push_cast; field_simp; ring
  · intro q; simp only [hgt, r1, c1]; push_cast; field_simp; ring
  · intro q; simp only [hgt, r2, c2]; push_cast; field_simp; ring
  · intro q; simp only [hgt, r3, c3]; push_cast; field_simp; ring

/-! ### All levels -/

include hm e0 e1 in
/-- The blend `w` itself has a larger linear cost at all levels. -/
lemma own_cost {L : ℤ → ℝ} (hL : TurnLevels (2 * m) L) {j : Fin (4 * m) → ℤ} (hj : CellsAt (fam m e 0) L j) : val m e < linearCost (len m) (fam m e 0) (fam m e 0) L j 0 := by
  have m' : (0:ℝ) < m := by exact_mod_cast hm
  have M : 0 < 4 * m := by omega
  set f : ℕ → ℤ := fun n => if h : n < 4 * m then j ⟨n, h⟩ else j ⟨0, M⟩ + (2 * m : ℕ) with hf
  have f1 : ∀ n (h : n < 4 * m), f n = j ⟨n, h⟩ := fun n h => dif_pos h
  have f2 : f (4 * m) = f 0 + (2 * m : ℕ) := by rw [f1 0 M]; exact dif_neg (lt_irrefl _)
  have H : ∀ n ≤ 4 * m, L (f n) ≤ hgt m e n ∧ hgt m e n < L (f n + 1) := fun n hn => by
    rcases hn.lt_or_eq with h | rfl
    · have := hj ⟨n, h⟩; rw [thr0] at this; rw [f1 n h]; exact this
    · have := hj ⟨0, M⟩
      rw [thr0, ← f1 0 M] at this
      have t := hgt_turn hm e 0
      rw [zero_add] at t
      rw [f2, t, hL.2, show f 0 + ((2 * m : ℕ):ℤ) + 1 = f 0 + 1 + ((2 * m : ℕ):ℤ) by ring, hL.2]
      constructor <;> linarith [this.1, this.2]
  by_contra c; push Not at c
  set δ := (1 - e) / (4 * m) with hδ
  have d0 : 0 < δ := div_pos (by linarith) (by positivity)
  have big : ∀ n, δ ≤ mass m e n := fun n => by unfold mass; rw [hδ]; gcongr; split_ifs <;> linarith
  have sum_t : ∑ n ∈ range (4 * m), ((f (n + 1) - f n : ℤ) : ℝ) = 2 * m := by
    rw [← Int.cast_sum, sum_range_sub, f2]; push_cast; ring
  have key := gap_count (4 * m) (fun n => hgt m e n - L (f n)) (fun n => L (f n + 1) - hgt m e n) (fun n => mass m e (n + 1)) (fun n => f (n + 1) - f n) d0
    (fun n hn => sub_nonneg.2 (H n hn).1) (fun n hn => sub_pos.2 (H n hn).2) (fun n _ => big _)
    (fun n hn => by
      by_contra q; push Not at q
      have a := hL.1.monotone (by omega : f (n + 1) + 1 ≤ f n)
      have b := (H n (by omega)).1; have c := (H (n + 1) (by omega)).2
      have d := hgt_step m e n; have := big (n + 1); linarith)
    (fun n hn h => by
      have h : f (n + 1) = f n := by omega
      simp only [h, hgt_step]; constructor <;> ring)
    (fun n hn h => by
      have h : f (n + 1) = f n + 1 := by omega
      simp only [h, hgt_step]; ring)
    (by
      have t := hgt_turn hm e 0; rw [zero_add] at t
      simp only [f2, hL.2, t]; ring)
    (by
      rw [sum_t]
      have e : linearCost (len m) (fam m e 0) (fam m e 0) L j 0 = 1 / (4 * m) * ∑ n ∈ range (4 * m), (hgt m e n - L (f n)) * (L (f n + 1) - hgt m e n) := by
        rw [← Fin.sum_univ_eq_sum_range (fun n => (hgt m e n - L (f n)) * (L (f n + 1) - hgt m e n)) (4 * m), mul_sum]
        unfold linearCost
        refine sum_congr rfl fun s _ => ?_
        rw [thr0, f1 s s.2, len]; ring
      rw [e, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at c
      refine c.trans (le_of_eq ?_)
      unfold val; rw [hδ]; push_cast; field_simp; ring)
  -- the large gaps carry a level each, and one of the two small gaps in every group of four does
  have lower : ∀ q ∈ range m, (3:ℝ) ≤ ((f (4 * q + 1) - f (4 * q) : ℤ) : ℝ) + ((f (4 * q + 1 + 1) - f (4 * q + 1) : ℤ) : ℝ) + ((f (4 * q + 2 + 1) - f (4 * q + 2) : ℤ) : ℝ) + ((f (4 * q + 3 + 1) - f (4 * q + 3) : ℤ) : ℝ) := fun q hq => by
    have hq := mem_range.1 hq
    have nn : ∀ n < 4 * m, 0 ≤ f (n + 1) - f n := fun n hn => by
      by_contra q; push Not at q
      have a := hL.1.monotone (by omega : f (n + 1) + 1 ≤ f n)
      have b := (H n (by omega)).1; have c := (H (n + 1) (by omega)).2
      have d := hgt_step m e n; have := big (n + 1); linarith
    have lg : ∀ n, n % 4 = 1 ∨ n % 4 = 2 → mass m e n ≠ δ := fun n hn h => by
      unfold mass at h; rw [if_pos hn, hδ, div_left_inj' (by positivity)] at h; linarith
    have x0 := nn (4 * q) (by omega); have x1 := nn (4 * q + 1) (by omega); have x2 := nn (4 * q + 2) (by omega); have x3 := nn (4 * q + 3) (by omega)
    have y0 : f (4 * q + 1) - f (4 * q) ≠ 0 := fun h => lg _ (by omega) (key (4 * q) (by omega) h).2
    have y1 : f (4 * q + 1 + 1) - f (4 * q + 1) ≠ 0 := fun h => lg _ (by omega) (key (4 * q + 1) (by omega) h).2
    have y2 : f (4 * q + 2 + 1) - f (4 * q + 2) = 0 → f (4 * q + 3 + 1) - f (4 * q + 3) ≠ 0 := fun h => (key (4 * q + 2) (by omega) h).1
    have : 3 ≤ (f (4 * q + 1) - f (4 * q)) + (f (4 * q + 1 + 1) - f (4 * q + 1)) + (f (4 * q + 2 + 1) - f (4 * q + 2)) + (f (4 * q + 3 + 1) - f (4 * q + 3)) := by omega
    exact_mod_cast this
  have := sum_le_sum lower
  rw [← sum_fours (fun n => ((f (n + 1) - f n : ℤ) : ℝ)), sum_t, sum_const, card_range, nsmul_eq_mul] at this
  linarith

end Pair

/-- A larger height of `ω` never belongs to a smaller height of another law. -/
lemma height_mono {P : ℕ} {ω b : Fin P → ℝ} (pos : ∀ i, 0 < ω i) (hb : ∀ i, 0 ≤ b i) {s q : Fin P} {a a' : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (a0' : 0 ≤ a') (a1' : a' ≤ 1)
    (h : below ω s + a * ω s ≤ below ω q + a' * ω q) : below b s + a * b s ≤ below b q + a' * b q := by
  have ps := pos s; have pq := pos q
  have gn : ∀ s q : Fin P, 0 ≤ ∑ i, if s < i ∧ i < q then b i else 0 := fun s q => sum_nonneg fun i _ => by split_ifs; exacts [hb i, le_rfl]
  rcases lt_trichotomy s q with c | rfl | c
  · have := below_gap b c; have := gn s q
    nlinarith [hb s, hb q, mul_nonneg a0' (hb q)]
  · have : a ≤ a' := by nlinarith
    have := mul_le_mul_of_nonneg_right this (hb s); linarith
  · have e := below_gap ω c; have g := gap_nonneg pos q s
    have x : a' * ω q ≤ ω q := by nlinarith
    have y : 0 ≤ a * ω s := mul_nonneg a0 ps.le
    refine le_of_eq (cross pos (l := below ω q + a' * ω q) a0 a1 (by linarith) (by nlinarith) (by linarith) b |>.trans ?_)
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ pq.ne']

namespace Pair
variable {m : ℕ} (hm : 0 < m) {e : ℝ} (e0 : 0 < e) (e1 : e < 1)

include hm e0 e1 in
/-- A matched law stays between the two levels. -/
lemma between {L : ℤ → ℝ} {z : ℝ} (hz : MatchesTurns (below (len m)) (fam m e 0) (fam m e 1) L z) (s : Fin (4 * m)) {i : ℤ} (hi : L i ≤ through (fam m e 0) s) (hi' : through (fam m e 0) s < L (i + 1)) :
    L i ≤ through (fam m e 1) s - z ∧ through (fam m e 1) s - z ≤ L (i + 1) := by
  have pos := fam_pos hm e0 e1
  have B := fam_blend hm e0 e1
  have nn := (B 1).1
  have T : ∀ g (s : Fin (4 * m)), 0 ≤ through (fam m e g) s ∧ through (fam m e g) s ≤ 1 := fun g s =>
    ⟨sum_nonneg fun i _ => by split_ifs; exacts [(B g).1 i, le_rfl], (B g).2 ▸ sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, (B g).1 i]⟩
  have U : ∀ g (s : Fin (4 * m)) a, 0 ≤ a → a ≤ 1 → 0 ≤ below (fam m e g) s + a * fam m e g s ∧ below (fam m e g) s + a * fam m e g s ≤ 1 := fun g s a a0 a1 => by
    have b : 0 ≤ below (fam m e g) s := sum_nonneg fun i _ => by split_ifs; exacts [(B g).1 i, le_rfl]
    have c := (T g s).2; rw [through_eq] at c
    have d := (B g).1 s
    constructor
    · positivity
    · nlinarith
  have tp : 0 < through (fam m e 0) s := by
    have : 0 ≤ below (fam m e 0) s := sum_nonneg fun i _ => by split_ifs; exacts [(pos i).le, le_rfl]
    rw [through_eq]; linarith [pos s]
  constructor
  · obtain ⟨n, q, a, a0, a1, h, h'⟩ := hz i
    rw [heightIn_below (len_pos hm)] at h h'
    have u := U 0 q a a0 a1; have u' := U 1 q a a0 a1
    rcases lt_trichotomy n 0 with c | c | c
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith [(T 1 s).1]
    · subst c; push_cast at h h'
      have := height_mono pos nn a0 a1 zero_le_one le_rfl (s := q) (q := s) (by rw [one_mul, ← through_eq]; linarith)
      rw [one_mul, ← through_eq] at this; linarith
    · have c : (1:ℝ) ≤ n := by exact_mod_cast c
      have M : 0 < 4 * m := by omega
      have t := (T 0 s).2
      have n1 : (n:ℝ) = 1 := by linarith [u.1]
      have x := height_mono pos nn a0 a1 le_rfl zero_le_one (s := q) (q := ⟨0, M⟩) (by
        have : below (fam m e 0) ⟨0, M⟩ = 0 := sum_eq_zero fun i _ => if_neg (by rw [Fin.lt_def]; simp)
        rw [this]; linarith)
      have x' : below (fam m e 1) ⟨0, M⟩ = 0 := sum_eq_zero fun i _ => if_neg (by rw [Fin.lt_def]; simp)
      have y := height_mono pos nn zero_le_one le_rfl zero_le_one le_rfl (s := ⟨4 * m - 1, by omega⟩) (q := s) (by
        rw [one_mul, one_mul, ← through_eq, ← through_eq]; have := (T 0 ⟨4 * m - 1, by omega⟩).2; linarith [u.1])
      rw [one_mul, one_mul, ← through_eq, ← through_eq] at y
      have y' : through (fam m e 1) ⟨4 * m - 1, by omega⟩ = 1 := by
        rw [← (B 1).2]; exact sum_congr rfl fun i _ => if_pos (by rw [Fin.le_def]; have := i.2; simp only; omega)
      linarith
  · obtain ⟨n, q, a, a0, a1, h, h'⟩ := hz (i + 1)
    rw [heightIn_below (len_pos hm)] at h h'
    have u := U 0 q a a0 a1; have u' := U 1 q a a0 a1
    rcases lt_trichotomy n 0 with c | c | c
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith
    · subst c; push_cast at h h'
      have := height_mono pos nn zero_le_one le_rfl a0 a1 (s := s) (q := q) (by rw [one_mul, ← through_eq]; linarith)
      rw [one_mul, ← through_eq] at this; linarith
    · have c : (1:ℝ) ≤ n := by exact_mod_cast c
      linarith [(T 1 s).2]

include hm e0 e1 in
lemma other_cost {L : ℤ → ℝ} {z : ℝ} (hz : MatchesTurns (below (len m)) (fam m e 0) (fam m e 1) L z) {j : Fin (4 * m) → ℤ} (hj : CellsAt (fam m e 0) L j) :
    val m e ≤ linearCost (len m) (fam m e 0) (fam m e 1) L j z := by
  rw [← dist_eq hm, lawVar_below (len_pos hm) (len_one hm)]
  set d : Fin (4 * m) → ℝ := fun s => through (fam m e 1) s - through (fam m e 0) s with hd
  have a : ∑ s, len m s * (d s - z) ^ 2 ≤ linearCost (len m) (fam m e 0) (fam m e 1) L j z := sum_le_sum fun s _ => by
    have h := between hm e0 e1 hz s (hj s).1 (hj s).2
    refine mul_le_mul_of_nonneg_left ?_ (len_pos hm s).le
    have := mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)
    simp only [hd]; nlinarith
  refine le_trans ?_ a
  have b : ∑ s, len m s * (d s - z) ^ 2 = ∑ s, len m s * d s ^ 2 - 2 * z * ∑ s, len m s * d s + z ^ 2 := by
    have : ∀ s, len m s * (d s - z) ^ 2 = len m s * d s ^ 2 - 2 * z * (len m s * d s) + z ^ 2 * len m s := fun s => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, len_one hm, mul_one]
  rw [b]; nlinarith [sq_nonneg (∑ s, len m s * d s - z)]

end Pair

/-- **The rule of the least linear cost takes a bad blend.** For every even `k = 2m` there are two groups with the following property. The second group matches some `k` levels on the circle, and its
linear cost there equals its squared distance from the first one, `(1 - ε)² · 3/2` times the constant of the conjecture. For all other choices of `k` levels and of a matched blend the linear cost is at
least as large, and it is larger for every other blend, also for the first group itself. -/
theorem linear_cost_fails {m : ℕ} (hm : 0 < m) {e : ℝ} (e0 : 0 < e) (e1 : e < 1) :
    ∃ (len : Fin (4 * m) → ℝ) (β : Fin 2 → Fin (4 * m) → ℝ), (∀ s, 0 < len s) ∧ ∑ s, len s = 1 ∧ (∀ g, IsBlend (β g)) ∧
      lawVar (below len) (β 1) (β 0) = 3 / 2 * (1 - e) ^ 2 * (1 / (12 * (2 * m) ^ 2)) ∧
      (∃ L j z, TurnLevels (2 * m) L ∧ MatchesTurns (below len) (β 0) (β 1) L z ∧ CellsAt (β 0) L j ∧ linearCost len (β 0) (β 1) L j z = 3 / 2 * (1 - e) ^ 2 * (1 / (12 * (2 * m) ^ 2))) ∧
      ∀ v, IsBlend v → ∀ L j z, TurnLevels (2 * m) L → MatchesTurns (below len) (β 0) (mix β v) L z → CellsAt (β 0) L j →
        3 / 2 * (1 - e) ^ 2 * (1 / (12 * (2 * m) ^ 2)) ≤ linearCost len (β 0) (mix β v) L j z ∧
        (linearCost len (β 0) (mix β v) L j z = 3 / 2 * (1 - e) ^ 2 * (1 / (12 * (2 * m) ^ 2)) → v 0 = 0 ∧ v 1 = 1) := by
  open Pair in
  refine ⟨len m, fam m e, len_pos hm, len_one hm, fam_blend hm e0 e1, dist_eq hm, ⟨lev m, fun s => cel s, 0, lev_turn hm, lev_match hm, lev_cells hm e0 e1, lev_cost hm⟩, fun v hv L j z hL hz hj => ?_⟩
  have hs := hv.2; rw [Fin.sum_univ_two] at hs
  have v1 := hv.1 1; have v0 := hv.1 0
  have x := own_cost hm e0 e1 hL hj
  have mx : ∀ s a, heightIn (below (len m)) (mix (fam m e) v) s a = v 0 * heightIn (below (len m)) (fam m e 0) s a + v 1 * heightIn (below (len m)) (fam m e 1) s a := fun s a => by
    rw [heightIn_below (len_pos hm), heightIn_below (len_pos hm), heightIn_below (len_pos hm), below_mix, Fin.sum_univ_two]
    simp only [mix, Fin.sum_univ_two]; ring
  have tx : ∀ s, through (mix (fam m e) v) s = v 0 * through (fam m e 0) s + v 1 * through (fam m e 1) s := fun s => by rw [through_mix, Fin.sum_univ_two]
  rcases v1.eq_or_lt with h | h
  · have v0' : v 0 = 1 := by linarith
    have z0 : z = 0 := by
      obtain ⟨n, s, a, _, _, h1, h2⟩ := hz 0
      rw [mx, v0', ← h, one_mul, zero_mul, add_zero, h1] at h2; linarith
    have : linearCost (len m) (fam m e 0) (mix (fam m e) v) L j z = linearCost (len m) (fam m e 0) (fam m e 0) L j 0 := by
      unfold linearCost; simp only [tx, v0', ← h, z0, one_mul, zero_mul, add_zero]
    rw [this]; exact ⟨x.le, fun c => absurd c x.ne'⟩
  · have hz' : MatchesTurns (below (len m)) (fam m e 0) (fam m e 1) L (z / v 1) := fun i => by
      obtain ⟨n, s, a, a0, a1, h1, h2⟩ := hz i
      refine ⟨n, s, a, a0, a1, h1, ?_⟩
      rw [mx] at h2
      have : v 0 = 1 - v 1 := by linarith
      rw [this] at h2; field_simp; linear_combination h2 - (1 - v 1) * h1
    have y := other_cost hm e0 e1 hz' hj
    have c : linearCost (len m) (fam m e 0) (mix (fam m e) v) L j z = v 0 * linearCost (len m) (fam m e 0) (fam m e 0) L j 0 + v 1 * linearCost (len m) (fam m e 0) (fam m e 1) L j (z / v 1) := by
      unfold linearCost; rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      have : v 0 = 1 - v 1 := by linarith
      rw [tx, this]; field_simp; ring
    rw [c]
    change val m e ≤ _ ∧ (_ = val m e → _)
    have w : val m e = v 0 * val m e + v 1 * val m e := by rw [← add_mul, hs, one_mul]
    refine ⟨?_, fun q => ?_⟩
    · rw [w]; exact add_le_add (mul_le_mul_of_nonneg_left x.le v0) (mul_le_mul_of_nonneg_left y v1)
    · have : v 0 = 0 := by
        by_contra n
        have n : 0 < v 0 := lt_of_le_of_ne v0 (Ne.symm n)
        have := mul_lt_mul_of_pos_left x n; have := mul_le_mul_of_nonneg_left y v1; linarith
      exact ⟨this, by linarith⟩

end BlendAudit
