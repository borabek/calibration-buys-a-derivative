import BlendAudit.RateFree

/-!
# The constant in the lower bound

There are `2 n` groups, placed so that `1 / x` moves in equal steps. On the equal blend the centred
distribution function of `B` is `± (1/2 - u u' / 8)` on the cell between two groups. The least
squared distance from a constant on `m` cells is exactly `(m³ - m) / (192 n³)`, so a blend of few
groups is far from it.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Exact sums on one side -/

lemma core_sum (a h c : ℝ) (m : ℕ) (ha : ∀ i ≤ m, a + i * h ≠ 0) :
    ∑ i ∈ range m, h / ((a + i * h) * (a + (i + 1 : ℕ) * h)) *
      ((a + i * h) * (a + (i + 1 : ℕ) * h) / 8 - 1 / 2 - c) ^ 2 =
    h ^ 3 * ((m:ℝ) ^ 3 - m) / 192 +
      m * h / (a * (a + m * h)) * (a * (a + m * h) / 8 - 1 / 2 - c) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : a ≠ 0 := by simpa using ha 0 (Nat.zero_le _)
    have h1 := ha m (Nat.le_succ _)
    have h2 := ha (m + 1) le_rfl
    rw [sum_range_succ, ih fun i hi => ha i (hi.trans (Nat.le_succ _))]
    push_cast at h2 ⊢
    have e : a + ((m:ℝ) + 1) * h = a + m * h + h := by ring
    rw [e] at h2 ⊢
    clear e ih ha
    obtain ⟨A, hA⟩ : ∃ A, A = a + m * h := ⟨_, rfl⟩
    rw [← hA] at h1 h2 ⊢
    field_simp
    rw [hA]
    ring

lemma core_mean (a h : ℝ) (m : ℕ) (ha : ∀ i ≤ m, a + i * h ≠ 0) :
    ∑ i ∈ range m, h / ((a + i * h) * (a + (i + 1 : ℕ) * h)) *
      ((a + i * h) * (a + (i + 1 : ℕ) * h) / 8 - 1 / 2) =
    m * h / 8 - m * h / (2 * (a * (a + m * h))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : a ≠ 0 := by simpa using ha 0 (Nat.zero_le _)
    have h1 := ha m (Nat.le_succ _)
    have h2 := ha (m + 1) le_rfl
    rw [sum_range_succ, ih fun i hi => ha i (hi.trans (Nat.le_succ _))]
    push_cast at h2 ⊢
    have e : a + ((m:ℝ) + 1) * h = a + m * h + h := by ring
    rw [e] at h2 ⊢
    clear e ih ha
    obtain ⟨A, hA⟩ : ∃ A, A = a + m * h := ⟨_, rfl⟩
    rw [← hA] at h1 h2 ⊢
    field_simp
    rw [hA]
    ring

/-! ### The grid -/

section grid
variable (n : ℕ)

/-- `1 / max x (1 - x)` at the position `x` of group `i`. -/
noncomputable def uu (i : ℕ) : ℝ := if i ≤ n then ((n:ℝ) + i) / n else (3 * n - i) / n
/-- The position of group `i`. -/
noncomputable def xx (i : ℕ) : ℝ := if i ≤ n then i / ((n:ℝ) + i) else n / (3 * n - i)
/-- The length of cell `i`. -/
noncomputable def len (i : ℕ) : ℝ := xx n (i + 1) - xx n i
/-- The centred distribution function of the equal blend on cell `i`. -/
noncomputable def bb (i : ℕ) : ℝ :=
  if i < n then uu n i * uu n (i + 1) / 8 - 1 / 2 else 1 / 2 - uu n i * uu n (i + 1) / 8

variable {n}

lemma uu_left {i : ℕ} (hn : 1 ≤ n) (h : i ≤ n) : uu n i = 1 + i * (1 / n) := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [uu, ite_eq_left h]; field_simp

lemma uu_right {i : ℕ} (hn : 1 ≤ n) (h : n ≤ i) : uu n i = 3 + i * (-(1 / n)) := by
  have h0 : (n:ℝ) ≠ 0 := by positivity
  rcases h.eq_or_lt with rfl | h
  · rw [uu, ite_eq_left le_rfl]; field_simp; ring
  · rw [uu, ite_eq_right (not_le.mpr h)]; field_simp; ring

lemma uu_pos {i : ℕ} (hn : 1 ≤ n) (h : i ≤ 2 * n) : 1 ≤ uu n i ∧ uu n i ≤ 2 := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_total i n with h1 | h1
  · have : (i:ℝ) * (1 / n) ≤ 1 := by
      rw [mul_one_div, div_le_one h0]; exact_mod_cast h1
    have : 0 ≤ (i:ℝ) * (1 / n) := by positivity
    rw [uu_left hn h1]; constructor <;> linarith
  · have a : (i:ℝ) * (1 / n) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ h0]; exact_mod_cast h
    have b : 1 ≤ (i:ℝ) * (1 / n) := by
      rw [mul_one_div, le_div_iff₀ h0, one_mul]; exact_mod_cast h1
    rw [uu_right hn h1]; constructor <;> linarith

lemma xx_left {i : ℕ} (hn : 1 ≤ n) (h : i ≤ n) : xx n i = 1 - 1 / uu n i := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (0:ℝ) < (n:ℝ) + i := by positivity
  rw [xx, uu, ite_eq_left h, ite_eq_left h]; field_simp; ring

lemma xx_right {i : ℕ} (hn : 1 ≤ n) (h : n ≤ i) (h2 : i ≤ 2 * n) : xx n i = 1 / uu n i := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  rcases h.eq_or_lt with rfl | h
  · rw [xx, uu, ite_eq_left le_rfl, ite_eq_left le_rfl]; field_simp
  · have : (i:ℝ) ≤ 2 * n := by exact_mod_cast h2
    have h1 : (0:ℝ) < 3 * n - i := by linarith
    rw [xx, uu, ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h)]; field_simp

lemma len_left {i : ℕ} (hn : 1 ≤ n) (h : i < n) : len n i = 1 / n / (uu n i * uu n (i + 1)) := by
  have h1 := (uu_pos hn (by omega : i ≤ 2 * n)).1
  have h2 := (uu_pos hn (by omega : i + 1 ≤ 2 * n)).1
  have e : uu n (i + 1) = uu n i + 1 / n := by
    rw [uu_left hn h.le, uu_left hn h]; push_cast; ring
  rw [len, xx_left hn h.le, xx_left hn h]
  have h3 : uu n i ≠ 0 := by linarith
  have h4 : uu n (i + 1) ≠ 0 := by linarith
  have : (1:ℝ) / n = uu n (i + 1) - uu n i := by rw [e]; ring
  rw [this]; field_simp; ring

lemma len_right {i : ℕ} (hn : 1 ≤ n) (h : n ≤ i) (h' : i < 2 * n) :
    len n i = 1 / n / (uu n i * uu n (i + 1)) := by
  have h1 := (uu_pos hn h'.le).1
  have h2 := (uu_pos hn h').1
  have e : uu n (i + 1) = uu n i - 1 / n := by
    rw [uu_right hn h, uu_right hn (by omega)]; push_cast; ring
  rw [len, xx_right hn h h'.le, xx_right hn (by omega) h']
  have h3 : uu n i ≠ 0 := by linarith
  have h4 : uu n (i + 1) ≠ 0 := by linarith
  have : (1:ℝ) / n = uu n i - uu n (i + 1) := by rw [e]; ring
  rw [this]; field_simp

lemma len_pos {i : ℕ} (hn : 1 ≤ n) (h : i < 2 * n) : 0 < len n i := by
  have h1 := (uu_pos hn h.le).1
  have h2 := (uu_pos hn (by omega : i + 1 ≤ 2 * n)).1
  have : 0 < 1 / (n:ℝ) / (uu n i * uu n (i + 1)) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have := mul_pos (by linarith : 0 < uu n i) (by linarith : 0 < uu n (i + 1))
    positivity
  rcases lt_or_ge i n with h3 | h3
  · rwa [len_left hn h3]
  · rwa [len_right hn h3 h]

lemma xx_zero : xx n 0 = 0 := by simp [xx]
lemma xx_top (hn : 1 ≤ n) : xx n (2 * n) = 1 := by
  rw [xx_right hn (by omega) le_rfl, uu_right hn (by omega)]
  have : (n:ℝ) ≠ 0 := by positivity
  push_cast; field_simp; norm_num

lemma xx_mono (hn : 1 ≤ n) {i j : ℕ} (h : i ≤ j) (hj : j ≤ 2 * n) : xx n i ≤ xx n j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := len_pos hn (by omega : j < 2 * n)
    rw [len] at this
    linarith [ih (by omega)]

lemma sum_len (r s : ℕ) (h : r ≤ s) : ∑ i ∈ Ico r s, len n i = xx n s - xx n r := by
  simp only [len]; exact sum_Ico_sub (xx n) h

/-- Exact error of a constant on cells left of the middle. -/
lemma piece_left (hn : 1 ≤ n) (r m : ℕ) (h : r + m ≤ n) (c : ℝ) :
    ∑ i ∈ Ico r (r + m), len n i * (bb n i - c) ^ 2 = (1 / n) ^ 3 * ((m:ℝ) ^ 3 - m) / 192 +
      m * (1 / n) / (uu n r * uu n (r + m)) * (uu n r * uu n (r + m) / 8 - 1 / 2 - c) ^ 2 := by
  have e : ∀ i ≤ m, uu n (r + i) = uu n r + i * (1 / n) := fun i hi => by
    rw [uu_left hn (by omega), uu_left hn (by omega)]; push_cast; ring
  have := core_sum (uu n r) (1 / n) c m fun i hi => by
    rw [← e i hi]; linarith [(uu_pos hn (by omega : r + i ≤ 2 * n)).1]
  rw [e m le_rfl, ← this, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [len_left hn (by omega), bb, ite_eq_left (by omega), ← e i hi'.le, ← e (i + 1) hi']
  rfl

/-- Exact error of a constant on cells right of the middle. -/
lemma piece_right (hn : 1 ≤ n) (r m : ℕ) (h0 : n ≤ r) (h : r + m ≤ 2 * n) (c : ℝ) :
    ∑ i ∈ Ico r (r + m), len n i * (bb n i - c) ^ 2 = (1 / n) ^ 3 * ((m:ℝ) ^ 3 - m) / 192 +
      m * (1 / n) / (uu n r * uu n (r + m)) * (uu n r * uu n (r + m) / 8 - 1 / 2 + c) ^ 2 := by
  have e : ∀ i ≤ m, uu n (r + i) = uu n r + i * (-(1 / n)) := fun i hi => by
    rw [uu_right hn (by omega), uu_right hn (by omega)]; push_cast; ring
  have := core_sum (uu n r) (-(1 / n)) (-c) m fun i hi => by
    rw [← e i hi]; linarith [(uu_pos hn (by omega : r + i ≤ 2 * n)).1]
  have h2 : ∑ i ∈ Ico r (r + m), len n i * (bb n i - c) ^ 2 =
      -∑ i ∈ range m, -(1 / (n:ℝ)) / ((uu n r + i * (-(1 / n))) * (uu n r + (i + 1 : ℕ) * (-(1 / n)))) *
      ((uu n r + i * (-(1 / n))) * (uu n r + (i + 1 : ℕ) * (-(1 / n))) / 8 - 1 / 2 - (-c)) ^ 2 := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [len_right hn (by omega) (by omega), bb, ite_eq_right (by omega), ← e i hi'.le,
      ← e (i + 1) hi']
    show _ = -(_ / (_ * uu n (r + i + 1)) * (_ * uu n (r + i + 1) / 8 - _ - _) ^ 2)
    ring
  rw [h2, this, e m le_rfl]
  ring

/-- **The error of a constant on `m` cells**, wherever they are. -/
lemma piece_bound (hn : 1 ≤ n) (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ 2 * n) (c : ℝ) :
    (((s:ℝ) - r) ^ 3 - (s - r)) / (192 * (n:ℝ) ^ 3) ≤
      ∑ i ∈ Ico r s, len n i * (bb n i - c) ^ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have pos : ∀ a b : ℕ, ∀ m : ℕ, a ≤ 2 * n → b ≤ 2 * n → 0 ≤ (m:ℝ) * (1 / n) / (uu n a * uu n b) :=
    fun a b m ha hb => by
      have := mul_pos (by linarith [(uu_pos hn ha).1] : 0 < uu n a)
        (by linarith [(uu_pos hn hb).1] : 0 < uu n b)
      positivity
  rcases le_total s n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [piece_left hn r m h]
    have := mul_nonneg (pos r (r + m) m (by omega) hs)
      (sq_nonneg (uu n r * uu n (r + m) / 8 - 1 / 2 - c))
    have e : (((r + m : ℕ) : ℝ) - r) = m := by push_cast; ring
    rw [e, show ((m:ℝ) ^ 3 - m) / (192 * (n:ℝ) ^ 3) = (1 / n) ^ 3 * ((m:ℝ) ^ 3 - m) / 192 by
      field_simp]
    linarith
  rcases le_total n r with h' | h'
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [piece_right hn r m h' hs]
    have := mul_nonneg (pos r (r + m) m (by omega) hs)
      (sq_nonneg (uu n r * uu n (r + m) / 8 - 1 / 2 + c))
    have e : (((r + m : ℕ) : ℝ) - r) = m := by push_cast; ring
    rw [e, show ((m:ℝ) ^ 3 - m) / (192 * (n:ℝ) ^ 3) = (1 / n) ^ 3 * ((m:ℝ) ^ 3 - m) / 192 by
      field_simp]
    linarith
  -- a piece across the middle
  obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_add_of_le h'
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le h
  have p1 := piece_left hn r m₁ (by omega) c
  have p2 := piece_right hn n m₂ le_rfl hs c
  rw [← hm₁] at p1
  rw [← sum_Ico_consecutive _ h' h, p1, p2]
  have hmid : uu n n = 2 := by rw [uu_left hn le_rfl]; field_simp; norm_num
  set y₁ : ℝ := m₁ * (1 / n) with hy₁
  set y₂ : ℝ := m₂ * (1 / n) with hy₂
  have e1 : uu n r = 2 - y₁ := by
    rw [uu_left hn h', hy₁]
    have : (n:ℝ) = r + m₁ := by exact_mod_cast hm₁
    have h3 : (n:ℝ) * (1 / n) = 1 := by field_simp
    have : (r:ℝ) * (1 / n) + m₁ * (1 / n) = 1 := by rw [← add_mul, ← this, h3]
    linarith
  have e2 : uu n (n + m₂) = 2 - y₂ := by
    rw [uu_right hn (by omega), hy₂]
    have h3 : (n:ℝ) * (1 / n) = 1 := by field_simp
    push_cast
    linear_combination -h3
  have y1 : 0 ≤ y₁ := by positivity
  have y2 : 0 ≤ y₂ := by positivity
  have b1 := (uu_pos hn (by omega : r ≤ 2 * n)).1
  have b2 := (uu_pos hn hs).1
  rw [e1] at b1
  rw [e2] at b2
  rw [hmid, e1, e2]
  have d1 : y₁ / 4 ≤ y₁ / ((2 - y₁) * 2) :=
    div_le_div_of_nonneg_left y1 (by linarith) (by linarith)
  have d2 : y₂ / 4 ≤ y₂ / (2 * (2 - y₂)) :=
    div_le_div_of_nonneg_left y2 (by linarith) (by linarith)
  have q1 := mul_le_mul_of_nonneg_right d1 (sq_nonneg ((2 - y₁) * 2 / 8 - 1 / 2 - c))
  have q2 := mul_le_mul_of_nonneg_right d2 (sq_nonneg (2 * (2 - y₂) / 8 - 1 / 2 + c))
  have key : y₁ / 4 * ((2 - y₁) * 2 / 8 - 1 / 2 - c) ^ 2 + y₂ / 4 * (2 * (2 - y₂) / 8 - 1 / 2 + c) ^ 2 =
      3 * y₁ * y₂ * (y₁ + y₂) / 192 + (y₁ + y₂) / 4 * (c - (y₂ - y₁) / 4) ^ 2 := by ring
  have q3 := mul_nonneg (by linarith : 0 ≤ (y₁ + y₂) / 4) (sq_nonneg (c - (y₂ - y₁) / 4))
  have e3 : ((((n + m₂ : ℕ) : ℝ) - r) ^ 3 - (((n + m₂ : ℕ) : ℝ) - r)) / (192 * (n:ℝ) ^ 3) =
      (1 / n) ^ 3 * ((m₁:ℝ) ^ 3 - m₁) / 192 + (1 / n) ^ 3 * ((m₂:ℝ) ^ 3 - m₂) / 192 +
        3 * y₁ * y₂ * (y₁ + y₂) / 192 := by
    have : ((n + m₂ : ℕ) : ℝ) - r = m₁ + m₂ := by
      have : (n:ℝ) = r + m₁ := by exact_mod_cast hm₁
      push_cast; linarith
    rw [this, hy₁, hy₂]; field_simp; ring
  rw [e3]
  linarith

/-- **Few jumps are far from the equal blend.** `J` contains all jumps of `ψ`. -/
lemma jumps_bound (hn : 1 ≤ n) (ψ : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H) (N : ℕ) :
    ∀ J : Finset ℕ, (∀ i, i + 1 < N → i + 1 ∉ J → ψ (i + 1) = ψ i) → N ≤ 2 * n →
      ((3 * H ^ 2 - 1) * N - 2 * H ^ 3 * (J.card + 1)) / (192 * (n:ℝ) ^ 3) ≤
        ∑ i ∈ range N, len n i * (bb n i - ψ i) ^ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hD : (0:ℝ) < 192 * (n:ℝ) ^ 3 := by positivity
  -- one constant piece
  have one : ∀ r s, r ≤ s → s ≤ 2 * n → (∀ i ∈ Ico r s, ψ i = ψ r) →
      ((3 * H ^ 2 - 1) * ((s:ℝ) - r) - 2 * H ^ 3) / (192 * (n:ℝ) ^ 3) ≤
        ∑ i ∈ Ico r s, len n i * (bb n i - ψ i) ^ 2 := fun r s hrs hs hc => by
    rw [sum_congr rfl fun i hi => by rw [hc i hi]]
    refine le_trans (div_le_div_of_nonneg_right ?_ hD.le) (piece_bound hn r s hrs hs (ψ r))
    have : (0:ℝ) ≤ s - r := by rw [sub_nonneg]; exact_mod_cast hrs
    nlinarith [mul_nonneg (sq_nonneg ((s:ℝ) - r - H)) (by linarith : 0 ≤ (s:ℝ) - r + 2 * H)]
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro J hJ hN
    have const : ∀ r, (∀ j ∈ J, j < N → j ≤ r) → ∀ i ∈ Ico r N, ψ i = ψ r := by
      intro r hr i hi
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      induction i, h1 using Nat.le_induction with
      | base => rfl
      | succ i hri ih' =>
        rw [← ih' (mem_Ico.mpr ⟨hri, by omega⟩) (by omega)]
        refine hJ i h2 fun hmem => ?_
        have := hr _ hmem h2
        omega
    by_cases hE : (J.filter fun j => 1 ≤ j ∧ j < N).Nonempty
    · obtain ⟨r, hr, hmax⟩ := exists_max_image _ id hE
      obtain ⟨hrJ, hr1, hrN⟩ := by simpa using hr
      have p1 := ih r hrN (J.erase r) (fun i hi hne => hJ i (by omega) fun hmem =>
        hne (mem_erase.mpr ⟨by omega, hmem⟩)) (by omega)
      have p2 := one r N hrN.le hN (const r fun j hj hjN => by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · omega
        · exact hmax j (by simp [hj, hjN]; omega))
      have hc : ((J.erase r).card : ℝ) = J.card - 1 := by
        rw [card_erase_of_mem hrJ, Nat.cast_sub (card_pos.mpr ⟨r, hrJ⟩)]; simp
      rw [hc] at p1
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le r) hrN.le, ← range_eq_Ico]
      refine le_trans (le_of_eq ?_) (add_le_add p1 p2)
      rw [← add_div]; congr 1; ring
    · have p := one 0 N (Nat.zero_le _) hN (const 0 fun j hj hjN => by
        by_contra hne
        exact hE ⟨j, by simp [hj, hjN]; omega⟩)
      rw [← range_eq_Ico] at p
      refine le_trans (div_le_div_of_nonneg_right ?_ hD.le) p
      have : 0 ≤ H ^ 3 * (J.card : ℝ) := by positivity
      push_cast
      nlinarith

/-! ### Products with the equal blend -/

lemma tail_mean (hn : 1 ≤ n) (g : ℕ) (hg : g ≤ 2 * n) :
    ∑ i ∈ Ico g (2 * n), len n i * bb n i =
      (uu n g - 1) * (4 - uu n g) / (8 * uu n g) := by
  have right : ∀ r, n ≤ r → r ≤ 2 * n → ∑ i ∈ Ico r (2 * n), len n i * bb n i =
      (uu n r - 1) * (4 - uu n r) / (8 * uu n r) := fun r h0 h => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    have e : ∀ i ≤ m, uu n (r + i) = uu n r + i * (-(1 / n)) := fun i hi => by
      rw [uu_right hn (by omega), uu_right hn (by omega)]; push_cast; ring
    have c := core_mean (uu n r) (-(1 / n)) m fun i hi => by
      rw [← e i hi]; linarith [(uu_pos hn (by omega : r + i ≤ 2 * n)).1]
    have top : uu n (2 * n) = 1 := by
      rw [uu_right hn (by omega)]
      have : (n:ℝ) ≠ 0 := by positivity
      push_cast; field_simp; norm_num
    have e1 := e m le_rfl
    rw [← hm, top] at e1
    have hu := (uu_pos hn h).1
    have : (m:ℝ) * (-(1 / n)) = 1 - uu n r := by linarith
    rw [this] at c
    have h3 : uu n r ≠ 0 := by linarith
    calc ∑ i ∈ Ico r (2 * n), len n i * bb n i = _ := by
          rw [hm, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          rw [len_right hn (by omega) (by omega), bb, ite_eq_right (by omega), ← e i hi'.le,
            ← e (i + 1) hi']
          show _ = _ / (_ * uu n (r + i + 1)) * (_ * uu n (r + i + 1) / 8 - _)
          ring
      _ = _ := c
      _ = _ := by rw [show uu n r + (1 - uu n r) = 1 by ring]; field_simp; ring
  rcases le_total n g with h | h
  · exact right g h hg
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    have hmid : uu n n = 2 := by
      have : (n:ℝ) ≠ 0 := by positivity
      rw [uu_left hn le_rfl]; field_simp; norm_num
    have e : ∀ i ≤ m, uu n (g + i) = uu n g + i * (1 / n) := fun i hi => by
      rw [uu_left hn (by omega), uu_left hn (by omega)]; push_cast; ring
    have c := core_mean (uu n g) (1 / n) m fun i hi => by
      rw [← e i hi]; linarith [(uu_pos hn (by omega : g + i ≤ 2 * n)).1]
    have e1 := e m le_rfl
    rw [← hm, hmid] at e1
    have hu := (uu_pos hn hg).1
    have h3 : uu n g ≠ 0 := by linarith
    have : (m:ℝ) * (1 / n) = 2 - uu n g := by linarith
    rw [this] at c
    have l : ∑ i ∈ Ico g n, len n i * bb n i =
        (2 - uu n g) / 8 - (2 - uu n g) / (2 * (uu n g * (uu n g + (2 - uu n g)))) := by
      calc ∑ i ∈ Ico g n, len n i * bb n i = _ := by
            have hI : Ico g n = Ico g (g + m) := by rw [← hm]
            rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
            refine sum_congr rfl fun i hi => ?_
            have hi' := mem_range.mp hi
            rw [len_left hn (by omega), bb, ite_eq_left (by omega), ← e i hi'.le, ← e (i + 1) hi']
            rfl
        _ = _ := c
    rw [← sum_Ico_consecutive _ h (by omega : n ≤ 2 * n), l, right n le_rfl (by omega), hmid]
    rw [show uu n g + (2 - uu n g) = 2 by ring]
    field_simp; ring

/-- The centred distribution function of group `g` on cell `i`. -/
noncomputable def ff (n g i : ℕ) : ℝ := uu n g / 2 * ((if g ≤ i then 1 else 0) - (1 - xx n g))

lemma sum_tail (f : ℕ → ℝ) (g : ℕ) (hg : g ≤ 2 * n) :
    ∑ i ∈ range (2 * n), f i * (if g ≤ i then (1:ℝ) else 0) = ∑ i ∈ Ico g (2 * n), f i := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le g) hg]
  rw [sum_eq_zero fun i hi => by rw [ite_eq_right (by simp at hi; omega), mul_zero], zero_add]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_Ico.mp hi).1, mul_one]

lemma ff_mean (hn : 1 ≤ n) (g : ℕ) (hg : g ≤ 2 * n) :
    ∑ i ∈ range (2 * n), len n i * ff n g i = 0 := by
  have h1 := sum_tail (len n) g hg
  rw [sum_len _ _ hg, xx_top hn] at h1
  have h2 := sum_len (n := n) 0 (2 * n) (Nat.zero_le _)
  rw [← range_eq_Ico, xx_top hn, xx_zero, sub_zero] at h2
  have : ∑ i ∈ range (2 * n), len n i * ff n g i = uu n g / 2 *
      (∑ i ∈ range (2 * n), len n i * (if g ≤ i then (1:ℝ) else 0) -
        (1 - xx n g) * ∑ i ∈ range (2 * n), len n i) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [ff]; ring
  rw [this, h1, h2]; ring

lemma ff_bb (hn : 1 ≤ n) (g : ℕ) (hg : g ≤ 2 * n) :
    ∑ i ∈ range (2 * n), len n i * ff n g i * bb n i = (uu n g - 1) * (4 - uu n g) / 16 := by
  have h1 := sum_tail (fun i => len n i * bb n i) g hg
  rw [tail_mean hn g hg] at h1
  have h2 := tail_mean hn 0 (Nat.zero_le _)
  rw [← range_eq_Ico, uu_left hn (Nat.zero_le _)] at h2
  have h3 : uu n g ≠ 0 := by linarith [(uu_pos hn hg).1]
  have : ∑ i ∈ range (2 * n), len n i * ff n g i * bb n i = uu n g / 2 *
      (∑ i ∈ range (2 * n), len n i * bb n i * (if g ≤ i then (1:ℝ) else 0) -
        (1 - xx n g) * ∑ i ∈ range (2 * n), len n i * bb n i) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [ff]; ring
  rw [this, h1, h2]; simp; field_simp; ring

lemma bb_step (hn : 1 ≤ n) (i : ℕ) :
    bb n (i + 1) - bb n i = uu n (i + 1) / 2 / (2 * n) := by
  have h0 : (n:ℝ) ≠ 0 := by positivity
  unfold bb
  rcases lt_trichotomy (i + 1) n with h | h | h
  · rw [ite_eq_left h, ite_eq_left (by omega), uu_left hn (by omega : i ≤ n), uu_left hn h.le,
      uu_left hn (by omega : i + 1 + 1 ≤ n)]
    push_cast; field_simp; ring
  · have h1 : (n:ℝ) = i + 1 := by exact_mod_cast h.symm
    rw [ite_eq_right (by omega), ite_eq_left (by omega), uu_left hn (by omega : i ≤ n),
      uu_left hn h.le, uu_right hn (by omega : n ≤ i + 1 + 1)]
    have h2 : (i:ℝ) + 1 ≠ 0 := by rw [← h1]; exact h0
    push_cast; rw [h1]; field_simp; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), uu_right hn (by omega : n ≤ i),
      uu_right hn h.le, uu_right hn (by omega : n ≤ i + 1 + 1)]
    push_cast; field_simp; ring

/-- `bb` is the equal blend of the groups. -/
lemma blend_eq (hn : 1 ≤ n) (i : ℕ) (hi : i < 2 * n) :
    ∑ g ∈ range (2 * n), 1 / (2 * (n:ℝ)) * ff n g i = bb n i := by
  set d : ℕ → ℝ := fun i => ∑ g ∈ range (2 * n), 1 / (2 * (n:ℝ)) * ff n g i - bb n i with hd
  have st : ∀ i, i + 1 < 2 * n → d (i + 1) = d i := fun i hi => by
    have : ∑ g ∈ range (2 * n), 1 / (2 * (n:ℝ)) * ff n g (i + 1) -
        ∑ g ∈ range (2 * n), 1 / (2 * (n:ℝ)) * ff n g i = uu n (i + 1) / 2 / (2 * n) := by
      rw [← sum_sub_distrib, sum_eq_single (i + 1)]
      · simp only [ff]; rw [ite_eq_left le_rfl, ite_eq_right (by omega)]; ring
      · intro g _ hne
        simp only [ff]
        by_cases h : g ≤ i
        · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
        · rw [ite_eq_right h, ite_eq_right (by omega)]; ring
      · intro h; exact absurd (mem_range.mpr hi) h
    have := bb_step hn i
    simp only [hd]; linarith
  have cst : ∀ i, i < 2 * n → d i = d 0 := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro h; rw [st i h, ih (by omega)]
  have h1 : ∑ i ∈ range (2 * n), len n i * d i = 0 := by
    have e : ∑ i ∈ range (2 * n), len n i * d i =
        ∑ g ∈ range (2 * n), 1 / (2 * (n:ℝ)) * ∑ i ∈ range (2 * n), len n i * ff n g i -
          ∑ i ∈ range (2 * n), len n i * bb n i := by
      simp only [hd, mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => by ring
    have h2 := tail_mean hn 0 (Nat.zero_le _)
    rw [← range_eq_Ico, uu_left hn (Nat.zero_le _)] at h2
    rw [e, h2, sum_eq_zero fun g hg => by rw [ff_mean hn g (mem_range.mp hg).le, mul_zero]]
    simp
  rw [sum_congr rfl fun i hi => by rw [cst i (mem_range.mp hi)], ← sum_mul, range_eq_Ico,
    sum_len _ _ (Nat.zero_le _), xx_top hn, xx_zero, sub_zero, one_mul] at h1
  have := cst i hi
  rw [h1] at this
  simp only [hd] at this
  linarith

lemma bb_energy (hn : 1 ≤ n) :
    ∑ i ∈ range (2 * n), len n i * bb n i ^ 2 = (7 - 1 / (n:ℝ) ^ 2) / 96 := by
  have h0 : (n:ℝ) ≠ 0 := by positivity
  have a := piece_left hn 0 n (by omega) 0
  have b := piece_right hn n n le_rfl (by omega) 0
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)]
  simp only [sub_zero, zero_add, add_zero] at a b
  rw [two_mul, a, b, ← two_mul, uu_left hn (Nat.zero_le n), uu_left hn le_rfl,
    uu_right hn (by omega : n ≤ 2 * n)]
  push_cast; field_simp; norm_num
  ring

end grid

/-! ### The two scores -/

lemma integral_const_on {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (h : ∀ t ∈ Set.Ioo a b, f t = c) :
    ∫ t in a..b, f t = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h]
  simp [hab]

section family
variable {n : ℕ}

/-- Mass of `B`: the share `u / 2` of group `g` has the score `x`, the rest `0` or `1`. -/
noncomputable def shareB (n : ℕ) (g : Fin (2 * n)) : Fin (2 * n) ⊕ Bool → ℝ
  | .inl i => if i = g then uu n g / 2 else 0
  | .inr true => 1 / 2 - uu n g / 2 * xx n g
  | .inr false => 1 / 2 - uu n g / 2 * (1 - xx n g)

noncomputable def ptB (n : ℕ) : Fin (2 * n) ⊕ Bool → ℝ
  | .inl i => xx n i
  | .inr true => 1
  | .inr false => 0

lemma xx_unit (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) : 0 ≤ xx n i ∧ xx n i ≤ 1 :=
  ⟨by rw [← xx_zero (n := n)]; exact xx_mono hn (Nat.zero_le _) hi,
    by rw [← xx_top hn]; exact xx_mono hn hi le_rfl⟩

/-- `x` and `1 - x` are at most `1 / u`. -/
lemma uu_xx (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) :
    uu n i * xx n i ≤ 1 ∧ uu n i * (1 - xx n i) ≤ 1 := by
  obtain ⟨h1, h2⟩ := uu_pos hn hi
  have h3 : uu n i ≠ 0 := by linarith
  rcases le_total i n with h | h
  · rw [xx_left hn h]
    have a : uu n i * (1 - 1 / uu n i) = uu n i - 1 := by field_simp
    have b : uu n i * (1 - (1 - 1 / uu n i)) = 1 := by field_simp; ring
    rw [a, b]; constructor <;> linarith
  · rw [xx_right hn h hi]
    have a : uu n i * (1 - 1 / uu n i) = uu n i - 1 := by field_simp
    have b : uu n i * (1 / uu n i) = 1 := by field_simp
    rw [a, b]; constructor <;> linarith

noncomputable def scoreB (hn : 1 ≤ n) : Model (Fin (2 * n)) (Fin (2 * n) ⊕ Bool) :=
  calibratedModel (ptB n) (shareB n)
    (fun s => by
      rcases s with i | _ | _
      · exact (xx_unit hn i.2.le).1
      · exact le_rfl
      · exact zero_le_one)
    (fun s => by
      rcases s with i | _ | _
      · exact (xx_unit hn i.2.le).2
      · exact zero_le_one
      · exact le_rfl)
    (fun g s => by
      have h := uu_xx hn g.2.le
      have h' := (uu_pos hn g.2.le).1
      rcases s with i | _ | _
      · show 0 ≤ if i = g then uu n g / 2 else 0
        split_ifs <;> linarith
      · show 0 ≤ 1 / 2 - uu n g / 2 * (1 - xx n g); linarith
      · show 0 ≤ 1 / 2 - uu n g / 2 * xx n g; linarith)
    (fun g => by
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, shareB, sum_ite_eq', mem_univ, ite_true]
      ring)

noncomputable def ptA : Fin 3 → ℝ := ![0, 1 / 2, 1]
noncomputable def shareA {ι : Type*} (a : ι → ℝ) (g : ι) : Fin 3 → ℝ :=
  ![1 / 2 - a g, 2 * a g, 1 / 2 - a g]

noncomputable def scoreA {ι : Type*} (a : ι → ℝ) (h0 : ∀ g, 0 ≤ a g) (h1 : ∀ g, a g ≤ 1 / 2) :
    Model ι (Fin 3) :=
  calibratedModel ptA (shareA a)
    (fun s => by fin_cases s <;> simp [ptA])
    (fun s => by fin_cases s <;> norm_num [ptA])
    (fun g s => by
      have := h0 g; have := h1 g
      fin_cases s <;> simp [shareA] <;> linarith)
    (fun g => by simp [Fin.sum_univ_three, shareA]; ring)

lemma calibrated_cdf {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (m : ι → S → ℝ) (h0 h1 hm hs)
    (w : ι → ℝ) (t : ℝ) : (calibratedModel x m h0 h1 hm hs).cdf w t =
      ∑ g, w g * ∑ s, m g s * step (x s) t := by
  refine sum_congr rfl fun g _ => ?_
  congr 1
  refine sum_congr rfl fun s _ => ?_
  show (x s * m g s + (1 - x s) * m g s) * step (x s) t = m g s * step (x s) t
  ring

lemma rateB (hn : 1 ≤ n) (g : Fin (2 * n)) : ∑ s, (scoreB hn).pos g s = 1 / 2 := by
  show ∑ s, ptB n s * shareB n g s = 1 / 2
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, shareB, ptB, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  ring

lemma rateA {ι : Type*} (a : ι → ℝ) (h0 h1) (g : ι) :
    ∑ s, (scoreA a h0 h1).pos g s = 1 / 2 := by
  show ∑ s, ptA s * shareA a g s = 1 / 2
  simp [Fin.sum_univ_three, ptA, shareA]

/-- The centred distribution function of `B` on a blend. -/
noncomputable def fv (n : ℕ) (v : Fin (2 * n) → ℝ) (i : ℕ) : ℝ := ∑ g, v g * ff n g i

lemma cdfB (hn : 1 ≤ n) {v : Fin (2 * n) → ℝ} (hv : IsBlend v) {i : ℕ} (hi : i < 2 * n) {t : ℝ}
    (ht : t ∈ Set.Ioo (xx n i) (xx n (i + 1))) : (scoreB hn).cdf v t = 1 / 2 + fv n v i := by
  rw [scoreB, calibrated_cdf]
  have h0 : 0 < t := (xx_unit hn hi.le).1.trans_lt ht.1
  have h1 : t < 1 := ht.2.trans_le (xx_unit hn hi).2
  have e : ∀ g : Fin (2 * n), ∑ s, shareB n g s * step (ptB n s) t = 1 / 2 + ff n g i := fun g => by
    have : step (xx n g) t = if g.val ≤ i then 1 else 0 := by
      rw [step]
      by_cases h : g.val ≤ i
      · rw [ite_eq_left h, ite_eq_left ((xx_mono hn h hi.le).trans ht.1.le)]
      · rw [ite_eq_right h, ite_eq_right (not_le.mpr
          (ht.2.trans_le (xx_mono hn (by omega) g.2.le)))]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, shareB, ptB, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
    rw [this, step, step, ite_eq_right (not_le.mpr h1), ite_eq_left h0.le, ff]
    ring
  simp only [e, mul_add, sum_add_distrib, ← sum_mul, hv.2, one_mul, fv]

lemma aurocB (hn : 1 ≤ n) {v : Fin (2 * n) → ℝ} (hv : IsBlend v) :
    (scoreB hn).auroc v = 1 - 2 * ∑ i ∈ range (2 * n), len n i * fv n v i ^ 2 := by
  have hp : (scoreB hn).prev v = 1 / 2 := by
    simp only [Model.prev, rateB, ← sum_mul, hv.2, one_mul]
  have hN := ((scoreB hn).nice_cdf v).sub (((scoreB hn).nice_cdf v).mul ((scoreB hn).nice_cdf v))
  have hint : ∀ i < 2 * n, IntervalIntegrable (fun t => (scoreB hn).cdf v t -
      (scoreB hn).cdf v t * (scoreB hn).cdf v t) volume (xx n i) (xx n (i + 1)) := fun i hi => by
    refine hN.integrable.mono_set ?_
    rw [Set.uIcc_of_le (xx_mono hn (Nat.le_succ i) hi), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (xx_unit hn hi.le).1 (xx_unit hn hi).2
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := 2 * n) hint
  rw [xx_zero, xx_top hn] at h
  rw [(scoreB hn).auroc_eq hv (by rw [hp]; norm_num) (by rw [hp]; norm_num), hp, ← h]
  have e : ∀ i ∈ range (2 * n), ∫ t in (xx n i)..(xx n (i + 1)), ((scoreB hn).cdf v t -
      (scoreB hn).cdf v t * (scoreB hn).cdf v t) = len n i * (1 / 4) - len n i * fv n v i ^ 2 :=
    fun i hi => by
      have hi' := mem_range.mp hi
      rw [integral_const_on (c := 1 / 4 - fv n v i ^ 2) (xx_mono hn (Nat.le_succ i) hi')
        fun t ht => by rw [cdfB hn hv hi' ht]; ring]
      rw [len]; ring
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, range_eq_Ico, sum_len _ _ (Nat.zero_le _),
    xx_top hn, xx_zero]
  ring

lemma aurocA {ι : Type*} [Fintype ι] (a : ι → ℝ) (h0 h1) {v : ι → ℝ} (hv : IsBlend v) :
    (scoreA a h0 h1).auroc v = 1 - 2 * (∑ g, v g * a g) ^ 2 := by
  have hp : (scoreA a h0 h1).prev v = 1 / 2 := by
    simp only [Model.prev, rateA, ← sum_mul, hv.2, one_mul]
  rw [(scoreA a h0 h1).auroc_eq hv (by rw [hp]; norm_num) (by rw [hp]; norm_num), hp]
  rw [integral_const_on (c := 1 / 4 - (∑ g, v g * a g) ^ 2) zero_le_one fun t ht => ?_]
  · ring
  have c1 : (scoreA a h0 h1).cdf v t = 1 / 2 + (if 1 / 2 ≤ t then 1 else -1) * ∑ g, v g * a g := by
    rw [scoreA, calibrated_cdf]
    have e : ∀ g, ∑ s, shareA a g s * step (ptA s) t =
        1 / 2 + (if 1 / 2 ≤ t then 1 else -1) * a g := fun g => by
      have t0 : (0:ℝ) ≤ t := ht.1.le
      have t1 : ¬ (1:ℝ) ≤ t := not_le.mpr ht.2
      by_cases h : (1:ℝ) / 2 ≤ t
      · simp only [Fin.sum_univ_three, shareA, ptA, step]
        simp [t0, t1]
        rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]; ring
      · simp only [Fin.sum_univ_three, shareA, ptA, step]
        simp [t0, t1]
        rw [ite_eq_right (by intro h'; exact h (by linarith)),
          ite_eq_right (by intro h'; exact h (by linarith))]; ring
    simp only [e, mul_add, sum_add_distrib, ← sum_mul, hv.2, one_mul]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun g _ => by ring
  rw [c1]
  split_ifs <;> ring

/-- **The lower bound with its constant.** For every `k ≥ 1` there are `4 (k + 1)²` groups with
outcome rate `1/2` and two calibrated scores such that `B` wins on the equal blend, and by at least
`1 / (12 ((k + 1)² + 3/2))` more than on any blend of at most `k` groups. -/
theorem sharp_lower (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A : Model (Fin (2 * (2 * (k + 1) ^ 2))) (Fin 3))
      (B : Model (Fin (2 * (2 * (k + 1) ^ 2))) (Fin (2 * (2 * (k + 1) ^ 2)) ⊕ Bool)),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      ∃ w, IsBlend w ∧ A.auroc w < B.auroc w ∧ ∀ v, IsBlend v → (supp v).card ≤ k →
        B.auroc v - A.auroc v + 1 / (12 * (((k:ℝ) + 1) ^ 2 + 3 / 2)) ≤ B.auroc w - A.auroc w := by
  set n := 2 * (k + 1) ^ 2 with hnk
  have hk2 : (2:ℝ) ≤ (k:ℝ) + 1 := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn : 1 ≤ n := by
    have : 0 < 2 * (k + 1) ^ 2 := by positivity
    exact this
  have hnr : (n:ℝ) = 2 * ((k:ℝ) + 1) ^ 2 := by rw [hnk]; push_cast; ring
  set κ : ℝ := (k:ℝ) + 1 with hκ
  have hn8 : (8:ℝ) ≤ n := by rw [hnr]; nlinarith
  have hn0 : (0:ℝ) < n := by linarith
  -- the energy of the equal blend
  set N : ℝ := (7 - 1 / (n:ℝ) ^ 2) / 96 with hN
  have hi : 1 / (n:ℝ) ^ 2 ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hi0 : 0 < 1 / (n:ℝ) ^ 2 := by positivity
  have hN1 : N ≤ 7 / 96 := by rw [hN]; linarith
  have hN2 : (7 - 1 / 64) / 96 ≤ N := by rw [hN]; linarith
  let l : Fin (2 * n) → ℝ := fun g => (uu n g - 1) * (4 - uu n g) / 16
  let a : Fin (2 * n) → ℝ := fun g => 7 / 20 + (l g - N) / (7 / 20)
  have hl : ∀ g, 0 ≤ l g ∧ l g ≤ 1 / 8 := fun g => by
    obtain ⟨h1, h2⟩ := uu_pos hn g.2.le
    simp only [l]
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have ha0 : ∀ g, 0 ≤ a g := fun g => by
    have := (hl g).1
    have : -(5 / 24) ≤ (l g - N) / (7 / 20) := by rw [le_div_iff₀ (by norm_num)]; linarith
    simp only [a]; linarith
  have ha1 : ∀ g, a g ≤ 1 / 2 := fun g => by
    have := (hl g).2
    have : (l g - N) / (7 / 20) ≤ 3 / 20 := by rw [div_le_iff₀ (by norm_num)]; linarith
    simp only [a]; linarith
  -- the value of `A` on a blend
  have av : ∀ v, IsBlend v → ∑ g, v g * a g = 7 / 20 + ((∑ g, v g * l g) - N) / (7 / 20) := by
    intro v hv
    have : ∀ g, v g * a g = v g * (7 / 20 - N / (7 / 20)) + v g * l g * (1 / (7 / 20)) :=
      fun g => by simp only [a]; ring
    simp only [this, sum_add_distrib, ← sum_mul, hv.2]
    ring
  have lv : ∀ v : Fin (2 * n) → ℝ, ∑ g, v g * l g =
      ∑ i ∈ range (2 * n), len n i * fv n v i * bb n i := fun v => by
    have : ∀ g : Fin (2 * n), v g * l g = ∑ i ∈ range (2 * n), v g * (len n i * ff n g i * bb n i) :=
      fun g => by rw [← mul_sum, ff_bb hn g g.2.le]
    simp only [this, fv]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun g _ => by ring
  let w : Fin (2 * n) → ℝ := fun _ => 1 / (2 * (n:ℝ))
  have hw : IsBlend w := ⟨fun _ => by positivity, by simp [w]; field_simp⟩
  have fw : ∀ i ∈ range (2 * n), fv n w i = bb n i := fun i hi => by
    rw [← blend_eq hn i (mem_range.mp hi), fv, ← Fin.sum_univ_eq_sum_range
      (fun g => 1 / (2 * (n:ℝ)) * ff n g i)]
  have lw : ∑ g, w g * l g = N := by
    rw [lv, hN, ← bb_energy hn]
    exact sum_congr rfl fun i hi => by rw [fw i hi]; ring
  have ew : ∑ i ∈ range (2 * n), len n i * fv n w i ^ 2 = N := by
    rw [hN, ← bb_energy hn]; exact sum_congr rfl fun i hi => by rw [fw i hi]
  -- the distance of a sparse blend
  set E : ℝ := 1 / (24 * κ ^ 2) - 1 / (96 * (n:ℝ) ^ 2) with hE
  have dist : ∀ v, IsBlend v → (supp v).card ≤ k → ∀ ρ : ℝ,
      ρ ^ 2 * E ≤ ∑ i ∈ range (2 * n), len n i * (ρ * bb n i - fv n v i) ^ 2 := by
    intro v _ hc ρ
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact sum_nonneg fun i hi => mul_nonneg (len_pos hn (mem_range.mp hi)).le (sq_nonneg _)
    have j := jumps_bound hn (fun i => fv n v i / ρ) (2 * n / κ) (by positivity) (2 * n)
      ((supp v).map Fin.valEmbedding) (fun i hi hmem => by
        simp only [fv]
        congr 1
        refine sum_congr rfl fun g _ => ?_
        by_cases hg : g.val = i + 1
        · have : v g = 0 := by
            by_contra hne
            exact hmem (mem_map.mpr ⟨g, by simp [supp, hne], hg⟩)
          rw [this, zero_mul, zero_mul]
        · simp only [ff]
          by_cases h : g.val ≤ i
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]) le_rfl
    rw [card_map] at j
    have hc' : ((supp v).card : ℝ) + 1 ≤ κ := by
      have : ((supp v).card : ℝ) ≤ k := by exact_mod_cast hc
      rw [hκ]; linarith
    have j2 : E ≤ ((3 * (2 * n / κ) ^ 2 - 1) * ((2 * n : ℕ) : ℝ) - 2 * (2 * n / κ) ^ 3 *
        (((supp v).card : ℝ) + 1)) / (192 * (n:ℝ) ^ 3) := by
      have h1 := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2 * (2 * (n:ℝ) / κ) ^ 3)
      have h2 : E = ((3 * (2 * n / κ) ^ 2 - 1) * ((2 * n : ℕ) : ℝ) - 2 * (2 * n / κ) ^ 3 * κ) /
          (192 * (n:ℝ) ^ 3) := by rw [hE]; push_cast; field_simp; ring
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have j3 := mul_le_mul_of_nonneg_left (j2.trans j) (sq_nonneg ρ)
    refine j3.trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  -- numbers
  have hκ0 : 0 < κ := by linarith
  set c : ℝ := 1 / (24 * (κ ^ 2 + 3 / 2)) with hc
  have hc0 : 0 < c := by positivity
  set G : ℝ := 59 / 2000 with hG
  have hEc : 1 / (24 * κ ^ 2 + 21 / 10) ≤ E := by
    have : E - 1 / (24 * κ ^ 2 + 21 / 10) =
        (24 * κ ^ 2 / 40 - 21 / 160) / (24 * κ ^ 4 * (24 * κ ^ 2 + 21 / 10)) := by
      rw [hE, hnr]; field_simp; ring
    have h3 : 0 ≤ (24 * κ ^ 2 / 40 - 21 / 160) / (24 * κ ^ 4 * (24 * κ ^ 2 + 21 / 10)) :=
      div_nonneg (by nlinarith) (by positivity)
    linarith
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hEc
  have hcGE : c * (G + E) ≤ G * E := by
    have h1 : 1 ≤ E * (24 * κ ^ 2 + 21 / 10) := by
      rwa [div_le_iff₀ (by positivity)] at hEc
    have h2 : c * (24 * κ ^ 2 + 36) = 1 := by rw [hc]; field_simp; ring
    have h3 : G + E ≤ G * E * (24 * κ ^ 2 + 36) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 59 / 2000)
      rw [hG]; nlinarith
    calc c * (G + E) ≤ c * (G * E * (24 * κ ^ 2 + 36)) := mul_le_mul_of_nonneg_left h3 hc0.le
      _ = G * E * (c * (24 * κ ^ 2 + 36)) := by ring
      _ = G * E := by rw [h2, mul_one]
  have hGN : G ≤ N * (1 - N / (49 / 400)) := by
    have : N * (1 - N / (49 / 400)) = N - N ^ 2 * (400 / 49) := by ring
    rw [this, hG]; nlinarith [mul_nonneg (sub_nonneg.mpr hN1) (sub_nonneg.mpr hN2)]
  refine ⟨scoreA a ha0 ha1, scoreB hn, rateA a ha0 ha1, rateB hn, w, hw, ?_, fun v hv hcard => ?_⟩
  · rw [aurocA a ha0 ha1 hw, aurocB hn hw, ew, av w hw, lw]
    norm_num; linarith
  · rw [aurocA a ha0 ha1 hw, aurocB hn hw, ew, av w hw, lw, aurocA a ha0 ha1 hv, aurocB hn hv,
      av v hv]
    have hN0 : 0 < N := by linarith
    set V := ∑ i ∈ range (2 * n), len n i * fv n v i ^ 2 with hV
    set α : ℝ := (∑ g, v g * l g) / N - 1 with hα
    have hlα : ∑ g, v g * l g = (1 + α) * N := by rw [hα]; field_simp; ring
    have d := dist v hv hcard (1 + α)
    have d2 : ∑ i ∈ range (2 * n), len n i * ((1 + α) * bb n i - fv n v i) ^ 2 =
        V - (1 + α) ^ 2 * N := by
      have e : ∀ i, len n i * ((1 + α) * bb n i - fv n v i) ^ 2 =
          (1 + α) ^ 2 * (len n i * bb n i ^ 2) - 2 * (1 + α) * (len n i * fv n v i * bb n i) +
            len n i * fv n v i ^ 2 := fun i => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [← lv, hlα, bb_energy hn, ← hN]; ring
    rw [d2] at d
    have f1 : c ≤ G * α ^ 2 + (1 + α) ^ 2 * E := by
      have hGE : 0 < G + E := by rw [hG]; linarith
      have : (G + E) * c ≤ (G + E) * (G * α ^ 2 + (1 + α) ^ 2 * E) := by
        nlinarith [sq_nonneg (G * α + E * (1 + α))]
      exact le_of_mul_le_mul_left this hGE
    have f2 := mul_le_mul_of_nonneg_right hGN (sq_nonneg α)
    have f3 : 1 / (12 * (κ ^ 2 + 3 / 2)) = 2 * c := by rw [hc]; field_simp; norm_num
    rw [f3, hlα]
    have f4 : (7 / 20 + (N - N) / (7 / 20)) ^ 2 - (7 / 20 + ((1 + α) * N - N) / (7 / 20)) ^ 2 =
        -(2 * N * α) - N ^ 2 * α ^ 2 / (49 / 400) := by ring
    have f5 : N * (1 - N / (49 / 400)) * α ^ 2 = N * α ^ 2 - N ^ 2 * α ^ 2 / (49 / 400) := by ring
    rw [f5] at f2
    have f6 : (1 + α) ^ 2 * N = N + 2 * N * α + N * α ^ 2 := by ring
    rw [f6] at d
    generalize (7 / 20 + (N - N) / (7 / 20)) ^ 2 = P at f4 ⊢
    generalize (7 / 20 + ((1 + α) * N - N) / (7 / 20)) ^ 2 = Q at f4 ⊢
    generalize N ^ 2 * α ^ 2 / (49 / 400) = Y at f2 f4
    generalize (1 + α) ^ 2 * E = Z at d f1
    generalize N * α ^ 2 = X at f2 d
    generalize G * α ^ 2 = W at f1 f2
    generalize 2 * N * α = U at f4 d
    clear_value V
    linarith only [d, f1, f2, f4]

end family
end BlendAudit
