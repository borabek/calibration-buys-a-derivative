import BlendAudit.LowerTied

/-!
# Average precision without calibration, ties broken at random: order `1/k`

A positive with a tied score sits at a uniform position `v ∈ [0, 1]` inside its tie. The people
in front of it are those with higher scores and the share `v` of the tie. For calibrated scores
this is the average precision of `AveragePrecision.lean`. Without calibration blends of `8 m + 4`
groups lose at most `16 / (p m)`, and a reversal of order `1/k` shows that the order is right.
-/

open Finset MeasureTheory

namespace BlendAudit

section laws
variable {n : ℕ}

/-- Precision at position `v` inside a tie with `P` positives and `N` negatives, when `p` of the
`c` people in front of the tie are positive. -/
noncomputable def precAt (p c P N v : ℝ) : ℝ := (p + v * P) / (c + v * (P + N))

/-- Positives of a tie times their mean precision. -/
noncomputable def part (p c P N : ℝ) : ℝ := P * ∫ v in (0:ℝ)..1, precAt p c P N v

/-- Outcome rate times average precision, ties broken at random. -/
noncomputable def randNum (P N : Fin n → ℝ) : ℝ :=
  ∑ s : Fin n, part (cum P s) (cum P s + cum N s) (P s) (N s)

/-- Average precision of a score on a blend, ties broken at random. -/
noncomputable def Coarse.rap {ι : Type*} [Fintype ι] (M : Coarse ι n) (w : ι → ℝ) : ℝ :=
  randNum (fun s => M.P s w) (fun s => M.N s w) / M.Ptot w

lemma gain_cum {x b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) (k : Fin n) :
    gain x b (cum b k) = cum (fun t => x t * b t) k := by
  show ∑ t, x t * clip b t (cum b k) = ∑ t : Fin n, if t.val < k.val then x t * b t else 0
  refine sum_congr rfl fun t _ => ?_
  rw [clip_eq hb k t le_rfl (cum_mono hb (Nat.le_succ _))]
  split_ifs <;> simp

/-- For calibrated scores this is the average precision defined by the gain curve. -/
theorem apNum_eq_randNum {x b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) :
    apNum x b = randNum (fun t => x t * b t) (fun t => (1 - x t) * b t) := by
  refine sum_congr rfl fun k _ => ?_
  have hc : cum (fun t => x t * b t) k + cum (fun t => (1 - x t) * b t) k = cum b k := by
    rw [← cum_add]; congr 1; ext t; ring
  have hsub := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun u => x k * (gain x b u / u)) (b k) (cum b k)
  rw [mul_zero, add_zero, mul_one, ← cum_succ, smul_eq_mul] at hsub
  rw [← hsub, part, hc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le zero_le_one] at hv
  have b0 := hb k
  have h1 : cum b k ≤ cum b k + b k * v := by nlinarith [hv.1]
  have h2 : cum b k + b k * v ≤ cum b (k + 1) := by rw [cum_succ]; nlinarith [hv.2]
  show b k * (x k * (gain x b (cum b k + b k * v) / (cum b k + b k * v))) =
    x k * b k * precAt _ _ _ _ v
  rw [gain_eq hb k h1 h2, gain_cum hb, precAt]
  have e1 : cum (fun t => x t * b t) k + x k * (cum b k + b k * v - cum b k) =
      cum (fun t => x t * b t) k + v * (x k * b k) := by ring
  have e2 : cum b k + v * (x k * b k + (1 - x k) * b k) = cum b k + b k * v := by ring
  rw [e1, e2]; ring

lemma precAt_mem {p c P N v : ℝ} (hp : 0 ≤ p) (hpc : p ≤ c) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hv : 0 ≤ v) : 0 ≤ precAt p c P N v ∧ precAt p c P N v ≤ 1 := by
  have h1 : 0 ≤ p + v * P := add_nonneg hp (mul_nonneg hv hP)
  have h2 : p + v * P ≤ c + v * (P + N) := by nlinarith [mul_nonneg hv hN]
  exact ⟨div_nonneg h1 (h1.trans h2), div_le_one_of_le₀ h2 (h1.trans h2)⟩

lemma precAt_integrable {p c P N : ℝ} (hp : 0 ≤ p) (hpc : p ≤ c) (hP : 0 ≤ P) (hN : 0 ≤ N) :
    IntervalIntegrable (precAt p c P N) volume 0 1 := by
  have hm : Measurable (precAt p c P N) := by unfold precAt; fun_prop
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun v hv => ?_
  rw [Set.uIoc_of_le zero_le_one] at hv
  obtain ⟨h1, h2⟩ := precAt_mem hp hpc hP hN hv.1.le
  show ‖precAt p c P N v‖ ≤ 1
  rwa [Real.norm_of_nonneg h1]

/-- A cut of the depth range in terms of the depth itself. -/
lemma cut_bound {m : ℕ} (hm : 1 ≤ m) {j : ℕ} {L E u₀ : ℝ} (h1 : ((j:ℝ) / m) ^ 2 ≤ L)
    (h2 : E ≤ (((j:ℝ) + 1) / m) ^ 2) (hE : 0 < E) (hu : 0 < u₀) (huE : u₀ ≤ E) :
    (E - L) / E ≤ 2 / m * (1 / √u₀) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs0 : 0 < √u₀ := Real.sqrt_pos.mpr hu
  have hj0 : (0:ℝ) < j + 1 := by positivity
  have g4 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have f1 : (E - L) / E ≤ 2 / (j + 1) := by
    rw [div_le_div_iff₀ hE hj0]
    rw [div_pow, div_le_iff₀ (by positivity)] at h1
    have h2' := h2
    rw [div_pow, le_div_iff₀ (by positivity)] at h2'
    have hL : 0 ≤ L := by
      have : 0 < (m:ℝ) ^ 2 := by positivity
      by_contra h; push Not at h; nlinarith [sq_nonneg (j:ℝ)]
    have g2 : E * (j:ℝ) ^ 2 ≤ L * (j + 1) ^ 2 := by
      have g3 : E * m ^ 2 * j ^ 2 ≤ (j + 1) ^ 2 * (L * m ^ 2) := by gcongr
      have : 0 < (m:ℝ) ^ 2 := by positivity
      nlinarith
    have g5 : (E - L) * (j + 1) ^ 2 ≤ E * (2 * j + 1) := by nlinarith
    have g6 : (E - L) * (j + 1) * (j + 1) ≤ 2 * E * (j + 1) := by nlinarith
    exact le_of_mul_le_mul_right g6 hj0
  have f2 : m * √u₀ ≤ j + 1 := by
    have : √u₀ ≤ ((j:ℝ) + 1) / m := by
      rw [Real.sqrt_le_left (by positivity)]; exact huE.trans h2
    rw [le_div_iff₀ hm0] at this; linarith
  refine f1.trans ?_
  rw [div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) f2

/-- The cell holds two or more values. -/
def Multi (κ : Fin n → ℕ) (c : ℕ) : Prop := ∃ s t, s < t ∧ κ s = c ∧ κ t = c

open Classical in
/-- Precision at the end of the cell for a value that shares its cell, the exact part otherwise. -/
noncomputable def refer (κ : Fin n → ℕ) (P N : Fin n → ℝ) (s : Fin n) : ℝ :=
  if Multi κ (κ s) then P s * cellPrec κ P N (κ s)
  else part (cum P s) (cum P s + cum N s) (P s) (N s)

/-- Reading the precision at the end of a shared cell costs `4 / m`. -/
lemma rand_cell (m : ℕ) (hm : 1 ≤ m) {b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) {P N : Fin n → ℝ}
    (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (h1 : ∑ s, (P s + N s) = 1)
    (hM : SameCells (dcell m b) (fun s => P s + N s) b) :
    |randNum P N - ∑ s, refer (dcell m b) P N s| ≤ 4 / m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set κ := dcell m b with hκd
  have hκ : Monotone κ := dcell_mono m hb
  let β : Fin n → ℝ := fun s => P s + N s
  have hβ : ∀ s, 0 ≤ β s := fun s => add_nonneg (hP s) (hN s)
  have key : ∀ s : Fin n, |part (cum P s) (cum P s + cum N s) (P s) (N s) - refer κ P N s| ≤
      2 / m * (β s / √(cum β (s + 1))) := fun s => by
    have hr : 0 ≤ 2 / m * (β s / √(cum β (s + 1))) :=
      mul_nonneg (by positivity) (div_nonneg (hβ s) (Real.sqrt_nonneg _))
    rw [refer]
    split_ifs with hmu
    swap
    · rw [sub_self, abs_zero]; exact hr
    rcases (hP s).eq_or_lt with h0 | h0
    · rw [part, ← h0]; simpa using hr
    have cP := cum_nonneg hP (s:ℕ)
    have cN := cum_nonneg hN (s:ℕ)
    have eu0 : cum P s + cum N s = cum β s := (cum_add P N _).symm
    have hsucc : cum β (s + 1) = cum β s + β s := cum_succ s
    have hu0 : 0 < cum β (s + 1) := by
      rw [hsucc, ← eu0]; have := hN s
      show 0 < cum P s + cum N s + (P s + N s); linarith
    have eE : upTo κ P (κ s) + upTo κ N (κ s) = upTo κ β (κ s) := (upTo_add κ P N _).symm
    have p1 := (cum_le_upTo hκ hP s).1
    have n1 := (cum_le_upTo hκ hN s).1
    have e1 := (cum_le_upTo hκ hβ s).1
    rw [cum_succ] at p1 n1
    set E := upTo κ β (κ s) with hEd
    have hE0 : 0 < E := by linarith
    -- the cell lies between two neighbouring cuts
    obtain ⟨r, t, hrt, hrc, htc⟩ := hmu
    obtain ⟨j, j1, j2⟩ := dcell_range m hm hb hrt (hrc.trans htc.symm)
    rw [show dcell m b t = κ s from htc] at j1 j2
    have j2' : E ≤ (((j:ℝ) + 1) / m) ^ 2 := by rw [hEd, upTo_same hM]; exact j2
    rw [← sum_below κ β b hM] at j1
    have hLu : (∑ r, if κ r < κ s then β r else 0) ≤ cum β s := by
      refine sum_le_sum fun r _ => ?_
      split_ifs with a1 a2 a2
      · exact le_rfl
      · exact absurd (hκ (show s ≤ r from not_lt.mp a2)) (not_le.mpr a1)
      · exact hβ r
      · exact le_rfl
    have hcut := cut_bound hm (j1.trans hLu) j2' hE0 hu0 (by linarith)
    have hpt : ∀ v ∈ Set.uIoc (0:ℝ) 1, ‖precAt (cum P s) (cum P s + cum N s) (P s) (N s) v -
        cellPrec κ P N (κ s)‖ ≤ 2 / m * (1 / √(cum β (s + 1))) := fun v hv => by
      rw [Set.uIoc_of_le zero_le_one] at hv
      have v1 : v * P s ≤ P s := by nlinarith [hv.2]
      have v2 : v * N s ≤ N s := by nlinarith [hv.2, hN s]
      have v3 : 0 < v * P s := mul_pos hv.1 h0
      have v4 : 0 ≤ v * N s := mul_nonneg hv.1.le (hN s)
      have hmain := prec_close (p := cum P s + v * P s) (q := upTo κ P (κ s))
        (u := cum P s + cum N s + v * (P s + N s)) (E := E)
        (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by nlinarith)
      rw [Real.norm_eq_abs, precAt, cellPrec, eE]
      refine hmain.trans (le_trans ?_ hcut)
      refine div_le_div_of_nonneg_right ?_ hE0.le
      nlinarith
    have hint := precAt_integrable cP (by linarith : cum P s ≤ cum P s + cum N s) (hP s) (hN s)
    have hdiff : part (cum P s) (cum P s + cum N s) (P s) (N s) - P s * cellPrec κ P N (κ s) =
        P s * ∫ v in (0:ℝ)..1, (precAt (cum P s) (cum P s + cum N s) (P s) (N s) v -
          cellPrec κ P N (κ s)) := by
      rw [intervalIntegral.integral_sub hint (by simp), intervalIntegral.integral_const, part]
      simp; ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hbd
    rw [hdiff, abs_mul, abs_of_nonneg (hP s)]
    calc P s * _ ≤ β s * (2 / m * (1 / √(cum β (s + 1)))) :=
          mul_le_mul (le_add_of_nonneg_right (hN s)) hbd (abs_nonneg _) (hβ s)
      _ = _ := by ring
  rw [randNum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => key s).trans ?_)
  rw [← mul_sum]
  have := sum_div_sqrt hβ h1
  calc 2 / (m:ℝ) * ∑ s, β s / √(cum β (s + 1)) ≤ 2 / m * 2 := by gcongr
    _ = 4 / m := by ring

/-- The reference value depends on the sums over cells alone. -/
lemma refer_same {κ : Fin n → ℕ} (hκ : Monotone κ) {T : ℕ} (hT : ∀ s, κ s < T)
    {P N P' N' : Fin n → ℝ} (mP : SameCells κ P' P) (mN : SameCells κ N' N) :
    ∑ s, refer κ P' N' s = ∑ s, refer κ P N s := by
  classical
  have e1 : ∀ c, cellPrec κ P' N' c = cellPrec κ P N c := fun c => by
    rw [cellPrec, cellPrec, upTo_same mP, upTo_same mN]
  have alone : ∀ s, ¬ Multi κ (κ s) → ∀ {f g : Fin n → ℝ}, SameCells κ f g →
      f s = g s ∧ cum f s = cum g s := fun s hs f g h => by
    have uniq : ∀ t, κ t = κ s ↔ t = s := fun t => ⟨fun ht => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact hs ⟨t, s, hl, ht, rfl⟩
      · exact hs ⟨s, t, hl, rfl, ht⟩, fun h => h ▸ rfl⟩
    have below : ∀ t : Fin n, κ t < κ s ↔ t.val < s.val := fun t => by
      constructor
      · intro h2
        by_contra h3
        exact absurd (hκ (show s ≤ t from not_lt.mp h3)) (not_le.mpr h2)
      · intro h2
        exact lt_of_le_of_ne (hκ (show t ≤ s from h2.le)) fun h3 =>
          h2.ne (congrArg Fin.val ((uniq t).mp h3))
    constructor
    · have := h (κ s)
      simpa [uniq] using this
    · have := sum_below κ f g h (κ s)
      simpa [below, cum] using this
  have split : ∀ P N : Fin n → ℝ, ∑ s, refer κ P N s =
      (∑ s, if Multi κ (κ s) then P s * cellPrec κ P N (κ s) else 0) +
      ∑ s : Fin n, if Multi κ (κ s) then 0 else part (cum P s) (cum P s + cum N s) (P s) (N s) :=
    fun P N => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by rw [refer]; split_ifs <;> simp
  have cells : ∀ f : Fin n → ℝ, (∑ s, if Multi κ (κ s) then f s * cellPrec κ P N (κ s) else 0) =
      ∑ c ∈ range T, (if Multi κ c then cellPrec κ P N c else 0) *
        ∑ s, if κ s = c then f s else 0 := fun f => by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range T) (κ s) fun c => (if Multi κ c then cellPrec κ P N c else 0) * f s,
      if_pos (mem_range.mpr (hT s))]
    split_ifs <;> ring
  rw [split, split]
  congr 1
  · simp only [e1]
    rw [cells, cells]
    exact sum_congr rfl fun c _ => by rw [mP c]
  · refine sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rfl
    · obtain ⟨a1, a2⟩ := alone s h mP
      obtain ⟨a3, a4⟩ := alone s h mN
      rw [a1, a2, a3, a4]

lemma rand_close (m : ℕ) (hm : 1 ≤ m) {P N P' N' : Fin n → ℝ}
    (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (h1 : ∑ s, (P s + N s) = 1)
    (hP' : ∀ s, 0 ≤ P' s) (hN' : ∀ s, 0 ≤ N' s) (h1' : ∑ s, (P' s + N' s) = 1)
    (mP : SameCells (dcell m fun s => P s + N s) P' P)
    (mN : SameCells (dcell m fun s => P s + N s) N' N) :
    |randNum P' N' - randNum P N| ≤ 8 / m := by
  set b : Fin n → ℝ := fun s => P s + N s with hbd
  have hb : ∀ s, 0 ≤ b s := fun s => add_nonneg (hP s) (hN s)
  set κ := dcell m b
  have k1 := rand_cell m hm hb hP hN h1 (fun _ => rfl)
  have k2 := rand_cell m hm hb hP' hN' h1' (fun c => by
    have e : ∀ f g : Fin n → ℝ, (∑ s, if κ s = c then f s + g s else 0) =
        (∑ s, if κ s = c then f s else 0) + ∑ s, if κ s = c then g s else 0 := fun f g => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
    show (∑ s, if κ s = c then P' s + N' s else 0) = ∑ s, if κ s = c then P s + N s else 0
    rw [e, e, mP c, mN c])
  rw [refer_same (dcell_mono m hb) (dcell_lt m hb h1) mP mN] at k2
  rw [abs_le] at k1 k2 ⊢
  have : 8 / (m:ℝ) = 4 / m + 4 / m := by ring
  constructor <;> linarith

end laws

section audit
variable {ι : Type*} [Fintype ι] {n n' : ℕ}

/-- **Average precision without calibration, ties broken at random**: blends of at most
`8 m + 4` groups lose at most `16 / (p m)`. -/
theorem random_ties_law (A : Coarse ι n) (B : Coarse ι n') (h : Paired A B)
    (hone : ∀ g, ∑ i, B.pos g i + ∑ i, B.neg g i = 1) (w : ι → ℝ) (hw : IsBlend w) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 8 * m + 4 ∧ B.Ptot v = B.Ptot w ∧
      B.rap w - A.rap w - 16 / (B.Ptot w * m) ≤ B.rap v - A.rap v := by
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  have hp := (h.hp w hw.1 hw0).1
  obtain ⟨v, hv, hc, sA, sB⟩ := exists_matched_tables A B h hone w hw m
  have cA := rand_close m hm (h.nnPA hw.1) (h.nnNA hw.1) (h.oneA hone hw) (h.nnPA hv.1)
    (h.nnNA hv.1) (h.oneA hone hv) sA.1 sA.2
  have cB := rand_close m hm (h.nnPB hw.1) (h.nnNB hw.1) (h.oneB hone hw) (h.nnPB hv.1)
    (h.nnNB hv.1) (h.oneB hone hv) sB.1 sB.2
  have hpv : B.Ptot v = B.Ptot w := by
    have := sum_below _ _ _ sB.1 (2 * m + 1)
    simp only [dcell_lt m (fun s => add_nonneg (h.nnPB hw.1 s) (h.nnNB hw.1 s)) (h.oneB hone hw),
      if_true] at this
    simpa [Coarse.Ptot] using this
  refine ⟨v, hv, hc, hpv, ?_⟩
  have e16 : 16 / (B.Ptot w * m) = 16 / (m:ℝ) / B.Ptot w := by rw [div_div, mul_comm]
  simp only [Coarse.rap]
  rw [h.hP, h.hP, hpv, e16, ← sub_div, ← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [abs_le] at cA cB
  have : 16 / (m:ℝ) = 8 / m + 8 / m := by ring
  linarith

end audit

/-! ### The reversal -/

section algebra

lemma precAt_cont {p c P N : ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hN : 0 ≤ N) :
    ContinuousOn (precAt p c P N) (Set.uIcc 0 1) := by
  have line : ∀ q r : ℝ, ContinuousOn (fun v : ℝ => q + v * r) (Set.uIcc 0 1) := fun q r =>
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  refine (line p P).div (line c (P + N)) fun v hv => ?_
  rw [Set.uIcc_of_le zero_le_one] at hv
  have := mul_nonneg hv.1 (add_nonneg hP hN)
  exact (by linarith : 0 < c + v * (P + N)).ne'

lemma part_zero (p c N : ℝ) : part p c 0 N = 0 := by simp [part]

/-- The first people in the ranking are all positive. -/
lemma part_top {P : ℝ} (hP : 0 < P) : part 0 0 P 0 = P := by
  have : ∫ v in (0:ℝ)..1, precAt 0 0 P 0 v = ∫ v in (0:ℝ)..1, (1:ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hv
    have := (mul_pos hv.1 hP).ne'
    rw [precAt, zero_add, zero_add, add_zero, div_self this]
  rw [part, this]; simp

lemma int_id (r : ℝ) : ∫ v in (0:ℝ)..1, r * v = r / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Positives in front of the negatives, against one tie of both. -/
lemma order_gain {p c h : ℝ} (hc : 1 / 2 ≤ c) (h0 : 0 ≤ h) (h1 : c + 2 * h ≤ 1) (hp : 3 / 8 ≤ p)
    (hpc : p ≤ c) :
    h ^ 2 / 8 ≤ part p c h 0 - part p c h h ∧ part p c h 0 - part p c h h ≤ h ^ 2 := by
  have i1 := (precAt_cont (p := p) (by linarith : 0 < c) h0 le_rfl).intervalIntegrable
    (μ := volume)
  have i2 := (precAt_cont (p := p) (by linarith : 0 < c) h0 h0).intervalIntegrable (μ := volume)
  have e : part p c h 0 - part p c h h =
      h * ∫ v in (0:ℝ)..1, (precAt p c h 0 v - precAt p c h h v) := by
    rw [intervalIntegral.integral_sub i1 i2, part, part]; ring
  have pt : ∀ v ∈ Set.Icc (0:ℝ) 1, 3 / 8 * h * v ≤ precAt p c h 0 v - precAt p c h h v ∧
      precAt p c h 0 v - precAt p c h h v ≤ 2 * h * v := fun v hv => by
    have k0 : 0 ≤ v * h := mul_nonneg hv.1 h0
    have k1 : v * h ≤ h := by nlinarith [hv.2]
    have d1 : 0 < c + v * h := by linarith
    have d2 : 0 < c + 2 * (v * h) := by linarith
    have e : precAt p c h 0 v - precAt p c h h v =
        (p + v * h) / (c + v * h) * (v * h / (c + 2 * (v * h))) := by
      rw [precAt, precAt, add_zero, show c + v * (h + h) = c + 2 * (v * h) by ring]
      field_simp; ring
    have q1 : 3 / 8 ≤ (p + v * h) / (c + v * h) := by rw [le_div_iff₀ d1]; linarith
    have q2 : (p + v * h) / (c + v * h) ≤ 1 := by rw [div_le_one d1]; linarith
    have q3 : v * h ≤ v * h / (c + 2 * (v * h)) := by rw [le_div_iff₀ d2]; nlinarith
    have q4 : v * h / (c + 2 * (v * h)) ≤ 2 * (v * h) := by rw [div_le_iff₀ d2]; nlinarith
    rw [e]
    constructor
    · calc 3 / 8 * h * v = 3 / 8 * (v * h) := by ring
        _ ≤ _ := mul_le_mul q1 q3 k0 (by linarith)
    · calc _ ≤ 1 * (2 * (v * h)) := mul_le_mul q2 q4 (k0.trans q3) zero_le_one
        _ = _ := by ring
  have c1 : ∀ r : ℝ, IntervalIntegrable (fun v => r * v) volume 0 1 := fun r =>
    (by fun_prop : Continuous fun v : ℝ => r * v).intervalIntegrable 0 1
  have b1 := intervalIntegral.integral_mono_on zero_le_one (c1 _) (i1.sub i2) fun v hv => (pt v hv).1
  have b2 := intervalIntegral.integral_mono_on zero_le_one (i1.sub i2) (c1 _) fun v hv => (pt v hv).2
  rw [int_id] at b1 b2
  rw [e]
  constructor <;> nlinarith

/-- Moving `θ` positives from a tie with `1/8` negatives to the front. -/
lemma shared_gain {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 8) :
    θ / 8 ≤ θ - part (3 / 8 - θ) (3 / 8 - θ) θ (1 / 8) ∧
      θ - part (3 / 8 - θ) (3 / 8 - θ) θ (1 / 8) ≤ θ / 4 := by
  have i1 := (precAt_cont (p := 3 / 8 - θ) (by linarith : 0 < 3 / 8 - θ) h0.le
    (by norm_num : (0:ℝ) ≤ 1 / 8)).intervalIntegrable (μ := volume)
  have pt : ∀ v ∈ Set.Icc (0:ℝ) 1, 1 - 1 / 2 * v ≤ precAt (3 / 8 - θ) (3 / 8 - θ) θ (1 / 8) v ∧
      precAt (3 / 8 - θ) (3 / 8 - θ) θ (1 / 8) v ≤ 1 - 1 / 4 * v := fun v hv => by
    have k0 : 0 ≤ v * θ := mul_nonneg hv.1 h0.le
    have k1 : v * θ ≤ θ := by nlinarith [hv.2]
    have d : 0 < 3 / 8 - θ + v * (θ + 1 / 8) := by nlinarith [hv.1]
    rw [precAt, le_div_iff₀ d, div_le_iff₀ d]
    have v0 := hv.1
    have v1 := hv.2
    constructor
    · nlinarith [mul_nonneg v0 k0]
    · have : v * (3 / 8 - θ + v * (θ + 1 / 8)) ≤ v * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) v0
      nlinarith
  have c1 : ∀ r : ℝ, IntervalIntegrable (fun v => 1 - r * v) volume 0 1 := fun r =>
    (by fun_prop : Continuous fun v : ℝ => 1 - r * v).intervalIntegrable 0 1
  have ie : ∀ r : ℝ, ∫ v in (0:ℝ)..1, (1 - r * v) = 1 - r / 2 := fun r => by
    rw [intervalIntegral.integral_sub (by simp)
      ((by fun_prop : Continuous fun v : ℝ => r * v).intervalIntegrable 0 1), int_id]
    simp
  have b1 := intervalIntegral.integral_mono_on zero_le_one (c1 _) i1 fun v hv => (pt v hv).1
  have b2 := intervalIntegral.integral_mono_on zero_le_one i1 (c1 _) fun v hv => (pt v hv).2
  rw [ie] at b1 b2
  rw [part]
  constructor <;> nlinarith

end algebra

section family
variable {K : ℕ}

lemma rand_pairs (P N : Fin ((K + 1) * 2) → ℝ) : randNum P N = ∑ j,
    (part (cum P (up j)) (cum P (up j) + cum N (up j)) (P (up j)) (N (up j)) +
      part (cum P (up j) + P (up j)) (cum P (up j) + cum N (up j) + (P (up j) + N (up j)))
        (P (dn j)) (N (dn j))) := by
  have hd : ∀ (f : Fin ((K + 1) * 2) → ℝ) j, cum f (dn j) = cum f (up j) + f (up j) := fun f j => by
    rw [← cum_succ]; rfl
  rw [randNum, sum_pairs]
  refine sum_congr rfl fun j _ => ?_
  rw [hd, hd]
  congr 2; ring

/-- Shared values first, then the pair of every group. -/
noncomputable def row (x y : ℝ) (w : Fin K → ℝ) : Fin (K + 1) → ℝ := Fin.cons x fun i => y * w i

noncomputable def posA (θ : ℝ) (w : Fin K → ℝ) := tab (row (3 / 8 - θ) (1 / 4) w) (row θ 0 w)
noncomputable def negA (w : Fin K → ℝ) := tab (row 0 0 w) (row (1 / 8) (1 / 4) w)
noncomputable def posB (w : Fin K → ℝ) := tab (row (3 / 8) (1 / 4) w) (row 0 0 w)
noncomputable def negB (w : Fin K → ℝ) := tab (row 0 (1 / 4) w) (row (1 / 8) 0 w)

lemma row_mix (x y : ℝ) {w : Fin K → ℝ} (hw : ∑ i, w i = 1) (j) :
    ∑ g, w g * row x y (fun i => if i = g then 1 else 0) j = row x y w j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [row, ← sum_mul, hw]
  · simp [row, mul_comm]

lemma tab_mix {f g : (Fin K → ℝ) → Fin (K + 1) → ℝ} {w : Fin K → ℝ}
    (hf : ∀ j, ∑ r, w r * f (fun i => if i = r then 1 else 0) j = f w j)
    (hg : ∀ j, ∑ r, w r * g (fun i => if i = r then 1 else 0) j = g w j) (t) :
    ∑ r, w r * tab (f fun i => if i = r then 1 else 0) (g fun i => if i = r then 1 else 0) t =
      tab (f w) (g w) t := by
  unfold tab; split_ifs; exacts [hf _, hg _]

lemma row_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) (j) :
    0 ≤ row x y w j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [row] using hx
  · simpa [row] using mul_nonneg hy (hw i)

lemma tab_sum {x y x' y' : ℝ} {w : Fin K → ℝ} (hw : ∑ i, w i = 1) :
    ∑ t, tab (row x y w) (row x' y' w) t = x + x' + (y + y') := by
  rw [sum_pairs]
  simp only [tab_up, tab_dn]
  rw [Fin.sum_univ_succ]
  simp only [row, Fin.cons_zero, Fin.cons_succ, ← add_mul, ← mul_sum, hw, mul_one]

/-- Mass in front of a pair. -/
lemma tab_cum {x y x' y' : ℝ} {w : Fin K → ℝ} (i : Fin K) :
    cum (tab (row x y w) (row x' y' w)) (up i.succ) =
      x + x' + (y + y') * ∑ j, if j < i then w j else 0 := by
  rw [cum_pair, Fin.sum_univ_succ]
  simp only [tab_up, tab_dn, row, Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true,
    Fin.succ_lt_succ_iff, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

lemma tab_cum_zero (f g : Fin (K + 1) → ℝ) : cum (tab f g) (up (0 : Fin (K + 1))) = 0 := by
  rw [cum_pair]; simp

/-- The lead of `B`, in the scale of `randNum`. -/
theorem random_lead {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 8) {w : Fin K → ℝ} (hw : IsBlend w) :
    θ / 8 - (∑ i, w i ^ 2) / 16 ≤
        randNum (posB w) (negB w) - randNum (posA θ w) (negA w) ∧
      randNum (posB w) (negB w) - randNum (posA θ w) (negA w) ≤
        θ / 4 - (∑ i, w i ^ 2) / 128 := by
  let W : Fin K → ℝ := fun i => ∑ j, if j < i then w j else 0
  let D : Fin K → ℝ := fun i =>
    part (3 / 8 + 1 / 4 * W i) (1 / 2 + 1 / 2 * W i) (1 / 4 * w i) 0 -
      part (3 / 8 + 1 / 4 * W i) (1 / 2 + 1 / 2 * W i) (1 / 4 * w i) (1 / 4 * w i)
  have hL : randNum (posB w) (negB w) - randNum (posA θ w) (negA w) =
      (θ - part (3 / 8 - θ) (3 / 8 - θ) θ (1 / 8)) + ∑ i, -D i := by
    rw [rand_pairs, rand_pairs, ← sum_sub_distrib, Fin.sum_univ_succ]
    congr 1
    · simp only [posA, negA, posB, negB, tab_cum_zero, tab_up, tab_dn, row, Fin.cons_zero, zero_add,
        add_zero, part_zero]
      rw [part_top (by norm_num), part_top (by linarith)]; ring
    · refine sum_congr rfl fun i _ => ?_
      simp only [posA, negA, posB, negB, tab_cum, tab_up, tab_dn]
      simp only [row, Fin.cons_succ, zero_mul, part_zero, add_zero, zero_add, D, W]
      ring_nf
  have hD : ∀ i, w i ^ 2 / 128 ≤ D i ∧ D i ≤ w i ^ 2 / 16 := fun i => by
    have w0 : 0 ≤ W i := sum_nonneg fun j _ => by split_ifs; exacts [hw.1 j, le_rfl]
    have w1 : W i + w i ≤ 1 := by
      have e2 : w i = ∑ j, if j = i then w j else 0 := by simp
      rw [← hw.2, e2, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have := hw.1 j
      split_ifs with h2 h3 h3
      · exact absurd h3 h2.ne
      · linarith
      · linarith
      · linarith
    have := order_gain (p := 3 / 8 + 1 / 4 * W i) (c := 1 / 2 + 1 / 2 * W i) (h := 1 / 4 * w i)
      (by linarith) (by linarith [hw.1 i]) (by linarith) (by linarith) (by linarith)
    constructor
    · refine le_trans (le_of_eq ?_) this.1; ring
    · refine this.2.trans (le_of_eq ?_); ring
  have s1 : (∑ i, w i ^ 2) / 128 ≤ ∑ i, D i := by
    rw [sum_div]; exact sum_le_sum fun i _ => (hD i).1
  have s2 : ∑ i, D i ≤ (∑ i, w i ^ 2) / 16 := by
    rw [sum_div]; exact sum_le_sum fun i _ => (hD i).2
  obtain ⟨g1, g2⟩ := shared_gain h0 h1
  rw [hL, sum_neg_distrib]
  constructor <;> linarith

end family

/-- **Without calibration, ties broken at random: a reversal of order `1/k`.** All outcome rates
are `5/8`. `A` wins by at least `1 / (160 k)` on every blend of at most `k` groups, and `B` wins
by at least `1 / (640 k)` on some blend. -/
theorem random_ties_reversal (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A B : Coarse (Fin (64 * k)) ((64 * k + 1) * 2)), Paired A B ∧
      (∀ g, ∑ i, B.pos g i = 5 / 8 ∧ ∑ i, B.neg g i = 3 / 8) ∧
      (∀ w, IsBlend w → (supp w).card ≤ k → B.rap w - A.rap w ≤ -(1 / (160 * (k:ℝ)))) ∧
      ∃ w, IsBlend w ∧ 1 / (640 * (k:ℝ)) ≤ B.rap w - A.rap w := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set K := 64 * k with hKd
  have hKr : (K:ℝ) = 64 * k := by rw [hKd]; push_cast; ring
  have hKpos : (0:ℝ) < K := by rw [hKr]; positivity
  set θ : ℝ := 1 / (64 * k) with hθ
  have h0 : 0 < θ := by positivity
  have h1 : θ ≤ 1 / 8 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let e : Fin K → Fin K → ℝ := fun g i => if i = g then 1 else 0
  have he : ∀ g, IsBlend (e g) := fun g =>
    ⟨fun i => by simp only [e]; split_ifs <;> norm_num, by simp [e]⟩
  let A : Coarse (Fin K) ((K + 1) * 2) := ⟨fun g => posA θ (e g), fun g => negA (e g)⟩
  let B : Coarse (Fin K) ((K + 1) * 2) := ⟨fun g => posB (e g), fun g => negB (e g)⟩
  have sPA : ∀ g, ∑ i, A.pos g i = 5 / 8 := fun g => (tab_sum (he g).2).trans (by ring)
  have sNA : ∀ g, ∑ i, A.neg g i = 3 / 8 := fun g => (tab_sum (he g).2).trans (by norm_num)
  have sPB : ∀ g, ∑ i, B.pos g i = 5 / 8 := fun g => (tab_sum (he g).2).trans (by norm_num)
  have sNB : ∀ g, ∑ i, B.neg g i = 3 / 8 := fun g => (tab_sum (he g).2).trans (by norm_num)
  have nn : ∀ {x y x' y' : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' → ∀ g t,
      0 ≤ tab (row x y (e g)) (row x' y' (e g)) t := fun a1 a2 a3 a4 g =>
    tab_all (p := fun y => 0 ≤ y) (row_nonneg a1 a2 (he g).1) (row_nonneg a3 a4 (he g).1)
  have hpair : Paired A B :=
    { posA := nn (by linarith) (by norm_num) h0.le le_rfl
      negA := nn le_rfl le_rfl (by norm_num) (by norm_num)
      posB := nn (by norm_num) (by norm_num) le_rfl le_rfl
      negB := nn le_rfl (by norm_num) (by norm_num) le_rfl
      pos_eq := fun g => (sPA g).trans (sPB g).symm
      neg_eq := fun g => (sNA g).trans (sNB g).symm
      pos_pos := fun g => by rw [sPB]; norm_num
      neg_pos := fun g => by rw [sNB]; norm_num }
  have ptot : ∀ w, IsBlend w → B.Ptot w = 5 / 8 := fun w hw => by
    rw [Paired.ptot, lin_apply]; simp only [sPB, ← sum_mul, hw.2, one_mul]
  have lead : ∀ w, IsBlend w → B.rap w - A.rap w =
      (randNum (posB w) (negB w) - randNum (posA θ w) (negA w)) / (5 / 8) := fun w hw => by
    have mix : ∀ (x y x' y' : ℝ) (t : Fin ((K + 1) * 2)),
        lin (fun g => tab (row x y (e g)) (row x' y' (e g)) t) w =
          tab (row x y w) (row x' y' w) t := fun x y x' y' t => by
      rw [lin_apply]
      exact tab_mix (f := row x y) (g := row x' y') (row_mix x y hw.2) (row_mix x' y' hw.2) t
    have pA : (fun t => A.P t w) = posA θ w := funext fun t => mix _ _ _ _ t
    have nA : (fun t => A.N t w) = negA w := funext fun t => mix _ _ _ _ t
    have pB : (fun t => B.P t w) = posB w := funext fun t => mix _ _ _ _ t
    have nB : (fun t => B.N t w) = negB w := funext fun t => mix _ _ _ _ t
    rw [Coarse.rap, Coarse.rap, hpair.hP, ptot w hw, pA, nA, pB, nB, ← sub_div]
  refine ⟨A, B, hpair, fun g => ⟨sPB g, sNB g⟩, fun w hw hc => ?_, fun _ => 1 / K, ?_⟩
  · have h1' := one_le_card_mul_sq w hw
    have h2 : ((supp w).card : ℝ) ≤ k := by exact_mod_cast hc
    have h3 : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h4 : 1 ≤ (k : ℝ) * ∑ i, w i ^ 2 := h1'.trans (mul_le_mul_of_nonneg_right h2 h3)
    have h5 : 1 / (k : ℝ) ≤ ∑ i, w i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
    have h6 := (random_lead h0 h1 hw).2
    have h8 : θ / 4 - 1 / (k:ℝ) / 128 = -(1 / (160 * (k:ℝ))) * (5 / 8) := by
      rw [hθ]; field_simp; norm_num
    rw [lead w hw, div_le_iff₀ (by norm_num)]
    linarith
  · have hw : IsBlend (fun _ : Fin K => 1 / (K:ℝ)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    refine ⟨hw, ?_⟩
    have h6 := (random_lead h0 h1 hw).1
    have h7 : ∑ _i : Fin K, (1 / (K:ℝ)) ^ 2 = 1 / (K:ℝ) := by simp; field_simp
    rw [h7] at h6
    have h8 : θ / 8 - 1 / (K:ℝ) / 16 = 1 / (640 * (k:ℝ)) * (5 / 8) := by
      rw [hKr, hθ]; field_simp; norm_num
    rw [lead _ hw, le_div_iff₀ (by norm_num)]
    linarith

end BlendAudit
