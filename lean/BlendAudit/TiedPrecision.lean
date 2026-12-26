import BlendAudit.AveragePrecision
import BlendAudit.Coarse

/-!
# Average precision when tied people are flagged together: the upper bound

A threshold can only be placed between two values, so the precision counts at the end of every
tie. No calibration is needed here. Blends of `8 m + 4` groups lose at most `16 / (p m)`.
-/

open Finset

namespace BlendAudit

section laws
variable {n : ℕ}

/-- Precision at the end of value `s`. Values are listed from the highest to the lowest. -/
noncomputable def endPrec (P N : Fin n → ℝ) (s : Fin n) : ℝ :=
  cum P (s + 1) / (cum P (s + 1) + cum N (s + 1))

/-- Outcome rate times average precision, tied people flagged together. -/
noncomputable def tiedNum (P N : Fin n → ℝ) : ℝ := ∑ s, P s * endPrec P N s

/-- Average precision of a score on a blend, tied people flagged together. -/
noncomputable def Coarse.tap {ι : Type*} [Fintype ι] (M : Coarse ι n) (w : ι → ℝ) : ℝ :=
  tiedNum (fun s => M.P s w) (fun s => M.N s w) / M.Ptot w

lemma cum_add (P N : Fin n → ℝ) (k : ℕ) : cum (fun s => P s + N s) k = cum P k + cum N k := by
  rw [cum, cum, cum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- The masses divided by the root of the depth add up to at most two. -/
lemma sum_div_sqrt {b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) :
    ∑ s : Fin n, b s / √(cum b (s + 1)) ≤ 2 := by
  have h : ∀ s : Fin n, b s / √(cum b (s + 1)) ≤ 2 * √(cum b (s + 1)) - 2 * √(cum b s) := fun s => by
    have e := cum_succ (b := b) s
    have c0 := cum_nonneg hb (s:ℕ)
    have c1 := cum_nonneg hb ((s:ℕ) + 1)
    have m1 : √(cum b s) ≤ √(cum b (s + 1)) := Real.sqrt_le_sqrt (cum_mono hb (Nat.le_succ _))
    have q0 := Real.sq_sqrt c0
    have q1 := Real.sq_sqrt c1
    rcases (Real.sqrt_nonneg (cum b (s + 1))).eq_or_lt with h | h
    · rw [← h] at m1 ⊢
      have := Real.sqrt_nonneg (cum b s)
      simp; linarith
    · rw [div_le_iff₀ h]
      nlinarith [sq_nonneg (√(cum b (s + 1)) - √(cum b s))]
  refine (sum_le_sum fun s _ => h s).trans (le_of_eq ?_)
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 * √(cum b (k + 1)) - 2 * √(cum b k)) n,
    sum_range_sub (fun k => 2 * √(cum b k)), cum_top, h1, cum_zero]
  simp

/-- Two laws with the same mass in every cell. -/
def SameCells (κ : Fin n → ℕ) (f g : Fin n → ℝ) : Prop :=
  ∀ c, (∑ s, if κ s = c then f s else 0) = ∑ s, if κ s = c then g s else 0

/-- Mass up to the end of cell `c`. -/
noncomputable def upTo (κ : Fin n → ℕ) (f : Fin n → ℝ) (c : ℕ) : ℝ := ∑ s, if κ s < c + 1 then f s else 0

lemma upTo_same {κ : Fin n → ℕ} {f g : Fin n → ℝ} (h : SameCells κ f g) (c : ℕ) :
    upTo κ f c = upTo κ g c := sum_below κ f g h (c + 1)

lemma cum_le_upTo {κ : Fin n → ℕ} (hκ : Monotone κ) {f : Fin n → ℝ} (hf : ∀ s, 0 ≤ f s) (s : Fin n) :
    0 ≤ upTo κ f (κ s) - cum f (s + 1) ∧ upTo κ f (κ s) - cum f (s + 1) =
      ∑ t, if κ t < κ s + 1 ∧ ¬ t.val < s.val + 1 then f t else 0 := by
  have e : upTo κ f (κ s) - cum f (s + 1) =
      ∑ t, if κ t < κ s + 1 ∧ ¬ t.val < s.val + 1 then f t else 0 := by
    rw [upTo, cum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases h1 : t.val < s.val + 1
    · have : κ t < κ s + 1 := Nat.lt_succ_of_le (hκ (Nat.le_of_lt_succ h1))
      simp [h1, this]
    · simp [h1]
  refine ⟨?_, e⟩
  rw [e]
  exact sum_nonneg fun t _ => by split_ifs; exacts [hf t, le_rfl]

/-- Cells for the depth alone. -/
noncomputable def dcell (m : ℕ) (b : Fin n → ℝ) (s : Fin n) : ℕ := dep m b s + dep m b (s + 1)

lemma dcell_mono (m : ℕ) {b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) : Monotone (dcell m b) :=
  fun _ _ h => Nat.add_le_add (dep_mono m hb h) (dep_mono m hb (Nat.succ_le_succ h))

lemma dcell_lt (m : ℕ) {b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (s : Fin n) :
    dcell m b s < 2 * m + 1 := by
  have e1 := dep_le m hb h1 s.2.le
  have e2 : dep m b (s + 1) ≤ m := dep_le m hb h1 s.2
  simp only [dcell]; omega

/-- A cell with two values lies between two neighbouring cuts. -/
lemma dcell_range (m : ℕ) (hm : 1 ≤ m) {b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) {s₀ t₀ : Fin n}
    (hlt : s₀ < t₀) (he : dcell m b s₀ = dcell m b t₀) :
    ∃ j : ℕ, ((j:ℝ) / m) ^ 2 ≤ (∑ s, if dcell m b s < dcell m b t₀ then b s else 0) ∧
      upTo (dcell m b) b (dcell m b t₀) ≤ (((j:ℝ) + 1) / m) ^ 2 := by
  classical
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set κ := dcell m b with hκd
  have hκ : Monotone κ := dcell_mono m hb
  have hidx : ∀ s, κ s = κ t₀ → dep m b s = dep m b t₀ ∧ dep m b (s + 1) = dep m b t₀ := by
    have a1 : dep m b (s₀ + 1) ≤ dep m b t₀ := dep_mono m hb (Nat.succ_le_of_lt hlt)
    have a2 : dep m b s₀ ≤ dep m b (s₀ + 1) := dep_mono m hb (Nat.le_succ _)
    have a3 : dep m b t₀ ≤ dep m b (t₀ + 1) := dep_mono m hb (Nat.le_succ _)
    have a4 : dep m b s₀ + dep m b (s₀ + 1) = dep m b t₀ + dep m b (t₀ + 1) := he
    intro s hs
    have b1 : dep m b s + dep m b (s + 1) = dep m b t₀ + dep m b (t₀ + 1) := hs
    have b2 : dep m b s ≤ dep m b (s + 1) := dep_mono m hb (Nat.le_succ _)
    rcases le_total s t₀ with h | h
    · have : dep m b s ≤ dep m b t₀ := dep_mono m hb h
      have : dep m b (s + 1) ≤ dep m b (t₀ + 1) := dep_mono m hb (Nat.succ_le_succ h)
      omega
    · have : dep m b t₀ ≤ dep m b s := dep_mono m hb h
      have : dep m b (t₀ + 1) ≤ dep m b (s + 1) := dep_mono m hb (Nat.succ_le_succ h)
      omega
  let C := univ.filter fun s => κ s = κ t₀
  have hCne : C.Nonempty := ⟨t₀, by simp [C]⟩
  set f := C.min' hCne with hf
  set l := C.max' hCne with hl
  have hfC : κ f = κ t₀ := by simpa [C] using C.min'_mem hCne
  have hlC : κ l = κ t₀ := by simpa [C] using C.max'_mem hCne
  have hcumf : cum b f = ∑ s, if κ s < κ t₀ then b s else 0 := sum_congr rfl fun s _ => by
    have : (s.val < f.val) ↔ κ s < κ t₀ := by
      constructor
      · intro h
        refine lt_of_le_of_ne (hfC ▸ hκ (show s ≤ f from h.le)) fun e => ?_
        exact absurd (C.min'_le s (by simp [C, e])) (not_le.mpr h)
      · intro h
        by_contra h2
        exact absurd (hfC ▸ hκ (show f ≤ s from not_lt.mp h2)) (not_le.mpr h)
    simp only [this]
  have hcuml : upTo κ b (κ t₀) = cum b (l + 1) := sum_congr rfl fun s _ => by
    have : κ s < κ t₀ + 1 ↔ s.val < l.val + 1 := by
      constructor
      · intro h
        by_contra h2
        have h3 : l < s := by
          have : l.val < s.val := by omega
          exact this
        have h4 : κ t₀ ≤ κ s := hlC ▸ hκ h3.le
        exact absurd (C.le_max' s (by simp only [C, mem_filter, mem_univ, true_and]; omega))
          (not_le.mpr h3)
      · intro h
        exact Nat.lt_succ_of_le (hlC ▸ hκ (show s ≤ l from Nat.le_of_lt_succ h))
    simp only [this]
  refine ⟨dep m b t₀, ?_, ?_⟩
  · rw [← hcumf]
    have h1 : ((dep m b t₀ : ℕ):ℝ) ≤ m * √(cum b f) := by
      rw [← (hidx f hfC).1]; exact Nat.floor_le (by positivity)
    have h2 : ((dep m b t₀ : ℕ):ℝ) / m ≤ √(cum b f) := by rw [div_le_iff₀ hm0]; linarith
    calc (((dep m b t₀ : ℕ):ℝ) / m) ^ 2 ≤ √(cum b f) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := Real.sq_sqrt (cum_nonneg hb _)
  · rw [hcuml]
    have h1 : (m:ℝ) * √(cum b (l + 1)) < (dep m b t₀ : ℕ) + 1 := by
      rw [← (hidx l hlC).2]; exact Nat.lt_floor_add_one _
    have h2 : √(cum b (l + 1)) ≤ (((dep m b t₀ : ℕ):ℝ) + 1) / m := by
      rw [le_div_iff₀ hm0]; linarith
    calc cum b (l + 1) = √(cum b (l + 1)) ^ 2 := (Real.sq_sqrt (cum_nonneg hb _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- Precision at two depths. -/
lemma prec_close {p q u E : ℝ} (h0 : 0 ≤ p) (hu : 0 < u) (hpu : p ≤ u) (hpq : p ≤ q)
    (hq : q - p ≤ E - u) : |p / u - q / E| ≤ (E - u) / E := by
  have hE : 0 < E := by linarith
  have e : p / u - q / E = (p * (E - u) / u - (q - p)) / E := by field_simp; ring
  have h1 : p * (E - u) / u ≤ E - u := by rw [div_le_iff₀ hu]; nlinarith
  have h2 : 0 ≤ p * (E - u) / u := div_nonneg (mul_nonneg h0 (by linarith)) hu.le
  rw [e, abs_div, abs_of_pos hE]
  refine div_le_div_of_nonneg_right ?_ hE.le
  rw [abs_le]; constructor <;> linarith

/-- Precision at the end of cell `c`. -/
noncomputable def cellPrec (κ : Fin n → ℕ) (P N : Fin n → ℝ) (c : ℕ) : ℝ :=
  upTo κ P c / (upTo κ P c + upTo κ N c)

lemma upTo_add (κ : Fin n → ℕ) (P N : Fin n → ℝ) (c : ℕ) :
    upTo κ (fun s => P s + N s) c = upTo κ P c + upTo κ N c := by
  rw [upTo, upTo, upTo, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- Reading the precision at the end of the cell instead of the end of the value costs `4 / m`. -/
lemma tied_cell (m : ℕ) (hm : 1 ≤ m) {b : Fin n → ℝ} (hb : ∀ t, 0 ≤ b t) {P N : Fin n → ℝ}
    (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (h1 : ∑ s, (P s + N s) = 1)
    (hM : SameCells (dcell m b) (fun s => P s + N s) b) :
    |tiedNum P N - ∑ s, P s * cellPrec (dcell m b) P N (dcell m b s)| ≤ 4 / m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set κ := dcell m b with hκd
  have hκ : Monotone κ := dcell_mono m hb
  let β : Fin n → ℝ := fun s => P s + N s
  have hβ : ∀ s, 0 ≤ β s := fun s => add_nonneg (hP s) (hN s)
  have key : ∀ s, |P s * endPrec P N s - P s * cellPrec κ P N (κ s)| ≤
      2 / m * (β s / √(cum β (s + 1))) := fun s => by
    have hr : 0 ≤ 2 / m * (β s / √(cum β (s + 1))) :=
      mul_nonneg (by positivity) (div_nonneg (hβ s) (Real.sqrt_nonneg _))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hP s)]
    rcases (hP s).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hr
    have hu0 : 0 < cum β (s + 1) := by
      rw [cum_succ]; have := cum_nonneg hβ (s:ℕ); have := hN s
      show 0 < cum β s + (P s + N s); linarith
    have eu : cum P (s + 1) + cum N (s + 1) = cum β (s + 1) := (cum_add P N _).symm
    have eE : upTo κ P (κ s) + upTo κ N (κ s) = upTo κ β (κ s) := (upTo_add κ P N _).symm
    obtain ⟨p1, p2⟩ := cum_le_upTo hκ hP s
    obtain ⟨n1, n2⟩ := cum_le_upTo hκ hN s
    obtain ⟨e1, e2⟩ := cum_le_upTo hκ hβ s
    have hprec : |endPrec P N s - cellPrec κ P N (κ s)| ≤
        (upTo κ β (κ s) - cum β (s + 1)) / upTo κ β (κ s) := by
      rw [endPrec, cellPrec, eu, eE]
      have := cum_nonneg hN ((s:ℕ) + 1)
      exact prec_close (cum_nonneg hP _) hu0 (by linarith) (by linarith) (by linarith)
    have hE0 : 0 < upTo κ β (κ s) := by linarith
    have hs0 : 0 < √(cum β (s + 1)) := Real.sqrt_pos.mpr hu0
    have hbound : (upTo κ β (κ s) - cum β (s + 1)) / upTo κ β (κ s) ≤
        2 / m * (1 / √(cum β (s + 1))) := by
      by_cases hex : ∃ t, t ≠ s ∧ κ t = κ s
      · obtain ⟨t, ht, hc⟩ := hex
        obtain ⟨j, j1, j2⟩ : ∃ j : ℕ, ((j:ℝ) / m) ^ 2 ≤ (∑ r, if κ r < κ s then b r else 0) ∧
            upTo κ b (κ s) ≤ (((j:ℝ) + 1) / m) ^ 2 := by
          rcases lt_or_gt_of_ne ht with h | h
          · exact dcell_range m hm hb h hc
          · have := dcell_range m hm hb h hc.symm
            rwa [show dcell m b t = κ s from hc] at this
        rw [← upTo_same hM] at j2
        rw [← sum_below κ β b hM] at j1
        have hLu : (∑ r, if κ r < κ s then β r else 0) ≤ cum β (s + 1) := by
          refine sum_le_sum fun r _ => ?_
          split_ifs with a1 a2 a2
          · exact le_rfl
          · exact absurd (hκ (show s ≤ r from by
              have : s.val ≤ r.val := by omega
              exact this)) (not_le.mpr a1)
          · exact hβ r
          · exact le_rfl
        set E := upTo κ β (κ s)
        set u := cum β (s + 1)
        have hj0 : (0:ℝ) < j + 1 := by positivity
        have f1 : (E - u) / E ≤ 2 / (j + 1) := by
          rw [div_le_div_iff₀ hE0 hj0]
          rw [div_pow, div_le_iff₀ (by positivity)] at j1
          rw [div_pow, le_div_iff₀ (by positivity)] at j2
          have g1 : (j:ℝ) ^ 2 ≤ u * m ^ 2 := j1.trans (by gcongr)
          have g2 : E * (j:ℝ) ^ 2 ≤ u * (j + 1) ^ 2 := by
            have g3 : E * m ^ 2 * j ^ 2 ≤ (j + 1) ^ 2 * (u * m ^ 2) := by gcongr
            have : 0 < (m:ℝ) ^ 2 := by positivity
            nlinarith
          have g4 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
          have g5 : (E - u) * (j + 1) ^ 2 ≤ E * (2 * j + 1) := by nlinarith
          have g6 : (E - u) * (j + 1) * (j + 1) ≤ 2 * E * (j + 1) := by nlinarith
          exact le_of_mul_le_mul_right g6 hj0
        have f2 : m * √u ≤ j + 1 := by
          have : √u ≤ ((j:ℝ) + 1) / m := by
            rw [Real.sqrt_le_left (by positivity)]
            exact le_trans (by linarith) j2
          rw [le_div_iff₀ hm0] at this; linarith
        refine f1.trans ?_
        rw [div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) f2
      · have : upTo κ β (κ s) - cum β (s + 1) = 0 := by
          rw [e2]
          refine sum_eq_zero fun t _ => if_neg fun ⟨h2, h3⟩ => hex ⟨t, ?_, ?_⟩
          · rintro rfl; exact h3 (Nat.lt_succ_self _)
          · exact le_antisymm (Nat.le_of_lt_succ h2) (hκ (by
              have : s.val ≤ t.val := by omega
              exact this))
        rw [this, zero_div]; positivity
    calc P s * |endPrec P N s - cellPrec κ P N (κ s)|
        ≤ β s * (2 / m * (1 / √(cum β (s + 1)))) :=
          mul_le_mul (le_add_of_nonneg_right (hN s)) (hprec.trans hbound) (abs_nonneg _) (hβ s)
      _ = _ := by ring
  rw [tiedNum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => key s).trans ?_)
  rw [← mul_sum]
  have := sum_div_sqrt hβ h1
  calc 2 / (m:ℝ) * ∑ s, β s / √(cum β (s + 1)) ≤ 2 / m * 2 := by gcongr
    _ = 4 / m := by ring

/-- Two laws with the same positives and negatives in every cell. -/
lemma tied_close (m : ℕ) (hm : 1 ≤ m) {P N P' N' : Fin n → ℝ}
    (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (h1 : ∑ s, (P s + N s) = 1)
    (hP' : ∀ s, 0 ≤ P' s) (hN' : ∀ s, 0 ≤ N' s) (h1' : ∑ s, (P' s + N' s) = 1)
    (mP : SameCells (dcell m fun s => P s + N s) P' P)
    (mN : SameCells (dcell m fun s => P s + N s) N' N) :
    |tiedNum P' N' - tiedNum P N| ≤ 8 / m := by
  set b : Fin n → ℝ := fun s => P s + N s with hbd
  have hb : ∀ s, 0 ≤ b s := fun s => add_nonneg (hP s) (hN s)
  set κ := dcell m b
  have k1 := tied_cell m hm hb hP hN h1 (fun _ => rfl)
  have k2 := tied_cell m hm hb hP' hN' h1' (fun c => by
    have e : ∀ f g : Fin n → ℝ, (∑ s, if κ s = c then f s + g s else 0) =
        (∑ s, if κ s = c then f s else 0) + ∑ s, if κ s = c then g s else 0 := fun f g => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
    show (∑ s, if κ s = c then P' s + N' s else 0) = ∑ s, if κ s = c then P s + N s else 0
    rw [e, e, mP c, mN c])
  have e1 : ∀ c, cellPrec κ P' N' c = cellPrec κ P N c := fun c => by
    rw [cellPrec, cellPrec, upTo_same mP, upTo_same mN]
  have e2 : ∀ f : Fin n → ℝ, ∑ s, f s * cellPrec κ P N (κ s) =
      ∑ c ∈ range (2 * m + 1), cellPrec κ P N c * ∑ s, if κ s = c then f s else 0 := fun f => by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range (2 * m + 1)) (κ s) fun c => cellPrec κ P N c * f s,
      if_pos (mem_range.mpr (dcell_lt m hb h1 s)), mul_comm]
  have e3 : ∑ s, P' s * cellPrec κ P' N' (κ s) = ∑ s, P s * cellPrec κ P N (κ s) := by
    simp only [e1]
    rw [e2, e2]
    exact sum_congr rfl fun c _ => by rw [mP c]
  rw [e3] at k2
  rw [abs_le] at k1 k2 ⊢
  have : 8 / (m:ℝ) = 4 / m + 4 / m := by ring
  constructor <;> linarith

end laws

section audit
variable {ι : Type*} [Fintype ι] {n n' : ℕ}

/-- A small blend with given sums on cells, for four tables at once. -/
lemma exists_same_cells {J : Type*} [Fintype J] (q : J → ℕ) (F : ∀ j, ι → Fin (q j) → ℝ)
    (κ : ∀ j, Fin (q j) → ℕ) (N : ℕ) (hκ : ∀ j s, κ j s < N)
    (hone : ∀ g, ∑ j, ∑ s, F j g s = 2) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J * N ∧
      ∀ j, SameCells (κ j) (fun s => lin (fun g => F j g s) v) (fun s => lin (fun g => F j g s) w) := by
  classical
  let ℓ : J × Fin N → (ι → ℝ) →ₗ[ℝ] ℝ := fun e =>
    ∑ s, if κ e.1 s = (e.2 : ℕ) then lin (fun g => F e.1 g s) else 0
  have hℓ : ∀ e v, ℓ e v = ∑ s, if κ e.1 s = (e.2 : ℕ) then lin (fun g => F e.1 g s) v else 0 :=
    fun e v => by
      simp only [ℓ, LinearMap.sum_apply]
      exact sum_congr rfl fun s _ => by split_ifs <;> simp
  have htot : ∀ v : ι → ℝ, ∑ e, ℓ e v = 2 * ∑ g, v g := fun v => by
    have h1 : ∀ j s, (∑ c : Fin N, if κ j s = (c : ℕ) then lin (fun g => F j g s) v else 0) =
        lin (fun g => F j g s) v := fun j s => by
      rw [Finset.sum_eq_single ⟨κ j s, hκ j s⟩]
      · simp
      · intro c _ hc
        rw [if_neg fun h => hc (Fin.ext h.symm)]
      · simp
    calc ∑ e, ℓ e v = ∑ j, ∑ s, lin (fun g => F j g s) v := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun j _ => ?_
          have h2 : ∑ c : Fin N, ℓ (j, c) v = ∑ c : Fin N, ∑ s : Fin (q j),
              if κ j s = (c : ℕ) then lin (fun g => F j g s) v else 0 :=
            sum_congr rfl fun c _ => hℓ (j, c) v
          rw [h2, sum_comm]
          exact sum_congr rfl fun s _ => h1 j s
      _ = ∑ g, v g * ∑ j, ∑ s, F j g s := by
          simp only [lin_apply, mul_sum]
          exact (sum_congr rfl fun j _ => sum_comm).trans sum_comm
      _ = _ := by simp only [hone, ← sum_mul]; ring
  obtain ⟨v, hv0, hv1, hv2, -⟩ := sparse_of_convexOn' ℓ (fun d hd h => by
      by_contra hne
      have := sum_pos_of_ne_zero d hd hne
      have h2 := htot d
      rw [sum_eq_zero fun e _ => h e] at h2
      linarith) (fun _ => 0) w hw.1
    (convexOn_const 0 (by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have := mul_nonneg ha (hx.1 i)
        have := mul_nonneg hb (hy.1 i)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]))
  refine ⟨v, ⟨hv0, ?_⟩, hv2.trans (by simp), fun j c => ?_⟩
  · have h1 := htot v
    have h2 := htot w
    rw [sum_congr rfl fun e _ => hv1 e, h2, hw.2] at h1
    linarith
  · by_cases hc : c < N
    · have := hv1 (j, ⟨c, hc⟩)
      rw [hℓ, hℓ] at this
      exact this
    · have : ∀ s, ¬ κ j s = c := fun s h => hc (h ▸ hκ j s)
      simp only [this, if_false]

namespace Paired
variable {A : Coarse ι n} {B : Coarse ι n'} (h : Paired A B)
include h

lemma nnPA {v : ι → ℝ} (hv : ∀ g, 0 ≤ v g) (s) : 0 ≤ A.P s v := lin_nonneg (fun g => h.posA g s) hv
lemma nnNA {v : ι → ℝ} (hv : ∀ g, 0 ≤ v g) (s) : 0 ≤ A.N s v := lin_nonneg (fun g => h.negA g s) hv
lemma nnPB {v : ι → ℝ} (hv : ∀ g, 0 ≤ v g) (s) : 0 ≤ B.P s v := lin_nonneg (fun g => h.posB g s) hv
lemma nnNB {v : ι → ℝ} (hv : ∀ g, 0 ≤ v g) (s) : 0 ≤ B.N s v := lin_nonneg (fun g => h.negB g s) hv

variable (hone : ∀ g, ∑ i, B.pos g i + ∑ i, B.neg g i = 1)
include hone

lemma oneB {v : ι → ℝ} (hv : IsBlend v) : ∑ s, (B.P s v + B.N s v) = 1 := by
  have e1 : ∑ s, B.P s v = B.Ptot v := by simp [Coarse.Ptot]
  have e2 : ∑ s, B.N s v = B.Ntot v := by simp [Coarse.Ntot]
  rw [sum_add_distrib, e1, e2, Paired.ptot, Paired.ntot, lin_apply, lin_apply, ← sum_add_distrib,
    ← hv.2]
  exact sum_congr rfl fun g _ => by rw [← mul_add, hone, mul_one]

lemma oneA {v : ι → ℝ} (hv : IsBlend v) : ∑ s, (A.P s v + A.N s v) = 1 := by
  have e1 : ∑ s, A.P s v = B.Ptot v := by rw [← h.hP]; simp [Coarse.Ptot]
  have e2 : ∑ s, A.N s v = B.Ntot v := by rw [← h.hN]; simp [Coarse.Ntot]
  have e3 : ∑ s, B.P s v = B.Ptot v := by simp [Coarse.Ptot]
  have e4 : ∑ s, B.N s v = B.Ntot v := by simp [Coarse.Ntot]
  have := h.oneB hone hv
  rw [sum_add_distrib] at this ⊢
  rw [e1, e2, ← e3, ← e4]; exact this

end Paired

/-- A blend of at most `8 m + 4` groups with the positives and negatives of `w` in every cell. -/
lemma exists_matched_tables (A : Coarse ι n) (B : Coarse ι n') (h : Paired A B)
    (hone : ∀ g, ∑ i, B.pos g i + ∑ i, B.neg g i = 1) (w : ι → ℝ) (hw : IsBlend w) (m : ℕ) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 8 * m + 4 ∧
      (SameCells (dcell m fun s => A.P s w + A.N s w) (fun s => A.P s v) (fun s => A.P s w) ∧
        SameCells (dcell m fun s => A.P s w + A.N s w) (fun s => A.N s v) (fun s => A.N s w)) ∧
      SameCells (dcell m fun s => B.P s w + B.N s w) (fun s => B.P s v) (fun s => B.P s w) ∧
        SameCells (dcell m fun s => B.P s w + B.N s w) (fun s => B.N s v) (fun s => B.N s w) := by
  let κA := dcell m fun s => A.P s w + A.N s w
  let κB := dcell m fun s => B.P s w + B.N s w
  have kA := dcell_lt m (fun s => add_nonneg (h.nnPA hw.1 s) (h.nnNA hw.1 s)) (h.oneA hone hw)
  have kB := dcell_lt m (fun s => add_nonneg (h.nnPB hw.1 s) (h.nnNB hw.1 s)) (h.oneB hone hw)
  let q : Fin 4 → ℕ := ![n, n, n', n']
  let F : ∀ j, ι → Fin (q j) → ℝ
    | 0 => A.pos
    | 1 => A.neg
    | 2 => B.pos
    | 3 => B.neg
  let κ : ∀ j, Fin (q j) → ℕ
    | 0 => κA
    | 1 => κA
    | 2 => κB
    | 3 => κB
  obtain ⟨v, hv, hc, hs⟩ := exists_same_cells q F κ (2 * m + 1)
    (fun j => by
      match j with
      | 0 => exact kA
      | 1 => exact kA
      | 2 => exact kB
      | 3 => exact kB)
    (fun g => by
      rw [Fin.sum_univ_four]
      show ∑ s, A.pos g s + ∑ s, A.neg g s + ∑ s, B.pos g s + ∑ s, B.neg g s = 2
      have := hone g
      rw [h.pos_eq, h.neg_eq]; linarith) w hw
  exact ⟨v, hv, by simp only [Fintype.card_fin] at hc; omega, ⟨hs 0, hs 1⟩, hs 2, hs 3⟩

/-- **Average precision with tied people flagged together**: blends of at most `8 m + 4` groups
lose at most `16 / (p m)`. The scores need not be calibrated. -/
theorem tied_precision_law (A : Coarse ι n) (B : Coarse ι n') (h : Paired A B)
    (hone : ∀ g, ∑ i, B.pos g i + ∑ i, B.neg g i = 1) (w : ι → ℝ) (hw : IsBlend w) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 8 * m + 4 ∧ B.Ptot v = B.Ptot w ∧
      B.tap w - A.tap w - 16 / (B.Ptot w * m) ≤ B.tap v - A.tap v := by
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
  have hp := (h.hp w hw.1 hw0).1
  obtain ⟨v, hv, hc, sA, sB⟩ := exists_matched_tables A B h hone w hw m
  have cA := tied_close m hm (h.nnPA hw.1) (h.nnNA hw.1) (h.oneA hone hw) (h.nnPA hv.1)
    (h.nnNA hv.1) (h.oneA hone hv) sA.1 sA.2
  have cB := tied_close m hm (h.nnPB hw.1) (h.nnNB hw.1) (h.oneB hone hw) (h.nnPB hv.1)
    (h.nnNB hv.1) (h.oneB hone hv) sB.1 sB.2
  have hpv : B.Ptot v = B.Ptot w := by
    have := sum_below _ _ _ sB.1 (2 * m + 1)
    simp only [dcell_lt m (fun s => add_nonneg (h.nnPB hw.1 s) (h.nnNB hw.1 s)) (h.oneB hone hw),
      if_true] at this
    simpa [Coarse.Ptot] using this
  refine ⟨v, hv, hc, hpv, ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have e16 : 16 / (B.Ptot w * m) = 16 / (m:ℝ) / B.Ptot w := by rw [div_div, mul_comm]
  simp only [Coarse.tap]
  rw [h.hP, h.hP, hpv, e16, ← sub_div, ← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [abs_le] at cA cB
  have : 16 / (m:ℝ) = 8 / m + 8 / m := by ring
  linarith

end audit

end BlendAudit
