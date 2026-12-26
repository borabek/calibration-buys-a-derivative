import BlendAudit.TiedPrecision
import BlendAudit.LowerPrecision

/-!
# Tied people flagged together: a calibrated reversal of order `1/k`

There are `K = 512 k` groups. In group `i`, model `B` gives half of the people one tied score,
and model `A` splits the tie into two values. Splitting a tie of mass `μ` raises the average
precision by an amount of order `μ²`, whatever the distance of the two values. A pair of values
shared by all groups favours `B` by an amount that does not depend on the blend.
-/

open Finset

namespace BlendAudit

/-- The score of a calibrated model, with its positives and negatives. -/
def Model.toCoarse {ι : Type*} {n : ℕ} (M : Model ι (Fin n)) : Coarse ι n := ⟨M.pos, M.neg⟩

section algebra

/-- Splitting a tie of mass `2 h` below depth `c`. -/
lemma split_gain {c g x a h : ℝ} (hc : 1 / 2 ≤ c) (h0 : 0 ≤ h) (h1 : c + 2 * h ≤ 1)
    (hg : x * c + 1 / 8 ≤ g) (hg1 : g ≤ c) (hx : 1 / 4 ≤ x) (ha : 0 < a) (hxa : x + a ≤ 1) :
    h ^ 2 / 32 ≤ ((x + a) * h * ((g + (x + a) * h) / (c + h)) +
        (x - a) * h * ((g + (x + a) * h + (x - a) * h) / (c + h + h))) -
        x * (2 * h) * ((g + x * (2 * h)) / (c + 2 * h)) ∧
      ((x + a) * h * ((g + (x + a) * h) / (c + h)) +
        (x - a) * h * ((g + (x + a) * h + (x - a) * h) / (c + h + h))) -
        x * (2 * h) * ((g + x * (2 * h)) / (c + 2 * h)) ≤ 4 * h ^ 2 := by
  have p1 : 0 < c + h := by linarith
  have p2 : 0 < c + 2 * h := by linarith
  have e3 : c + h + h = c + 2 * h := by ring
  have e : ((x + a) * h * ((g + (x + a) * h) / (c + h)) +
        (x - a) * h * ((g + (x + a) * h + (x - a) * h) / (c + h + h))) -
        x * (2 * h) * ((g + x * (2 * h)) / (c + 2 * h)) =
      h ^ 2 * ((x + a) * ((g - x * c + a * (c + 2 * h)) / ((c + h) * (c + 2 * h)))) := by
    rw [e3]; field_simp; ring
  rw [e]
  have b0 : 0 ≤ a * (c + 2 * h) := by positivity
  have p3 : 0 < (c + h) * (c + 2 * h) := mul_pos p1 p2
  have q1 : 1 / 8 ≤ (g - x * c + a * (c + 2 * h)) / ((c + h) * (c + 2 * h)) := by
    rw [le_div_iff₀ p3]
    have : (c + h) * (c + 2 * h) ≤ 1 := by nlinarith
    linarith
  have q2 : (g - x * c + a * (c + 2 * h)) / ((c + h) * (c + 2 * h)) ≤ 4 := by
    rw [div_le_iff₀ p3]
    have r1 : a * (c + 2 * h) ≤ c + 2 * h := by nlinarith
    have r2 : g - x * c ≤ c + 2 * h := by nlinarith
    nlinarith
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  constructor
  · have : 1 / 32 ≤ (x + a) * ((g - x * c + a * (c + 2 * h)) / ((c + h) * (c + 2 * h))) := by
      nlinarith
    nlinarith
  · have : (x + a) * ((g - x * c + a * (c + 2 * h)) / ((c + h) * (c + 2 * h))) ≤ 4 := by
      nlinarith
    nlinarith

end algebra

section pairs
variable {K : ℕ}

/-- A table on pairs from its upper and lower entries. -/
def tab (f g : Fin (K + 1) → ℝ) (t : Fin ((K + 1) * 2)) : ℝ :=
  if t.val % 2 = 0 then f (pairOf t) else g (pairOf t)

@[simp] lemma tab_up (f g : Fin (K + 1) → ℝ) (j) : tab f g (up j) = f j := by
  have : (up j).val % 2 = 0 := by simp only [up]; omega
  rw [tab, if_pos this, pairOf_up]
@[simp] lemma tab_dn (f g : Fin (K + 1) → ℝ) (j) : tab f g (dn j) = g j := by
  have : ¬ (dn j).val % 2 = 0 := by simp only [dn]; omega
  rw [tab, if_neg this, pairOf_dn]

lemma tab_all {f g : Fin (K + 1) → ℝ} {p : ℝ → Prop} (hf : ∀ j, p (f j)) (hg : ∀ j, p (g j)) (t) :
    p (tab f g t) := by unfold tab; split_ifs; exacts [hf _, hg _]

lemma tab_anti {f g : Fin (K + 1) → ℝ} (h1 : ∀ j, g j < f j) (h2 : ∀ i j, i < j → f j < g i) :
    StrictAnti (tab f g) := by
  intro t t' h
  have hv : t.val < t'.val := h
  rcases lt_or_ge (pairOf t) (pairOf t') with hh | hh
  · have g1 := h2 _ _ hh
    have r1 := h1 (pairOf t)
    have r2 := h1 (pairOf t')
    rcases up_or_dn t with e | e <;> rcases up_or_dn t' with e' | e' <;> rw [e, e'] <;>
      simp only [tab_up, tab_dn] <;> linarith
  · have hh' : t'.val / 2 ≤ t.val / 2 := hh
    have e : t.val % 2 = 0 := by omega
    have e' : ¬ t'.val % 2 = 0 := by omega
    have e2 : pairOf t' = pairOf t := Fin.ext (by simp only [pairOf]; omega)
    rw [tab, tab, if_pos e, if_neg e', e2]
    exact h1 _

/-- Mass before a pair. -/
lemma cum_pair (f : Fin ((K + 1) * 2) → ℝ) (j : Fin (K + 1)) :
    cum f (up j) = ∑ i, if i < j then f (up i) + f (dn i) else 0 := by
  rw [cum, sum_pairs]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (up i).val < (up j).val ↔ i < j := by simp only [up, Fin.lt_def]; omega
  have h2 : (dn i).val < (up j).val ↔ i < j := by simp only [up, dn, Fin.lt_def]; omega
  simp only [h1, h2]
  split_ifs <;> simp

/-- The numerator, pair by pair, for a calibrated law with score `x` and mass `b`. -/
lemma tied_pairs (x b : Fin ((K + 1) * 2) → ℝ) :
    tiedNum (fun t => x t * b t) (fun t => (1 - x t) * b t) = ∑ j,
      (x (up j) * b (up j) * ((cum (fun t => x t * b t) (up j) + x (up j) * b (up j)) /
          (cum b (up j) + b (up j))) +
        x (dn j) * b (dn j) * ((cum (fun t => x t * b t) (up j) + x (up j) * b (up j)
          + x (dn j) * b (dn j)) / (cum b (up j) + b (up j) + b (dn j)))) := by
  have hs : ∀ k, cum (fun t => x t * b t) k + cum (fun t => (1 - x t) * b t) k = cum b k := fun k => by
    rw [← cum_add]; congr 1; ext t; ring
  have hd : ∀ (f : Fin ((K + 1) * 2) → ℝ) j, cum f (dn j) = cum f (up j) + f (up j) := fun f j => by
    rw [← cum_succ]; rfl
  rw [tiedNum, sum_pairs]
  refine sum_congr rfl fun j _ => ?_
  rw [endPrec, endPrec, hs, hs, cum_succ, cum_succ, cum_succ, cum_succ, hd, hd]

variable {a s : ℝ} {w : Fin K → ℝ}

/-- Centres of the groups. -/
noncomputable def cen' (a : ℝ) (i : Fin K) : ℝ := 1 / 2 - (8 * (i.val : ℝ) + 4) * a

noncomputable def xsA (a s : ℝ) : Fin ((K + 1) * 2) → ℝ :=
  tab (Fin.cons (3 / 4) fun i => cen' a i + a) (Fin.cons (3 / 4 - s) fun i => cen' a i - a)
noncomputable def xsB (a s : ℝ) : Fin ((K + 1) * 2) → ℝ :=
  tab (Fin.cons (3 / 4 + s) fun i => cen' a i) (Fin.cons (3 / 4 - s) fun i => cen' a i - a)
noncomputable def bsA (w : Fin K → ℝ) : Fin ((K + 1) * 2) → ℝ :=
  tab (Fin.cons (1 / 2) fun i => w i / 4) (Fin.cons 0 fun i => w i / 4)
noncomputable def bsB (w : Fin K → ℝ) : Fin ((K + 1) * 2) → ℝ :=
  tab (Fin.cons (1 / 4) fun i => w i / 2) (Fin.cons (1 / 4) fun _ => 0)

/-- Mass and positives before pair `j`, the same for both models. -/
noncomputable def cAt (w : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
  ∑ i, if i < j then (Fin.cons (1 / 2) fun i => w i / 2 : Fin (K + 1) → ℝ) i else 0
noncomputable def gAt (a : ℝ) (w : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
  ∑ i, if i < j then (Fin.cons (3 / 8) fun i => cen' a i * (w i / 2) : Fin (K + 1) → ℝ) i else 0

lemma pair_eqs (i : Fin (K + 1)) :
    bsA w (up i) + bsA w (dn i) = (Fin.cons (1 / 2) fun i => w i / 2 : Fin (K + 1) → ℝ) i ∧
    bsB w (up i) + bsB w (dn i) = (Fin.cons (1 / 2) fun i => w i / 2 : Fin (K + 1) → ℝ) i ∧
    xsA a s (up i) * bsA w (up i) + xsA a s (dn i) * bsA w (dn i) =
      (Fin.cons (3 / 8) fun i => cen' a i * (w i / 2) : Fin (K + 1) → ℝ) i ∧
    xsB a s (up i) * bsB w (up i) + xsB a s (dn i) * bsB w (dn i) =
      (Fin.cons (3 / 8) fun i => cen' a i * (w i / 2) : Fin (K + 1) → ℝ) i := by
  simp only [bsA, bsB, xsA, xsB, tab_up, tab_dn]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [Fin.cons_succ]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma cen_range (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (i : Fin K) :
    1 / 4 + 4 * a ≤ cen' a i ∧ cen' a i ≤ 1 / 2 - 4 * a := grid_le hK ha i

/-- Depth, positives and head room in front of the pair of group `i`. -/
lemma before (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hw : IsBlend w) (i : Fin K) :
    1 / 2 ≤ cAt w i.succ ∧ cAt w i.succ + w i / 2 ≤ 1 ∧
      cen' a i * cAt w i.succ + 1 / 8 ≤ gAt a w i.succ ∧ gAt a w i.succ ≤ cAt w i.succ := by
  have r := cen_range hK ha
  have eC : cAt w i.succ = 1 / 2 + ∑ j, if j < i then w j / 2 else 0 := by
    rw [cAt, Fin.sum_univ_succ]; simp [Fin.succ_lt_succ_iff]
  have eG : gAt a w i.succ = 3 / 8 + ∑ j, if j < i then cen' a j * (w j / 2) else 0 := by
    rw [gAt, Fin.sum_univ_succ]; simp [Fin.succ_lt_succ_iff]
  have h0 : 0 ≤ ∑ j, if j < i then w j / 2 else 0 := sum_nonneg fun j _ => by
    split_ifs; exacts [by linarith [hw.1 j], le_rfl]
  have h1 : (∑ j, if j < i then w j / 2 else 0) + w i / 2 ≤ 1 / 2 := by
    have e : ∑ j, w j / 2 = 1 / 2 := by rw [← sum_div, hw.2]
    have e2 : w i / 2 = ∑ j, if j = i then w j / 2 else 0 := by simp
    rw [← e, e2, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := hw.1 j
    split_ifs with h2 h3 h3
    · exact absurd h3 h2.ne
    · linarith
    · linarith
    · linarith
  have h2 : cen' a i * (∑ j, if j < i then w j / 2 else 0) ≤
      ∑ j, if j < i then cen' a j * (w j / 2) else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h
    · have h3 : (j.val:ℝ) ≤ i.val := by exact_mod_cast h.le
      have h4 : cen' a i ≤ cen' a j := by unfold cen'; nlinarith
      exact mul_le_mul_of_nonneg_right h4 (by linarith [hw.1 j])
    · simp
  have h3 : (∑ j, if j < i then cen' a j * (w j / 2) else 0) ≤
      ∑ j, if j < i then w j / 2 else 0 := sum_le_sum fun j _ => by
    split_ifs
    · have := (r j).2; have := hw.1 j; nlinarith
    · exact le_rfl
  have := (r i).2
  rw [eC, eG]
  refine ⟨by linarith, by linarith, by nlinarith, by linarith⟩

/-- The lead of `B`, in the scale of `tiedNum`, between two multiples of `s` and `∑ wᵢ²`. -/
theorem tied_lead (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hw : IsBlend w) :
    let L := tiedNum (fun t => xsB a s t * bsB w t) (fun t => (1 - xsB a s t) * bsB w t) -
      tiedNum (fun t => xsA a s t * bsA w t) (fun t => (1 - xsA a s t) * bsA w t)
    (3 * s / 4 + s ^ 2) / 4 - (∑ i, w i ^ 2) / 4 ≤ L ∧
      L ≤ (3 * s / 4 + s ^ 2) / 4 - (∑ i, w i ^ 2) / 512 := by
  intro L
  have cA : ∀ j, cum (bsA w) (up j) = cAt w j := fun j => by
    rw [cum_pair]; exact sum_congr rfl fun i _ => by rw [(pair_eqs (a := a) (s := s) i).1]
  have cB : ∀ j, cum (bsB w) (up j) = cAt w j := fun j => by
    rw [cum_pair]; exact sum_congr rfl fun i _ => by rw [(pair_eqs (a := a) (s := s) i).2.1]
  have gA : ∀ j, cum (fun t => xsA a s t * bsA w t) (up j) = gAt a w j := fun j => by
    rw [cum_pair]; exact sum_congr rfl fun i _ => by rw [(pair_eqs i).2.2.1]
  have gB : ∀ j, cum (fun t => xsB a s t * bsB w t) (up j) = gAt a w j := fun j => by
    rw [cum_pair]; exact sum_congr rfl fun i _ => by rw [(pair_eqs i).2.2.2]
  have c0 : cAt w 0 = 0 := by simp [cAt]
  have g0 : gAt a w 0 = 0 := by simp [gAt]
  let D : Fin K → ℝ := fun i =>
    ((cen' a i + a) * (w i / 4) * ((gAt a w i.succ + (cen' a i + a) * (w i / 4)) /
        (cAt w i.succ + w i / 4)) +
      (cen' a i - a) * (w i / 4) * ((gAt a w i.succ + (cen' a i + a) * (w i / 4) +
        (cen' a i - a) * (w i / 4)) / (cAt w i.succ + w i / 4 + w i / 4))) -
      cen' a i * (2 * (w i / 4)) * ((gAt a w i.succ + cen' a i * (2 * (w i / 4))) /
        (cAt w i.succ + 2 * (w i / 4)))
  have hL : L = (3 * s / 4 + s ^ 2) / 4 - ∑ i, D i := by
    simp only [L]
    rw [tied_pairs, tied_pairs, ← sum_sub_distrib, Fin.sum_univ_succ,
      show (3 * s / 4 + s ^ 2) / 4 - ∑ i, D i = (3 * s / 4 + s ^ 2) / 4 + ∑ i, -D i by
        rw [sum_neg_distrib]; ring]
    simp only [cA, cB, gA, gB, c0, g0]
    congr 1
    · simp only [xsA, xsB, bsA, bsB, tab_up, tab_dn, Fin.cons_zero]; ring
    · refine sum_congr rfl fun i _ => ?_
      simp only [D, xsA, xsB, bsA, bsB, tab_up, tab_dn, Fin.cons_succ,
        show 2 * (w i / 4) = w i / 2 by ring, mul_zero, zero_mul, add_zero]
      ring
  have hD : ∀ i, w i ^ 2 / 512 ≤ D i ∧ D i ≤ w i ^ 2 / 4 := fun i => by
    obtain ⟨b1, b2, b3, b4⟩ := before hK ha hw i
    have r := cen_range hK ha i
    have := split_gain (c := cAt w i.succ) (g := gAt a w i.succ) (x := cen' a i) (a := a)
      (h := w i / 4) b1 (by linarith [hw.1 i]) (by linarith) b3 b4 (by linarith) ha (by linarith)
    constructor
    · refine le_trans (le_of_eq ?_) this.1; ring
    · refine this.2.trans (le_of_eq ?_); ring
  have s1 : (∑ i, w i ^ 2) / 512 ≤ ∑ i, D i := by
    rw [sum_div]; exact sum_le_sum fun i _ => (hD i).1
  have s2 : ∑ i, D i ≤ (∑ i, w i ^ 2) / 4 := by
    rw [sum_div]; exact sum_le_sum fun i _ => (hD i).2
  rw [hL]
  constructor <;> linarith

end pairs

/-- **Ties flagged together: a calibrated reversal of order `1/k`.** Both scores are calibrated
in every group and see the same outcomes. `A` wins by at least `1 / (1024 k)` on every blend of
at most `k` groups, and `B` wins by at least `1 / (4096 k)` on some blend. -/
theorem tied_precision_reversal (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A B : Model (Fin (512 * k)) (Fin ((512 * k + 1) * 2))),
      StrictAnti A.x ∧ StrictAnti B.x ∧ Paired A.toCoarse B.toCoarse ∧
      (∀ w, IsBlend w → 1 / 4 ≤ B.prev w ∧ B.prev w ≤ 3 / 4) ∧
      (∀ w, IsBlend w → (supp w).card ≤ k →
        B.toCoarse.tap w - A.toCoarse.tap w ≤ -(1 / (1024 * (k:ℝ)))) ∧
      ∃ w, IsBlend w ∧ 1 / (4096 * (k:ℝ)) ≤ B.toCoarse.tap w - A.toCoarse.tap w := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set K := 512 * k with hKd
  have hKr : (K:ℝ) = 512 * k := by rw [hKd]; push_cast; ring
  have hKpos : (0:ℝ) < K := by rw [hKr]; positivity
  set a : ℝ := 1 / (32 * K) with ha
  set s : ℝ := 1 / (256 * k) with hs
  have ha0 : 0 < a := by positivity
  have hs0 : 0 < s := by positivity
  have hK : 32 * (K:ℝ) * a = 1 := by rw [ha]; field_simp
  have hs1 : s ≤ 1 / 256 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have r := cen_range (K := K) hK ha0
  let e : Fin K → Fin K → ℝ := fun g i => if i = g then 1 else 0
  have he : ∀ g, IsBlend (e g) := fun g =>
    ⟨fun i => by simp only [e]; split_ifs <;> norm_num, by simp [e]⟩
  have n4 : ∀ {w : Fin K → ℝ}, IsBlend w → (∀ t, 0 ≤ bsA w t) ∧ ∀ t, 0 ≤ bsB w t := fun hw => by
    constructor
    · refine tab_all (p := fun y => 0 ≤ y) (fun j => ?_) (fun j => ?_) <;>
        refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ] <;>
        first | linarith [hw.1 i] | norm_num
    · refine tab_all (p := fun y => 0 ≤ y) (fun j => ?_) (fun j => ?_) <;>
        refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ] <;>
        first | linarith [hw.1 i] | norm_num
  have mass : ∀ {w : Fin K → ℝ}, IsBlend w → ∑ t, bsA w t = 1 ∧ ∑ t, bsB w t = 1 := fun {w} hw => by
    have e1 : ∑ j : Fin (K + 1), (Fin.cons (1 / 2) fun i => w i / 2 : Fin (K + 1) → ℝ) j = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← sum_div, hw.2]; norm_num
    constructor
    · rw [sum_pairs, ← e1]
      exact sum_congr rfl fun i _ => (pair_eqs (a := a) (s := s) i).1
    · rw [sum_pairs, ← e1]
      exact sum_congr rfl fun i _ => (pair_eqs (a := a) (s := s) i).2.1
  have xA : ∀ t, 1 / 4 ≤ xsA (K := K) a s t ∧ xsA (K := K) a s t ≤ 1 := by
    refine tab_all (p := fun y => 1 / 4 ≤ y ∧ y ≤ 1) (fun j => ?_) (fun j => ?_) <;>
      refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · norm_num
    · have := r i; constructor <;> linarith
    · constructor <;> linarith
    · have := r i; constructor <;> linarith
  have xB : ∀ t, 1 / 4 ≤ xsB (K := K) a s t ∧ xsB (K := K) a s t ≤ 1 := by
    refine tab_all (p := fun y => 1 / 4 ≤ y ∧ y ≤ 1) (fun j => ?_) (fun j => ?_) <;>
      refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · constructor <;> linarith
    · have := r i; constructor <;> linarith
    · constructor <;> linarith
    · have := r i; constructor <;> linarith
  have step : ∀ {i j : Fin K}, i.succ < j.succ → cen' a j + 8 * a ≤ cen' a i := fun {i j} h => by
    have h1 : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (Fin.succ_lt_succ_iff.mp h : i < j)
    unfold cen'; nlinarith
  have antiA : StrictAnti (xsA (K := K) a s) := by
    refine tab_anti (fun j => ?_) (fun i j h => ?_)
    · refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> linarith
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt h)
      revert h
      refine Fin.cases (fun _ => ?_) (fun i' h => ?_) i
      · have := (r j').2; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
      · have := step h; simp only [Fin.cons_succ]; linarith
  have antiB : StrictAnti (xsB (K := K) a s) := by
    refine tab_anti (fun j => ?_) (fun i j h => ?_)
    · refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> linarith
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt h)
      revert h
      refine Fin.cases (fun _ => ?_) (fun i' h => ?_) i
      · have := (r j').2; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
      · have := step h; simp only [Fin.cons_succ]; linarith
  let A : Model (Fin K) (Fin ((K + 1) * 2)) := calibratedModel (xsA a s) (fun g => bsA (e g))
    (fun t => by linarith [(xA t).1]) (fun t => (xA t).2) (fun g => (n4 (he g)).1)
    (fun g => (mass (he g)).1)
  let B : Model (Fin K) (Fin ((K + 1) * 2)) := calibratedModel (xsB a s) (fun g => bsB (e g))
    (fun t => by linarith [(xB t).1]) (fun t => (xB t).2) (fun g => (n4 (he g)).2)
    (fun g => (mass (he g)).2)
  have mixA : ∀ w : Fin K → ℝ, IsBlend w → ∀ t, ∑ g, w g * bsA (e g) t = bsA w t := fun w hw t => by
    unfold bsA tab
    split_ifs <;> refine Fin.cases ?_ (fun i => ?_) (pairOf t) <;>
      simp [e, ← sum_mul, hw.2, ite_div] <;> ring
  have mixB : ∀ w : Fin K → ℝ, IsBlend w → ∀ t, ∑ g, w g * bsB (e g) t = bsB w t := fun w hw t => by
    unfold bsB tab
    split_ifs <;> refine Fin.cases ?_ (fun i => ?_) (pairOf t) <;>
      simp [e, ← sum_mul, hw.2, ite_div] <;> ring
  have PA : ∀ w, IsBlend w → ∀ t, A.toCoarse.P t w = xsA a s t * bsA w t := fun w hw t => by
    rw [← mixA w hw t, mul_sum, Coarse.P, lin_apply]
    exact sum_congr rfl fun g _ => by
      show w g * (xsA a s t * bsA (e g) t) = _; ring
  have NA : ∀ w, IsBlend w → ∀ t, A.toCoarse.N t w = (1 - xsA a s t) * bsA w t := fun w hw t => by
    rw [← mixA w hw t, mul_sum, Coarse.N, lin_apply]
    exact sum_congr rfl fun g _ => by
      show w g * ((1 - xsA a s t) * bsA (e g) t) = _; ring
  have PB : ∀ w, IsBlend w → ∀ t, B.toCoarse.P t w = xsB a s t * bsB w t := fun w hw t => by
    rw [← mixB w hw t, mul_sum, Coarse.P, lin_apply]
    exact sum_congr rfl fun g _ => by
      show w g * (xsB a s t * bsB (e g) t) = _; ring
  have NB : ∀ w, IsBlend w → ∀ t, B.toCoarse.N t w = (1 - xsB a s t) * bsB w t := fun w hw t => by
    rw [← mixB w hw t, mul_sum, Coarse.N, lin_apply]
    exact sum_congr rfl fun g _ => by
      show w g * ((1 - xsB a s t) * bsB (e g) t) = _; ring
  have moA : ∀ w : Fin K → ℝ, ∑ t, xsA a s t * bsA w t =
      ∑ j, (Fin.cons (3 / 8) fun i => cen' a i * (w i / 2) : Fin (K + 1) → ℝ) j := fun w => by
    rw [sum_pairs]; exact sum_congr rfl fun i _ => (pair_eqs i).2.2.1
  have moB : ∀ w : Fin K → ℝ, ∑ t, xsB a s t * bsB w t =
      ∑ j, (Fin.cons (3 / 8) fun i => cen' a i * (w i / 2) : Fin (K + 1) → ℝ) j := fun w => by
    rw [sum_pairs]; exact sum_congr rfl fun i _ => (pair_eqs i).2.2.2
  have rate : ∀ w, IsBlend w → 3 / 8 ≤ ∑ t, xsB a s t * bsB w t ∧
      ∑ t, xsB a s t * bsB w t ≤ 3 / 4 := fun w hw => by
    rw [moB, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h2 : ∑ i : Fin K, cen' a i * (w i / 2) ≤ ∑ i, w i / 4 := sum_le_sum fun i _ => by
      have := (r i).2; have := hw.1 i; nlinarith
    have h3 : 0 ≤ ∑ i : Fin K, cen' a i * (w i / 2) := sum_nonneg fun i _ => by
      have := (r i).1; have := hw.1 i
      exact mul_nonneg (by linarith) (by linarith)
    rw [← sum_div, hw.2] at h2
    constructor <;> linarith
  have ptB : ∀ w, IsBlend w → B.toCoarse.Ptot w = ∑ t, xsB a s t * bsB w t := fun w hw => by
    rw [Coarse.Ptot, LinearMap.sum_apply]; exact sum_congr rfl fun t _ => PB w hw t
  have hpair : Paired A.toCoarse B.toCoarse :=
    { posA := A.pos_nonneg
      negA := A.neg_nonneg
      posB := B.pos_nonneg
      negB := B.neg_nonneg
      pos_eq := fun g => (moA (e g)).trans (moB (e g)).symm
      neg_eq := fun g => by
        show ∑ t, (1 - xsA a s t) * bsA (e g) t = ∑ t, (1 - xsB a s t) * bsB (e g) t
        simp only [sub_mul, one_mul, sum_sub_distrib]
        rw [moA, moB, (mass (he g)).1, (mass (he g)).2]
      pos_pos := fun g => by
        show 0 < ∑ t, xsB a s t * bsB (e g) t
        linarith [(rate _ (he g)).1]
      neg_pos := fun g => by
        show 0 < ∑ t, (1 - xsB a s t) * bsB (e g) t
        simp only [sub_mul, one_mul, sum_sub_distrib]
        rw [(mass (he g)).2]; linarith [(rate _ (he g)).2] }
  have hprev : ∀ w, IsBlend w → B.prev w = ∑ t, xsB a s t * bsB w t := fun w hw => by
    rw [← ptB w hw, Paired.ptot, lin_apply]; rfl
  have lead : ∀ w, IsBlend w → B.toCoarse.tap w - A.toCoarse.tap w =
      (tiedNum (fun t => xsB a s t * bsB w t) (fun t => (1 - xsB a s t) * bsB w t) -
        tiedNum (fun t => xsA a s t * bsA w t) (fun t => (1 - xsA a s t) * bsA w t)) /
        ∑ t, xsB a s t * bsB w t := fun w hw => by
    rw [Coarse.tap, Coarse.tap, hpair.hP, ptB w hw, ← sub_div]
    simp only [PA w hw, NA w hw, PB w hw, NB w hw]
  refine ⟨A, B, antiA, antiB, hpair, fun w hw => ?_, fun w hw hc => ?_, fun _ => 1 / K, ?_⟩
  · rw [hprev w hw]; have := rate w hw; constructor <;> linarith
  · have h1 := one_le_card_mul_sq w hw
    have h2 : ((supp w).card : ℝ) ≤ k := by exact_mod_cast hc
    have h3 : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h4 : 1 ≤ (k : ℝ) * ∑ i, w i ^ 2 := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    have h5 : 1 / (k : ℝ) ≤ ∑ i, w i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
    obtain ⟨p0, p1⟩ := rate w hw
    have h6 := (tied_lead (s := s) hK ha0 hw).2
    have h7 : (3 * s / 4 + s ^ 2) / 4 ≤ s / 4 := by nlinarith
    have h8 : s / 4 - 1 / (k:ℝ) / 512 = -(1 / (1024 * (k:ℝ))) := by
      rw [hs]; field_simp; norm_num
    rw [lead w hw, div_le_iff₀ (by linarith)]
    have h9 : 0 < 1 / (1024 * (k:ℝ)) := by positivity
    have h10 : 1 / (k:ℝ) / 512 ≤ (∑ i, w i ^ 2) / 512 := by linarith
    nlinarith
  · have hw : IsBlend (fun _ : Fin K => 1 / (K:ℝ)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    refine ⟨hw, ?_⟩
    obtain ⟨p0, p1⟩ := rate _ hw
    have h6 := (tied_lead (s := s) hK ha0 hw).1
    have h7 : ∑ _i : Fin K, (1 / (K:ℝ)) ^ 2 = 1 / (K:ℝ) := by simp; field_simp
    rw [h7] at h6
    have h8 : 3 * s / 16 - 1 / (K:ℝ) / 4 = 1 / (4096 * (k:ℝ)) := by
      rw [hKr, hs]; field_simp; norm_num
    rw [lead _ hw, le_div_iff₀ (by linarith)]
    have h9 : 0 < 1 / (4096 * (k:ℝ)) := by positivity
    nlinarith [sq_nonneg s]

end BlendAudit
