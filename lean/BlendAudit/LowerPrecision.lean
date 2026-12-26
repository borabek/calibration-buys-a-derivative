import BlendAudit.AveragePrecision
import BlendAudit.Reversal

/-!
# Average precision: a reversal of order `1/k²` that no blend of `k` groups shows

There are `K = 256 k` groups. All of them share one pair of score values around `3/4`, and group
`i` has a pair of its own below `1/2`. Model `A` spreads the pairs of the groups more, model `B`
spreads the shared pair more. The two gain curves then differ by one tent per pair. The shared
tent favours `B` by an amount that does not depend on the blend. The other tents favour `A` by
an amount of order `∑ wᵢ²`, which is large on small blends and small on the uniform one.
-/

open Finset MeasureTheory

namespace BlendAudit

section ramps

lemma integral_ramp {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ u in (0:ℝ)..1, max 0 (u - c) = (1 - c) ^ 2 / 2 := by
  have hc : Continuous fun u : ℝ => max 0 (u - c) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 c)
    (hc.intervalIntegrable c 1)]
  have e1 : ∫ u in (0:ℝ)..c, max 0 (u - c) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le h0] at hu
      exact max_eq_left (by linarith [hu.2])
  have e2 : ∫ u in c..1, max 0 (u - c) = ∫ u in c..1, (u - c) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le h1] at hu
      exact max_eq_right (by linarith [hu.1])
  rw [e1, e2, intervalIntegral.integral_sub (by simp) (by simp), integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

variable {n : ℕ} {x b : Fin n → ℝ}

lemma clip_ramp (hb : ∀ t, 0 ≤ b t) (t : Fin n) (u : ℝ) :
    clip b t u = max 0 (u - cum b t) - max 0 (u - (cum b t + b t)) := by
  have := hb t
  rw [clip]
  rcases le_total u (cum b t) with h | h
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), max_eq_left (by linarith),
      max_eq_left (by linarith)]; ring
  · rcases le_total u (cum b t + b t) with h2 | h2
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_right this, max_eq_right (by linarith),
        max_eq_right (by linarith)]; ring

lemma continuous_clip (t : Fin n) : Continuous (clip b t) := by unfold clip; fun_prop

/-- Two neighbouring values of equal mass: the difference of their clips is a tent. -/
lemma tent_nonneg (hb : ∀ t, 0 ≤ b t) {t t' : Fin n} (h : cum b t' = cum b t + b t)
    (he : b t' = b t) (u : ℝ) : 0 ≤ clip b t u - clip b t' u := by
  have := hb t
  rw [clip, clip, h, he, sub_nonneg]
  exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

lemma tent_integral (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) {t t' : Fin n}
    (hv : (t' : ℕ) = t + 1) (he : b t' = b t) :
    ∫ u in (0:ℝ)..1, (clip b t u - clip b t' u) = b t ^ 2 := by
  have h : cum b t' = cum b t + b t := by rw [hv, cum_succ]
  have c0 := cum_nonneg hb (t : ℕ)
  have c1 : cum b t + b t + b t ≤ 1 := by
    have := cum_mono hb (show (t':ℕ) + 1 ≤ n from t'.2)
    rwa [cum_succ, cum_top, h1, h, he] at this
  have b0 := hb t
  have hc : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => max 0 (u - c)) volume 0 1 := fun c =>
    (by fun_prop : Continuous fun u : ℝ => max 0 (u - c)).intervalIntegrable 0 1
  simp only [clip_ramp hb, h, he]
  rw [intervalIntegral.integral_sub ((hc _).sub (hc _)) ((hc _).sub (hc _)),
    intervalIntegral.integral_sub (hc _) (hc _), intervalIntegral.integral_sub (hc _) (hc _),
    integral_ramp c0 (by linarith), integral_ramp (by linarith) (by linarith),
    integral_ramp (by linarith) c1]
  ring

lemma clip_eq_zero {t : Fin n} {u : ℝ} (h : u ≤ cum b t) : clip b t u = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

lemma clip_eq_full (hb : ∀ t, 0 ≤ b t) {t : Fin n} {u : ℝ} (h : cum b (t + 1) ≤ u) :
    clip b t u = b t := by
  rw [cum_succ] at h
  rw [clip, min_eq_right (by linarith), max_eq_right (hb t)]

end ramps

section pairs
variable {K : ℕ}

/-- Upper and lower value of a pair. -/
def up (j : Fin (K + 1)) : Fin ((K + 1) * 2) := ⟨2 * j, by omega⟩
def dn (j : Fin (K + 1)) : Fin ((K + 1) * 2) := ⟨2 * j + 1, by omega⟩
/-- Pair of a value. -/
def pairOf (t : Fin ((K + 1) * 2)) : Fin (K + 1) := ⟨t / 2, by omega⟩

@[simp] lemma pairOf_up (j : Fin (K + 1)) : pairOf (up j) = j := Fin.ext (by simp [pairOf, up])
@[simp] lemma pairOf_dn (j : Fin (K + 1)) : pairOf (dn j) = j := Fin.ext (by simp [pairOf, dn]; omega)

lemma sum_pairs (f : Fin ((K + 1) * 2) → ℝ) : ∑ t, f t = ∑ j, (f (up j) + f (dn j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  have e0 : finProdFinEquiv (j, (0 : Fin 2)) = up j := Fin.ext (by simp [up])
  have e1 : finProdFinEquiv (j, (1 : Fin 2)) = dn j := Fin.ext (by simp [dn]; omega)
  rw [e0, e1]

/-- Centres of the pairs. -/
noncomputable def ctr (a : ℝ) : Fin (K + 1) → ℝ :=
  Fin.cons (3 / 4) fun i : Fin K => 1 / 2 - (8 * (i.val : ℝ) + 4) * a

/-- Spreads of the pairs: `p` for the shared one, `q` for the others. -/
noncomputable def spr (p q : ℝ) : Fin (K + 1) → ℝ := Fin.cons p fun _ => q

/-- Score values. -/
noncomputable def val (a p q : ℝ) (t : Fin ((K + 1) * 2)) : ℝ :=
  ctr a (pairOf t) + (if t.val % 2 = 0 then 1 else -1) * spr p q (pairOf t)

/-- Masses of a blend. -/
noncomputable def mas (w : Fin K → ℝ) (t : Fin ((K + 1) * 2)) : ℝ :=
  (Fin.cons (1 / 4) fun i => w i / 4 : Fin (K + 1) → ℝ) (pairOf t)

lemma val_up (a p q : ℝ) (j : Fin (K + 1)) : val a p q (up j) = ctr a j + spr p q j := by
  simp [val, up, pairOf]
lemma val_dn (a p q : ℝ) (j : Fin (K + 1)) : val a p q (dn j) = ctr a j - spr p q j := by
  have h : pairOf (dn j) = j := pairOf_dn j
  have h2 : (dn j).val % 2 = 1 := by simp only [dn]; omega
  rw [val, h, h2]; norm_num; ring

@[simp] lemma mas_up (w : Fin K → ℝ) (j) :
    mas w (up j) = (Fin.cons (1 / 4) fun i => w i / 4 : Fin (K + 1) → ℝ) j := by simp [mas]
@[simp] lemma mas_dn (w : Fin K → ℝ) (j) :
    mas w (dn j) = (Fin.cons (1 / 4) fun i => w i / 4 : Fin (K + 1) → ℝ) j := by simp [mas]

lemma mas_nonneg {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) (t) : 0 ≤ mas w t := by
  unfold mas
  refine Fin.cases ?_ (fun i => ?_) (pairOf t)
  · simp
  · simp only [Fin.cons_succ]; linarith [hw i]

lemma mas_sum {w : Fin K → ℝ} (hw : ∑ i, w i = 1) : ∑ t, mas w t = 1 := by
  rw [sum_pairs]
  simp only [mas_up, mas_dn, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib,
    ← sum_div, hw]
  norm_num

variable {a p q : ℝ}

lemma grid_le (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (i : Fin K) :
    1 / 4 + 4 * a ≤ 1 / 2 - (8 * (i.val : ℝ) + 4) * a ∧
      1 / 2 - (8 * (i.val : ℝ) + 4) * a ≤ 1 / 2 - 4 * a := by
  have h1 : (i.val : ℝ) + 1 ≤ K := by exact_mod_cast i.2
  have h2 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- All values of a pair, with room to the next pair. -/
lemma pair_range (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1 / 16)
    (hq : 0 < q) (hq1 : q ≤ 2 * a) (j : Fin (K + 1)) :
    0 < spr p q j ∧ 1 / 4 ≤ ctr a j - spr p q j ∧ ctr a j + spr p q j ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [spr, ctr, Fin.cons_zero]; refine ⟨hp, ?_, ?_⟩ <;> linarith
  · have := grid_le hK ha i
    simp only [spr, ctr, Fin.cons_succ]; refine ⟨hq, ?_, ?_⟩ <;> linarith

lemma pair_gap (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hp1 : p ≤ 1 / 16)
    (hq1 : q ≤ 2 * a) {i j : Fin (K + 1)} (h : i < j) :
    ctr a j + spr p q j < ctr a i - spr p q i := by
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt h)
  have hj := grid_le hK ha j'
  revert h
  refine Fin.cases (fun _ => ?_) (fun i' h => ?_) i
  · simp only [spr, ctr, Fin.cons_zero, Fin.cons_succ]; linarith
  · have h1 : (i'.val : ℝ) + 1 ≤ j'.val := by
      exact_mod_cast (Fin.succ_lt_succ_iff.mp h : i' < j')
    simp only [spr, ctr, Fin.cons_succ]
    nlinarith

lemma up_or_dn (t : Fin ((K + 1) * 2)) : t = up (pairOf t) ∨ t = dn (pairOf t) := by
  rcases Nat.mod_two_eq_zero_or_one t.val with h | h
  · exact .inl (Fin.ext (by simp only [up, pairOf]; omega))
  · exact .inr (Fin.ext (by simp only [dn, pairOf]; omega))

lemma val_anti (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1 / 16)
    (hq : 0 < q) (hq1 : q ≤ 2 * a) : StrictAnti (val (K := K) a p q) := by
  intro t t' h
  have hr := pair_range hK ha hp hp1 hq hq1
  have hv : t.val < t'.val := h
  rcases lt_or_ge (pairOf t) (pairOf t') with hh | hh
  · have g := pair_gap hK ha hp1 hq1 hh
    have r1 := (hr (pairOf t)).1
    have r2 := (hr (pairOf t')).1
    rcases up_or_dn t with e | e <;> rcases up_or_dn t' with e' | e' <;> rw [e, e'] <;>
      simp only [val_up, val_dn] <;> linarith
  · have hh' : t'.val / 2 ≤ t.val / 2 := hh
    have e : t = up (pairOf t) := by
      rcases up_or_dn t with e | e
      · exact e
      · have := congrArg Fin.val e; simp only [dn, pairOf] at this; omega
    have e' : t' = dn (pairOf t) := Fin.ext (by
      have := congrArg Fin.val e
      simp only [up, pairOf] at this
      simp only [dn, pairOf]; omega)
    have r1 := (hr (pairOf t)).1
    rw [e', e, val_up, pairOf_up, val_dn]; linarith

lemma val_range (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1 / 16)
    (hq : 0 < q) (hq1 : q ≤ 2 * a) (t) : 1 / 4 ≤ val (K := K) a p q t ∧ val a p q t ≤ 1 := by
  obtain ⟨r1, r2, r3⟩ := pair_range hK ha hp hp1 hq hq1 (pairOf t)
  rcases up_or_dn t with e | e <;> rw [e] <;> simp only [val_up, val_dn] <;>
    constructor <;> linarith

/-! ### The gain curves -/

/-- Tent of a pair. -/
noncomputable def tent (w : Fin K → ℝ) (j : Fin (K + 1)) (u : ℝ) : ℝ :=
  clip (mas w) (up j) u - clip (mas w) (dn j) u

lemma gain_diff (p' q' : ℝ) (w : Fin K → ℝ) (u : ℝ) :
    gain (val a p' q') (mas w) u - gain (val a p q) (mas w) u =
      (p' - p) * tent w 0 u + (q' - q) * ∑ i : Fin K, tent w i.succ u := by
  rw [gain, gain, ← sum_sub_distrib, sum_pairs, Fin.sum_univ_succ, mul_sum]
  simp only [val_up, val_dn, tent, spr, Fin.cons_zero, Fin.cons_succ]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

variable {w : Fin K → ℝ}

lemma cum_two : cum (mas w) 2 = 1 / 2 := by
  have h1 := cum_succ (b := mas w) (up 0)
  have h2 := cum_succ (b := mas w) (dn 0)
  have e1 : ((up (0 : Fin (K + 1))).val) = 0 := rfl
  have e2 : ((dn (0 : Fin (K + 1))).val) = 1 := rfl
  rw [e1] at h1
  rw [e2] at h2
  simp only [mas_up, mas_dn, Fin.cons_zero, cum_zero] at h1 h2
  norm_num at h1 h2
  rw [h2, h1]; norm_num

lemma cum_up_succ (hw : ∀ i, 0 ≤ w i) (i : Fin K) : 1 / 2 ≤ cum (mas w) (up i.succ) ∧
    1 / 2 ≤ cum (mas w) (dn i.succ) := by
  rw [← cum_two (w := w)]
  constructor <;> refine cum_mono (mas_nonneg hw) ?_ <;> simp only [up, dn, Fin.val_succ] <;> omega

lemma tent_ge (hw : ∀ i, 0 ≤ w i) (j : Fin (K + 1)) (u : ℝ) : 0 ≤ tent w j u :=
  tent_nonneg (mas_nonneg hw) (by
    rw [show ((dn j).val) = (up j).val + 1 from rfl, cum_succ]) (by simp) u

lemma tent_int (hw : IsBlend w) (j : Fin (K + 1)) :
    ∫ u in (0:ℝ)..1, tent w j u = mas w (up j) ^ 2 :=
  tent_integral (mas_nonneg hw.1) (mas_sum hw.2) rfl (by simp)

/-- Among the top half of the people only the shared pair counts. -/
lemma tent_low (hw : ∀ i, 0 ≤ w i) (i : Fin K) {u : ℝ} (hu : u ≤ 1 / 2) : tent w i.succ u = 0 := by
  obtain ⟨h1, h2⟩ := cum_up_succ hw i
  rw [tent, clip_eq_zero (hu.trans h1), clip_eq_zero (hu.trans h2), sub_zero]

/-- Below the top half it is used up. -/
lemma tent_high (hw : ∀ i, 0 ≤ w i) {u : ℝ} (hu : 1 / 2 ≤ u) : tent w 0 u = 0 := by
  have hb := mas_nonneg hw
  have h2 : cum (mas w) ((dn (0 : Fin (K + 1))).val + 1) ≤ u := (cum_two (w := w)).le.trans hu
  have h1 : cum (mas w) ((up (0 : Fin (K + 1))).val + 1) ≤ u :=
    (cum_mono hb (by simp [up, dn])).trans h2
  rw [tent, clip_eq_full hb h1, clip_eq_full hb h2]
  simp

lemma tent_le (hw : IsBlend w) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (j : Fin (K + 1)) :
    tent w j u ≤ u := by
  have h2 : clip (mas w) (up j) u ≤ ∑ t, clip (mas w) t u :=
    single_le_sum (fun t _ => clip_nonneg t u) (mem_univ _)
  rw [sum_clip (mas_nonneg hw.1) (mas_sum hw.2) h0 h1] at h2
  have h3 := clip_nonneg (b := mas w) (dn j) u
  rw [tent]; linarith

/-- Among the top half of the people the precision is at least one half. -/
lemma gain_low (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hw : IsBlend w) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    u / 2 ≤ gain (val a p q) (mas w) u := by
  have h1 := sum_clip (mas_nonneg hw.1) (mas_sum hw.2) h0 (by linarith : u ≤ 1)
  rw [sum_pairs, Fin.sum_univ_succ, sum_eq_zero (s := univ) fun i _ => ?_] at h1
  · rw [gain, sum_pairs, Fin.sum_univ_succ, sum_eq_zero (s := univ) fun i _ => ?_]
    · have c1 := clip_nonneg (b := mas w) (up 0) u
      have c2 := clip_nonneg (b := mas w) (dn 0) u
      simp only [val_up, val_dn, ctr, spr, Fin.cons_zero]
      nlinarith
    · obtain ⟨h1, h2⟩ := cum_up_succ hw.1 i
      rw [clip_eq_zero (hu.trans h1), clip_eq_zero (hu.trans h2)]; ring
  · obtain ⟨h1, h2⟩ := cum_up_succ hw.1 i
    rw [clip_eq_zero (hu.trans h1), clip_eq_zero (hu.trans h2)]; ring

/-- From the middle on there are at least three eighths. -/
lemma gain_high (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hp : 0 < p) (hp1 : p ≤ 1 / 16)
    (hq : 0 < q) (hq1 : q ≤ 2 * a) (hw : IsBlend w) {u : ℝ} (hu : 1 / 2 ≤ u) :
    3 / 8 ≤ gain (val a p q) (mas w) u := by
  have hb := mas_nonneg hw.1
  have h2 : cum (mas w) ((dn (0 : Fin (K + 1))).val + 1) ≤ u := (cum_two (w := w)).le.trans hu
  have h1 : cum (mas w) ((up (0 : Fin (K + 1))).val + 1) ≤ u :=
    (cum_mono hb (by simp [up, dn])).trans h2
  have h3 : 0 ≤ ∑ i : Fin K, (val a p q (up i.succ) * clip (mas w) (up i.succ) u +
      val a p q (dn i.succ) * clip (mas w) (dn i.succ) u) := sum_nonneg fun i _ => by
    have r := val_range hK ha hp hp1 hq hq1
    exact add_nonneg (mul_nonneg (by linarith [(r (up i.succ)).1]) (clip_nonneg _ _))
      (mul_nonneg (by linarith [(r (dn i.succ)).1]) (clip_nonneg _ _))
  rw [gain, sum_pairs, Fin.sum_univ_succ, clip_eq_full hb h1, clip_eq_full hb h2]
  simp only [val_up, val_dn, ctr, spr, Fin.cons_zero, mas_up, mas_dn] at h3 ⊢
  linarith

end pairs

/-! ### The comparison on every blend -/

section compare
variable {K : ℕ} {a s : ℝ} {w : Fin K → ℝ}

/-- Twice the lead of `B`, in the scale of `apNum`, between two multiples of `s` and `∑ wᵢ²`. -/
theorem lead_bounds (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) (hs : 0 < s) (hs1 : s ≤ 1 / 32)
    (hw : IsBlend w) :
    s / 8 - a / 4 * ∑ i, w i ^ 2 ≤
        2 * (apNum (val a (2 * s) a) (mas w) - apNum (val a s (2 * a)) (mas w)) ∧
      2 * (apNum (val a (2 * s) a) (mas w) - apNum (val a s (2 * a)) (mas w)) ≤
        2 * s - 3 * a / 64 * ∑ i, w i ^ 2 := by
  have hb := mas_nonneg hw.1
  have hb1 := mas_sum hw.2
  have rA := val_range (K := K) hK ha hs (by linarith) (by linarith : 0 < 2 * a) le_rfl
  have rB := val_range (K := K) hK ha (by linarith : 0 < 2 * s) (by linarith) ha (by linarith)
  set gA := gain (val (K := K) a s (2 * a)) (mas w) with hgA
  set gB := gain (val (K := K) a (2 * s) a) (mas w) with hgB
  set Y : ℝ → ℝ := fun u => ∑ i : Fin K, tent w i.succ u with hY
  have mom : ∀ p q : ℝ, ∑ t, val a p q t * mas w t = ∑ j, 2 * ctr a j *
      (Fin.cons (1 / 4) fun i => w i / 4 : Fin (K + 1) → ℝ) j := fun p q => by
    rw [sum_pairs]
    refine sum_congr rfl fun j _ => ?_
    rw [val_up, val_dn, mas_up, mas_dn]; ring
  have iA := sq_integrable hb hb1 (fun t => by linarith [(rA t).1]) (fun t => (rA t).2)
    le_rfl zero_le_one le_rfl
  have iB := sq_integrable hb hb1 (fun t => by linarith [(rB t).1]) (fun t => (rB t).2)
    le_rfl zero_le_one le_rfl
  have hJ : 2 * (apNum (val a (2 * s) a) (mas w) - apNum (val a s (2 * a)) (mas w)) =
      ∫ u in (0:ℝ)..1, ((gB u / u) ^ 2 - (gA u / u) ^ 2) := by
    rw [apNum_eq hb hb1 (fun t => by linarith [(rA t).1]) (fun t => (rA t).2),
      apNum_eq hb hb1 (fun t => by linarith [(rB t).1]) (fun t => (rB t).2), mom, mom,
      intervalIntegral.integral_sub iB iA]
    ring
  have cT : ∀ j : Fin (K + 1), Continuous (tent w j) := fun j =>
    (continuous_clip _).sub (continuous_clip _)
  have cY : Continuous Y := continuous_finsetSum _ fun i _ => cT i.succ
  have intY : ∫ u in (0:ℝ)..1, Y u = (∑ i, w i ^ 2) / 16 := by
    rw [hY, intervalIntegral.integral_finsetSum fun i _ => (cT i.succ).intervalIntegrable 0 1,
      sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [tent_int hw]; simp; ring
  have intT : ∫ u in (0:ℝ)..1, tent w 0 u = 1 / 16 := by
    rw [tent_int hw]; simp; norm_num
  -- pointwise bounds
  have pt : ∀ u ∈ Set.Ioo (0:ℝ) 1,
      2 * s * tent w 0 u - 4 * a * Y u ≤ (gB u / u) ^ 2 - (gA u / u) ^ 2 ∧
        (gB u / u) ^ 2 - (gA u / u) ^ 2 ≤ 2 * s - 3 * a / 4 * Y u := fun u hu => by
    obtain ⟨h0, h1⟩ := hu
    have hd : gB u - gA u = s * tent w 0 u - a * Y u := by
      rw [hgA, hgB, gain_diff]; ring
    have uA := gain_le hb hb1 (fun t => (rA t).2) h0.le h1.le
    have uB := gain_le hb hb1 (fun t => (rB t).2) h0.le h1.le
    have fac : (gB u / u) ^ 2 - (gA u / u) ^ 2 =
        (gB u - gA u) * ((gA u + gB u) / u ^ 2) := by field_simp; ring
    have hS2 : (gA u + gB u) / u ^ 2 ≤ 2 / u := by
      rw [div_le_div_iff₀ (by positivity) h0]; nlinarith
    rw [fac, hd]
    have hT := tent_ge hw.1 (0 : Fin (K + 1)) u
    have hYn : 0 ≤ Y u := sum_nonneg fun i _ => tent_ge hw.1 i.succ u
    set S := (gA u + gB u) / u ^ 2 with hS
    rcases le_total u (1 / 2) with h | h
    · have hY0 : Y u = 0 := sum_eq_zero fun i _ => tent_low hw.1 i h
      have lA := gain_low (a := a) (q := 2 * a) hs (by linarith) hw h0.le h
      have lB := gain_low (a := a) (q := a) (by linarith : 0 < 2 * s) (by linarith) hw h0.le h
      have hS1 : 2 ≤ S := by
        rw [hS, le_div_iff₀ (by positivity)]
        have : 2 * u ^ 2 ≤ u := by nlinarith
        linarith
      have hTu := tent_le hw h0.le h1.le (0 : Fin (K + 1))
      have hTS : tent w 0 u * S ≤ 2 := by
        calc tent w 0 u * S ≤ u * (2 / u) :=
              mul_le_mul hTu hS2 (by linarith) h0.le
          _ = 2 := by field_simp
      rw [hY0]
      constructor
      · have := mul_le_mul_of_nonneg_left hS1 (mul_nonneg hs.le hT)
        linarith
      · have := mul_le_mul_of_nonneg_left hTS hs.le
        linarith
    · have hT0 := tent_high (w := w) hw.1 h
      have lA := gain_high hK ha hs (by linarith) (by linarith : 0 < 2 * a) le_rfl hw h
      have lB := gain_high hK ha (by linarith : 0 < 2 * s) (by linarith) ha (by linarith) hw h
      have hS1 : 3 / 4 ≤ S := by
        rw [hS, le_div_iff₀ (by positivity)]
        have : u ^ 2 ≤ 1 := by nlinarith
        linarith
      have hS4 : S ≤ 4 := hS2.trans (by rw [div_le_iff₀ h0]; linarith)
      have hay := mul_nonneg ha.le hYn
      rw [hT0]
      constructor
      · have := mul_le_mul_of_nonneg_left hS4 hay
        linarith
      · have := mul_le_mul_of_nonneg_left hS1 hay
        linarith
  have iP := iB.sub iA
  have c1 : Continuous fun u => 2 * s * tent w 0 u := continuous_const.mul (cT 0)
  have c2 : Continuous fun u => 4 * a * Y u := continuous_const.mul cY
  have c3 : Continuous fun u => 3 * a / 4 * Y u := continuous_const.mul cY
  have i1 : IntervalIntegrable (fun u => 2 * s * tent w 0 u - 4 * a * Y u) volume 0 1 :=
    (c1.sub c2).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun u => 2 * s - 3 * a / 4 * Y u) volume 0 1 :=
    (continuous_const.sub c3).intervalIntegrable 0 1
  have k1 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one i1 iP fun u hu => (pt u hu).1
  have k2 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one iP i2 fun u hu => (pt u hu).2
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 1)
    (c2.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intT, intY] at k1
  rw [intervalIntegral.integral_sub (by simp) (c3.intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intY] at k2
  rw [hJ]
  constructor
  · refine le_trans (le_of_eq ?_) k1; ring
  · refine k2.trans (le_of_eq ?_); simp; ring

end compare

/-! ### The reversal -/

/-- **A reversal in average precision that no blend of `k` groups shows.** Both scores are
calibrated in every group, have distinct values, and see the same outcomes. `A` wins by at least
`1 / (2²⁰ k²)` on every blend of at most `k` groups, and `B` wins by at least `1 / (2²⁴ k²)` on
some blend. All outcome rates lie between `1/4` and `3/4`. -/
theorem average_precision_reversal (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A B : Model (Fin (256 * k)) (Fin ((256 * k + 1) * 2))),
      StrictAnti A.x ∧ StrictAnti B.x ∧ (∀ g, ∑ t, A.pos g t = ∑ t, B.pos g t) ∧
      (∀ w, IsBlend w → 1 / 4 ≤ B.prev w ∧ B.prev w ≤ 3 / 4) ∧
      (∀ w, IsBlend w → (supp w).card ≤ k →
        B.ap w - A.ap w ≤ -(1 / (2 ^ 20 * (k:ℝ) ^ 2))) ∧
      ∃ w, IsBlend w ∧ 1 / (2 ^ 24 * (k:ℝ) ^ 2) ≤ B.ap w - A.ap w := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set K := 256 * k with hKd
  have hKr : (K:ℝ) = 256 * k := by rw [hKd]; push_cast; ring
  set a : ℝ := 1 / (8192 * k) with ha
  set s : ℝ := a / (64 * k) with hs
  have ha0 : 0 < a := by positivity
  have hs0 : 0 < s := by positivity
  have hK : 32 * (K:ℝ) * a = 1 := by rw [hKr, ha]; field_simp; norm_num
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith
  have hs1 : s ≤ 1 / 32 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have rA := val_range (K := K) hK ha0 hs0 (by linarith) (by linarith : 0 < 2 * a) le_rfl
  have rB := val_range (K := K) hK ha0 (by linarith : 0 < 2 * s) (by linarith) ha0 (by linarith)
  -- laws of the single groups
  let e : Fin K → Fin K → ℝ := fun g i => if i = g then 1 else 0
  have he : ∀ g, IsBlend (e g) := fun g =>
    ⟨fun i => by simp only [e]; split_ifs <;> norm_num, by simp [e]⟩
  have m0 : ∀ g t, 0 ≤ mas (e g) t := fun g => mas_nonneg (he g).1
  have m1 : ∀ g, ∑ t, mas (e g) t = 1 := fun g => mas_sum (he g).2
  let A : Model (Fin K) (Fin ((K + 1) * 2)) := calibratedModel (val a s (2 * a))
    (fun g => mas (e g)) (fun t => by linarith [(rA t).1]) (fun t => (rA t).2) m0 m1
  let B : Model (Fin K) (Fin ((K + 1) * 2)) := calibratedModel (val a (2 * s) a)
    (fun g => mas (e g)) (fun t => by linarith [(rB t).1]) (fun t => (rB t).2) m0 m1
  have hmix : ∀ w : Fin K → ℝ, IsBlend w → ∀ t, ∑ g, w g * mas (e g) t = mas w t :=
    fun w hw t => by
      unfold mas
      refine Fin.cases ?_ (fun i => ?_) (pairOf t)
      · simp only [Fin.cons_zero, ← sum_mul, hw.2, one_mul]
      · simp only [Fin.cons_succ, e, ite_div, zero_div, mul_ite, mul_zero, sum_ite_eq, mem_univ,
          if_true]; ring
  have bA : ∀ w, IsBlend w → A.βw w = mas w := fun w hw => by
    ext t; rw [← hmix w hw t]
    exact sum_congr rfl fun g _ => by simp only [Model.β, A, calibratedModel]; ring
  have bB : ∀ w, IsBlend w → B.βw w = mas w := fun w hw => by
    ext t; rw [← hmix w hw t]
    exact sum_congr rfl fun g _ => by simp only [Model.β, B, calibratedModel]; ring
  have hpos : ∀ g, ∑ t, A.pos g t = ∑ t, B.pos g t := fun g => by
    show ∑ t, val a s (2 * a) t * mas (e g) t = ∑ t, val a (2 * s) a t * mas (e g) t
    rw [sum_pairs, sum_pairs]
    refine sum_congr rfl fun j _ => ?_
    simp only [val_up, val_dn, mas_up, mas_dn]; ring
  have hprev : ∀ w, A.prev w = B.prev w := fun w => sum_congr rfl fun g _ => by rw [hpos]
  have hrate : ∀ w, IsBlend w → 1 / 4 ≤ B.prev w ∧ B.prev w ≤ 3 / 4 := fun w hw => by
    have h1 : B.prev w = ∑ j : Fin (K + 1), 2 * ctr a j *
        (Fin.cons (1 / 4) fun i => w i / 4 : Fin (K + 1) → ℝ) j := by
      rw [B.prev_eq, bB w hw]
      show ∑ t, val a (2 * s) a t * mas w t = _
      rw [sum_pairs]
      refine sum_congr rfl fun j _ => ?_
      rw [val_up, val_dn, mas_up, mas_dn]; ring
    rw [h1, Fin.sum_univ_succ]
    simp only [ctr, Fin.cons_zero, Fin.cons_succ]
    have h2 : ∑ i : Fin K, 2 * (1 / 2 - (8 * (i.val:ℝ) + 4) * a) * (w i / 4) ≤ ∑ i, w i / 4 :=
      sum_le_sum fun i _ => by
        have := (grid_le hK ha0 i).2; have := hw.1 i; nlinarith
    have h3 : 0 ≤ ∑ i : Fin K, 2 * (1 / 2 - (8 * (i.val:ℝ) + 4) * a) * (w i / 4) :=
      sum_nonneg fun i _ => by
        have := (grid_le hK ha0 i).1; have := hw.1 i
        exact mul_nonneg (by linarith) (by linarith)
    rw [← sum_div, hw.2] at h2
    constructor <;> linarith
  have hap : ∀ w, IsBlend w → B.ap w - A.ap w =
      (apNum (val a (2 * s) a) (mas w) - apNum (val a s (2 * a)) (mas w)) / B.prev w :=
    fun w hw => by
      simp only [Model.ap]
      rw [hprev, bA w hw, bB w hw, ← sub_div]; rfl
  refine ⟨A, B, val_anti hK ha0 hs0 (by linarith) (by linarith) le_rfl,
    val_anti hK ha0 (by linarith) (by linarith) ha0 (by linarith), hpos, hrate,
    fun w hw hc => ?_, fun _ => 1 / K, ?_⟩
  · have h1 := one_le_card_mul_sq w hw
    have h2 : ((supp w).card : ℝ) ≤ k := by exact_mod_cast hc
    have h3 : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h4 : 1 ≤ (k : ℝ) * ∑ i, w i ^ 2 := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    have h5 : 1 / (k : ℝ) ≤ ∑ i, w i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
    obtain ⟨p0, p1⟩ := hrate w hw
    have h6 := (lead_bounds hK ha0 hs0 hs1 hw).2
    have h7 : 3 * a / 64 * (1 / (k:ℝ)) ≤ 3 * a / 64 * ∑ i, w i ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h8 : 2 * s - 3 * a / 64 * (1 / (k:ℝ)) = -(2 * (1 / (2 ^ 20 * (k:ℝ) ^ 2))) := by
      rw [hs, ha]; field_simp; norm_num
    rw [hap w hw, div_le_iff₀ (by linarith)]
    have h9 : 0 < 1 / (2 ^ 20 * (k:ℝ) ^ 2) := by positivity
    nlinarith
  · have hKpos : (0:ℝ) < K := by rw [hKr]; positivity
    have hw : IsBlend (fun _ : Fin K => 1 / (K:ℝ)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    refine ⟨hw, ?_⟩
    obtain ⟨p0, p1⟩ := hrate _ hw
    have h6 := (lead_bounds hK ha0 hs0 hs1 hw).1
    have h7 : ∑ _i : Fin K, (1 / (K:ℝ)) ^ 2 = 1 / (K:ℝ) := by simp; field_simp
    rw [h7] at h6
    have h8 : s / 8 - a / 4 * (1 / (K:ℝ)) = 2 * (1 / (2 ^ 24 * (k:ℝ) ^ 2)) := by
      rw [hKr, hs, ha]; field_simp; norm_num
    rw [hap _ hw, le_div_iff₀ (by linarith)]
    have h9 : 0 < 1 / (2 ^ 24 * (k:ℝ) ^ 2) := by positivity
    nlinarith

end BlendAudit
