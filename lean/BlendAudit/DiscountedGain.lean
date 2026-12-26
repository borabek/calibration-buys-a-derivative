import BlendAudit.LowerPrecision

/-!
# Discounted gain: order `1/k²` for calibrated scores, in both directions

A positive at depth `u` of the ranking is worth `D u`, where `D` is a decreasing discount and
ties are broken at random. The discounted gain is a mean of the gain curve over the levels of
the discount, so it moves by at most `D 0 - D 1` times the largest change of the gain curve.
This gives the upper bound for every decreasing discount, also with jumps. For a discount whose
slope lies between two positive constants there is a reversal of the same order.
-/

open Finset MeasureTheory

namespace BlendAudit

section levels
variable {n : ℕ}

/-- Discounted gain: the positives, each weighted by the discount at its depth, ties broken at
random. -/
noncomputable def dgain (D : ℝ → ℝ) (x b : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * ∫ u in (cum b k)..(cum b (k + 1)), D u

/-- Discounted gain of a model on a blend. -/
noncomputable def Model.dg {ι : Type*} [Fintype ι] (D : ℝ → ℝ) (M : Model ι (Fin n))
    (w : ι → ℝ) : ℝ := dgain D M.x (M.βw w)

variable {D : ℝ → ℝ}

/-- The depth down to which the discount is at least `t`. -/
lemma exists_level (hD : AntitoneOn D (Set.Icc 0 1)) (t : ℝ) :
    ∃ l ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, (u < l → t ≤ D u) ∧ (t ≤ D u → u ≤ l) := by
  let L := {u | u ∈ Set.Icc (0:ℝ) 1 ∧ t ≤ D u}
  have hbd : BddAbove L := ⟨1, fun u hu => hu.1.2⟩
  rcases L.eq_empty_or_nonempty with h | h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun u hu => ⟨fun h2 => absurd hu.1 (not_le.mpr h2), fun h2 => ?_⟩⟩
    have h3 : u ∈ L := ⟨hu, h2⟩
    rw [h] at h3
    exact absurd h3 (Set.notMem_empty u)
  · obtain ⟨u₀, hu₀⟩ := h
    refine ⟨sSup L, ⟨hu₀.1.1.trans (le_csSup hbd hu₀), csSup_le ⟨u₀, hu₀⟩ fun u hu => hu.1.2⟩,
      fun u hu => ⟨fun h2 => ?_, fun h2 => le_csSup hbd ⟨hu, h2⟩⟩⟩
    obtain ⟨v, hv, huv⟩ := exists_lt_of_lt_csSup ⟨u₀, hu₀⟩ h2
    exact hv.2.trans (hD hu hv.1 huv.le)

/-- The part of a level set inside an interval. -/
lemma level_measure {c d l t : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    (hl : ∀ u ∈ Set.Icc (0:ℝ) 1, (u < l → t ≤ D u - D 1) ∧ (t ≤ D u - D 1 → u ≤ l)) :
    (volume.restrict (Set.Ioc c d)).real {u | t ≤ D u - D 1} = max 0 (min (l - c) (d - c)) := by
  have e : volume ({u | t ≤ D u - D 1} ∩ Set.Ioc c d) = ENNReal.ofReal (min l d - c) := by
    refine le_antisymm ?_ ?_
    · rw [← Real.volume_Ioc]
      refine measure_mono fun u hu => ⟨hu.2.1, le_min ?_ hu.2.2⟩
      exact (hl u ⟨hc.trans hu.2.1.le, hu.2.2.trans hd⟩).2 hu.1
    · rw [← Real.volume_Ioo]
      refine measure_mono fun u hu => ?_
      have h1 := lt_min_iff.mp hu.2
      exact ⟨(hl u ⟨hc.trans hu.1.le, h1.2.le.trans hd⟩).1 h1.1, hu.1, h1.2.le⟩
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioc, e, ENNReal.toReal_ofReal',
    max_comm, min_sub_sub_right]

/-- An interval of the discount, level by level. -/
lemma level_piece (hD : AntitoneOn D (Set.Icc 0 1)) {lev : ℝ → ℝ}
    (hl : ∀ t, ∀ u ∈ Set.Icc (0:ℝ) 1, (u < lev t → t ≤ D u - D 1) ∧ (t ≤ D u - D 1 → u ≤ lev t))
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    IntervalIntegrable (fun t => max 0 (min (lev t - c) (d - c))) volume 0 (D 0 - D 1) ∧
    ∫ u in c..d, D u = D 1 * (d - c) + ∫ t in (0:ℝ)..(D 0 - D 1), max 0 (min (lev t - c) (d - c)) := by
  have hsub : Set.Icc c d ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc hc hd
  have mem : ∀ u ∈ Set.Ioc c d, u ∈ Set.Icc (0:ℝ) 1 := fun u hu => hsub ⟨hu.1.le, hu.2⟩
  have hM : 0 ≤ D 0 - D 1 := sub_nonneg.mpr (hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  have hI : IntegrableOn D (Set.Ioc c d) volume :=
    ((hD.mono hsub).integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hII : IntervalIntegrable D volume c d := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr hI
  have hf : Integrable (fun u => D u - D 1) (volume.restrict (Set.Ioc c d)) :=
    hI.sub (integrable_const _)
  have efun : (fun t => max 0 (min (lev t - c) (d - c))) =
      fun t => (volume.restrict (Set.Ioc c d)).real {u | t ≤ D u - D 1} :=
    funext fun t => (level_measure hc hd (hl t)).symm
  have hanti : Antitone fun t => (volume.restrict (Set.Ioc c d)).real {u | t ≤ D u - D 1} :=
    fun t t' h => measureReal_mono fun u hu => h.trans hu
  refine ⟨by rw [efun]; exact hanti.intervalIntegrable, ?_⟩
  have key := hf.integral_eq_integral_Ioc_meas_le (M := D 0 - D 1)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
      sub_nonneg.mpr (hD (mem u hu) ⟨zero_le_one, le_rfl⟩ (mem u hu).2))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
      sub_le_sub_right (hD ⟨le_rfl, zero_le_one⟩ (mem u hu) (mem u hu).1) _)
  rw [efun, intervalIntegral.integral_of_le hM, ← key, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_sub hII (by simp), intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Discounted gain is a mean of the gain curve**: with `lev t` the depth down to which the
discount exceeds its last value by `t`, it equals `D 1 · p + ∫ gain (lev t) dt`. -/
theorem dgain_levels (hD : AntitoneOn D (Set.Icc 0 1)) :
    ∃ lev : ℝ → ℝ, (∀ t, lev t ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ {n : ℕ} (x b : Fin n → ℝ), (∀ t, 0 ≤ b t) → ∑ t, b t = 1 →
        IntervalIntegrable (fun t => gain x b (lev t)) volume 0 (D 0 - D 1) ∧
        dgain D x b = D 1 * ∑ s, x s * b s + ∫ t in (0:ℝ)..(D 0 - D 1), gain x b (lev t) := by
  choose lev h01 hl using fun t => exists_level (D := fun u => D u - D 1)
    (fun u hu v hv h => sub_le_sub_right (hD hu hv h) _) t
  refine ⟨lev, h01, fun {n} x b hb h1 => ?_⟩
  have pc := fun k : Fin n => level_piece hD hl (cum_nonneg hb (k:ℕ)) (cum_mono hb (Nat.le_succ _))
    (show cum b (k + 1) ≤ 1 by rw [← h1, ← cum_top]; exact cum_mono hb k.2)
  have hcl : ∀ (k : Fin n) t, max 0 (min (lev t - cum b k) (cum b (k + 1) - cum b k)) =
      clip b k (lev t) := fun k t => by rw [cum_succ, add_sub_cancel_left, clip]
  simp only [hcl] at pc
  have hint : ∀ k ∈ (univ : Finset (Fin n)),
      IntervalIntegrable (fun t => x k * clip b k (lev t)) volume 0 (D 0 - D 1) :=
    fun k _ => (pc k).1.const_mul _
  constructor
  · have := IntervalIntegrable.sum univ hint
    exact this.congr fun t _ => by simp only [Finset.sum_apply, gain]
  · simp only [gain]
    rw [intervalIntegral.integral_finsetSum hint, dgain, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [(pc k).2, intervalIntegral.integral_const_mul, cum_succ]; ring

/-- Two laws with the same outcome rate: the discounted gains differ by at most the range of the
discount times the largest distance of the gain curves. -/
theorem dgain_close (hD : AntitoneOn D (Set.Icc 0 1)) {n' : ℕ} {x b : Fin n → ℝ}
    {x' b' : Fin n' → ℝ} (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (hb' : ∀ t, 0 ≤ b' t)
    (h1' : ∑ t, b' t = 1) (hp : ∑ s, x' s * b' s = ∑ s, x s * b s) {δ : ℝ}
    (h : ∀ u, 0 ≤ u → u ≤ 1 → |gain x' b' u - gain x b u| ≤ δ) :
    |dgain D x' b' - dgain D x b| ≤ δ * (D 0 - D 1) := by
  have hM : 0 ≤ D 0 - D 1 := sub_nonneg.mpr (hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  obtain ⟨lev, h01, key⟩ := dgain_levels hD
  obtain ⟨i1, e1⟩ := key x b hb h1
  obtain ⟨i2, e2⟩ := key x' b' hb' h1'
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := D 0 - D 1)
    (f := fun t => gain x' b' (lev t) - gain x b (lev t)) (C := δ)
    fun t _ => h _ (h01 t).1 (h01 t).2
  rw [intervalIntegral.integral_sub i2 i1, sub_zero, abs_of_nonneg hM, Real.norm_eq_abs] at this
  rw [e1, e2, hp]
  convert this using 2
  ring

end levels

section audit
variable {ι : Type*} [Fintype ι] {n n' : ℕ}

/-- **The square law for discounted gain.** For two calibrated scores and every decreasing
discount, blends of at most `12 m + 4` groups lose at most `6 (D 0 - D 1) / m²`. The blend does
not depend on the discount. -/
theorem discounted_gain_law (A : Model ι (Fin n)) (B : Model ι (Fin n'))
    (hA : StrictAnti A.x) (hB : StrictAnti B.x) (w : ι → ℝ) (hw : IsBlend w) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 12 * m + 4 ∧ B.prev v = B.prev w ∧
      ∀ D : ℝ → ℝ, AntitoneOn D (Set.Icc 0 1) →
        B.dg D w - A.dg D w - 6 * (D 0 - D 1) / (m:ℝ) ^ 2 ≤ B.dg D v - A.dg D v := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a0 := A.βw_nonneg hw.1
  have b0 := B.βw_nonneg hw.1
  have a1 := A.sum_βw hw
  have b1 := B.sum_βw hw
  have cA := cell_lt (x := A.x) m a0 a1
  have cB := cell_lt (x := B.x) m b0 b1
  obtain ⟨v, hv, hcard, mA, mB⟩ := exists_matched A B _ _ (3 * m + 1) cA cB w hw
  have small : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (2 * √u / m + 1 / (m:ℝ) ^ 2) / m ≤ 3 / (m:ℝ) ^ 2 :=
    fun u _ hu => by
      have h1 : √u ≤ 1 := Real.sqrt_le_one.mpr hu
      have h2 : (2 * √u / m + 1 / (m:ℝ) ^ 2) / m = (2 * √u + 1 / m) / (m:ℝ) ^ 2 := by
        field_simp
      rw [h2]
      have h3 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm1
      gcongr
      linarith
  refine ⟨v, hv, by omega, by rw [B.prev_eq, B.prev_eq, mB.moment cB], fun D hD => ?_⟩
  have kA := dgain_close hD a0 a1 (A.βw_nonneg hv.1) (A.sum_βw hv) (mA.moment cA) fun u h0 h1 =>
    (gain_close m hm hA A.x_nonneg A.x_le_one a0 a1 (A.βw_nonneg hv.1) (A.sum_βw hv) mA h0
      h1).trans (small u h0 h1)
  have kB := dgain_close hD b0 b1 (B.βw_nonneg hv.1) (B.sum_βw hv) (mB.moment cB) fun u h0 h1 =>
    (gain_close m hm hB B.x_nonneg B.x_le_one b0 b1 (B.βw_nonneg hv.1) (B.sum_βw hv) mB h0
      h1).trans (small u h0 h1)
  rw [abs_le] at kA kB
  have : 6 * (D 0 - D 1) / (m:ℝ) ^ 2 = 3 / (m:ℝ) ^ 2 * (D 0 - D 1) + 3 / (m:ℝ) ^ 2 * (D 0 - D 1) := by
    ring
  simp only [Model.dg]
  linarith

end audit

/-! ### The reversal -/

section pairs
variable {K : ℕ}

/-- Two neighbouring stretches of equal length. -/
lemma stretch {D : ℝ → ℝ} {c₁ c₂ c μ : ℝ} (hD : AntitoneOn D (Set.Icc 0 1))
    (hs : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → c₁ * (v - u) ≤ D u - D v ∧ D u - D v ≤ c₂ * (v - u))
    (hc : 0 ≤ c) (hμ : 0 ≤ μ) (h1 : c + μ + μ ≤ 1) :
    c₁ * μ ^ 2 ≤ (∫ u in c..(c + μ), D u) - ∫ u in (c + μ)..(c + μ + μ), D u ∧
      (∫ u in c..(c + μ), D u) - ∫ u in (c + μ)..(c + μ + μ), D u ≤ c₂ * μ ^ 2 := by
  have h2 : c ≤ c + μ := by linarith
  have i1 : IntervalIntegrable D volume c (c + μ) :=
    AntitoneOn.intervalIntegrable (hD.mono (by
      rw [Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc hc (by linarith)))
  have i2 : IntervalIntegrable (fun u => D (u + μ)) volume c (c + μ) :=
    AntitoneOn.intervalIntegrable fun u hu v hv huv => by
      rw [Set.uIcc_of_le h2] at hu hv
      exact hD ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
        (by linarith)
  have e : (∫ u in c..(c + μ), D u) - ∫ u in (c + μ)..(c + μ + μ), D u =
      ∫ u in c..(c + μ), (D u - D (u + μ)) := by
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_comp_add_right]
  have pt : ∀ u ∈ Set.Icc c (c + μ), c₁ * μ ≤ D u - D (u + μ) ∧ D u - D (u + μ) ≤ c₂ * μ :=
    fun u hu => by
      have := hs u (u + μ) (by linarith [hu.1]) (by linarith) (by linarith [hu.2])
      rwa [add_sub_cancel_left] at this
  have k1 := intervalIntegral.integral_mono_on h2 (by simp) (i1.sub i2) fun u hu => (pt u hu).1
  have k2 := intervalIntegral.integral_mono_on h2 (i1.sub i2) (by simp) fun u hu => (pt u hu).2
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at k1 k2
  rw [e]
  constructor
  · refine le_trans (le_of_eq ?_) k1; ring
  · refine k2.trans (le_of_eq ?_); ring

/-- The lead of `B` between two multiples of `s` and `∑ wᵢ²`. -/
theorem discounted_lead {D : ℝ → ℝ} {c₁ c₂ a s : ℝ} {w : Fin K → ℝ}
    (hD : AntitoneOn D (Set.Icc 0 1))
    (hs : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → c₁ * (v - u) ≤ D u - D v ∧ D u - D v ≤ c₂ * (v - u))
    (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hw : IsBlend w) :
    (s * c₁ - a * c₂ * ∑ i, w i ^ 2) / 16 ≤
        dgain D (val a (2 * s) a) (mas w) - dgain D (val a s (2 * a)) (mas w) ∧
      dgain D (val a (2 * s) a) (mas w) - dgain D (val a s (2 * a)) (mas w) ≤
        (s * c₂ - a * c₁ * ∑ i, w i ^ 2) / 16 := by
  have hb := mas_nonneg hw.1
  let T : Fin (K + 1) → ℝ := fun j =>
    (∫ u in (cum (mas w) (up j))..(cum (mas w) ((up j).val + 1)), D u) -
      ∫ u in (cum (mas w) (dn j))..(cum (mas w) ((dn j).val + 1)), D u
  have hT : ∀ j, c₁ * mas w (up j) ^ 2 ≤ T j ∧ T j ≤ c₂ * mas w (up j) ^ 2 := fun j => by
    have e1 : cum (mas w) ((up j).val + 1) = cum (mas w) (up j) + mas w (up j) := cum_succ _
    have e2 : cum (mas w) (dn j) = cum (mas w) (up j) + mas w (up j) := e1
    have e3 : cum (mas w) ((dn j).val + 1) = cum (mas w) (up j) + mas w (up j) + mas w (up j) := by
      rw [cum_succ, e2, mas_dn, mas_up]
    have h1 : cum (mas w) ((dn j).val + 1) ≤ 1 := by
      rw [← mas_sum hw.2, ← cum_top]; exact cum_mono hb (dn j).2
    simp only [T]
    rw [e3] at h1
    rw [e1, e2, e3]
    exact stretch hD hs (cum_nonneg hb _) (hb _) h1
  have hL : dgain D (val a (2 * s) a) (mas w) - dgain D (val a s (2 * a)) (mas w) =
      s * T 0 - a * ∑ i : Fin K, T i.succ := by
    rw [dgain, dgain, ← sum_sub_distrib, sum_pairs, Fin.sum_univ_succ,
      show s * T 0 - a * ∑ i : Fin K, T i.succ = s * T 0 + ∑ i : Fin K, -(a * T i.succ) by
        rw [sum_neg_distrib, mul_sum]; ring]
    simp only [val_up, val_dn, spr, Fin.cons_zero, Fin.cons_succ, T]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have h0 := hT 0
  simp only [mas_up, Fin.cons_zero] at h0
  have hi : ∀ i : Fin K, c₁ * (w i ^ 2 / 16) ≤ T i.succ ∧ T i.succ ≤ c₂ * (w i ^ 2 / 16) :=
    fun i => by
      have := hT i.succ
      simp only [mas_up, Fin.cons_succ] at this
      constructor
      · refine le_trans (le_of_eq ?_) this.1; ring
      · refine this.2.trans (le_of_eq ?_); ring
  have s1 : c₁ * ((∑ i, w i ^ 2) / 16) ≤ ∑ i : Fin K, T i.succ := by
    rw [sum_div, mul_sum]; exact sum_le_sum fun i _ => (hi i).1
  have s2 : ∑ i : Fin K, T i.succ ≤ c₂ * ((∑ i, w i ^ 2) / 16) := by
    rw [sum_div, mul_sum]; exact sum_le_sum fun i _ => (hi i).2
  have m1 := mul_le_mul_of_nonneg_left s1 ha
  have m2 := mul_le_mul_of_nonneg_left s2 ha
  have m3 := mul_le_mul_of_nonneg_left h0.1 hs0
  have m4 := mul_le_mul_of_nonneg_left h0.2 hs0
  rw [hL]
  constructor <;> linarith

/-- The calibrated model with pairs of spread `p` (shared) and `q` (own pair of the group). -/
lemma exists_pair_model {a p q : ℝ} (hr : ∀ t, 1 / 4 ≤ val (K := K) a p q t ∧ val (K := K) a p q t ≤ 1) :
    ∃ M : Model (Fin K) (Fin ((K + 1) * 2)), M.x = val a p q ∧
      (∀ w, IsBlend w → M.βw w = mas w) ∧
      ∀ g, ∑ t, M.pos g t = ∑ j, 2 * ctr a j * mas (fun i => if i = g then 1 else 0) (up j) := by
  have he : ∀ g : Fin K, IsBlend (fun i => if i = g then (1:ℝ) else 0) := fun g =>
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩
  refine ⟨calibratedModel (val a p q) (fun g => mas fun i => if i = g then 1 else 0)
    (fun t => by linarith [(hr t).1]) (fun t => (hr t).2) (fun g => mas_nonneg (he g).1)
    (fun g => mas_sum (he g).2), rfl, fun w hw => ?_, fun g => ?_⟩
  · have hmix : ∀ t, ∑ g, w g * mas (fun i => if i = g then 1 else 0) t = mas w t := fun t => by
      unfold mas
      refine Fin.cases ?_ (fun i => ?_) (pairOf t)
      · simp only [Fin.cons_zero, ← sum_mul, hw.2, one_mul]
      · simp only [Fin.cons_succ, ite_div, zero_div, mul_ite, mul_zero, sum_ite_eq, mem_univ,
          ite_true]; ring
    ext t
    rw [← hmix t]
    exact sum_congr rfl fun g _ => by simp only [Model.β, calibratedModel]; ring
  · show ∑ t, val a p q t * mas (fun i => if i = g then 1 else 0) t = _
    rw [sum_pairs]
    refine sum_congr rfl fun j _ => ?_
    rw [val_up, val_dn, mas_dn, mas_up]; ring

/-- Outcome rates of the family. -/
lemma pair_rate {a : ℝ} (hK : 32 * (K:ℝ) * a = 1) (ha : 0 < a) {w : Fin K → ℝ} (hw : IsBlend w) :
    1 / 4 ≤ ∑ j, 2 * ctr a j * mas w (up j) ∧ ∑ j, 2 * ctr a j * mas w (up j) ≤ 3 / 4 := by
  rw [Fin.sum_univ_succ]
  simp only [ctr, mas_up, Fin.cons_zero, Fin.cons_succ]
  have h2 : ∑ i : Fin K, 2 * (1 / 2 - (8 * (i.val:ℝ) + 4) * a) * (w i / 4) ≤ ∑ i, w i / 4 :=
    sum_le_sum fun i _ => by
      have := (grid_le hK ha i).2; have := hw.1 i; nlinarith
  have h3 : 0 ≤ ∑ i : Fin K, 2 * (1 / 2 - (8 * (i.val:ℝ) + 4) * a) * (w i / 4) :=
    sum_nonneg fun i _ => by
      have := (grid_le hK ha i).1; have := hw.1 i
      exact mul_nonneg (by linarith) (by linarith)
  rw [← sum_div, hw.2] at h2
  constructor <;> linarith

end pairs

/-- **A reversal in discounted gain that no blend of `k` groups shows.** Let the slope of the
discount lie between `c₁ > 0` and `c₂ ≤ R c₁`. There are `4 k R²` groups and two scores, calibrated
in every group, with the same outcomes and all outcome rates in `[1/4, 3/4]`. `A` wins by at least
`c₁ / (4096 R² k²)` on every blend of at most `k` groups, and `B` wins by at least
`c₁ / (8192 R³ k²)` on some blend. -/
theorem discounted_gain_reversal (D : ℝ → ℝ) (c₁ c₂ : ℝ) (hc : 0 < c₁)
    (hs : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → c₁ * (v - u) ≤ D u - D v ∧ D u - D v ≤ c₂ * (v - u))
    (R : ℕ) (hR : 1 ≤ R) (hcR : c₂ ≤ R * c₁) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A B : Model (Fin (4 * k * R ^ 2)) (Fin ((4 * k * R ^ 2 + 1) * 2))),
      StrictAnti A.x ∧ StrictAnti B.x ∧ (∀ g, ∑ t, A.pos g t = ∑ t, B.pos g t) ∧
      (∀ w, IsBlend w → 1 / 4 ≤ B.prev w ∧ B.prev w ≤ 3 / 4) ∧
      (∀ w, IsBlend w → (supp w).card ≤ k →
        B.dg D w - A.dg D w ≤ -(c₁ / (4096 * (R:ℝ) ^ 2 * (k:ℝ) ^ 2))) ∧
      ∃ w, IsBlend w ∧ c₁ / (8192 * (R:ℝ) ^ 3 * (k:ℝ) ^ 2) ≤ B.dg D w - A.dg D w := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hD : AntitoneOn D (Set.Icc 0 1) := fun u hu v hv h => by
    have := (hs u v hu.1 h hv.2).1
    have := mul_nonneg hc.le (sub_nonneg.mpr h)
    linarith
  set K := 4 * k * R ^ 2 with hKd
  have hKr : (K:ℝ) = 4 * k * R ^ 2 := by rw [hKd]; push_cast; ring
  have hKpos : (0:ℝ) < K := by rw [hKr]; positivity
  set a : ℝ := 1 / (128 * k * R ^ 2) with ha
  set s : ℝ := a / (2 * R * k) with hsd
  have ha0 : 0 < a := by positivity
  have hs0 : 0 < s := by positivity
  have hK : 32 * (K:ℝ) * a = 1 := by rw [hKr, ha]; field_simp; norm_num
  have ha1 : a ≤ 1 / 128 := by
    rw [ha]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (1:ℝ) ≤ k * R ^ 2 := one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hR1)
    linarith
  have hs1 : s ≤ a := by
    rw [hsd]
    refine div_le_self ha0.le ?_
    have : (1:ℝ) ≤ R * k := one_le_mul_of_one_le_of_one_le hR1 hk1
    linarith
  obtain ⟨A, xA, bA, pA⟩ := exists_pair_model
    (val_range (K := K) hK ha0 hs0 (by linarith) (by linarith : 0 < 2 * a) le_rfl)
  obtain ⟨B, xB, bB, pB⟩ := exists_pair_model
    (val_range (K := K) hK ha0 (by linarith : 0 < 2 * s) (by linarith) ha0 (by linarith))
  have hprev : ∀ w, IsBlend w → B.prev w = ∑ j, 2 * ctr a j * mas w (up j) := fun w hw => by
    rw [B.prev_eq, bB w hw, xB, sum_pairs]
    refine sum_congr rfl fun j _ => ?_
    rw [val_up, val_dn, mas_dn, mas_up]; ring
  have lead := fun w (hw : IsBlend w) => discounted_lead (K := K) hD hs ha0.le hs0.le hw
  have hdg : ∀ w, IsBlend w → B.dg D w - A.dg D w =
      dgain D (val a (2 * s) a) (mas w) - dgain D (val a s (2 * a)) (mas w) := fun w hw => by
    simp only [Model.dg]; rw [xA, xB, bA w hw, bB w hw]
  refine ⟨A, B, ?_, ?_, fun g => (pA g).trans (pB g).symm,
    fun w hw => by rw [hprev w hw]; exact pair_rate hK ha0 hw, fun w hw hcd => ?_,
    fun _ => 1 / K, ?_⟩
  · rw [xA]; exact val_anti hK ha0 hs0 (by linarith) (by linarith) le_rfl
  · rw [xB]; exact val_anti hK ha0 (by linarith) (by linarith) ha0 (by linarith)
  · have h1 := one_le_card_mul_sq w hw
    have h2 : ((supp w).card : ℝ) ≤ k := by exact_mod_cast hcd
    have h3 : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h4 : 1 ≤ (k : ℝ) * ∑ i, w i ^ 2 := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    have h5 : 1 / (k : ℝ) ≤ ∑ i, w i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
    have h6 := (lead w hw).2
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg ha0.le hc.le)
    have h8 := mul_le_mul_of_nonneg_left hcR hs0.le
    have h9 : (s * (R * c₁) - a * c₁ * (1 / (k:ℝ))) / 16 =
        -(c₁ / (4096 * (R:ℝ) ^ 2 * (k:ℝ) ^ 2)) := by
      rw [hsd, ha]; field_simp; norm_num
    rw [hdg w hw, ← h9]
    linarith
  · have hw : IsBlend (fun _ : Fin K => 1 / (K:ℝ)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    refine ⟨hw, ?_⟩
    have h6 := (lead _ hw).1
    have h7 : ∑ _i : Fin K, (1 / (K:ℝ)) ^ 2 = 1 / (K:ℝ) := by simp; field_simp
    rw [h7] at h6
    have h8 := mul_le_mul_of_nonneg_left hcR (mul_nonneg ha0.le (by positivity : 0 ≤ 1 / (K:ℝ)))
    have h9 : (s * c₁ - a * (1 / (K:ℝ)) * (R * c₁)) / 16 =
        c₁ / (8192 * (R:ℝ) ^ 3 * (k:ℝ) ^ 2) := by
      rw [hKr, hsd, ha]; field_simp; norm_num
    rw [hdg _ hw, ← h9]
    linarith

end BlendAudit
