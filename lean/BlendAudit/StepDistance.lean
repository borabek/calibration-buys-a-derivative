import Mathlib

/-!
# A curve that step functions follow badly

The curve `bestCurve` is the centred distribution function of the best blend in the smooth family with the largest constant. In the coordinate `bestPlace`, which runs through an interval of length `2`, every
constant has a squared distance of at least `y ^ 3 / 192` from the curve on an interval of length `y`. So a step function with `k` jumps has a squared distance of at least `1 / (24 (k + 1) ^ 2)`.
-/

open MeasureTheory Set

namespace BlendAudit

/-- The curve. -/
noncomputable def bestCurve (s : ℝ) : ℝ := if s ≤ 1 / 2 then 1 / (8 * (1 - s) ^ 2) - 1 / 2 else 1 / 2 - 1 / (8 * s ^ 2)

/-- The coordinate. -/
noncomputable def bestPlace (s : ℝ) : ℝ := if s ≤ 1 / 2 then 1 / (1 - s) else 4 - 1 / s

lemma bestCurve_right {s : ℝ} (h : 1 / 2 ≤ s) : bestCurve s = 1 / 2 - 1 / (8 * s ^ 2) := by
  unfold bestCurve; split_ifs with h'
  · have : s = 1 / 2 := le_antisymm h' h
    rw [this]; norm_num
  · rfl

lemma bestPlace_right {s : ℝ} (h : 1 / 2 ≤ s) : bestPlace s = 4 - 1 / s := by
  unfold bestPlace; split_ifs with h'
  · have : s = 1 / 2 := le_antisymm h' h
    rw [this]; norm_num
  · rfl

lemma bestCurve_left {s : ℝ} (h : s ≤ 1 / 2) : bestCurve s = 1 / (8 * (1 - s) ^ 2) - 1 / 2 := if_pos h

lemma bestPlace_left {s : ℝ} (h : s ≤ 1 / 2) : bestPlace s = 1 / (1 - s) := if_pos h

lemma bestCurve_flip (s : ℝ) : bestCurve (1 - s) = -bestCurve s := by
  rcases le_total s (1 / 2) with h | h
  · rw [bestCurve_right (by linarith), bestCurve_left h]; ring
  · rw [bestCurve_left (by linarith), bestCurve_right h, sub_sub_cancel]; ring

lemma bestCurve_cont : ContinuousOn bestCurve (Icc 0 1) := by
  have h : EqOn bestCurve (fun s => 1 / (8 * (max (1 / 2) (1 - s)) ^ 2) - 1 / (8 * (max (1 / 2) s) ^ 2)) (Icc 0 1) := fun s _ => by
    rcases le_total s (1 / 2) with h | h
    · simp only; rw [bestCurve_left h, max_eq_right (by linarith), max_eq_left h]; norm_num
    · simp only; rw [bestCurve_right h, max_eq_left (by linarith), max_eq_right h]; norm_num
  refine ContinuousOn.congr (Continuous.continuousOn ?_) h
  have p : ∀ x : ℝ, 8 * (max (1 / 2) x) ^ 2 ≠ 0 := fun x => by
    have : (0:ℝ) < max (1 / 2) x := lt_max_of_lt_left (by norm_num)
    positivity
  exact (continuous_const.div₀ (by fun_prop) fun s => p _).sub (continuous_const.div₀ (by fun_prop) fun s => p _)

lemma bestCurve_abs {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) : |bestCurve s| ≤ 1 := by
  rcases le_total s (1 / 2) with h' | h'
  · rw [bestCurve_left h']
    have : 1 / (8 * (1 - s) ^ 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by nlinarith) two_pos]; nlinarith
    have : 0 ≤ 1 / (8 * (1 - s) ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith
  · rw [bestCurve_right h']
    have : 1 / (8 * s ^ 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by nlinarith) two_pos]; nlinarith
    have : 0 ≤ 1 / (8 * s ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith

/-- The squared distance from a constant on the right. -/
lemma right_exact {r r' : ℝ} (h : 1 / 2 ≤ r) (h' : r ≤ r') (c : ℝ) :
    ∫ s in r..r', (bestCurve s - c) ^ 2 = (1 / r - 1 / r') ^ 3 / 192 + (r' - r) * (1 / 2 - c - 1 / (8 * (r * r'))) ^ 2 := by
  have r0 : 0 < r := by linarith
  have r1 : 0 < r' := by linarith
  have e : EqOn (fun s => (bestCurve s - c) ^ 2) (fun s => (1 / 2 - 1 / (8 * s ^ 2) - c) ^ 2) (uIcc r r') := fun s hs => by
    rw [uIcc_of_le h'] at hs; simp only; rw [bestCurve_right (h.trans hs.1)]
  have co : ContinuousOn (fun s : ℝ => (1 / 2 - 1 / (8 * s ^ 2) - c) ^ 2) (uIcc r r') := by
    rw [uIcc_of_le h']
    have n : ∀ s ∈ Icc r r', (8:ℝ) * s ^ 2 ≠ 0 := fun s hs => by
      have : 0 < s := r0.trans_le hs.1
      positivity
    have d : ContinuousOn (fun s : ℝ => (8:ℝ) * s ^ 2) (Icc r r') := by fun_prop
    exact ((continuousOn_const.sub (continuousOn_const.div d n)).sub continuousOn_const).pow 2
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (1 / 2 - c) ^ 2 * s + (1 / 2 - c) / 4 * s⁻¹ - 1 / 192 * (s ^ 3)⁻¹) (fun s hs => ?_) co.intervalIntegrable]
  · field_simp; ring
  · rw [uIcc_of_le h'] at hs
    have s0 : s ≠ 0 := (r0.trans_le hs.1).ne'
    refine ((((hasDerivAt_id s).const_mul _).add ((hasDerivAt_inv s0).const_mul _)).sub (((hasDerivAt_pow 3 s).inv (pow_ne_zero 3 s0)).const_mul _)).congr_deriv ?_
    field_simp; push_cast; ring

/-- The same on the left. -/
lemma left_exact {l l' : ℝ} (h : l ≤ l') (h' : l' ≤ 1 / 2) (c : ℝ) :
    ∫ s in l..l', (bestCurve s - c) ^ 2 = (1 / (1 - l') - 1 / (1 - l)) ^ 3 / 192 + (l' - l) * (1 / 2 + c - 1 / (8 * ((1 - l') * (1 - l)))) ^ 2 := by
  have := right_exact (r := 1 - l') (r' := 1 - l) (by linarith) (by linarith) (-c)
  rw [show 1 - l - (1 - l') = l' - l by ring, sub_neg_eq_add] at this
  rw [← this, ← intervalIntegral.integral_comp_sub_left (fun s => (bestCurve s - -c) ^ 2) 1]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [bestCurve_flip]; ring

lemma bestPlace_mono {l r : ℝ} (h0 : 0 ≤ l) (h : l ≤ r) (h1 : r ≤ 1) : bestPlace l ≤ bestPlace r := by
  rcases le_total r (1 / 2) with hr | hr
  · rw [bestPlace_left (h.trans hr), bestPlace_left hr]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rcases le_total l (1 / 2) with hl | hl
    · rw [bestPlace_left hl, bestPlace_right hr]
      have a : 1 / (1 - l) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have b : 1 / r ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · rw [bestPlace_right hl, bestPlace_right hr]
      have := one_div_le_one_div_of_le (by linarith : 0 < l) h
      linarith

/-- **A constant is far from the curve.** -/
lemma const_far {l r : ℝ} (h0 : 0 ≤ l) (h : l ≤ r) (h1 : r ≤ 1) (c : ℝ) : (bestPlace r - bestPlace l) ^ 3 / 192 ≤ ∫ s in l..r, (bestCurve s - c) ^ 2 := by
  rcases le_total r (1 / 2) with hr | hr
  · rw [left_exact h hr, bestPlace_left (h.trans hr), bestPlace_left hr]
    have : 0 ≤ (r - l) * (1 / 2 + c - 1 / (8 * ((1 - r) * (1 - l)))) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · rcases le_total l (1 / 2) with hl | hl
    · have int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun s => (bestCurve s - c) ^ 2) volume a b := fun a b a0 ab b1 => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ab]; exact ((bestCurve_cont.mono (Icc_subset_Icc a0 b1)).sub continuousOn_const).pow 2
      rw [← intervalIntegral.integral_add_adjacent_intervals (int l (1 / 2) h0 hl (by norm_num)) (int (1 / 2) r (by norm_num) hr h1), left_exact hl le_rfl, right_exact le_rfl hr, bestPlace_left hl, bestPlace_right hr]
      have r0 : 0 < r := by linarith
      have l0 : 0 < 1 - l := by linarith
      obtain ⟨y, hy⟩ : ∃ y, y = 2 - 1 / r := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, x = 2 - 1 / (1 - l) := ⟨_, rfl⟩
      have ir : 1 / r = 2 - y := by rw [hy]; ring
      have il : 1 / (1 - l) = 2 - x := by rw [hx]; ring
      have r1' : 1 ≤ 1 / r := by rw [le_div_iff₀ r0]; linarith
      have r2' : 1 / r ≤ 2 := by rw [div_le_iff₀ r0]; linarith
      have l1' : 1 ≤ 1 / (1 - l) := by rw [le_div_iff₀ l0]; linarith
      have l2' : 1 / (1 - l) ≤ 2 := by rw [div_le_iff₀ l0]; linarith
      have y0 : 0 ≤ y := by linarith
      have x0 : 0 ≤ x := by linarith
      have e1 : 1 / (8 * (1 / 2 * r)) = (2 - y) / 4 := by rw [← ir]; field_simp; norm_num
      have e2 : 1 / (8 * ((1 - 1 / 2) * (1 - l))) = (2 - x) / 4 := by rw [← il]; field_simp; norm_num
      have g1 : y / 4 ≤ r - 1 / 2 := by rw [hy]; have : r * (1 / r) = 1 := by field_simp
                                        nlinarith
      have g2 : x / 4 ≤ 1 / 2 - l := by rw [hx]; have : (1 - l) * (1 / (1 - l)) = 1 := by field_simp
                                        nlinarith
      rw [e1, e2, ir, il]
      have f1 : y / 4 * (1 / 2 - c - (2 - y) / 4) ^ 2 ≤ (r - 1 / 2) * (1 / 2 - c - (2 - y) / 4) ^ 2 := mul_le_mul_of_nonneg_right g1 (sq_nonneg _)
      have f2 : x / 4 * (1 / 2 + c - (2 - x) / 4) ^ 2 ≤ (1 / 2 - l) * (1 / 2 + c - (2 - x) / 4) ^ 2 := mul_le_mul_of_nonneg_right g2 (sq_nonneg _)
      have key : x * y * (x + y) / 16 ≤ x * (x / 4 + c) ^ 2 + y * (y / 4 - c) ^ 2 := by
        rcases (add_nonneg x0 y0).eq_or_lt with z | z
        · have hx' : x = 0 := by linarith
          have hy' : y = 0 := by linarith
          rw [hx', hy']; norm_num
        · refine le_of_mul_le_mul_left ?_ z
          nlinarith [sq_nonneg (x * (x / 4 + c) - y * (y / 4 - c))]
      have e3 : 1 / (1 - 1 / 2 : ℝ) = 2 := by norm_num
      have e4 : 1 / (1 / 2 : ℝ) = 2 := by norm_num
      rw [e3, e4]
      have t1 : (1 / 2 - c - (2 - y) / 4) = y / 4 - c := by ring
      have t2 : (1 / 2 + c - (2 - x) / 4) = x / 4 + c := by ring
      rw [t1] at f1 ⊢; rw [t2] at f2 ⊢
      nlinarith
    · rw [right_exact hl h, bestPlace_right hl, bestPlace_right hr]
      have : 0 ≤ (r - l) * (1 / 2 - c - 1 / (8 * (l * r))) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have e : 4 - 1 / r - (4 - 1 / l) = 1 / l - 1 / r := by ring
      rw [e]; linarith

lemma cubes_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) : (a + b) ^ 3 / (n + 1) ^ 2 ≤ a ^ 3 / n ^ 2 + b ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = a / n := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have e : a = n * x := by rw [hx]; field_simp
  have e2 : a ^ 3 / n ^ 2 = n * x ^ 3 := by rw [e]; field_simp
  rw [e2, div_le_iff₀ (by positivity), e]
  have : 0 ≤ n * (x - b) ^ 2 * ((2 * n + 1) * x + (n + 2) * b) := by positivity
  nlinarith

/-- **Step functions are far from the curve.** The function `ψ` changes only at places of `C`. -/
theorem steps_far (C : Finset ℝ) : ∀ (l r : ℝ), 0 ≤ l → l ≤ r → r ≤ 1 → ∀ (ψ : ℝ → ℝ) (K : ℝ), Measurable ψ → (∀ s, |ψ s| ≤ K) →
    (∀ s ∈ Ioo l r, ∀ t ∈ Ioo l r, s < t → (∀ c ∈ C, ¬(s < c ∧ c ≤ t)) → ψ s = ψ t) → (bestPlace r - bestPlace l) ^ 3 / (192 * ((C.card : ℝ) + 1) ^ 2) ≤ ∫ s in l..r, (bestCurve s - ψ s) ^ 2 := by
  have flat : ∀ (l r : ℝ), 0 ≤ l → l ≤ r → r ≤ 1 → ∀ ψ : ℝ → ℝ, (∀ s ∈ Ioo l r, ∀ t ∈ Ioo l r, s < t → ψ s = ψ t) → (bestPlace r - bestPlace l) ^ 3 / 192 ≤ ∫ s in l..r, (bestCurve s - ψ s) ^ 2 := fun l r l0 lr r1 ψ h => by
    have : ∫ s in l..r, (bestCurve s - ψ s) ^ 2 = ∫ s in l..r, (bestCurve s - ψ ((l + r) / 2)) ^ 2 := by
      rw [intervalIntegral.integral_of_le lr, intervalIntegral.integral_of_le lr, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have m : (l + r) / 2 ∈ Ioo l r := by have := hs.1.trans hs.2; constructor <;> linarith
      have : ψ s = ψ ((l + r) / 2) := by
        rcases lt_trichotomy s ((l + r) / 2) with a | a | a
        exacts [h s hs _ m a, by rw [← a], (h _ m s hs a).symm]
      simp only [this]
    rw [this]; exact const_far l0 lr r1 _
  induction C using Finset.induction_on_max with
  | empty => intro l r l0 lr r1 ψ K _ _ h; simpa using flat l r l0 lr r1 ψ fun s hs t ht st => h s hs t ht st (by simp)
  | insert a C ha ih =>
    intro l r l0 lr r1 ψ K mψ bψ h
    have na : a ∉ C := fun h => lt_irrefl _ (ha a h)
    rw [Finset.card_insert_of_notMem na]; push_cast
    have n0 : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
    have p0 : 0 ≤ bestPlace r - bestPlace l := sub_nonneg.2 (bestPlace_mono l0 lr r1)
    rcases le_or_gt a l with al | al
    · refine le_trans ?_ (flat l r l0 lr r1 ψ fun s hs t ht st => h s hs t ht st fun c hc => ?_)
      · gcongr; nlinarith
      · have : c ≤ a := by rcases Finset.mem_insert.1 hc with rfl | hc; exacts [le_rfl, (ha c hc).le]
        intro hh; linarith [hs.1, hh.1]
    rcases le_or_gt r a with ra | ra
    · refine le_trans ?_ (ih l r l0 lr r1 ψ K mψ bψ fun s hs t ht st hc => h s hs t ht st fun c hc' => ?_)
      · gcongr; linarith
      · rcases Finset.mem_insert.1 hc' with rfl | hc'
        · intro hh; linarith [ht.2, hh.2]
        · exact hc c hc'
    have int : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable (fun s => (bestCurve s - ψ s) ^ 2) volume x y := fun x y x0 xy y1 => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le xy]
      have mb : AEStronglyMeasurable bestCurve (volume.restrict (Ioc x y)) := (bestCurve_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc x0 y1))).aestronglyMeasurable measurableSet_Ioc
      refine Integrable.of_bound (C := (1 + K) ^ 2) ((mb.sub mψ.aestronglyMeasurable).pow 2) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bestCurve_abs ⟨by linarith [hs.1], hs.2.trans y1⟩) (bψ s))) 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (int l a l0 al.le (by linarith)) (int a r (by linarith) ra.le r1)]
    have i1 := ih l a l0 al.le (by linarith) ψ K mψ bψ fun s hs t ht st hc => h s ⟨hs.1, hs.2.trans ra⟩ t ⟨ht.1, ht.2.trans ra⟩ st fun c hc' => by
      rcases Finset.mem_insert.1 hc' with rfl | hc'
      · intro hh; linarith [ht.2, hh.2]
      · exact hc c hc'
    have i2 := flat a r (by linarith) ra.le r1 ψ fun s hs t ht st => h s ⟨al.trans hs.1, hs.2⟩ t ⟨al.trans ht.1, ht.2⟩ st fun c hc => by
      have : c ≤ a := by rcases Finset.mem_insert.1 hc with rfl | hc; exacts [le_rfl, (ha c hc).le]
      intro hh; linarith [hs.1, hh.1]
    refine le_trans ?_ (add_le_add i1 i2)
    have := cubes_split (a := bestPlace a - bestPlace l) (b := bestPlace r - bestPlace a) (n := C.card + 1) (sub_nonneg.2 (bestPlace_mono l0 al.le (by linarith))) (sub_nonneg.2 (bestPlace_mono (by linarith) ra.le r1)) (by positivity)
    rw [show bestPlace a - bestPlace l + (bestPlace r - bestPlace a) = bestPlace r - bestPlace l by ring] at this
    calc _ = (bestPlace r - bestPlace l) ^ 3 / ((C.card : ℝ) + 1 + 1) ^ 2 / 192 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right this (by norm_num)
      _ = _ := by field_simp

/-- On the whole interval, for a multiple of the curve. -/
theorem steps_far_unit (C : Finset ℝ) {ψ : ℝ → ℝ} {K : ℝ} (mψ : Measurable ψ) (bψ : ∀ s, |ψ s| ≤ K) (h : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s < t → (∀ c ∈ C, ¬(s < c ∧ c ≤ t)) → ψ s = ψ t) (ρ : ℝ) :
    ρ ^ 2 / (24 * ((C.card : ℝ) + 1) ^ 2) ≤ ∫ s in (0:ℝ)..1, (ψ s - ρ * bestCurve s) ^ 2 := by
  by_cases ρ0 : ρ = 0
  · rw [ρ0]; simp only [zero_pow two_ne_zero, zero_div]; exact intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have := steps_far C 0 1 le_rfl zero_le_one le_rfl (fun s => ψ s / ρ) (K / |ρ|) (mψ.div_const _) (fun s => by rw [abs_div]; gcongr; exact bψ s) fun s hs t ht st hc => by simp only [h s hs t ht st hc]
  rw [bestPlace_left (by norm_num : (0:ℝ) ≤ 1 / 2), bestPlace_right (by norm_num : (1:ℝ) / 2 ≤ 1)] at this
  have e : ∫ s in (0:ℝ)..1, (ψ s - ρ * bestCurve s) ^ 2 = ρ ^ 2 * ∫ s in (0:ℝ)..1, (bestCurve s - ψ s / ρ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ => ?_
    field_simp; ring
  rw [e]
  calc _ = ρ ^ 2 * ((4 - 1 / 1 - 1 / (1 - 0)) ^ 3 / (192 * ((C.card : ℝ) + 1) ^ 2)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)

end BlendAudit
