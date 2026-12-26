import BlendAudit.Quantisation

/-!
# Ordered groups

The groups stand in a list. Round the running weights of a blend `w` to `m` shifted levels, `0` and `1`. This gives a blend `v` of at most `m + 1` groups, and for a good shift the squared
`L²` distance between the laws on `v` and on `w` is at most `1 / (12 m²)` times the integral of the squared variation of the distribution functions along the list.
If the laws are ordered, the variation is at most one.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Distance to the integers -/

/-- Squared distance to the nearest integer. -/
noncomputable def near (y : ℝ) : ℝ := (Int.fract (y + 1 / 2) - 1 / 2) ^ 2

lemma near_periodic : Function.Periodic near 1 := fun y => by
  have : y + 1 + 1 / 2 = y + 1 / 2 + 1 := by ring
  rw [near, near, this, Int.fract_add_one]

lemma measurable_near : Measurable near :=
  ((measurable_fract.comp (measurable_id.add_const _)).sub_const _).pow_const 2

lemma near_bounds (y : ℝ) : 0 ≤ near y ∧ near y ≤ 1 := by
  have h0 := Int.fract_nonneg (y + 1 / 2); have h1 := Int.fract_lt_one (y + 1 / 2)
  exact ⟨sq_nonneg _, by unfold near; nlinarith⟩

lemma near_eq (y : ℝ) : near y = (y - ⌊y + 1 / 2⌋) ^ 2 := by
  rw [near, Int.fract]; ring

lemma integral_near : ∫ y in (0:ℝ)..1, near y = 1 / 12 := by
  have h := near_periodic.intervalIntegral_add_eq (-(1 / 2)) 0
  rw [zero_add] at h; rw [← h]
  have : ∫ y in (-(1 / 2):ℝ)..(-(1 / 2) + 1), near y = ∫ y in (-(1 / 2):ℝ)..(-(1 / 2) + 1), y ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    show near y = _
    rw [near, Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring
  rw [this, integral_pow]; norm_num

lemma integral_near_shift (y : ℝ) : ∫ ϑ in (0:ℝ)..1, near (y - ϑ) = 1 / 12 := by
  rw [intervalIntegral.integral_comp_sub_left near y]
  have := near_periodic.intervalIntegral_add_eq (y - 1) 0
  rw [sub_add_cancel, zero_add, integral_near] at this
  rw [sub_zero, this]

/-- One shift is good for a weighted sum. -/
lemma exists_near_shift (n : ℕ) (y c : ℕ → ℝ) (hc : ∀ g, 0 ≤ c g) :
    ∃ ϑ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∑ g ∈ range n, near (y g - ϑ) * c g ≤ 1 / 12 * ∑ g ∈ range n, c g := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have one : ∀ g, Integrable (fun ϑ => near (y g - ϑ) * c g) μ := fun g => by
    refine (Integrable.of_bound (measurable_near.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)).mul_const _
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (by norm_num) (near_bounds (y g - z)).1, (near_bounds _).2⟩
  obtain ⟨ϑ, h⟩ := exists_le_integral (μ := μ) (integrable_finsetSum (range n) fun g _ => one g)
  rw [integral_finsetSum _ fun g _ => one g] at h
  have e : ∀ g, ∫ ϑ, near (y g - ϑ) * c g ∂μ = 1 / 12 * c g := fun g => by
    rw [integral_mul_const, ← integral_near_shift (y g), intervalIntegral.integral_of_le zero_le_one]
  simp only [e] at h
  have fr : ∀ g, near (y g - Int.fract ϑ) = near (y g - ϑ) := fun g => by
    have : y g - Int.fract ϑ = y g - ϑ + (⌊ϑ⌋ : ℤ) := by rw [Int.fract]; ring
    rw [this]; simpa using (near_periodic.int_mul ⌊ϑ⌋) (y g - ϑ)
  exact ⟨Int.fract ϑ, Int.fract_nonneg _, Int.fract_lt_one _, by simpa only [fr, mul_sum] using h⟩

/-! ### Rounding -/

/-- The nearest shifted level, cut to `[0, 1]`. -/
noncomputable def roundTo (m : ℕ) (ϑ y : ℝ) : ℝ := min 1 (max 0 ((⌊m * y - ϑ + 1 / 2⌋ + ϑ) / m))

variable {m : ℕ} {ϑ : ℝ}

lemma roundTo_mono (hm : 1 ≤ m) {y z : ℝ} (h : y ≤ z) : roundTo m ϑ y ≤ roundTo m ϑ z := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have : (⌊m * y - ϑ + 1 / 2⌋ : ℝ) ≤ ⌊m * z - ϑ + 1 / 2⌋ := by exact_mod_cast Int.floor_mono (by nlinarith)
  unfold roundTo; gcongr

lemma roundTo_mem (y : ℝ) : 0 ≤ roundTo m ϑ y ∧ roundTo m ϑ y ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma roundTo_error (hm : 1 ≤ m) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (roundTo m ϑ y - y) ^ 2 ≤ near (m * y - ϑ) / m ^ 2 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set z : ℝ := (⌊m * y - ϑ + 1 / 2⌋ + ϑ) / m with hz
  have e : near (m * y - ϑ) / m ^ 2 = (z - y) ^ 2 := by rw [near_eq, hz]; field_simp; ring
  rw [e]
  refine sq_le_sq.2 ?_
  unfold roundTo; rw [← hz]
  rcases le_total 0 z with a | a
  · rcases le_total z 1 with b | b
    · rw [max_eq_right a, min_eq_right b]
    · rw [max_eq_right a, min_eq_left b, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left a, min_eq_right zero_le_one, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- Positive values are `1` or one of `m` levels. -/
lemma roundTo_values (hm : 1 ≤ m) (h0 : 0 ≤ ϑ) (h1 : ϑ < 1) (y : ℝ) (hy : 0 < roundTo m ϑ y) : ∃ j : Fin (m + 1), roundTo m ϑ y = if j.val = m then 1 else (j.val + ϑ) / m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set f := ⌊m * y - ϑ + 1 / 2⌋ with hf
  have def' : roundTo m ϑ y = min 1 (max 0 ((f + ϑ) / m)) := rfl
  rcases lt_or_ge f 0 with a | a
  · have : ((f:ℝ) + ϑ) / m ≤ 0 := by
      have : (f:ℝ) ≤ -1 := by exact_mod_cast (by omega : f ≤ -1)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) m0.le
    rw [def', max_eq_left this, min_eq_right zero_le_one] at hy; exact absurd hy (lt_irrefl _)
  rcases lt_or_ge f m with b | b
  · refine ⟨⟨f.toNat, by omega⟩, ?_⟩
    have c : ((f.toNat : ℕ) : ℝ) = f := by exact_mod_cast Int.toNat_of_nonneg a
    have a' : (0:ℝ) ≤ f := by exact_mod_cast a
    have b' : (f:ℝ) + 1 ≤ m := by exact_mod_cast b
    have ne : f.toNat ≠ m := by omega
    rw [ite_eq_right ne, c, def', max_eq_right (by positivity), min_eq_right ((div_le_one m0).2 (by linarith))]
  · refine ⟨⟨m, by omega⟩, ?_⟩
    have b' : (m:ℝ) ≤ f := by exact_mod_cast b
    have : 1 ≤ ((f:ℝ) + ϑ) / m := (one_le_div m0).2 (by linarith)
    rw [ite_eq_left rfl, def', min_eq_left (this.trans (le_max_right _ _))]

/-! ### Summation by parts -/

lemma by_parts (e Φ : ℕ → ℝ) (h0 : e 0 = 0) (n : ℕ) :
    ∑ g ∈ range n, (e (g + 1) - e g) * Φ g = e n * Φ n - ∑ g ∈ range n, e (g + 1) * (Φ (g + 1) - Φ g) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring

lemma weighted_square (n : ℕ) (e d : ℕ → ℝ) : (∑ g ∈ range n, e g * d g) ^ 2 ≤ (∑ g ∈ range n, |d g|) * ∑ g ∈ range n, e g ^ 2 * |d g| := by
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun g => √|d g|) fun g => e g * SignType.sign (d g) * √|d g|
  have r : ∀ g, √|d g| * √|d g| = |d g| := fun g => Real.mul_self_sqrt (abs_nonneg _)
  have a : ∀ g, √|d g| * (e g * SignType.sign (d g) * √|d g|) = e g * d g := fun g => by
    calc _ = e g * (SignType.sign (d g) * (√|d g| * √|d g|)) := by ring
      _ = _ := by rw [r, sign_mul_abs]
  have b : ∀ g, (e g * SignType.sign (d g) * √|d g|) ^ 2 ≤ e g ^ 2 * |d g| := fun g => by
    have : (e g * SignType.sign (d g) * √|d g|) ^ 2 = e g ^ 2 * (SignType.sign (d g) : ℝ) ^ 2 * (√|d g| * √|d g|) := by ring
    rw [this, r]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rcases lt_trichotomy (d g) 0 with h | h | h <;> simp [h, sq_nonneg]
  have c : ∀ g, √|d g| ^ 2 = |d g| := fun g => by rw [sq, r]
  simp only [a, c] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => b g) (sum_nonneg fun g _ => abs_nonneg _))

/-- **Rounding a blend of listed groups.** `W` are the running weights and `Φ g t` the distribution function of group `g`. -/
theorem ordered_rounding (n m : ℕ) (hm : 1 ≤ m) (W : ℕ → ℝ) (W0 : W 0 = 0) (Wn : W n = 1) (Wm : Monotone W) (Φ : ℕ → ℝ → ℝ) (hΦ : ∀ g, Nice (Φ g)) :
    ∃ U : ℕ → ℝ, U 0 = 0 ∧ U n = 1 ∧ (∀ g < n, U g ≤ U (g + 1)) ∧ (∀ g h, W g = W h → U g = U h) ∧ ((range n).filter fun g => U (g + 1) ≠ U g).card ≤ m + 1 ∧
      ∫ t in (0:ℝ)..1, (∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t) * (∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t) ≤
        1 / (12 * m ^ 2) * ∫ t in (0:ℝ)..1, (∑ g ∈ range (n - 1), |Φ (g + 1) t - Φ g t|) * ∑ g ∈ range (n - 1), |Φ (g + 1) t - Φ g t| := by
  classical
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, W0] at Wn; norm_num at Wn
  have W01 : ∀ g ≤ n, 0 ≤ W g ∧ W g ≤ 1 := fun g hg => ⟨W0 ▸ Wm (Nat.zero_le g), Wn ▸ Wm hg⟩
  let T : ℝ → ℝ := fun t => ∑ g ∈ range (n - 1), |Φ (g + 1) t - Φ g t|
  have nd : ∀ g, Nice fun t => |Φ (g + 1) t - Φ g t| := fun g => by
    obtain ⟨a, C, hC⟩ := (hΦ (g + 1)).sub (hΦ g)
    exact ⟨a.abs, C, fun t => by rw [abs_abs]; exact hC t⟩
  have nT : Nice T := Nice.sum _ fun g _ => nd g
  let c : ℕ → ℝ := fun g => ∫ t in (0:ℝ)..1, T t * |Φ (g + 1) t - Φ g t|
  have T0 : ∀ t, 0 ≤ T t := fun t => sum_nonneg fun g _ => abs_nonneg _
  have c0 : ∀ g, 0 ≤ c g := fun g => intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (T0 t) (abs_nonneg _)
  obtain ⟨ϑ, h0, h1, hϑ⟩ := exists_near_shift (n - 1) (fun g => m * W (g + 1)) c c0
  let U : ℕ → ℝ := fun g => if W g ≤ 0 then 0 else if 1 ≤ W g then 1 else roundTo m ϑ (W g)
  have U0 : U 0 = 0 := by simp [U, W0]
  have Un : U n = 1 := by simp [U, Wn]
  have cases : ∀ g ≤ n, (W g = 0 ∧ U g = 0) ∨ (W g = 1 ∧ U g = 1) ∨ (0 < W g ∧ W g < 1 ∧ U g = roundTo m ϑ (W g)) := fun g hg => by
    have w := W01 g hg
    rcases w.1.eq_or_lt with a | a
    · left; exact ⟨a.symm, by simp [U, ← a]⟩
    rcases w.2.eq_or_lt with b | b
    · right; left; exact ⟨b, by simp [U, b]⟩
    · right; right; exact ⟨a, b, by simp [U, not_le.2 a, not_le.2 b]⟩
  have U01 : ∀ g, 0 ≤ U g ∧ U g ≤ 1 := fun g => by
    simp only [U]; split_ifs
    · simp
    · simp
    · exact roundTo_mem _
  have Um : ∀ g < n, U g ≤ U (g + 1) := fun g hg => by
    have w := Wm (Nat.le_succ g)
    rcases cases g hg.le with a | a | a
    · rw [a.2]; exact (U01 _).1
    · rcases cases (g + 1) hg with b | b | b
      · rw [a.1] at w; rw [Nat.succ_eq_add_one, b.1] at w; norm_num at w
      · rw [b.2]; exact (U01 _).2
      · rw [a.1] at w; exact absurd b.2.1 (not_lt.2 w)
    · rcases cases (g + 1) hg with b | b | b
      · rw [Nat.succ_eq_add_one, b.1] at w; exact absurd a.1 (not_lt.2 w)
      · rw [b.2]; exact (U01 _).2
      · rw [a.2.2, b.2.2]; exact roundTo_mono hm w
  have Umm : ∀ a b, a ≤ b → b ≤ n → U a ≤ U b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b _ ih => intro hb; exact (ih (by omega)).trans (Um b (by omega))
  refine ⟨U, U0, Un, Um, fun g h e => by simp only [U, e], ?_, ?_⟩
  · let lev : Fin (m + 1) → ℝ := fun j => if j.val = m then 1 else (j.val + ϑ) / m
    have ex : ∀ g, ∃ j, g < n → U (g + 1) ≠ U g → lev j = U (g + 1) := fun g => by
      by_cases hg : g < n ∧ U (g + 1) ≠ U g
      · have pos : 0 < U (g + 1) := lt_of_le_of_lt (U01 g).1 (lt_of_le_of_ne (Um g hg.1) hg.2.symm)
        rcases cases (g + 1) hg.1 with b | b | b
        · rw [b.2] at pos; exact absurd pos (lt_irrefl _)
        · exact ⟨⟨m, by omega⟩, fun _ _ => by rw [b.2]; simp [lev]⟩
        · rw [b.2.2] at pos
          obtain ⟨j, hj⟩ := roundTo_values hm h0 h1 _ pos
          exact ⟨j, fun _ _ => by rw [b.2.2, hj]⟩
      · exact ⟨⟨m, by omega⟩, fun a b => absurd ⟨a, b⟩ hg⟩
    choose J hJ using ex
    have inj : Set.InjOn J ((range n).filter fun g => U (g + 1) ≠ U g : Finset ℕ) := by
      have lt : ∀ a b, a < b → b < n → U (b + 1) ≠ U b → U (a + 1) < U (b + 1) := fun a b hab hb hne =>
        lt_of_le_of_lt (Umm (a + 1) b hab hb.le) (lt_of_le_of_ne (Um b hb) hne.symm)
      intro a ha b hb hab
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
      have e : U (a + 1) = U (b + 1) := by rw [← hJ a ha.1 ha.2, ← hJ b hb.1 hb.2, hab]
      rcases lt_trichotomy a b with h | h | h
      · exact absurd e (lt a b h hb.1 hb.2).ne
      · exact h
      · exact absurd e (lt b a h ha.1 ha.2).ne'
    have := card_le_card_of_injOn J (fun _ _ => mem_univ _) inj
    simpa using this
  · let e : ℕ → ℝ := fun g => U g - W g
    have e0 : e 0 = 0 := by simp [e, U0, W0]
    have en : e n = 0 := by simp [e, Un, Wn]
    have err : ∀ g ∈ range (n - 1), e (g + 1) ^ 2 ≤ near (m * W (g + 1) - ϑ) / m ^ 2 := fun g hg => by
      have b : g + 1 < n := by have := mem_range.1 hg; omega
      have w := W01 (g + 1) b.le
      have nn : 0 ≤ near (m * W (g + 1) - ϑ) / m ^ 2 := div_nonneg (near_bounds _).1 (by positivity)
      simp only [e]
      rcases cases (g + 1) b.le with c | c | c
      · have : U (g + 1) - W (g + 1) = 0 := by rw [c.1, c.2]; ring
        rw [this]; simpa using nn
      · have : U (g + 1) - W (g + 1) = 0 := by rw [c.1, c.2]; ring
        rw [this]; simpa using nn
      · rw [c.2.2]; exact roundTo_error hm w.1 w.2
    have pt : ∀ t, (∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t) * (∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t) ≤
        ∑ g ∈ range (n - 1), near (m * W (g + 1) - ϑ) / m ^ 2 * (T t * |Φ (g + 1) t - Φ g t|) := fun t => by
      have s1 : ∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t = -∑ g ∈ range (n - 1), e (g + 1) * (Φ (g + 1) t - Φ g t) := by
        have a : ∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t = ∑ g ∈ range n, (e (g + 1) - e g) * Φ g t :=
          sum_congr rfl fun g _ => by simp only [e]; ring
        have b : ∑ g ∈ range n, e (g + 1) * (Φ (g + 1) t - Φ g t) = ∑ g ∈ range (n - 1), e (g + 1) * (Φ (g + 1) t - Φ g t) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [sum_range_succ, en, zero_mul, add_zero, Nat.add_sub_cancel]
        rw [a, by_parts e (fun g => Φ g t) e0 n, en, zero_mul, zero_sub, b]
      have s2 := weighted_square (n - 1) (fun g => e (g + 1)) fun g => Φ (g + 1) t - Φ g t
      rw [s1, neg_mul_neg, ← sq]
      refine s2.trans ?_
      rw [mul_sum]
      refine sum_le_sum fun g hg => ?_
      have := mul_le_mul_of_nonneg_right (err g hg) (mul_nonneg (T0 t) (abs_nonneg (Φ (g + 1) t - Φ g t)))
      calc _ = e (g + 1) ^ 2 * (T t * |Φ (g + 1) t - Φ g t|) := by simp only [T]; ring
        _ ≤ _ := this
    have nl : Nice fun t => ∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t := Nice.sum _ fun g _ => (Nice.const _).mul (hΦ g)
    have nr : ∀ g, Nice fun t => near (m * W (g + 1) - ϑ) / m ^ 2 * (T t * |Φ (g + 1) t - Φ g t|) := fun g => (Nice.const _).mul (nT.mul (nd g))
    have tot : ∑ g ∈ range (n - 1), c g = ∫ t in (0:ℝ)..1, T t * T t := by
      rw [← intervalIntegral.integral_finsetSum fun g _ => (nT.mul (nd g)).integrable]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [← mul_sum, T]
    calc _ ≤ ∫ t in (0:ℝ)..1, ∑ g ∈ range (n - 1), near (m * W (g + 1) - ϑ) / m ^ 2 * (T t * |Φ (g + 1) t - Φ g t|) :=
          intervalIntegral.integral_mono_on zero_le_one (nl.mul nl).integrable (Nice.sum _ fun g _ => nr g).integrable fun t _ => pt t
      _ = 1 / m ^ 2 * ∑ g ∈ range (n - 1), near (m * W (g + 1) - ϑ) * c g := by
          rw [intervalIntegral.integral_finsetSum fun g _ => (nr g).integrable, mul_sum]
          refine sum_congr rfl fun g _ => ?_
          rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ 1 / m ^ 2 * (1 / 12 * ∑ g ∈ range (n - 1), c g) := mul_le_mul_of_nonneg_left hϑ (by positivity)
      _ = 1 / (12 * m ^ 2) * ∫ t in (0:ℝ)..1, T t * T t := by rw [tot]; ring

/-! ### Consequence for the win -/

section win
variable {n : ℕ} {S T : Type*} [Fintype S] [Fintype T]

/-- The outcome rates of two blends differ by at most the distance of the laws. -/
lemma rate_le_dist {ι S : Type*} [Fintype ι] [Fintype S] (M : Model ι S) {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w) :
    (M.prev v - M.prev w) ^ 2 ≤ lawDist M.x (mix M.toScore.β v) (mix M.toScore.β w) := by
  have nv := nice_upto M.toScore.x (mix M.toScore.β v); have nw := nice_upto M.toScore.x (mix M.toScore.β w)
  have nd := nv.sub nw
  set δ := M.prev w - M.prev v with hδ
  have mean : ∫ t in (0:ℝ)..1, (upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) = δ := by
    rw [intervalIntegral.integral_sub nv.integrable nw.integrable, mean_upto M hv, mean_upto M hw]; ring
  have pos : 0 ≤ ∫ t in (0:ℝ)..1, ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) - δ) * ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) - δ) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _
  have ex : ∫ t in (0:ℝ)..1, ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) - δ) * ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) - δ) =
      lawDist M.x (mix M.toScore.β v) (mix M.toScore.β w) - 2 * δ * δ + δ ^ 2 := by
    have : ∀ t, ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) - δ) * ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) - δ) =
        ((upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) * (upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t) -
          2 * δ * (upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β w) t)) + δ ^ 2 := fun t => by ring
    simp only [this]
    rw [intervalIntegral.integral_add (((nd.mul nd).sub ((Nice.const _).mul nd)).integrable) (Nice.const _).integrable,
      intervalIntegral.integral_sub (nd.mul nd).integrable ((Nice.const _).mul nd).integrable, intervalIntegral.integral_const_mul, mean]
    simp [lawDist]; rfl
  rw [ex] at pos
  have : (M.prev v - M.prev w) ^ 2 = δ ^ 2 := by rw [hδ]; ring
  rw [this]; nlinarith

/-- Calibrated scores: the energy is at most the product of the outcome rates. -/
lemma energy_le_prod {ι S : Type*} [Fintype ι] [Fintype S] (M : Model ι S) {v : ι → ℝ} (hv : IsBlend v) :
    energy M.toScore.x (mix M.toScore.β v) ≤ M.prev v * (1 - M.prev v) := by
  have nv := nice_upto M.toScore.x (mix M.toScore.β v)
  set q := 1 - M.prev v with hq
  have mean := mean_upto M hv
  have ex : ∫ t in (0:ℝ)..1, (upto M.toScore.x (mix M.toScore.β v) t - q) * (upto M.toScore.x (mix M.toScore.β v) t - q) = -energy M.toScore.x (mix M.toScore.β v) + (1 - 2 * q) * q + q ^ 2 := by
    have : ∀ t, (upto M.toScore.x (mix M.toScore.β v) t - q) * (upto M.toScore.x (mix M.toScore.β v) t - q) =
        ((1 - 2 * q) * upto M.toScore.x (mix M.toScore.β v) t + q ^ 2) - (upto M.toScore.x (mix M.toScore.β v) t - upto M.toScore.x (mix M.toScore.β v) t * upto M.toScore.x (mix M.toScore.β v) t) := fun t => by ring
    simp only [this]
    have a := (nice_energy M.toScore.x (mix M.toScore.β v)).integrable
    have b := ((Nice.const (1 - 2 * q)).mul nv).integrable
    rw [intervalIntegral.integral_sub (b.add (Nice.const _).integrable) a, intervalIntegral.integral_add b (Nice.const _).integrable, intervalIntegral.integral_const_mul, mean, energy]
    simp; ring
  have pos : 0 ≤ ∫ t in (0:ℝ)..1, (upto M.toScore.x (mix M.toScore.β v) t - q) * (upto M.toScore.x (mix M.toScore.β v) t - q) := intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _
  rw [ex] at pos
  have : M.prev v = 1 - q := by rw [hq]; ring
  rw [this]; nlinarith

/-- The loss of a blend at a maximiser with outcome rate `1/2` is at most twice the distance of the laws of `B`. -/
lemma loss_le_twice {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    {w : ι → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2) (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {v : ι → ℝ} (hv : IsBlend v) (hs : ∀ g, w g = 0 → v g = 0) (near : lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) < 1 / 4) :
    0 < B.prev v ∧ B.prev v < 1 ∧ (B.auroc w - A.auroc w) - (B.auroc v - A.auroc v) ≤ 2 * lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have dB := rate_le_dist B hv hw; have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  rw [half] at dA dB
  have v0 : 0 < B.prev v := by nlinarith
  have v1 : B.prev v < 1 := by nlinarith
  refine ⟨v0, v1, ?_⟩
  have id := quantisation_identity A B hAB hw (by rw [half]; norm_num) (by rw [half]; norm_num) H hv hs v0 v1
  rw [half] at id
  have P : 0 < B.prev v * (1 - B.prev v) := mul_pos v0 (sub_pos.2 v1)
  have we := win_energy A B hv (hprev v) rfl v0 v1
  have eA := energy_le_prod A hv; rw [hprev] at eA
  have eB := (energy_le_rate B hv).1
  have low : -(1 / 2) ≤ B.auroc v - A.auroc v := by
    rw [we, le_div_iff₀ (by linarith)]; linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * (B.auroc v - A.auroc v)) (sq_nonneg (B.prev v - 1 / 2))]

/-- **Ordered groups.** The laws of `B` decrease in distribution function along the list. Then `m + 1` groups lose at most `1 / (6 m²)` against a maximiser with outcome rate `1/2`. -/
theorem ordered_law (A : Model (Fin n) S) (B : Model (Fin n) T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (hord : ∀ g h : Fin n, g ≤ h → ∀ t, upto B.x (B.toScore.β h) t ≤ upto B.x (B.toScore.β g) t)
    {w : Fin n → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2) (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 1 ∧ 0 < B.prev v ∧ B.prev v < 1 ∧ (B.auroc w - A.auroc w) - (B.auroc v - A.auroc v) ≤ 1 / (6 * m ^ 2) := by
  classical
  let w' : ℕ → ℝ := fun i => if h : i < n then w ⟨i, h⟩ else 0
  let W : ℕ → ℝ := fun g => ∑ i ∈ range g, w' i
  let Φ : ℕ → ℝ → ℝ := fun g t => if h : g < n then upto B.x (B.toScore.β ⟨g, h⟩) t else 0
  have w0 : ∀ i, 0 ≤ w' i := fun i => by simp only [w']; split_ifs; exacts [hw.1 _, le_rfl]
  have wi : ∀ i : Fin n, w' i = w i := fun i => by simp [w']
  have Φi : ∀ (i : Fin n) t, Φ i t = upto B.x (B.toScore.β i) t := fun i t => by simp [Φ]
  have Wn : W n = 1 := by simp only [W]; rw [Finset.sum_range]; simp only [wi]; exact hw.2
  have Wm : Monotone W := fun a b h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => w0 i
  have Ws : ∀ g, W (g + 1) - W g = w' g := fun g => by simp only [W, sum_range_succ]; ring
  have nΦ : ∀ g, Nice (Φ g) := fun g => by
    by_cases h : g < n
    · have : Φ g = upto B.x (B.toScore.β ⟨g, h⟩) := by funext t; simp [Φ, h]
      rw [this]; exact nice_upto _ _
    · have : Φ g = fun _ => 0 := by funext t; simp [Φ, h]
      rw [this]; exact Nice.const 0
  obtain ⟨U, U0, Un, Um, Us, Uc, Ud⟩ := ordered_rounding n m hm W (by simp [W]) Wn Wm Φ nΦ
  let v : Fin n → ℝ := fun i => U (i + 1) - U i
  have hv : IsBlend v := ⟨fun i => sub_nonneg.2 (Um i i.2), by
    have := Finset.sum_range (n := n) fun i => U (i + 1) - U i
    rw [sum_range_sub, U0, Un, sub_zero] at this; exact this.symm⟩
  have hs : ∀ g, w g = 0 → v g = 0 := fun g hg => by
    have : W (g + 1) = W g := by have := Ws g; rw [wi, hg] at this; linarith
    simp only [v, Us _ _ this, sub_self]
  have card : (supp v).card ≤ m + 1 := by
    refine le_trans (card_le_card_of_injOn (fun i : Fin n => (i : ℕ)) (fun i hi => ?_) fun a _ b _ h => Fin.ext h) Uc
    have : v i ≠ 0 := by simpa [supp] using hi
    simpa [i.2] using sub_ne_zero.1 this
  have diff : ∀ t, upto B.x (mix B.toScore.β v) t - upto B.x (mix B.toScore.β w) t = ∑ g ∈ range n, ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t := fun t => by
    rw [upto_mix, upto_mix, ← sum_sub_distrib, Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [Ws, wi, Φi]; ring
  have var : ∀ t, ∑ g ∈ range (n - 1), |Φ (g + 1) t - Φ g t| ≤ 1 := fun t => by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    have e : ∀ g ∈ range (n - 1), |Φ (g + 1) t - Φ g t| = -(Φ (g + 1) t - Φ g t) := fun g hg => by
      have a : g < n := by have := mem_range.1 hg; omega
      have b : g + 1 < n := by have := mem_range.1 hg; omega
      refine abs_of_nonpos ?_
      have := hord ⟨g, a⟩ ⟨g + 1, b⟩ (by simp) t
      simp only [Φ, a, b, dite_true]; linarith
    rw [sum_congr rfl e, sum_neg_distrib, sum_range_sub fun g => Φ g t]
    have a : 0 ≤ Φ (n - 1) t := by
      have := Φi ⟨n - 1, by omega⟩ t; simp only at this; rw [this]; exact upto_nonneg (B.toScore.β_nonneg _) t
    have b : Φ 0 t ≤ 1 := by
      have := Φi ⟨0, h⟩ t; simp only at this; rw [this]
      exact (upto_le (B.toScore.β_nonneg _) t).trans (B.mass _).le
    linarith
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have dist : lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) ≤ 1 / (12 * m ^ 2) := by
    rw [lawDist]; simp only [diff]
    refine Ud.trans (mul_le_of_le_one_right (by positivity) ?_)
    have nd : ∀ g, Nice fun t => |Φ (g + 1) t - Φ g t| := fun g => by
      obtain ⟨a, C, hC⟩ := (nΦ (g + 1)).sub (nΦ g)
      exact ⟨a.abs, C, fun t => by rw [abs_abs]; exact hC t⟩
    have nT : Nice fun t => ∑ g ∈ range (n - 1), |Φ (g + 1) t - Φ g t| := Nice.sum _ fun g _ => nd g
    calc _ ≤ ∫ _t in (0:ℝ)..1, (1:ℝ) := intervalIntegral.integral_mono_on zero_le_one (nT.mul nT).integrable (by simp) fun t _ =>
          mul_le_one₀ (var t) (sum_nonneg fun g _ => abs_nonneg _) (var t)
      _ = 1 := by simp
  have small : 1 / (12 * (m:ℝ) ^ 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨p0, p1, L⟩ := loss_le_twice A B hAB hw half H hv hs (lt_of_le_of_lt dist small)
  refine ⟨v, hv, card, p0, p1, L.trans ?_⟩
  calc _ ≤ 2 * (1 / (12 * (m:ℝ) ^ 2)) := by linarith
    _ = _ := by field_simp; norm_num

end win

end BlendAudit
