import BlendAudit.PowerLaw

/-!
# The term with the calibration error: tools

`A` and `B` have the same law, and `B` moves positives slightly below the negatives of the same group, on a narrow pair of values. A wide pair of values moves the other way, so that the whole change
has no first moment. Far from the pairs its effect is then small: `fourWay`.
-/

open Finset

namespace BlendAudit

variable {γ : ℝ}

/-- Slopes of `t ^ γ`. -/
lemma power_slope (h0 : 0 ≤ γ) (h1 : γ < 1) {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) : (b - a) * (γ * b ^ (γ - 1)) ≤ b ^ γ - a ^ γ ∧ b ^ γ - a ^ γ ≤ (b - a) * (γ * a ^ (γ - 1)) := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · have hb : 0 < b := ha.trans_le ab
    have u := power_tangent h0 h1 ha hb.le
    have l := power_tangent h0 h1 hb ha.le
    constructor <;> nlinarith

/-- The change on the two pairs, seen from the distance `z`. -/
noncomputable def fourWay (γ h R z : ℝ) : ℝ := signPower γ (z - h) - signPower γ (z + h) - 1 / R * (signPower γ (z - R * h) - signPower γ (z + R * h))

lemma fourWay_even (h R z : ℝ) : fourWay γ h R (-z) = fourWay γ h R z := by
  unfold fourWay
  rw [show -z - h = -(z + h) by ring, show -z + h = -(z - h) by ring, show -z - R * h = -(z + R * h) by ring, show -z + R * h = -(z - R * h) by ring, signPower_neg, signPower_neg, signPower_neg, signPower_neg]
  ring

/-- **Small from far away.** -/
lemma fourWay_far (h0 : 0 ≤ γ) (h1 : γ < 1) {h R z l r : ℝ} (hh : 0 < h) (hR : 1 ≤ R) (hl : 0 < l) (lz : l ≤ |z| - R * h) (rz : |z| + R * h ≤ r) : |fourWay γ h R z| ≤ 2 * h * (l ^ (γ - 1) - r ^ (γ - 1)) := by
  wlog z0 : 0 ≤ z generalizing z
  · rw [← fourWay_even]; exact this (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg z0] at lz rz
  have hRh : h ≤ R * h := le_mul_of_one_le_left hh.le hR
  have R0 : 0 < R := by linarith
  have a1 : 0 < z - h := by linarith
  have a2 : 0 < z - R * h := by linarith
  have s := power_slope h0 h1 a1 (show z - h ≤ z + h by linarith)
  have t := power_slope h0 h1 a2 (show z - R * h ≤ z + R * h by linarith)
  have m : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ^ (γ - 1) ≤ x ^ (γ - 1) := fun hx hxy => Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  unfold fourWay
  rw [signPower_pos a1, signPower_pos (by linarith), signPower_pos a2, signPower_pos (by linarith)]
  have s1 := mul_le_mul_of_nonneg_left (m (show 0 < z + h by linarith) (show z + h ≤ r by linarith)) (by positivity : 0 ≤ 2 * h * γ)
  have s2 := mul_le_mul_of_nonneg_left (m hl (show l ≤ z - h by linarith)) (by positivity : 0 ≤ 2 * h * γ)
  have t1 := mul_le_mul_of_nonneg_left (m (show 0 < z + R * h by linarith) rz) (by positivity : 0 ≤ 2 * h * γ)
  have t2 := mul_le_mul_of_nonneg_left (m hl lz) (by positivity : 0 ≤ 2 * h * γ)
  have t' : 2 * h * γ * r ^ (γ - 1) ≤ 1 / R * ((z + R * h) ^ γ - (z - R * h) ^ γ) ∧ 1 / R * ((z + R * h) ^ γ - (z - R * h) ^ γ) ≤ 2 * h * γ * l ^ (γ - 1) := by
    have e : ∀ x : ℝ, 1 / R * ((z + R * h - (z - R * h)) * (γ * x)) = 2 * h * γ * x := fun x => by field_simp; ring
    have i : 0 ≤ 1 / R := by positivity
    constructor
    · refine t1.trans ?_; rw [← e]; exact mul_le_mul_of_nonneg_left t.1 i
    · refine le_trans ?_ t2; rw [← e]; exact mul_le_mul_of_nonneg_left t.2 i
  have d : 0 ≤ l ^ (γ - 1) - r ^ (γ - 1) := sub_nonneg.2 (m hl (by linarith))
  have top : 2 * h * γ * (l ^ (γ - 1) - r ^ (γ - 1)) ≤ 2 * h * (l ^ (γ - 1) - r ^ (γ - 1)) := mul_le_mul_of_nonneg_right (by nlinarith) d
  refine le_trans ?_ top
  rw [abs_le]
  constructor <;> nlinarith [s.1, s.2, t'.1, t'.2]

/-- A fixed distance away the effect is of second order. -/
lemma fourWay_const (h0 : 0 ≤ γ) (h1 : γ < 1) {h R z : ℝ} (hh : 0 < h) (hR : 1 ≤ R) (small : R * h ≤ 1 / 32) (hz : 1 / 16 ≤ |z|) : |fourWay γ h R z| ≤ 2048 * R * h ^ 2 := by
  have l0 : (1:ℝ) / 32 ≤ |z| - R * h := by linarith
  have Rh : 0 < R * h := by positivity
  refine (fourWay_far h0 h1 hh hR (by linarith) le_rfl le_rfl).trans ?_
  set l := |z| - R * h with hl
  set r := |z| + R * h with hr
  have lr : r - l = 2 * (R * h) := by rw [hl, hr]; ring
  have l1 : 0 < l := by linarith
  have r1 : 1 / 16 ≤ r := by linarith
  have big : l ^ (γ - 1) ≤ 32 := by
    calc l ^ (γ - 1) ≤ (1 / 32 : ℝ) ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos (by norm_num) l0 (by linarith)
      _ ≤ (1 / 32 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 32 := by rw [Real.rpow_neg_one]; norm_num
  have low : l ^ (γ - 1) * (l / r) ≤ r ^ (γ - 1) := by
    have q0 : 0 < l / r := by positivity
    have q1 : l / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : l / r ≤ (l / r) ^ (1 - γ) := by
      calc l / r = (l / r) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge q0 q1 (by linarith)
    calc _ ≤ l ^ (γ - 1) * (l / r) ^ (1 - γ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = r ^ (γ - 1) := by
        rw [Real.div_rpow l1.le (by linarith), show γ - 1 = -(1 - γ) by ring, Real.rpow_neg l1.le, Real.rpow_neg (by linarith)]
        have := (Real.rpow_pos_of_pos l1 (1 - γ)).ne'
        field_simp
  have d : l ^ (γ - 1) - r ^ (γ - 1) ≤ 1024 * (R * h) := by
    have rn : r ≠ 0 := by linarith
    have e : l ^ (γ - 1) - l ^ (γ - 1) * (l / r) = l ^ (γ - 1) * ((r - l) / r) := by rw [sub_div r l r, div_self rn]; ring
    have f : (r - l) / r ≤ 32 * (R * h) := by rw [div_le_iff₀ (by linarith), lr]; nlinarith
    calc _ ≤ l ^ (γ - 1) * ((r - l) / r) := by rw [← e]; linarith
      _ ≤ 32 * (32 * (R * h)) := mul_le_mul big f (div_nonneg (by linarith) (by linarith)) (by norm_num)
      _ = _ := by ring
  calc _ ≤ 2 * h * (1024 * (R * h)) := mul_le_mul_of_nonneg_left d (by positivity)
    _ = _ := by ring

/-- The effect of the change on the pairs of its own group. -/
noncomputable def own (γ h R z : ℝ) : ℝ := fourWay γ h R (z - h) + fourWay γ h R (z + h) + (fourWay γ h R (z - R * h) + fourWay γ h R (z + R * h))

/-- **Positives below the negatives of their own group**: a loss of the order `h ^ γ`. -/
lemma own_self (h0 : 0 ≤ γ) (h1 : γ < 1) {h R : ℝ} (hh : 0 < h) (hR : 2 ≤ R) (far : 64 * R ^ (γ - 1) ≤ 1) : 2 ^ γ * h ^ γ ≤ -own γ h R 0 ∧ -own γ h R 0 ≤ 3 * (2 ^ γ * h ^ γ) := by
  have R0 : 0 < R := by linarith
  have e : own γ h R 0 = -(2 * (2 * h) ^ γ) + 2 / R * ((R * h + h) ^ γ + (R * h - h) ^ γ) - 2 * ((R * h + h) ^ γ - (R * h - h) ^ γ) + 2 / R * (2 * (R * h)) ^ γ := by
    have p1 : 0 < R * h - h := by nlinarith
    have p2 : 0 < R * h := by positivity
    unfold own fourWay
    rw [show (0:ℝ) - h - h = -(2 * h) by ring, show (0:ℝ) - h + h = 0 by ring, show (0:ℝ) + h - h = 0 by ring, show (0:ℝ) + h + h = 2 * h by ring,
      show (0:ℝ) - h - R * h = -(R * h + h) by ring, show (0:ℝ) - h + R * h = R * h - h by ring, show (0:ℝ) + h - R * h = -(R * h - h) by ring, show (0:ℝ) + h + R * h = R * h + h by ring,
      show (0:ℝ) - R * h - h = -(R * h + h) by ring, show (0:ℝ) - R * h + h = -(R * h - h) by ring, show (0:ℝ) + R * h - h = R * h - h by ring, show (0:ℝ) + R * h + h = R * h + h by ring,
      show (0:ℝ) - R * h - R * h = -(2 * (R * h)) by ring, show (0:ℝ) - R * h + R * h = 0 by ring, show (0:ℝ) + R * h - R * h = 0 by ring, show (0:ℝ) + R * h + R * h = 2 * (R * h) by ring]
    simp only [signPower_neg, signPower_zero]
    rw [signPower_pos (by positivity : 0 < 2 * h), signPower_pos (by positivity : 0 < R * h + h), signPower_pos p1, signPower_pos (by positivity : 0 < 2 * (R * h))]
    ring
  have hg : 0 < h ^ γ := Real.rpow_pos_of_pos hh γ
  have two : (1:ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) h0
  have Rg : R ^ γ = R * R ^ (γ - 1) := by rw [Real.rpow_sub_one R0.ne']; field_simp
  have Rm : 0 < R ^ (γ - 1) := Real.rpow_pos_of_pos R0 _
  have s2 : (2 * (R * h)) ^ γ ≤ 2 * (R * R ^ (γ - 1)) * h ^ γ := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow R0.le hh.le, Rg]
    have : (2:ℝ) ^ γ ≤ 2 := by calc (2:ℝ) ^ γ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
                                 _ = 2 := Real.rpow_one _
    calc _ ≤ 2 * (R * R ^ (γ - 1) * h ^ γ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have p1 : 0 < R * h - h := by nlinarith
  have m1 : (R * h + h) ^ γ ≤ (2 * (R * h)) ^ γ := Real.rpow_le_rpow (by positivity) (by nlinarith) h0
  have m2 : (R * h - h) ^ γ ≤ (2 * (R * h)) ^ γ := Real.rpow_le_rpow p1.le (by nlinarith) h0
  have m0 : 0 ≤ (R * h - h) ^ γ := Real.rpow_nonneg p1.le _
  have n0 : (R * h - h) ^ γ ≤ (R * h + h) ^ γ := Real.rpow_le_rpow p1.le (by linarith) h0
  have g1 : (R * h + h) ^ γ - (R * h - h) ^ γ ≤ 4 * R ^ (γ - 1) * h ^ γ := by
    have s := (power_slope h0 h1 p1 (show R * h - h ≤ R * h + h by linarith)).2
    have hb : (R * h - h) ^ (γ - 1) ≤ (R * h / 2) ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have hc : (R * h / 2) ^ (γ - 1) ≤ 2 * (R ^ (γ - 1) * h ^ (γ - 1)) := by
      rw [show R * h / 2 = R * h * (1 / 2) by ring, Real.mul_rpow (by positivity) (by norm_num), Real.mul_rpow R0.le hh.le]
      have : (1 / 2 : ℝ) ^ (γ - 1) ≤ 2 := by
        calc (1 / 2 : ℝ) ^ (γ - 1) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by rw [Real.rpow_neg_one]; norm_num
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ R ^ (γ - 1) * h ^ (γ - 1))
      linarith
    have hd : h ^ γ = h * h ^ (γ - 1) := by rw [Real.rpow_sub_one hh.ne']; field_simp
    have pos : 0 ≤ (R * h - h) ^ (γ - 1) := (Real.rpow_pos_of_pos p1 _).le
    calc _ ≤ (R * h + h - (R * h - h)) * (γ * (R * h - h) ^ (γ - 1)) := s
      _ ≤ (R * h + h - (R * h - h)) * (1 * (R * h - h) ^ (γ - 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1.le pos) (by linarith)
      _ = 2 * h * (R * h - h) ^ (γ - 1) := by ring
      _ ≤ 2 * h * (2 * (R ^ (γ - 1) * h ^ (γ - 1))) := mul_le_mul_of_nonneg_left (hb.trans hc) (by positivity)
      _ = _ := by rw [hd]; ring
  have q1 : 2 / R * ((R * h + h) ^ γ + (R * h - h) ^ γ) ≤ 8 * R ^ (γ - 1) * h ^ γ := by
    calc _ ≤ 2 / R * (2 * (R * R ^ (γ - 1)) * h ^ γ + 2 * (R * R ^ (γ - 1)) * h ^ γ) := mul_le_mul_of_nonneg_left (add_le_add (m1.trans s2) (m2.trans s2)) (by positivity)
      _ = _ := by field_simp; norm_num
  have q2 : 2 / R * (2 * (R * h)) ^ γ ≤ 4 * R ^ (γ - 1) * h ^ γ := by
    calc _ ≤ 2 / R * (2 * (R * R ^ (γ - 1)) * h ^ γ) := mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = _ := by field_simp; norm_num
  have q0 : 0 ≤ 2 / R * ((R * h + h) ^ γ + (R * h - h) ^ γ) := by positivity
  have q3 : 0 ≤ 2 / R * (2 * (R * h)) ^ γ := by positivity
  have small : R ^ (γ - 1) * h ^ γ ≤ 1 / 64 * (2 ^ γ * h ^ γ) := by nlinarith
  have D : (2 * h) ^ γ = 2 ^ γ * h ^ γ := Real.mul_rpow (by norm_num) hh.le
  rw [e, D]
  constructor <;> nlinarith

/-- **Sums over the other groups.** -/
lemma off_sum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {C : ℝ} (hC : ∀ N, ∑ n ∈ range N, f (n + 1) ≤ C) (N i : ℕ) (hi : i < N) :
    ∑ j ∈ (range N).erase i, f (if j < i then i - j else j - i) ≤ 2 * C := by
  have split : (range N).erase i = range i ∪ Ico (i + 1) N := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have dis : Disjoint (range i) (Ico (i + 1) N) := disjoint_left.2 fun j h1 h2 => by simp only [mem_range, mem_Ico] at h1 h2; omega
  rw [split, sum_union dis]
  have a : ∑ j ∈ range i, f (if j < i then i - j else j - i) ≤ C := by
    refine le_trans (le_of_eq ?_) (hC i)
    rw [← sum_range_reflect (fun n => f (n + 1)) i]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [if_pos hj]; congr 1; omega
  have b : ∑ j ∈ Ico (i + 1) N, f (if j < i then i - j else j - i) ≤ C := by
    refine le_trans (le_of_eq ?_) (hC (N - (i + 1)))
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [if_neg (by omega)]; congr 1; omega
  linarith

end BlendAudit
