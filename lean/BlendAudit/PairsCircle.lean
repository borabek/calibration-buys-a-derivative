import BlendAudit.AnyRate
import BlendAudit.CellFrame

/-!
# Two groups

Two groups drawn independently from a blend `w` lie within `1 / 24` of it, up to a constant. Here the two draws depend on each other: a pair is less likely if the first Fourier coefficients of its groups point
the same way from their mean. The draws keep the mean `w`, and the bound falls to `1 / 24 - 1 / (12 π²)`. So if `B` wins by at most `D ≥ 0` on every pair, it wins by at most
`D + 1 / 12 - 1 / (6 π²) < D + 1 / 15` on every blend.
-/

open Finset MeasureTheory Real

namespace BlendAudit

/-- The two waves of the lowest frequency. -/
noncomputable def cosPart (f : ℝ → ℝ) : ℝ := itg fun t => f t * cos (2 * π * t)
noncomputable def sinPart (f : ℝ → ℝ) : ℝ := itg fun t => f t * sin (2 * π * t)

/-- The covariance of two functions without the part of the lowest frequency. -/
noncomputable def restForm (f g : ℝ → ℝ) : ℝ := itg (fun t => f t * g t) - itg f * itg g - 2 * (cosPart f * cosPart g + sinPart f * sinPart g)

lemma nice_cos : Nice fun t => cos (2 * π * t) := ⟨by fun_prop, 1, fun t => abs_cos_le_one _⟩
lemma nice_sin : Nice fun t => sin (2 * π * t) := ⟨by fun_prop, 1, fun t => abs_sin_le_one _⟩

section linear
variable {J : Type*} {s : Finset J} {φ : J → ℝ → ℝ} (nφ : ∀ j, Nice (φ j)) (a : J → ℝ)
include nφ

lemma itg_comb {g : ℝ → ℝ} (ng : Nice g) : itg (fun t => (∑ j ∈ s, a j * φ j t) * g t) = ∑ j ∈ s, a j * itg fun t => φ j t * g t := by
  have e : (fun t => (∑ j ∈ s, a j * φ j t) * g t) = fun t => ∑ j ∈ s, a j * (φ j t * g t) := by ext t; rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [e, itg_sum _ fun j _ => (Nice.const _).mul ((nφ j).mul ng)]
  exact sum_congr rfl fun j _ => itg_mul _ _

lemma itg_comb_one : itg (fun t => ∑ j ∈ s, a j * φ j t) = ∑ j ∈ s, a j * itg (φ j) := by
  have := itg_comb (s := s) nφ a (Nice.const 1); simpa using this

lemma rest_comb {g : ℝ → ℝ} (ng : Nice g) : restForm (fun t => ∑ j ∈ s, a j * φ j t) g = ∑ j ∈ s, a j * restForm (φ j) g := by
  unfold restForm cosPart sinPart
  rw [itg_comb nφ a ng, itg_comb nφ a nice_cos, itg_comb nφ a nice_sin, itg_comb_one nφ a]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  · congr 1; exact sum_congr rfl fun j _ => by ring
  · congr 1 <;> exact sum_congr rfl fun j _ => by ring
end linear

lemma rest_comm (f g : ℝ → ℝ) : restForm f g = restForm g f := by
  unfold restForm; rw [show (fun t => f t * g t) = fun t => g t * f t from funext fun t => mul_comm _ _]; ring

lemma restForm_sub {f g h : ℝ → ℝ} (nf : Nice f) (ng : Nice g) (nh : Nice h) : restForm (fun t => f t - g t) h = restForm f h - restForm g h := by
  have := rest_comb (s := univ) (φ := fun b : Bool => if b then f else g) (by intro b; cases b <;> simpa) (fun b => if b then 1 else -1) nh
  simpa [Fintype.sum_bool, sub_eq_add_neg] using this

lemma waves : itg (fun t => cos (2 * π * t)) = 0 ∧ itg (fun t => sin (2 * π * t)) = 0 ∧ itg (fun t => cos (2 * π * t) * cos (2 * π * t)) = 1 / 2 ∧
    itg (fun t => sin (2 * π * t) * sin (2 * π * t)) = 1 / 2 ∧ itg (fun t => cos (2 * π * t) * sin (2 * π * t)) = 0 := by
  have p : (2 * π) ≠ 0 := by positivity
  have ftc : ∀ (F f : ℝ → ℝ), Continuous f → (∀ t, HasDerivAt F (f t) t) → itg f = F 1 - F 0 := fun F f c h =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (c.intervalIntegrable _ _)
  have lin : ∀ t : ℝ, HasDerivAt (fun t => 2 * π * t) (2 * π) t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 * π)
  have dc : ∀ t, HasDerivAt (fun t => cos (2 * π * t)) (-sin (2 * π * t) * (2 * π)) t := fun t => (lin t).cos
  have ds : ∀ t, HasDerivAt (fun t => sin (2 * π * t)) (cos (2 * π * t) * (2 * π)) t := fun t => (lin t).sin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ftc (fun t => sin (2 * π * t) / (2 * π)) _ (by fun_prop) fun t => by convert (ds t).div_const (2 * π) using 1; field_simp]; simp
  · rw [ftc (fun t => -cos (2 * π * t) / (2 * π)) _ (by fun_prop) fun t => by convert (dc t).neg.div_const (2 * π) using 1; field_simp]; simp
  · rw [ftc (fun t => t / 2 + sin (2 * π * t) * cos (2 * π * t) / (2 * (2 * π))) _ (by fun_prop) fun t =>
      (((hasDerivAt_id' t).div_const 2).add (((ds t).mul (dc t)).div_const (2 * (2 * π)))).congr_deriv (by
        have h := sin_sq_add_cos_sq (2 * π * t)
        have e : (cos (2 * π * t) * (2 * π) * cos (2 * π * t) + sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))) / (2 * (2 * π)) = (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2) / 2 := by field_simp; ring
        rw [e]; linear_combination (-1 / 2 : ℝ) * h)]; simp
  · rw [ftc (fun t => t / 2 - sin (2 * π * t) * cos (2 * π * t) / (2 * (2 * π))) _ (by fun_prop) fun t =>
      (((hasDerivAt_id' t).div_const 2).sub (((ds t).mul (dc t)).div_const (2 * (2 * π)))).congr_deriv (by
        have h := sin_sq_add_cos_sq (2 * π * t)
        have e : (cos (2 * π * t) * (2 * π) * cos (2 * π * t) + sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))) / (2 * (2 * π)) = (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2) / 2 := by field_simp; ring
        rw [e]; linear_combination (-1 / 2 : ℝ) * h)]; simp
  · rw [ftc (fun t => sin (2 * π * t) ^ 2 / (2 * (2 * π))) _ (by fun_prop) fun t => by
      convert ((ds t).pow 2).div_const (2 * (2 * π)) using 1; field_simp; ring]; simp

/-- Bessel's inequality for the constant and the two waves. -/
lemma rest_nonneg {f : ℝ → ℝ} (nf : Nice f) : 0 ≤ restForm f f := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := waves
  set m := itg f; set a := cosPart f; set b := sinPart f
  have nc := nice_cos; have ns := nice_sin
  have ncc := nc.mul nc; have nss := ns.mul ns; have ncs := nc.mul ns
  have h : 0 ≤ itg fun t => (f t - (m + 2 * a * cos (2 * π * t) + 2 * b * sin (2 * π * t))) ^ 2 := itg_nonneg fun t => sq_nonneg _
  have e : (fun t => (f t - (m + 2 * a * cos (2 * π * t) + 2 * b * sin (2 * π * t))) ^ 2) = fun t => ((((((((f t * f t - 2 * m * f t) - 4 * a * (f t * cos (2 * π * t))) - 4 * b * (f t * sin (2 * π * t))) + m ^ 2)
      + 4 * a * m * cos (2 * π * t)) + 4 * b * m * sin (2 * π * t)) + 4 * a ^ 2 * (cos (2 * π * t) * cos (2 * π * t))) + 4 * b ^ 2 * (sin (2 * π * t) * sin (2 * π * t)))
      + 8 * a * b * (cos (2 * π * t) * sin (2 * π * t)) := by ext t; ring
  have k : ∀ c : ℝ, Nice fun _ => c := Nice.const
  have n1 := (nf.mul nf).sub ((k (2 * m)).mul nf); have n2 := n1.sub ((k (4 * a)).mul (nf.mul nc)); have n3 := n2.sub ((k (4 * b)).mul (nf.mul ns)); have n4 := n3.add (k (m ^ 2))
  have n5 := n4.add ((k (4 * a * m)).mul nc); have n6 := n5.add ((k (4 * b * m)).mul ns); have n7 := n6.add ((k (4 * a ^ 2)).mul ncc); have n8 := n7.add ((k (4 * b ^ 2)).mul nss)
  rw [e, itg_add n8 ((k _).mul ncs), itg_add n7 ((k _).mul nss), itg_add n6 ((k _).mul ncc), itg_add n5 ((k _).mul ns), itg_add n4 ((k _).mul nc), itg_add n3 (k _), itg_sub n2 ((k _).mul (nf.mul ns)),
    itg_sub n1 ((k _).mul (nf.mul nc)), itg_sub (nf.mul nf) ((k _).mul nf)] at h
  simp only [itg_mul, itg_const, w1, w2, w3, w4, w5] at h
  have ea : itg (fun t => f t * cos (2 * π * t)) = a := rfl
  have eb : itg (fun t => f t * sin (2 * π * t)) = b := rfl
  have em : itg (fun t => f t) = m := rfl
  rw [ea, eb, em] at h
  change 0 ≤ itg (fun t => f t * f t) - m * m - 2 * (a * a + b * b)
  nlinarith

/-- The mean over blends: the weighted sum of the form at the differences from the mean. -/
lemma rest_mean {J : Type*} [Fintype J] {φ : J → ℝ → ℝ} (nφ : ∀ j, Nice (φ j)) {a : J → ℝ} (a1 : ∑ j, a j = 1) {g : ℝ → ℝ} (ng : Nice g) :
    ∑ j, a j * restForm (fun t => φ j t - ∑ i, a i * φ i t) (fun t => φ j t - ∑ i, a i * φ i t) =
      ∑ j, a j * restForm (fun t => φ j t - g t) (fun t => φ j t - g t) - restForm (fun t => ∑ i, a i * φ i t - g t) (fun t => ∑ i, a i * φ i t - g t) := by
  set Φ : ℝ → ℝ := fun t => ∑ i, a i * φ i t with hΦ
  have nΦ : Nice Φ := Nice.sum _ fun i _ => (Nice.const _).mul (nφ i)
  have ex : ∀ {f h : ℝ → ℝ}, Nice f → Nice h → restForm (fun t => f t - h t) (fun t => f t - h t) = restForm f f - 2 * restForm f h + restForm h h := fun {f h} nf nh => by
    rw [restForm_sub nf nh (nf.sub nh), rest_comm f, rest_comm h, restForm_sub nf nh nf, restForm_sub nf nh nh, rest_comm h f]; ring
  have l : ∀ {h : ℝ → ℝ}, Nice h → ∑ j, a j * restForm (φ j) h = restForm Φ h := fun nh => (rest_comb nφ a nh).symm
  have s : ∀ {h : ℝ → ℝ}, Nice h → ∑ j, a j * restForm (fun t => φ j t - h t) (fun t => φ j t - h t) = ∑ j, a j * restForm (φ j) (φ j) - 2 * restForm Φ h + restForm h h := fun {h} nh => by
    have : ∀ j, a j * restForm (fun t => φ j t - h t) (fun t => φ j t - h t) = a j * restForm (φ j) (φ j) - 2 * (a j * restForm (φ j) h) + a j * restForm h h := fun j => by rw [ex (nφ j) nh]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, a1, one_mul, l nh]
  rw [s nΦ, s ng, ex nΦ ng]; ring

/-- The identity on the unit interval, zero elsewhere. -/
noncomputable def unitRamp (t : ℝ) : ℝ := if t ∈ Set.Icc (0:ℝ) 1 then t else 0

lemma nice_unitRamp : Nice unitRamp := by
  refine ⟨Measurable.ite measurableSet_Icc measurable_id measurable_const, 1, fun t => ?_⟩
  unfold unitRamp; split_ifs with h
  · rw [abs_of_nonneg h.1]; exact h.2
  · simp

lemma itg_ramp (f : ℝ → ℝ → ℝ) : itg (fun t => f (unitRamp t) t) = itg fun t => f t t :=
  intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le zero_le_one] at ht; simp only [unitRamp, if_pos ht]

lemma itg_step_mul {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {F f : ℝ → ℝ} (c : Continuous f) (h : ∀ t, HasDerivAt F (f t) t) : itg (fun t => step a t * f t) = F 1 - F a := by
  have m : ∀ p q : ℝ, 0 ≤ p → q ≤ 1 → p ≤ q → IntervalIntegrable (fun t => step a t * f t) volume p q := fun p q hp hq hpq =>
    ((Nice.step a).integrable.mul_continuousOn c.continuousOn).mono_set (by rw [Set.uIcc_of_le hpq, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hp hq)
  have z : ∫ t in (0:ℝ)..a, step a t * f t = 0 := by
    have : ∫ t in (0:ℝ)..a, step a t * f t = ∫ t in (0:ℝ)..a, (0:ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have ne : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
      filter_upwards [ne] with t ht h
      rw [Set.uIoc_of_le h0] at h
      simp only [step, if_neg (not_le.2 (lt_of_le_of_ne h.2 ht)), zero_mul]
    rw [this]; simp
  have o : ∫ t in a..1, step a t * f t = F 1 - F a := by
    have : ∫ t in a..1, step a t * f t = ∫ t in a..1, f t := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le h1] at ht; simp only [step, if_pos ht.1, one_mul]
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (c.intervalIntegrable _ _)]
  unfold itg
  rw [← intervalIntegral.integral_add_adjacent_intervals (m 0 a le_rfl h1 h0) (m a 1 h0 le_rfl h1), z, o, zero_add]

/-- The two waves of a step. -/
lemma step_waves {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : cosPart (step a) = -sin (2 * π * a) / (2 * π) ∧ sinPart (step a) = (cos (2 * π * a) - 1) / (2 * π) := by
  have p : (2 * π) ≠ 0 := by positivity
  have lin : ∀ t : ℝ, HasDerivAt (fun t => 2 * π * t) (2 * π) t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 * π)
  constructor
  · unfold cosPart
    rw [itg_step_mul h0 h1 (F := fun t => sin (2 * π * t) / (2 * π)) (by fun_prop) fun t => by convert (lin t).sin.div_const (2 * π) using 1; field_simp]; simp; ring
  · unfold sinPart
    rw [itg_step_mul h0 h1 (F := fun t => -cos (2 * π * t) / (2 * π)) (by fun_prop) fun t => by convert (lin t).cos.neg.div_const (2 * π) using 1; field_simp]; simp; ring

lemma ramp_waves : cosPart unitRamp = 0 ∧ sinPart unitRamp = -1 / (2 * π) := by
  have p : (2 * π) ≠ 0 := by positivity
  have lin : ∀ t : ℝ, HasDerivAt (fun t => 2 * π * t) (2 * π) t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 * π)
  have ftc : ∀ (F f : ℝ → ℝ), Continuous f → (∀ t, HasDerivAt F (f t) t) → itg f = F 1 - F 0 := fun F f c h =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (c.intervalIntegrable _ _)
  constructor
  · unfold cosPart
    rw [itg_ramp fun y t => y * cos (2 * π * t), ftc (fun t => t * (sin (2 * π * t) / (2 * π)) + cos (2 * π * t) / (2 * π) ^ 2) _ (by fun_prop) fun t =>
      (((hasDerivAt_id' t).mul ((lin t).sin.div_const (2 * π))).add ((lin t).cos.div_const ((2 * π) ^ 2))).congr_deriv (by field_simp; ring)]; simp
  · unfold sinPart
    rw [itg_ramp fun y t => y * sin (2 * π * t), ftc (fun t => t * (-cos (2 * π * t) / (2 * π)) + sin (2 * π * t) / (2 * π) ^ 2) _ (by fun_prop) fun t =>
      (((hasDerivAt_id' t).mul ((lin t).cos.neg.div_const (2 * π))).add ((lin t).sin.div_const ((2 * π) ^ 2))).congr_deriv (by simp only [Pi.neg_apply]; field_simp; ring)]; simp

/-- For a point the form at the difference from the uniform law does not depend on the place. -/
lemma rest_point {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : restForm (fun t => step a t - unitRamp t) (fun t => step a t - unitRamp t) = 1 / 12 - 1 / (2 * π ^ 2) := by
  have ns := Nice.step a; have nr := nice_unitRamp
  have sq' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := fun t => by convert (hasDerivAt_pow 2 t).div_const 2 using 1; simp
  have cu : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t * t) t := fun t => by convert (hasDerivAt_pow 3 t).div_const 3 using 1; simp; ring
  have r1 : itg unitRamp = 1 / 2 := by
    rw [show itg unitRamp = itg fun t => t from itg_ramp fun y _ => y]; unfold itg; rw [integral_id]; norm_num
  have r2 : itg (fun t => unitRamp t * unitRamp t) = 1 / 3 := by
    rw [itg_ramp fun y _ => y * y]; unfold itg; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cu t) ((by fun_prop : Continuous fun t : ℝ => t * t).intervalIntegrable _ _)]; norm_num
  have s1 : itg (step a) = 1 - a := integral_step h0 h1
  have s2 : itg (fun t => step a t * step a t) = 1 - a := by rw [show (fun t => step a t * step a t) = step a from funext fun t => by unfold step; split_ifs <;> simp]; exact s1
  have sr : itg (fun t => step a t * unitRamp t) = (1 - a ^ 2) / 2 := by
    rw [itg_ramp fun y t => step a t * y, itg_step_mul h0 h1 (F := fun t => t ^ 2 / 2) (f := fun t => t) continuous_id sq']; ring
  obtain ⟨c1, c2⟩ := step_waves h0 h1; obtain ⟨d1, d2⟩ := ramp_waves
  have p : (2 * π) ≠ 0 := by positivity
  rw [restForm_sub ns nr (ns.sub nr), rest_comm (step a), rest_comm unitRamp, restForm_sub ns nr ns, restForm_sub ns nr nr, rest_comm unitRamp (step a)]
  unfold restForm
  rw [r1, r2, s1, s2, sr, c1, c2, d1, d2]
  have t := sin_sq_add_cos_sq (2 * π * a)
  have e : (-sin (2 * π * a) / (2 * π)) * (-sin (2 * π * a) / (2 * π)) = (1 - cos (2 * π * a) ^ 2) / (2 * π) ^ 2 := by rw [← t]; field_simp; ring
  rw [e]; field_simp; ring

section draws
variable {ι : Type*} [Fintype ι]

/-- **Two dependent draws.** `R` is a covariance on the groups, and every group has a point `(a g, b g)` in a disc of radius `r`. Then some two groups have half the sum of the covariance `R` and twice the
covariance of the points below `ρ / 2 + 2 r² / 3`. Independent draws would give `ρ / 2 + r²`. -/
lemma two_draws {w : ι → ℝ} (hw : IsBlend w) {a b : ι → ℝ} {r ρ : ℝ} (r0 : 0 < r) (disc : ∀ g, a g ^ 2 + b g ^ 2 ≤ r ^ 2) {R : ι → ι → ℝ} (Rc : ∀ g h, R g h = R h g)
    (part : ∀ c : ι → ℝ, 0 ≤ ∑ g, ∑ h, w g * w h * (c g * c h * R g h)) (Rz : ∀ h, ∑ g, w g * R g h = 0) (diag : ∑ g, w g * R g g ≤ ρ) {u v : ι → ℝ} (hu : ∀ g, u g = a g - ∑ i, w i * a i)
    (hv : ∀ g, v g = b g - ∑ i, w i * b i) {K : ι → ι → ℝ} (hK : ∀ g h, K g h = R g h + 2 * (u g * u h + v g * v h)) :
    ∃ g h, w g ≠ 0 ∧ w h ≠ 0 ∧ (K g g + 2 * K g h + K h h) / 4 ≤ ρ / 2 + 2 / 3 * r ^ 2 := by
  set A := ∑ g, w g * a g with hA
  set C := ∑ g, w g * b g with hC
  have u0 : ∑ g, w g * u g = 0 := by simp only [hu, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, ← hA]; ring
  have v0 : ∑ g, w g * v g = 0 := by simp only [hv, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, ← hC]; ring
  obtain ⟨T, T0, T2⟩ : ∃ T : ℝ, 0 ≤ T ∧ T ^ 2 = A ^ 2 + C ^ 2 := ⟨√(A ^ 2 + C ^ 2), sqrt_nonneg _, sq_sqrt (by positivity)⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ g, w g * (u g ^ 2 + v g ^ 2) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ sum_nonneg fun g _ => mul_nonneg (hw.1 g) (by positivity)
  have pT : p ≤ r ^ 2 - T ^ 2 := by
    have e : p = ∑ g, w g * (a g ^ 2 + b g ^ 2) - T ^ 2 := by
      have : ∀ g, w g * (u g ^ 2 + v g ^ 2) = w g * (a g ^ 2 + b g ^ 2) - 2 * A * (w g * a g) - 2 * C * (w g * b g) + (A ^ 2 + C ^ 2) * w g := fun g => by rw [hu, hv]; ring
      rw [hp]; simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw.2, ← hA, ← hC]; rw [T2]; ring
    have := sum_le_sum fun g (_ : g ∈ univ) => mul_le_mul_of_nonneg_left (disc g) (hw.1 g)
    rw [← sum_mul, hw.2, one_mul] at this; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = r + T := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have m2 : 0 < m ^ 2 := by positivity
  have len : ∀ g, u g ^ 2 + v g ^ 2 ≤ m ^ 2 := fun g => by
    have cs : -(a g * A + b g * C) ≤ r * T := by
      refine le_of_abs_le (abs_le_of_sq_le_sq (?_) (by positivity))
      nlinarith [sq_nonneg (a g * C - b g * A), mul_le_mul_of_nonneg_right (disc g) (sq_nonneg T), T2]
    rw [hu, hv, hm]; nlinarith [disc g, T2]
  obtain ⟨d, hd⟩ : ∃ d : ι → ι → ℝ, ∀ g h, d g h = 1 - (u g * u h + v g * v h) / m ^ 2 := ⟨_, fun _ _ => rfl⟩
  have d0 : ∀ g h, 0 ≤ d g h := fun g h => by
    have : (u g * u h + v g * v h) / m ^ 2 ≤ 1 := by rw [div_le_one m2]; nlinarith [len g, len h, sq_nonneg (u g - u h), sq_nonneg (v g - v h)]
    rw [hd]; linarith
  have row : ∀ g, ∑ h, w h * d g h = 1 := fun g => by
    have : ∀ h, w h * d g h = w h - u g / m ^ 2 * (w h * u h) - v g / m ^ 2 * (w h * v h) := fun h => by rw [hd]; ring
    simp only [this, sum_sub_distrib, ← mul_sum, u0, v0, hw.2]; ring
  have dc : ∀ g h, d g h = d h g := fun g h => by rw [hd, hd]; ring
  have V : ∑ g, w g * K g g ≤ ρ + 2 * p := by
    have : ∑ g, w g * K g g = ∑ g, w g * R g g + 2 * p := by
      rw [hp, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by rw [hK]; ring
    linarith
  have K0 : ∀ h, ∑ g, w g * K g h = 0 := fun h => by
    have : ∀ g, w g * K g h = w g * R g h + 2 * u h * (w g * u g) + 2 * v h * (w g * v g) := fun g => by rw [hK]; ring
    simp only [this, sum_add_distrib, ← mul_sum, u0, v0, Rz]; ring
  have dep : p ^ 2 ≤ ∑ g, ∑ h, w g * w h * ((u g * u h + v g * v h) * K g h) := by
    obtain ⟨s1, h1⟩ : ∃ s, s = ∑ g, w g * u g ^ 2 := ⟨_, rfl⟩
    obtain ⟨s2, h2⟩ : ∃ s, s = ∑ g, w g * v g ^ 2 := ⟨_, rfl⟩
    obtain ⟨s3, h3⟩ : ∃ s, s = ∑ g, w g * (u g * v g) := ⟨_, rfl⟩
    have ps : p = s1 + s2 := by rw [hp, h1, h2, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
    have q1 : 2 * (s1 * s1) = ∑ g, ∑ h, 2 * ((w g * u g ^ 2) * (w h * u h ^ 2)) := by rw [h1, sum_mul_sum]; simp only [mul_sum]
    have q2 : 2 * (s2 * s2) = ∑ g, ∑ h, 2 * ((w g * v g ^ 2) * (w h * v h ^ 2)) := by rw [h2, sum_mul_sum]; simp only [mul_sum]
    have q3 : 4 * (s3 * s3) = ∑ g, ∑ h, 4 * ((w g * (u g * v g)) * (w h * (u h * v h))) := by rw [h3, sum_mul_sum]; simp only [mul_sum]
    have e : ∑ g, ∑ h, w g * w h * ((u g * u h + v g * v h) * K g h) =
        ∑ g, ∑ h, w g * w h * (u g * u h * R g h) + ∑ g, ∑ h, w g * w h * (v g * v h * R g h) + 2 * (s1 * s1) + 2 * (s2 * s2) + 4 * (s3 * s3) := by
      rw [q1, q2, q3]; simp only [← sum_add_distrib]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [hK]; ring
    rw [e, ps]; nlinarith [part u, part v, sq_nonneg (s1 - s2), sq_nonneg s3]
  have cov : ∑ g, ∑ h, w g * w h * (d g h * K g h) ≤ -(p ^ 2 / m ^ 2) := by
    have z : ∑ g, ∑ h, w g * w h * K g h = 0 := by
      rw [sum_comm]; refine sum_eq_zero fun h _ => ?_
      calc _ = w h * ∑ g, w g * K g h := by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
        _ = 0 := by rw [K0, mul_zero]
    have e : ∑ g, ∑ h, w g * w h * (d g h * K g h) = ∑ g, ∑ h, w g * w h * K g h - (∑ g, ∑ h, w g * w h * ((u g * u h + v g * v h) * K g h)) / m ^ 2 := by
      simp only [sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [hd]; ring
    rw [e, z, zero_sub]; exact neg_le_neg (div_le_div_of_nonneg_right dep m2.le)
  have num : 2 * p - p ^ 2 / m ^ 2 ≤ 4 / 3 * r ^ 2 := by
    have T1 : T ≤ r := (sq_le_sq₀ T0 r0.le).1 (by linarith)
    have P : p ≤ (r - T) * m := by rw [hm]; linarith
    have P2 : (r - T) * m ≤ m ^ 2 := by rw [hm]; nlinarith
    have h1 : 0 ≤ ((r - T) * m - p) * (2 * m ^ 2 - p - (r - T) * m) := mul_nonneg (sub_nonneg.2 P) (by linarith)
    have h2 : 4 / 3 * r ^ 2 * m ^ 2 + (((r - T) * m) ^ 2 - 2 * ((r - T) * m) * m ^ 2) = m ^ 2 * (1 / 3 * (r - 3 * T) ^ 2) := by rw [hm]; ring
    have h3 : 0 ≤ m ^ 2 * (1 / 3 * (r - 3 * T) ^ 2) := by positivity
    have : 2 * p - 4 / 3 * r ^ 2 ≤ p ^ 2 / m ^ 2 := by rw [le_div_iff₀ m2]; linarith
    linarith
  obtain ⟨cost, hcost⟩ : ∃ c : ι → ι → ℝ, ∀ g h, c g h = (K g g + 2 * K g h + K h h) / 4 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Bd, hB⟩ : ∃ B, B = ρ / 2 + 2 / 3 * r ^ 2 := ⟨_, rfl⟩
  have total : ∑ g, ∑ h, w g * w h * d g h * cost g h ≤ Bd := by
    have e1 : ∑ g, ∑ h, w g * w h * d g h * K g g = ∑ g, w g * K g g := sum_congr rfl fun g _ => by
      calc _ = w g * K g g * ∑ h, w h * d g h := by rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
        _ = _ := by rw [row, mul_one]
    have e2 : ∑ g, ∑ h, w g * w h * d g h * K h h = ∑ g, w g * K g g := by
      rw [sum_comm, ← e1]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [dc]; ring
    have e : ∑ g, ∑ h, w g * w h * d g h * cost g h = (∑ g, ∑ h, w g * w h * d g h * K g g + 2 * ∑ g, ∑ h, w g * w h * (d g h * K g h) + ∑ g, ∑ h, w g * w h * d g h * K h h) / 4 := by
      simp only [mul_sum, ← sum_add_distrib, sum_div]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [hcost]; ring
    rw [e, e1, e2, hB]; linarith
  have mass : ∑ g, ∑ h, w g * w h * d g h = 1 := by
    rw [← hw.2]; exact sum_congr rfl fun g _ => by
      calc _ = w g * ∑ h, w h * d g h := by rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
        _ = _ := by rw [row, mul_one]
  by_contra no; push Not at no
  simp only [← hcost, ← hB] at no
  have nn : ∀ g h, 0 ≤ w g * w h * d g h * (cost g h - Bd) := fun g h => by
    by_cases hg : w g = 0
    · simp [hg]
    by_cases hh : w h = 0
    · simp [hh]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw.1 g) (hw.1 h)) (d0 g h)) (sub_nonneg.2 (no g h hg hh).le)
  have s : ∑ g, ∑ h, w g * w h * d g h * (cost g h - Bd) ≤ 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; rw [mass]; linarith
  have s0 := le_antisymm s (sum_nonneg fun g _ => sum_nonneg fun h _ => nn g h)
  have z : ∀ g h, w g * w h * d g h * (cost g h - Bd) = 0 := fun g h =>
    (sum_eq_zero_iff_of_nonneg fun h _ => nn g h).1 ((sum_eq_zero_iff_of_nonneg fun g _ => sum_nonneg fun h _ => nn g h).1 s0 g (mem_univ g)) h (mem_univ h)
  have all : ∀ g h, w g * w h * d g h = 0 := fun g h => by
    by_cases hg : w g = 0
    · simp [hg]
    by_cases hh : w h = 0
    · simp [hh]
    exact (mul_eq_zero.1 (z g h)).resolve_right (sub_pos.2 (no g h hg hh)).ne'
  simp only [all, sum_const_zero] at mass; exact zero_ne_one mass
end draws

section pairs
variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]

omit [Fintype ι] [DecidableEq ι] in
lemma jensen_sq {β : S → ℝ} (b0 : ∀ s, 0 ≤ β s) (b1 : ∑ s, β s = 1) (f : S → ℝ) : (∑ s, β s * f s) ^ 2 ≤ ∑ s, β s * f s ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ s, β s * f s := ⟨_, rfl⟩
  have h : 0 ≤ ∑ s, β s * (f s - y) ^ 2 := sum_nonneg fun s _ => mul_nonneg (b0 s) (sq_nonneg _)
  have e : ∑ s, β s * (f s - y) ^ 2 = ∑ s, β s * f s ^ 2 - 2 * y * ∑ s, β s * f s + y ^ 2 * ∑ s, β s := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [e, b1, ← hy] at h; rw [← hy]; nlinarith

/-- The two waves of a law on the unit interval, with the point `(a, b)` in a disc of radius `1 / (2 π)`. -/
lemma law_waves (x : S → ℝ) (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {β : S → ℝ} (b0 : ∀ s, 0 ≤ β s) (b1 : ∑ s, β s = 1) :
    cosPart (upto x β) ^ 2 + (sinPart (upto x β) + 1 / (2 * π)) ^ 2 ≤ (1 / (2 * π)) ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / (2 * π) := ⟨_, rfl⟩
  have c : cosPart (upto x β) = ∑ s, β s * (-sin (2 * π * x s) * r) := by
    unfold cosPart; change itg (fun t => (∑ s, β s * step (x s) t) * _) = _
    rw [itg_comb (fun s => Nice.step (x s)) β nice_cos]
    exact sum_congr rfl fun s _ => by rw [show itg _ = _ from (step_waves (hx s).1 (hx s).2).1, hr]; ring
  have d : sinPart (upto x β) + r = ∑ s, β s * (cos (2 * π * x s) * r) := by
    unfold sinPart; change itg (fun t => (∑ s, β s * step (x s) t) * _) + _ = _
    rw [itg_comb (fun s => Nice.step (x s)) β nice_sin]
    have : ∑ s, β s * itg (fun t => step (x s) t * sin (2 * π * t)) = ∑ s, (β s * (cos (2 * π * x s) * r) - β s * r) :=
      sum_congr rfl fun s _ => by rw [show itg _ = _ from (step_waves (hx s).1 (hx s).2).2, hr]; ring
    rw [this, sum_sub_distrib, ← sum_mul, b1, one_mul]; ring
  rw [← hr, c, d]
  calc _ ≤ ∑ s, β s * (-sin (2 * π * x s) * r) ^ 2 + ∑ s, β s * (cos (2 * π * x s) * r) ^ 2 := add_le_add (jensen_sq b0 b1 _) (jensen_sq b0 b1 _)
    _ = ∑ s, β s * r ^ 2 := by rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by linear_combination β s * r ^ 2 * sin_sq_add_cos_sq (2 * π * x s)
    _ = r ^ 2 := by rw [← sum_mul, b1, one_mul]

/-- No law is further from the uniform law than a point, also without the lowest frequency. -/
lemma rest_law (x : S → ℝ) (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {β : S → ℝ} (b0 : ∀ s, 0 ≤ β s) (b1 : ∑ s, β s = 1) :
    restForm (fun t => upto x β t - unitRamp t) (fun t => upto x β t - unitRamp t) ≤ 1 / 12 - 1 / (2 * π ^ 2) := by
  have e := rest_mean (fun s => Nice.step (x s)) b1 nice_unitRamp
  have n : 0 ≤ ∑ s, β s * restForm (fun t => step (x s) t - ∑ i, β i * step (x i) t) (fun t => step (x s) t - ∑ i, β i * step (x i) t) :=
    sum_nonneg fun s _ => mul_nonneg (b0 s) (rest_nonneg ((Nice.step _).sub (nice_upto x β)))
  have c : ∑ s, β s * restForm (fun t => step (x s) t - unitRamp t) (fun t => step (x s) t - unitRamp t) = 1 / 12 - 1 / (2 * π ^ 2) := by
    rw [sum_congr rfl fun s _ => by rw [rest_point (hx s).1 (hx s).2], ← sum_mul, b1, one_mul]
  rw [e, c] at n
  change restForm (fun t => ∑ i, β i * step (x i) t - unitRamp t) (fun t => ∑ i, β i * step (x i) t - unitRamp t) ≤ _; linarith

/-- **Two groups.** Every blend `w` has two groups with a blend of equal parts within `1 / 24 - 1 / (12 π²)`, up to a constant. -/
theorem circle_two (x : S → ℝ) (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (β : ι → S → ℝ) (b0 : ∀ g s, 0 ≤ β g s) (b1 : ∀ g, ∑ s, β g s = 1) {w : ι → ℝ} (hw : IsBlend w) :
    ∃ g h, w g ≠ 0 ∧ w h ≠ 0 ∧ lawVar x (mix β fun i => (if i = g then 1 / 2 else 0) + if i = h then 1 / 2 else 0) (mix β w) ≤ 1 / 24 - 1 / (12 * π ^ 2) := by
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ → ℝ, ∀ g, F g = upto x (β g) := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun t => ∑ g, w g * F g t := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ι → ℝ → ℝ, ∀ g, X g = fun t => F g t - W t := ⟨_, fun _ => rfl⟩
  have nF : ∀ g, Nice (F g) := fun g => by rw [hF]; exact nice_upto _ _
  have nW : Nice W := by rw [hW]; exact Nice.sum _ fun g _ => (Nice.const _).mul (nF g)
  have nX : ∀ g, Nice (X g) := fun g => by rw [hX]; exact (nF g).sub nW
  have r0 : 0 < 1 / (2 * π) := by positivity
  have cW : cosPart W = ∑ g, w g * cosPart (F g) := by rw [hW]; unfold cosPart; rw [itg_comb nF w nice_cos]
  have sW : sinPart W = ∑ g, w g * sinPart (F g) := by rw [hW]; unfold sinPart; rw [itg_comb nF w nice_sin]
  have cX : ∀ g, cosPart (X g) = cosPart (F g) - ∑ i, w i * cosPart (F i) := fun g => by
    rw [← cW, hX]; unfold cosPart; simp only [sub_mul]; rw [itg_sub ((nF g).mul nice_cos) (nW.mul nice_cos)]
  have sX : ∀ g, sinPart (X g) = (sinPart (F g) + 1 / (2 * π)) - ∑ i, w i * (sinPart (F i) + 1 / (2 * π)) := fun g => by
    have : ∑ i, w i * (sinPart (F i) + 1 / (2 * π)) = sinPart W + 1 / (2 * π) := by rw [sW]; simp only [mul_add, sum_add_distrib, ← sum_mul, hw.2, one_mul]
    rw [this, hX]; unfold sinPart; simp only [sub_mul]; rw [itg_sub ((nF g).mul nice_sin) (nW.mul nice_sin)]; ring
  have part : ∀ c : ι → ℝ, 0 ≤ ∑ g, ∑ h, w g * w h * (c g * c h * restForm (X g) (X h)) := fun c => by
    have ns : Nice fun t => ∑ g, w g * c g * X g t := Nice.sum _ fun g _ => (Nice.const _).mul (nX g)
    have n := rest_nonneg ns
    rw [rest_comb nX (fun g => w g * c g) ns] at n
    refine n.trans (le_of_eq (sum_congr rfl fun g _ => ?_))
    rw [rest_comm, rest_comb nX (fun g => w g * c g) (nX g), mul_sum]; exact sum_congr rfl fun h _ => by rw [rest_comm]; ring
  have Rz : ∀ h, ∑ g, w g * restForm (X g) (X h) = 0 := fun h => by
    rw [← rest_comb nX w (nX h)]
    have : (fun t => ∑ g, w g * X g t) = fun _ => 0 := funext fun t => by simp only [hX, mul_sub, sum_sub_distrib, ← sum_mul, hw.2]; simp [hW]
    rw [this]; simp [restForm, cosPart, sinPart, itg]
  have diag : ∑ g, w g * restForm (X g) (X g) ≤ 1 / 12 - 1 / (2 * π ^ 2) := by
    have e := rest_mean nF hw.2 nice_unitRamp
    have n : 0 ≤ restForm (fun t => ∑ i, w i * F i t - unitRamp t) (fun t => ∑ i, w i * F i t - unitRamp t) := by have := rest_nonneg (nW.sub nice_unitRamp); rw [hW] at this; exact this
    have s : ∑ g, w g * restForm (fun t => F g t - unitRamp t) (fun t => F g t - unitRamp t) ≤ ∑ g, w g * (1 / 12 - 1 / (2 * π ^ 2)) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by rw [hF]; exact rest_law x hx (b0 g) (b1 g)) (hw.1 g)
    rw [← sum_mul, hw.2, one_mul] at s
    simp only [hX, hW]; linarith
  obtain ⟨g, h, hg, hh, H⟩ := two_draws hw r0 (a := fun g => cosPart (F g)) (b := fun g => sinPart (F g) + 1 / (2 * π)) (fun g => by simp only [hF]; exact law_waves x hx (b0 g) (b1 g))
    (R := fun g h => restForm (X g) (X h)) (fun g h => rest_comm _ _) part Rz diag (u := fun g => cosPart (X g)) (v := fun g => sinPart (X g)) cX sX
    (K := fun g h => itg (fun t => X g t * X h t) - itg (X g) * itg (X h)) fun g h => by simp only [restForm]; ring
  refine ⟨g, h, hg, hh, le_trans (le_of_eq ?_) (H.trans (le_of_eq ?_))⟩
  swap
  · field_simp; ring
  have dif : ∀ t, upto x (mix β fun i => (if i = g then 1 / 2 else 0) + if i = h then 1 / 2 else 0) t - upto x (mix β w) t = 1 / 2 * X g t + 1 / 2 * X h t := fun t => by
    rw [upto_mix, upto_mix]; simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hX, hW, hF]; ring
  have e1 : itg (fun t => 1 / 2 * X g t + 1 / 2 * X h t) = 1 / 2 * itg (X g) + 1 / 2 * itg (X h) := by
    rw [itg_add ((Nice.const _).mul (nX g)) ((Nice.const _).mul (nX h)), itg_mul, itg_mul]
  have e2 : itg (fun t => (1 / 2 * X g t + 1 / 2 * X h t) ^ 2) = 1 / 4 * itg (fun t => X g t * X g t) + 1 / 2 * itg (fun t => X g t * X h t) + 1 / 4 * itg (fun t => X h t * X h t) := by
    have : (fun t => (1 / 2 * X g t + 1 / 2 * X h t) ^ 2) = fun t => (1 / 4 * (X g t * X g t) + 1 / 2 * (X g t * X h t)) + 1 / 4 * (X h t * X h t) := funext fun t => by ring
    have n1 := (nX g).mul (nX g); have n2 := (nX g).mul (nX h); have n3 := (nX h).mul (nX h)
    rw [this, itg_add (((Nice.const _).mul n1).add ((Nice.const _).mul n2)) ((Nice.const _).mul n3), itg_add ((Nice.const _).mul n1) ((Nice.const _).mul n2), itg_mul, itg_mul, itg_mul]
  unfold lawVar; simp only [dif]
  change itg _ - itg _ ^ 2 = _
  rw [e1, e2]; ring
end pairs

/-- **What pairs miss.** If `B` wins by at most `D ≥ 0` on every blend of at most two groups, it wins by at most `D + 1 / 12 - 1 / (6 π²)` on every blend, at all outcome rates. -/
theorem hidden_win_pairs {ι S T : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype T] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (r0 : ∀ g, 0 < ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s < 1) {D : ℝ} (hD : 0 ≤ D) (few : ∀ v, IsBlend v → (supp v).card ≤ 2 → B.auroc v - A.auroc v ≤ D) {w : ι → ℝ} (hw : IsBlend w) :
    B.auroc w - A.auroc w ≤ D + (1 / 12 - 1 / (6 * π ^ 2)) := by
  refine (circle_reduction A B hAB r0 r1 hD (Q := 1 / 24 - 1 / (12 * π ^ 2)) (fun x β hx b0 b1 w hw => ?_) few hw).trans (le_of_eq (by field_simp; ring))
  obtain ⟨g, h, hg, hh, H⟩ := circle_two x hx β b0 b1 hw
  refine ⟨_, ⟨fun i => by positivity, ?_⟩, ?_, fun i hi => ?_, H⟩
  · simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
  · refine (card_le_card (t := {g, h}) fun i hi => ?_).trans card_le_two
    by_contra no
    simp only [mem_insert, mem_singleton, not_or] at no
    simp [supp, no.1, no.2] at hi
  · have a : i ≠ g := fun e => hg (e ▸ hi); have b : i ≠ h := fun e => hh (e ▸ hi)
    simp [a, b]

/-- The same with a round number: less than `1 / 15`. -/
theorem hidden_win_pairs_fifteenth {ι S T : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype T] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (r0 : ∀ g, 0 < ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s < 1) {D : ℝ} (hD : 0 ≤ D) (few : ∀ v, IsBlend v → (supp v).card ≤ 2 → B.auroc v - A.auroc v ≤ D) {w : ι → ℝ} (hw : IsBlend w) :
    B.auroc w - A.auroc w < D + 1 / 15 := by
  refine (hidden_win_pairs A B hAB r0 r1 hD few hw).trans_lt ?_
  have : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have : 1 / (6 * π ^ 2) > 1 / 60 := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

end BlendAudit
