import BlendAudit.PrecisionCertificate

/-!
# People that the survey does not reach

A certificate speaks about the population behind the survey. If in every group the people that are missing add at most the share `ε` to the
positives and the share `ε` to the negatives, a bound `t` for the difference of two AUROCs becomes
`1 - (1 - t) / (1 + ε) ^ 2`, whatever the scores of the missing people are.
-/

open Finset

namespace BlendAudit

variable {K R q : ℕ}

lemma half_range (x y : Fin q) : 0 ≤ half x y ∧ half x y ≤ 1 := by
  unfold half; split_ifs <;> norm_num

/-- The numerator of the difference of the two scores. -/
lemma rank_gap (a b : Fin R → Fin q) (μ : Fin R × Bool → ℝ) : rankScore b μ - rankScore a μ =
    (∑ z, ∑ z', μ (z, true) * μ (z', false) * ((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) : ℝ)) /
      (positives μ * ∑ z, μ (z, false)) := by
  rw [rankScore, rankScore, ← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_sub_distrib]; exact sum_congr rfl fun z' _ => by ring

/-- **Missing people, one population.** -/
theorem rank_missing (a b : Fin R → Fin q) {μ κ : Fin R × Bool → ℝ} (h0 : ∀ v, 0 ≤ μ v) (k0 : ∀ v, 0 ≤ κ v)
    (p0 : 0 < positives μ) (n0 : 0 < ∑ z, μ (z, false)) {ε t : ℝ} (e0 : 0 ≤ ε) (t1 : t ≤ 1)
    (hp : positives κ ≤ ε * positives μ) (hn : ∑ z, κ (z, false) ≤ ε * ∑ z, μ (z, false))
    (h : rankScore b μ - rankScore a μ ≤ t) :
    rankScore b (fun v => μ v + κ v) - rankScore a (fun v => μ v + κ v) ≤ 1 - (1 - t) / (1 + ε) ^ 2 := by
  set P := positives μ with hP
  set N := ∑ z, μ (z, false) with hN
  let g : Fin R → Fin R → ℝ := fun z z' => (half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ)
  have g1 : ∀ z z', g z z' ≤ 1 := fun z z' => by
    have h1 : ((half (b z) (b z') : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (half_range (b z) (b z')).2
    have h2 : (0:ℝ) ≤ (half (a z) (a z') : ℚ) := by exact_mod_cast (half_range (a z) (a z')).1
    simp only [g]; linarith
  have ep : positives (fun v => μ v + κ v) = P + positives κ := by rw [hP, positives, positives, positives, ← sum_add_distrib]
  have en : ∑ z, (μ (z, false) + κ (z, false)) = N + ∑ z, κ (z, false) := by rw [hN, ← sum_add_distrib]
  have q0 : 0 ≤ positives κ := sum_nonneg fun z _ => k0 _
  have m0 : 0 ≤ ∑ z, κ (z, false) := sum_nonneg fun z _ => k0 _
  set P' := P + positives κ with hP'
  set N' := N + ∑ z, κ (z, false) with hN'
  have PN : 0 < P * N := mul_pos p0 n0
  have P'0 : 0 < P' := by linarith
  have N'0 : 0 < N' := by linarith
  rw [rank_gap, ep, en]
  rw [rank_gap, div_le_iff₀ PN] at h
  have full : ∀ ρ : Fin R × Bool → ℝ, ∑ z, ∑ z', ρ (z, true) * ρ (z', false) = positives ρ * ∑ z, ρ (z, false) := fun ρ => by
    rw [positives, sum_mul_sum]
  have num : ∑ z, ∑ z', (μ (z, true) + κ (z, true)) * (μ (z', false) + κ (z', false)) * g z z' ≤ t * (P * N) + (P' * N' - P * N) := by
    have one : ∀ z z', (μ (z, true) + κ (z, true)) * (μ (z', false) + κ (z', false)) * g z z' ≤
        μ (z, true) * μ (z', false) * g z z' + ((μ (z, true) + κ (z, true)) * (μ (z', false) + κ (z', false)) -
          μ (z, true) * μ (z', false)) := fun z z' => by
      have r : 0 ≤ (μ (z, true) + κ (z, true)) * (μ (z', false) + κ (z', false)) - μ (z, true) * μ (z', false) := by
        have := mul_nonneg (h0 (z, true)) (k0 (z', false))
        have := mul_nonneg (k0 (z, true)) (h0 (z', false))
        have := mul_nonneg (k0 (z, true)) (k0 (z', false))
        linarith
      have := mul_le_mul_of_nonneg_left (g1 z z') r
      linarith
    refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => one z z').trans ?_
    simp only [sum_add_distrib, sum_sub_distrib]
    have f1 : ∑ z, ∑ z', (μ (z, true) + κ (z, true)) * (μ (z', false) + κ (z', false)) = P' * N' := by
      rw [← ep, ← en]; exact full fun v => μ v + κ v
    have f2 := full μ
    rw [f1, f2]
    simp only [g] at h ⊢
    linarith
  rw [div_le_iff₀ (mul_pos P'0 N'0)]
  refine num.trans ?_
  have big : P' * N' ≤ (1 + ε) ^ 2 * (P * N) := by
    have h1 : P' ≤ (1 + ε) * P := by linarith
    have h2 : N' ≤ (1 + ε) * N := by linarith
    calc _ ≤ (1 + ε) * P * ((1 + ε) * N) := mul_le_mul h1 h2 N'0.le (by positivity)
      _ = _ := by ring
  have e1 : (0:ℝ) < (1 + ε) ^ 2 := by positivity
  have : (1 - t) / (1 + ε) ^ 2 * (P' * N') ≤ (1 - t) * (P * N) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ e1]
    have := mul_le_mul_of_nonneg_left big (sub_nonneg.mpr t1)
    linarith
  linarith

/-- **Missing people, every blend.** The shares are bounded in every group; the blend may be any. -/
theorem blend_missing (a b : Fin R → Fin q) {ν κ : Fin K → Fin R × Bool → ℝ} (h0 : ∀ g v, 0 ≤ ν g v) (k0 : ∀ g v, 0 ≤ κ g v)
    {ε t : ℝ} (e0 : 0 ≤ ε) (t1 : t ≤ 1) (hp : ∀ g, positives (κ g) ≤ ε * positives (ν g))
    (hn : ∀ g, ∑ z, κ g (z, false) ≤ ε * ∑ z, ν g (z, false))
    (h : ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) → 0 < ∑ z, mixOf ν w (z, false) →
      rankScore b (mixOf ν w) - rankScore a (mixOf ν w) ≤ t) {w : Fin K → ℝ} (w0 : ∀ g, 0 ≤ w g)
    (p0 : 0 < positives (mixOf ν w)) (n0 : 0 < ∑ z, mixOf ν w (z, false)) :
    rankScore b (mixOf (fun g v => ν g v + κ g v) w) - rankScore a (mixOf (fun g v => ν g v + κ g v) w) ≤
      1 - (1 - t) / (1 + ε) ^ 2 := by
  have split : mixOf (fun g v => ν g v + κ g v) w = fun v => mixOf ν w v + mixOf κ w v := by
    funext v; simp only [mixOf, mul_add, sum_add_distrib]
  have swap : ∀ (ρ : Fin K → Fin R × Bool → ℝ) (o : Bool), ∑ z, mixOf ρ w (z, o) = ∑ g, w g * ∑ z, ρ g (z, o) := fun ρ o => by
    simp only [mixOf, mul_sum]; exact sum_comm
  rw [split]
  refine rank_missing a b (fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (h0 g v))
    (fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (k0 g v)) p0 n0 e0 t1 ?_ ?_ (h w w0 p0 n0)
  · change ∑ z, mixOf κ w (z, true) ≤ ε * ∑ z, mixOf ν w (z, true)
    rw [swap κ true, swap ν true, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have := mul_le_mul_of_nonneg_left (hp g) (w0 g)
    simp only [positives] at this
    linarith
  · change ∑ z, mixOf κ w (z, false) ≤ ε * ∑ z, mixOf ν w (z, false)
    rw [swap κ false, swap ν false, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have := mul_le_mul_of_nonneg_left (hn g) (w0 g)
    linarith

end BlendAudit
