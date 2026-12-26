import BlendAudit.AuditNumber

/-!
# Balancing a family by small doses

Group `q` carries its own law with a small dose `t q`. The doses can be chosen so that a blend with equal effective weights is critical.
Then the energy at any other blend is lower by exactly the quadratic form of the difference of the effective weights.
-/

open Finset

namespace BlendAudit

lemma balance {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → ι → ℝ) (sym : ∀ q r, R q r = R r q) (u : ι → ℝ) {g U b e₀ : ℝ} (hg : 0 < g) (e0 : 0 < e₀)
    (lo : ∀ q, g ≤ u q) (hi : ∀ q, u q ≤ U) (hR : ∀ q r, |R q r| ≤ b) (h1 : 2 * e₀ * b ≤ g) (h2 : e₀ * (2 * U + g) ≤ g) :
    ∃ t w : ι → ℝ, (∀ q, 0 < t q ∧ t q ≤ 1) ∧ IsBlend w ∧ (∀ q, w q * t q = e₀ / Fintype.card ι) ∧
      ∑ q, w q * t q * u q + (∑ q, ∑ r, (w q * t q) * (w r * t r) * R q r) / 2 ≥ 0 ∧
      ∀ v : ι → ℝ, ∑ q, v q = 1 → 2 * ∑ q, v q * t q * u q + ∑ q, ∑ r, (v q * t q) * (v r * t r) * R q r =
        2 * ∑ q, w q * t q * u q + ∑ q, ∑ r, (w q * t q) * (w r * t r) * R q r +
          ∑ q, ∑ r, (v q * t q - e₀ / Fintype.card ι) * (v r * t r - e₀ / Fintype.card ι) * R q r := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set e := e₀ / n with he
  have ep : 0 < e := by positivity
  let G : ι → ℝ := fun q => 2 * u q + 2 * e * ∑ r, R q r
  have small : ∀ q, |2 * e * ∑ r, R q r| ≤ g := fun q => by
    have : |∑ r, R q r| ≤ n * b := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hR q r).trans_eq (by simp [hn]))
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 * e * (n * b) := by gcongr
      _ = 2 * e₀ * b := by rw [he]; field_simp
      _ ≤ g := h1
  have G1 : ∀ q, g ≤ G q := fun q => by have := (abs_le.1 (small q)).1; have := lo q; simp only [G]; linarith
  have G2 : ∀ q, G q ≤ 2 * U + g := fun q => by have := (abs_le.1 (small q)).2; have := hi q; simp only [G]; linarith
  have Gp : ∀ q, 0 < G q := fun q => hg.trans_le (G1 q)
  set T := ∑ q, G q with hT
  have T0 : 0 < T := sum_pos (fun q _ => Gp q) univ_nonempty
  have T2 : T ≤ n * (2 * U + g) := (sum_le_sum fun q _ => G2 q).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  let t : ι → ℝ := fun q => e * T / G q
  let w : ι → ℝ := fun q => G q / T
  have wt : ∀ q, w q * t q = e := fun q => by have := (Gp q).ne'; have := T0.ne'; simp only [w, t]; field_simp
  have tG : ∀ q, t q * G q = e * T := fun q => div_mul_cancel₀ _ (Gp q).ne'
  refine ⟨t, w, fun q => ⟨div_pos (by positivity) (Gp q), ?_⟩, ⟨fun q => (div_pos (Gp q) T0).le, by simp only [w]; rw [← sum_div, div_self T0.ne']⟩, wt, ?_, fun v hv => ?_⟩
  · simp only [t]; rw [div_le_one (Gp q)]
    calc e * T ≤ e * (n * (2 * U + g)) := by gcongr
      _ = e₀ * (2 * U + g) := by rw [he]; field_simp
      _ ≤ _ := h2.trans (G1 q)
  · simp only [wt]
    have : ∑ q, e * u q + (∑ q, ∑ r, e * e * R q r) / 2 = ∑ q, e / 2 * (G q - e * ∑ r, R q r) := by
      rw [sum_div, ← sum_add_distrib]; refine sum_congr rfl fun q _ => ?_
      rw [← mul_sum]; simp only [G]; ring
    rw [this]
    refine sum_nonneg fun q _ => mul_nonneg (by positivity) ?_
    have := (abs_le.1 (small q)).1; have := lo q; simp only [G]; linarith
  · simp only [wt]
    let δ : ι → ℝ := fun q => v q * t q - e
    have vt : ∀ q, v q * t q = δ q + e := fun q => by simp only [δ]; ring
    have crit : ∑ q, δ q * G q = 0 := by
      have a : ∑ q, δ q * G q = ∑ q, v q * (t q * G q) - e * ∑ q, G q := by rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by simp only [δ]; ring
      rw [a]; simp only [tG]; rw [← sum_mul, hv]; ring
    have crit2 : 2 * ∑ q, δ q * u q + 2 * e * ∑ q, ∑ r, δ q * R q r = 0 := by
      rw [← crit, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun q _ => by rw [← mul_sum]; simp only [G]; ring
    have flip : ∑ q, ∑ r, δ r * R q r = ∑ q, ∑ r, δ q * R q r := by rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by rw [sym]
    have ex : ∑ q, ∑ r, (δ q + e) * (δ r + e) * R q r = ∑ q, ∑ r, δ q * δ r * R q r + e * ∑ q, ∑ r, δ q * R q r + e * ∑ q, ∑ r, δ r * R q r + ∑ q, ∑ r, e * e * R q r := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
    have li : ∑ q, (δ q + e) * u q = ∑ q, δ q * u q + ∑ q, e * u q := by rw [← sum_add_distrib]; exact sum_congr rfl fun q _ => by ring
    change 2 * ∑ q, v q * t q * u q + ∑ q, ∑ r, (v q * t q) * (v r * t r) * R q r = 2 * ∑ q, e * u q + ∑ q, ∑ r, e * e * R q r + ∑ q, ∑ r, δ q * δ r * R q r
    simp only [vt]; rw [ex, li, flip]; linarith

end BlendAudit
