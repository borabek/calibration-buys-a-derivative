import BlendAudit.ErrorLower

/-!
# The lower bound at every outcome rate

Positives are kept with probability `r` and scores are multiplied by `r`. This multiplies the numerator of the gain by `r ^ (1 + γ)` and the calibration error by `r`.
-/

open Finset

namespace BlendAudit

variable {ι S : Type*} [Fintype ι] [Fintype S] {γ : ℝ}

/-- Multiply a score by `r` and turn a share `1 - r` of the positives into negatives. -/
def Score.thin (M : Score ι S) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Score ι S where
  x s := r * M.x s
  pos g s := r * M.pos g s
  neg g s := M.neg g s + (1 - r) * M.pos g s
  x_nonneg s := mul_nonneg h0 (M.x_nonneg s)
  x_le_one s := (mul_le_of_le_one_right h0 (M.x_le_one s)).trans h1
  pos_nonneg g s := mul_nonneg h0 (M.pos_nonneg g s)
  neg_nonneg g s := add_nonneg (M.neg_nonneg g s) (mul_nonneg (by linarith) (M.pos_nonneg g s))
  mass g := (sum_congr rfl fun s _ => by ring).trans (M.mass g)

lemma signPower_mul {r : ℝ} (hr : 0 < r) (t : ℝ) : signPower γ (r * t) = r ^ γ * signPower γ t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [signPower_of_neg h, signPower_of_neg (mul_neg_of_pos_of_neg hr h), show -(r * t) = r * -t by ring, Real.mul_rpow hr.le (by linarith)]; ring
  · subst h; simp [signPower_zero]
  · rw [signPower_pos h, signPower_pos (mul_pos hr h), Real.mul_rpow hr.le h.le]

lemma Score.thin_calErr (M : Score ι S) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (g : ι) : (M.thin r h0 h1).calErr g = r * M.calErr g := by
  unfold Score.calErr; rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  show |r * M.pos g s - r * M.x s * (r * M.pos g s + (M.neg g s + (1 - r) * M.pos g s))| = _
  rw [show r * M.pos g s - r * M.x s * (r * M.pos g s + (M.neg g s + (1 - r) * M.pos g s)) = r * (M.pos g s - M.x s * (M.pos g s + M.neg g s)) by ring, abs_mul, abs_of_nonneg h0]

/-- The gain after thinning to the outcome rate `p`. -/
lemma Score.thin_gain (M : Score ι S) (g0 : 0 ≤ γ) {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) {v : ι → ℝ} (hv : IsBlend v) :
    (M.thin (2 * p) (by linarith) (by linarith)).gain γ v = (2 * p) ^ (1 + γ) / (4 * (p * (1 - p))) * M.gain γ v := by
  have r0 : 0 < 2 * p := by linarith
  set N := M.thin (2 * p) (by linarith) (by linarith) with hN
  have e1 : M.prev v = 1 / 2 := by unfold Score.prev; simp only [hM]; rw [← sum_mul, hv.2, one_mul]
  have e2 : N.prev v = p := by
    have : ∀ g, ∑ s, N.pos g s = p := fun g => by show ∑ s, 2 * p * M.pos g s = p; rw [← mul_sum, hM]; ring
    unfold Score.prev; simp only [this]; rw [← sum_mul, hv.2, one_mul]
  have eβ : mix N.β v = mix M.β v := by
    funext s; exact sum_congr rfl fun g _ => by show v g * (2 * p * M.pos g s + (M.neg g s + (1 - 2 * p) * M.pos g s)) = v g * (M.pos g s + M.neg g s); ring
  have ee : ∀ s, mix N.err v s = 2 * p * mix M.err v s := fun s => by
    unfold mix; rw [mul_sum]
    exact sum_congr rfl fun g _ => by show v g * (2 * p * M.pos g s - 2 * p * M.x s * (2 * p * M.pos g s + (M.neg g s + (1 - 2 * p) * M.pos g s))) = 2 * p * (v g * (M.pos g s - M.x s * (M.pos g s + M.neg g s))); ring
  have pw : (2 * p) ^ (1 + γ) = 2 * p * (2 * p) ^ γ := by rw [Real.rpow_add r0, Real.rpow_one]
  have f : crossForm (N.far γ) (mix N.β v) (mix N.β v) = (2 * p) ^ (1 + γ) * crossForm (M.far γ) (mix M.β v) (mix M.β v) := by
    rw [eβ]; unfold crossForm; rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    have : N.far γ s t = (2 * p) ^ (1 + γ) * M.far γ s t := by
      show |2 * p * M.x s - 2 * p * M.x t| ^ (1 + γ) = _ * |M.x s - M.x t| ^ (1 + γ)
      rw [← mul_sub, abs_mul, abs_of_pos r0, Real.mul_rpow r0.le (abs_nonneg _)]
    rw [this]; ring
  have l : crossForm (N.lead γ) (mix N.err v) (mix N.β v) = (2 * p) ^ (1 + γ) * crossForm (M.lead γ) (mix M.err v) (mix M.β v) := by
    rw [eβ]; unfold crossForm; rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    have : N.lead γ s t = (2 * p) ^ γ * M.lead γ s t := by
      show signPower γ (2 * p * M.x s - 2 * p * M.x t) = _ * signPower γ (M.x s - M.x t)
      rw [← mul_sub, signPower_mul r0]
    rw [this, ee, pw]; ring
  unfold Score.gain
  rw [N.gain_num g0 v hv.1, M.gain_num g0 v hv.1, f, l, e1, e2]
  have : 1 - p ≠ 0 := by linarith
  field_simp; ring

/-- **The law for ranking metrics, lower bound with its dependence on the error and the outcome rate.** For `0 ≤ γ < 1` there is `c > 0` such that for every `k ≥ 1`, `ρ ∈ (0, 1/2]` and `ε ∈ [0, 1]` there are two scores with
outcome rates in `[ρ, 1 - ρ]` and calibration error at most `ε`, for which `B` wins on no blend of at most `k` groups, and wins by at least `c (k ^ (-(2 + γ)) + ε max (ε, ρ) ^ (γ - 1) k ^ (-(1 + γ)))` on some blend. -/
theorem ranking_law_lower_error (g0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ρ ε : ℝ, 0 < ρ → ρ ≤ 1 / 2 → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), (∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) ∧ (∀ g, ρ ≤ ∑ s, B.pos g s ∧ ∑ s, B.pos g s ≤ 1 - ρ) ∧ (∀ g, A.calErr g ≤ ε ∧ B.calErr g ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧ ∃ w, IsBlend w ∧ c * ((k:ℝ) ^ (-(2 + γ)) + ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) ≤ B.gain γ w - A.gain γ w := by
  obtain ⟨c₁, c10, H1⟩ := ranking_law_lower g0 h1
  obtain ⟨c₂, c20, k₀, k01, H2⟩ := error_half g0 h1
  have K0 : (0:ℝ) < k₀ := by exact_mod_cast k01
  set κ := (k₀:ℝ) ^ (-(1 + γ)) with hκ
  have κ0 : 0 < κ := by positivity
  set c₃ := c₂ * κ / 8 with hc3
  have c30 : 0 < c₃ := by positivity
  refine ⟨min c₁ c₃ / 2, by positivity, fun k hk ρ ε ρ0 ρ1 ε0 ε1 => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have m0 : 0 < max ε ρ := lt_of_lt_of_le ρ0 (le_max_right _ _)
  have T1 : 0 ≤ (k:ℝ) ^ (-(2 + γ)) := by positivity
  have T2 : 0 ≤ ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) := by positivity
  have mc : 0 < min c₁ c₃ := lt_min c10 c30
  rcases le_total (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) ((k:ℝ) ^ (-(2 + γ))) with big | big
  · obtain ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, win⟩ := H1 k hk
    refine ⟨ι, S, i1, i2, A, B, fun g => by rw [(rate g).1, (rate g).2], fun g => by rw [(rate g).2]; constructor <;> linarith, fun g => ⟨(cal g).1.le.trans ε0, (cal g).2.le.trans ε0⟩, no, w, hw, le_trans ?_ win⟩
    calc _ ≤ min c₁ c₃ / 2 * ((k:ℝ) ^ (-(2 + γ)) + (k:ℝ) ^ (-(2 + γ))) := by gcongr
      _ = min c₁ c₃ * (k:ℝ) ^ (-(2 + γ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) T1
  · have εp : 0 < ε := by
      rcases ε0.eq_or_lt with e | e
      · exfalso; rw [← e, zero_mul, zero_mul] at big
        have : 0 < (k:ℝ) ^ (-(2 + γ)) := by positivity
        linarith
      · exact e
    obtain ⟨p, hp⟩ : ∃ p, p = min (1 / 2) (max ε ρ) := ⟨_, rfl⟩
    have p0 : 0 < p := by rw [hp]; exact lt_min (by norm_num) m0
    have p1 : p ≤ 1 / 2 := by rw [hp]; exact min_le_left _ _
    have pρ : ρ ≤ p := by rw [hp]; exact le_min ρ1 (le_max_right _ _)
    have pε : ε ≤ 2 * p := by
      rw [hp]; rcases le_total (1 / 2) (max ε ρ) with a | a
      · rw [min_eq_left a]; linarith
      · rw [min_eq_right a]; linarith [le_max_left ε ρ]
    have r0 : 0 < 2 * p := by linarith
    obtain ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, win⟩ := H2 (max k k₀) (le_max_right _ _) (ε / (2 * p)) (by positivity) (by rw [div_le_one r0]; exact pε)
    have gA := fun v (hv : IsBlend v) => A.thin_gain g0 p0 p1 (fun g => (rate g).1) hv
    have gB := fun v (hv : IsBlend v) => B.thin_gain g0 p0 p1 (fun g => (rate g).2) hv
    have q0 : 0 < 1 - p := by linarith
    have f0 : 0 ≤ (2 * p) ^ (1 + γ) / (4 * (p * (1 - p))) := by positivity
    have rt : ∀ g, ∑ s, (B.thin (2 * p) (by linarith) (by linarith)).pos g s = p := fun g => by show ∑ s, 2 * p * B.pos g s = p; rw [← mul_sum, (rate g).2]; ring
    have rt' : ∀ g, ∑ s, (A.thin (2 * p) (by linarith) (by linarith)).pos g s = p := fun g => by show ∑ s, 2 * p * A.pos g s = p; rw [← mul_sum, (rate g).1]; ring
    have back : 2 * p * (ε / (2 * p)) = ε := by field_simp
    refine ⟨ι, S, i1, i2, A.thin (2 * p) (by linarith) (by linarith), B.thin (2 * p) (by linarith) (by linarith), fun g => by rw [rt, rt'], fun g => by rw [rt]; constructor <;> linarith,
      fun g => ⟨?_, ?_⟩, fun v hv hs => ?_, w, hw, ?_⟩
    · rw [A.thin_calErr, ← back]; exact mul_le_mul_of_nonneg_left (cal g).1 r0.le
    · rw [B.thin_calErr, ← back]; exact mul_le_mul_of_nonneg_left (cal g).2 r0.le
    · rw [gA v hv, gB v hv]; exact mul_le_mul_of_nonneg_left (no v hv (hs.trans (le_max_left _ _))) f0
    · rw [gA w hw, gB w hw, ← mul_sub]
      have big_k : κ * (k:ℝ) ^ (-(1 + γ)) ≤ ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ)) := by
        rw [hκ, ← Real.mul_rpow K0.le k0.le]
        have m1 : (0:ℝ) < ((max k k₀ : ℕ):ℝ) := lt_of_lt_of_le k0 (by exact_mod_cast le_max_left _ _)
        refine Real.rpow_le_rpow_of_nonpos m1 ?_ (by linarith)
        have : max k k₀ ≤ k₀ * k := max_le (Nat.le_mul_of_pos_left _ k01) (Nat.le_mul_of_pos_right _ hk)
        exact_mod_cast this
      have pow : max ε ρ ^ (γ - 1) ≤ 2 * (2 * p) ^ (γ - 1) := by
        have hm : 2 * p ≤ 2 * max ε ρ := by rw [hp]; linarith [min_le_right (1 / 2) (max ε ρ)]
        have a : (2 * max ε ρ) ^ (γ - 1) ≤ (2 * p) ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos r0 hm (by linarith)
        have b : (1:ℝ) / 2 ≤ 2 ^ (γ - 1) := by
          calc (1:ℝ) / 2 = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.mul_rpow (by norm_num) m0.le] at a
        have := mul_le_mul_of_nonneg_right b (Real.rpow_nonneg m0.le (γ - 1))
        linarith
      have fac : 1 / 2 * (2 * p) ^ (γ - 1) * (2 * p) ≤ (2 * p) ^ (1 + γ) / (4 * (p * (1 - p))) := by
        have e : (2 * p) ^ (1 + γ) = (2 * p) ^ (γ - 1) * (2 * p) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_add r0]; congr 1; push_cast; ring
        have q : 0 < 1 - p := by linarith
        rw [e, le_div_iff₀ (by positivity)]
        have z : 0 ≤ (2 * p) ^ (γ - 1) * p ^ 2 := by positivity
        nlinarith
      calc _ ≤ min c₁ c₃ / 2 * (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) + ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by gcongr
        _ = min c₁ c₃ * (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by ring
        _ ≤ c₃ * (ε * (2 * (2 * p) ^ (γ - 1)) * (k:ℝ) ^ (-(1 + γ))) := by gcongr; exact min_le_right _ _
        _ = 1 / 4 * (2 * p) ^ (γ - 1) * (c₂ * ε * (κ * (k:ℝ) ^ (-(1 + γ)))) := by rw [hc3]; ring
        _ ≤ 1 / 2 * (2 * p) ^ (γ - 1) * (c₂ * ε * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ))) := by gcongr; norm_num
        _ = 1 / 2 * (2 * p) ^ (γ - 1) * (2 * p) * (c₂ * (ε / (2 * p)) * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ))) := by field_simp
        _ ≤ (2 * p) ^ (1 + γ) / (4 * (p * (1 - p))) * (c₂ * (ε / (2 * p)) * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ))) := mul_le_mul_of_nonneg_right fac (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left win f0

end BlendAudit
