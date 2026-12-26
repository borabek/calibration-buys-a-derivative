import BlendAudit.ErrorLaw

/-!
# Scores in a short interval, lower bound

Squeeze the scores of a hard family into an interval of length `r` around one half and exchange some of the labels. Every win is multiplied by the same number, so no blend changes its sign.
-/

open Finset

namespace BlendAudit

variable {ι S : Type*} [Fintype ι] [Fintype S] {γ : ℝ}

/-- Scores `1/2 + r (x - 1/2)`, and labels that are kept with probability `(1 + θ) / 2`. -/
noncomputable def Score.narrowed (M : Score ι S) (r θ : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) : Score ι S where
  x s := 1 / 2 + r * (M.x s - 1 / 2)
  pos g s := (1 + θ) / 2 * M.pos g s + (1 - θ) / 2 * M.neg g s
  neg g s := (1 + θ) / 2 * M.neg g s + (1 - θ) / 2 * M.pos g s
  x_nonneg s := by nlinarith [M.x_nonneg s]
  x_le_one s := by nlinarith [M.x_le_one s]
  pos_nonneg g s := add_nonneg (mul_nonneg (by linarith) (M.pos_nonneg g s)) (mul_nonneg (by linarith) (M.neg_nonneg g s))
  neg_nonneg g s := add_nonneg (mul_nonneg (by linarith) (M.neg_nonneg g s)) (mul_nonneg (by linarith) (M.pos_nonneg g s))
  mass g := (sum_congr rfl fun s _ => by ring).trans (M.mass g)

section narrowed
variable (M : Score ι S) (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) {r θ : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1)
include hM

lemma Score.narrowed_rate (g : ι) : ∑ s, (M.narrowed r θ r0.le r1 t0 t1).pos g s = 1 / 2 := by
  have a := M.mass g; rw [sum_add_distrib, hM] at a
  show ∑ s, ((1 + θ) / 2 * M.pos g s + (1 - θ) / 2 * M.neg g s) = 1 / 2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hM]
  have : ∑ s, M.neg g s = 1 / 2 := by linarith
  rw [this]; ring

omit hM in
lemma Score.narrowed_calErr (rt : r ≤ θ) (g : ι) : (M.narrowed r θ r0.le r1 t0 t1).calErr g ≤ θ * M.calErr g + (θ - r) / 2 := by
  calc _ ≤ ∑ s, (θ * |M.pos g s - M.x s * (M.pos g s + M.neg g s)| + (θ - r) / 2 * (M.pos g s + M.neg g s)) := sum_le_sum fun s _ => by
        have b := M.β_nonneg g s; unfold Score.β at b
        have e : (M.narrowed r θ r0.le r1 t0 t1).pos g s - (M.narrowed r θ r0.le r1 t0 t1).x s * ((M.narrowed r θ r0.le r1 t0 t1).pos g s + (M.narrowed r θ r0.le r1 t0 t1).neg g s)
            = θ * (M.pos g s - M.x s * (M.pos g s + M.neg g s)) + (θ - r) * ((M.x s - 1 / 2) * (M.pos g s + M.neg g s)) := by
          show (1 + θ) / 2 * M.pos g s + (1 - θ) / 2 * M.neg g s - (1 / 2 + r * (M.x s - 1 / 2)) * ((1 + θ) / 2 * M.pos g s + (1 - θ) / 2 * M.neg g s + ((1 + θ) / 2 * M.neg g s + (1 - θ) / 2 * M.pos g s)) = _
          ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg t0]) ?_)
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ θ - r), abs_mul, abs_of_nonneg b]
        have h : |M.x s - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [M.x_nonneg s, M.x_le_one s]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h b) (by linarith : 0 ≤ θ - r)
        linarith
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, M.mass, mul_one]; rfl

/-- Every win is multiplied by `r ^ γ θ`. -/
lemma Score.narrowed_gain {v : ι → ℝ} (hv : IsBlend v) : (M.narrowed r θ r0.le r1 t0 t1).gain γ v = r ^ γ * θ * M.gain γ v := by
  have e1 : M.prev v = 1 / 2 := by unfold Score.prev; simp only [hM]; rw [← sum_mul, hv.2, one_mul]
  have e2 : (M.narrowed r θ r0.le r1 t0 t1).prev v = 1 / 2 := by unfold Score.prev; simp only [M.narrowed_rate hM r0 r1 t0 t1]; rw [← sum_mul, hv.2, one_mul]
  set P := mix M.pos v with hP
  set N := mix M.neg v with hN
  have a : ∀ s, mix (M.narrowed r θ r0.le r1 t0 t1).pos v s = (1 + θ) / 2 * P s + (1 - θ) / 2 * N s := fun s => by
    simp only [hP, hN, mix, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by show v g * ((1 + θ) / 2 * M.pos g s + (1 - θ) / 2 * M.neg g s) = _; ring
  have b : ∀ s, mix (M.narrowed r θ r0.le r1 t0 t1).neg v s = (1 + θ) / 2 * N s + (1 - θ) / 2 * P s := fun s => by
    simp only [hP, hN, mix, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by show v g * ((1 + θ) / 2 * M.neg g s + (1 - θ) / 2 * M.pos g s) = _; ring
  let k : S → S → ℝ := fun s t => signPower γ (M.x s - M.x t)
  have c : ∀ s t, signPower γ ((M.narrowed r θ r0.le r1 t0 t1).x s - (M.narrowed r θ r0.le r1 t0 t1).x t) = r ^ γ * k s t := fun s t => by
    show signPower γ (1 / 2 + r * (M.x s - 1 / 2) - (1 / 2 + r * (M.x t - 1 / 2))) = _
    rw [← signPower_mul r0]; congr 1; ring
  have flip : ∀ s t, k s t = -k t s := fun s t => by simp only [k]; rw [← signPower_neg, neg_sub]
  have odd : ∀ f g : S → ℝ, ∑ s, ∑ t, f s * g t * k s t = -∑ s, ∑ t, g s * f t * k s t := fun f g => by
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun s _ => ?_
    rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by rw [flip]; ring
  have zero : ∀ f : S → ℝ, ∑ s, ∑ t, f s * f t * k s t = 0 := fun f => by linarith [odd f f]
  have num : ∑ s, ∑ t, mix (M.narrowed r θ r0.le r1 t0 t1).pos v s * mix (M.narrowed r θ r0.le r1 t0 t1).neg v t * signPower γ ((M.narrowed r θ r0.le r1 t0 t1).x s - (M.narrowed r θ r0.le r1 t0 t1).x t)
      = r ^ γ * θ * ∑ s, ∑ t, P s * N t * k s t := by
    have : ∀ s t, mix (M.narrowed r θ r0.le r1 t0 t1).pos v s * mix (M.narrowed r θ r0.le r1 t0 t1).neg v t * signPower γ ((M.narrowed r θ r0.le r1 t0 t1).x s - (M.narrowed r θ r0.le r1 t0 t1).x t)
        = r ^ γ * ((1 + θ) / 2) ^ 2 * (P s * N t * k s t) + r ^ γ * ((1 - θ) / 2) ^ 2 * (N s * P t * k s t) + r ^ γ * ((1 + θ) / 2 * ((1 - θ) / 2)) * (P s * P t * k s t) + r ^ γ * ((1 + θ) / 2 * ((1 - θ) / 2)) * (N s * N t * k s t) := fun s t => by
      rw [a, b, c]; ring
    simp only [this, sum_add_distrib, ← mul_sum]
    rw [zero P, zero N, odd N P]; ring
  unfold Score.gain; rw [num, e1, e2]; ring
end narrowed

/-- **Resolution, lower bound.** The scores lie in one interval of length `r`, and all outcome rates are one half. -/
theorem narrow_law_lower (g0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ r ε : ℝ, 0 < r → r ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), (∀ s, |A.x s - 1 / 2| ≤ r / 2 ∧ |B.x s - 1 / 2| ≤ r / 2) ∧ (∀ g, ∑ s, A.pos g s = 1 / 2 ∧ ∑ s, B.pos g s = 1 / 2) ∧
      (∀ g, A.calErr g ≤ ε ∧ B.calErr g ≤ ε) ∧ (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧
      ∃ w, IsBlend w ∧ c * (r ^ (1 + γ) * (k:ℝ) ^ (-(2 + γ)) + ε * r ^ γ * (k:ℝ) ^ (-(1 + γ))) ≤ B.gain γ w - A.gain γ w := by
  obtain ⟨c, c0, H⟩ := ranking_law_lower_error g0 h1
  refine ⟨c / 2, by positivity, fun k hk r ε r0 r1 ε0 ε1 => ?_⟩
  -- the error of the first family, and the share of the labels
  obtain ⟨δ, θ, δ0, δ1, t0, t1, rt, err, win⟩ : ∃ δ θ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ r ≤ θ ∧ θ * δ + (θ - r) / 2 ≤ ε ∧ ε / 2 ≤ θ * δ := by
    rcases le_total ε r with h | h
    · refine ⟨ε / r, r, by positivity, (div_le_one r0).2 h, r0.le, r1, le_rfl, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ r0.ne'] <;> linarith
    · exact ⟨1, (2 * ε + r) / 3, zero_le_one, le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨ι, S, i1, i2, A, B, same, rate, cal, no, w, hw, big⟩ := H k hk (1 / 2) δ (by norm_num) le_rfl δ0 δ1
  have hB : ∀ g, ∑ s, B.pos g s = 1 / 2 := fun g => by have := rate g; linarith [this.1, this.2]
  have hA : ∀ g, ∑ s, A.pos g s = 1 / 2 := fun g => (same g).trans (hB g)
  have near : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |1 / 2 + r * (x - 1 / 2) - 1 / 2| ≤ r / 2 := fun x a b => by
    rw [abs_le]; constructor <;> nlinarith
  have rg : 0 < r ^ γ := by positivity
  refine ⟨ι, S, i1, i2, A.narrowed r θ r0.le r1 t0 t1, B.narrowed r θ r0.le r1 t0 t1, fun s => ⟨near _ (A.x_nonneg s) (A.x_le_one s), near _ (B.x_nonneg s) (B.x_le_one s)⟩,
    fun g => ⟨A.narrowed_rate hA r0 r1 t0 t1 g, B.narrowed_rate hB r0 r1 t0 t1 g⟩, fun g => ⟨?_, ?_⟩, fun v hv hs => ?_, w, hw, ?_⟩
  · exact (A.narrowed_calErr r0 r1 t0 t1 rt g).trans ((add_le_add (mul_le_mul_of_nonneg_left (cal g).1 t0) le_rfl).trans err)
  · exact (B.narrowed_calErr r0 r1 t0 t1 rt g).trans ((add_le_add (mul_le_mul_of_nonneg_left (cal g).2 t0) le_rfl).trans err)
  · rw [A.narrowed_gain hA r0 r1 t0 t1 hv, B.narrowed_gain hB r0 r1 t0 t1 hv]
    exact mul_le_mul_of_nonneg_left (no v hv hs) (by positivity)
  · rw [A.narrowed_gain hA r0 r1 t0 t1 hw, B.narrowed_gain hB r0 r1 t0 t1 hw, ← mul_sub]
    have one : 1 ≤ max δ (1 / 2) ^ (γ - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_le δ1 (by norm_num)) (by linarith)
    set X := (k:ℝ) ^ (-(2 + γ)) with hX
    set Y := (k:ℝ) ^ (-(1 + γ)) with hY
    have X0 : 0 ≤ X := by positivity
    have Y0 : 0 ≤ Y := by positivity
    have e : r ^ (1 + γ) = r * r ^ γ := by rw [Real.rpow_add r0, Real.rpow_one]
    have a1 : r * X ≤ θ * X := mul_le_mul_of_nonneg_right rt X0
    have a2 : ε / 2 * Y ≤ θ * (δ * max δ (1 / 2) ^ (γ - 1) * Y) := by
      calc _ ≤ θ * δ * Y := mul_le_mul_of_nonneg_right win Y0
        _ ≤ θ * δ * Y * max δ (1 / 2) ^ (γ - 1) := le_mul_of_one_le_right (by positivity) one
        _ = _ := by ring
    have a3 : 0 ≤ r * X := by positivity
    calc _ = c * r ^ γ * (r * X / 2 + ε / 2 * Y) := by rw [e]; ring
      _ ≤ c * r ^ γ * (θ * X + θ * (δ * max δ (1 / 2) ^ (γ - 1) * Y)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = r ^ γ * θ * (c * (X + δ * max δ (1 / 2) ^ (γ - 1) * Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left big (by positivity)

end BlendAudit
