import BlendAudit.TwoOrders

/-!
# From the spread to a number of groups, with a constant

Draw `k` groups from the best blend. The mean squared distance is the spread divided by `k`. So some blend of `k` groups loses at most `s² / (2 ρ (1 - ρ) k)`.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- One choice after the other: the squares add up at most to `k` times their mean. -/
lemma sample_square {w : ι → ℝ} (hw : IsBlend w) {x : ι → ℝ → ℝ} (nx : ∀ g, Nice (x g)) (zero : ∀ t, ∑ g, w g * x g t = 0) (k : ℕ) :
    ∃ τ : Fin k → ι, (∀ i, w (τ i) ≠ 0) ∧ ∫ t in (0:ℝ)..1, (∑ i, x (τ i) t) ^ 2 ≤ k * ∑ g, w g * ∫ t in (0:ℝ)..1, x g t ^ 2 := by
  classical
  set V := ∑ g, w g * ∫ t in (0:ℝ)..1, x g t ^ 2 with hV
  have sq : ∀ {f : ℝ → ℝ}, Nice f → Nice fun t => f t ^ 2 := fun {f} hf => by
    have := hf.mul hf; simp only [pow_two]; exact this
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨τ, h0, h1⟩ := ih
    have nS : Nice fun t => ∑ i, x (τ i) t := Nice.sum _ fun i _ => nx _
    set Y : ℝ → ℝ := fun t => ∑ i, x (τ i) t with hY
    have each : ∀ g, ∫ t in (0:ℝ)..1, (x g t + Y t) ^ 2 = (∫ t in (0:ℝ)..1, Y t ^ 2) + 2 * (∫ t in (0:ℝ)..1, x g t * Y t) + ∫ t in (0:ℝ)..1, x g t ^ 2 := fun g => by
      have e : ∀ t, (x g t + Y t) ^ 2 = (Y t ^ 2 + 2 * (x g t * Y t)) + x g t ^ 2 := fun t => by ring
      simp only [e]
      rw [intervalIntegral.integral_add ((sq nS).add ((Nice.const 2).mul ((nx g).mul nS))).integrable (sq (nx g)).integrable, intervalIntegral.integral_add (sq nS).integrable ((Nice.const 2).mul ((nx g).mul nS)).integrable, intervalIntegral.integral_const_mul]
    have cross : ∑ g, w g * ∫ t in (0:ℝ)..1, x g t * Y t = 0 := by
      have a : ∀ g, w g * ∫ t in (0:ℝ)..1, x g t * Y t = ∫ t in (0:ℝ)..1, w g * (x g t * Y t) := fun g => (intervalIntegral.integral_const_mul _ _).symm
      simp only [a]
      rw [← intervalIntegral.integral_finsetSum fun g _ => ((Nice.const (w g)).mul ((nx g).mul nS)).integrable]
      have b : ∀ t, ∑ g, w g * (x g t * Y t) = 0 := fun t => by
        have : ∑ g, w g * (x g t * Y t) = (∑ g, w g * x g t) * Y t := by rw [sum_mul]; exact sum_congr rfl fun g _ => by ring
        rw [this, zero, zero_mul]
      simp only [b]; simp
    have mean : ∑ g, w g * ∫ t in (0:ℝ)..1, (x g t + Y t) ^ 2 = (∫ t in (0:ℝ)..1, Y t ^ 2) + V := by
      have : ∀ g, w g * ∫ t in (0:ℝ)..1, (x g t + Y t) ^ 2 = w g * (∫ t in (0:ℝ)..1, Y t ^ 2) + 2 * (w g * ∫ t in (0:ℝ)..1, x g t * Y t) + w g * ∫ t in (0:ℝ)..1, x g t ^ 2 := fun g => by rw [each]; ring
      simp only [this, sum_add_distrib, ← sum_mul, ← mul_sum, hw.2, cross]; ring
    obtain ⟨g, hg, le⟩ : ∃ g, w g ≠ 0 ∧ ∫ t in (0:ℝ)..1, (x g t + Y t) ^ 2 ≤ (∫ t in (0:ℝ)..1, Y t ^ 2) + V := by
      by_contra hc
      push Not at hc
      obtain ⟨g₀, h₀⟩ : ∃ g, w g ≠ 0 := by
        by_contra h; push Not at h; have := hw.2; simp [h] at this
      set b := (∫ t in (0:ℝ)..1, Y t ^ 2) + V
      have : ∑ g, w g * b < ∑ g, w g * ∫ t in (0:ℝ)..1, (x g t + Y t) ^ 2 := sum_lt_sum (fun g _ => by
        by_cases h : w g = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hc g h).le (hw.1 g)) ⟨g₀, mem_univ _, mul_lt_mul_of_pos_left (hc g₀ h₀) (lt_of_le_of_ne (hw.1 g₀) (Ne.symm h₀))⟩
      rw [← sum_mul, hw.2, one_mul] at this
      linarith
    refine ⟨Fin.cons g τ, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hg
      · simpa using h0 j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast
      linarith

/-- **The spread and a number of groups.** Let `w` maximise the win and let all outcome rates lie in `[ρ, 1 - ρ]`. For every `k ≥ 1` some blend of at most `k` groups loses at most `s² / (2 ρ (1 - ρ) k)`, where `s²` is the spread of the laws of `B` on `w`. -/
theorem spread_number (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ : ℝ} (ρ0 : 0 < ρ) (rate : ∀ g, ρ ≤ ∑ s, B.pos g s ∧ ∑ s, B.pos g s ≤ 1 - ρ) {w : ι → ℝ} (hw : IsBlend w)
    (H : ∀ v, IsBlend v → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (B.auroc w - A.auroc w) - (B.auroc v - A.auroc v) ≤ lawSpread B.x B.toScore.β w / (2 * (ρ * (1 - ρ)) * k) := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let F : ι → ℝ → ℝ := fun g => upto B.x (B.toScore.β g)
  have nw : Nice fun t => ∑ g, w g * F g t := Nice.sum _ fun g _ => (Nice.const _).mul (nice_upto _ _)
  obtain ⟨τ, τw, hτ⟩ := sample_square hw (x := fun g t => F g t - ∑ h, w h * F h t) (fun g => (nice_upto _ _).sub nw) (fun t => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul, sub_self]) k
  have hv := ofList_blend (by omega : 0 < k) τ
  have zero : ∀ g, (∀ i, τ i ≠ g) → ofList τ g = 0 := fun g hg => by
    have : (univ.filter fun i => τ i = g) = ∅ := filter_eq_empty_iff.2 fun i _ => hg i
    simp [ofList, this]
  have hc : (supp (ofList τ)).card ≤ k := by
    refine (card_le_card fun g hg => ?_).trans ((card_image_le (s := univ) (f := τ)).trans (by simp))
    by_contra h
    exact (mem_filter.1 hg).2 (zero g fun i hi => h (mem_image.2 ⟨i, mem_univ _, hi⟩))
  have hs : ∀ g, w g = 0 → ofList τ g = 0 := fun g hg => zero g fun i hi => τw i (by rw [hi, hg])
  have near : lawDist B.x (mix B.toScore.β (ofList τ)) (mix B.toScore.β w) ≤ lawSpread B.x B.toScore.β w / k := by
    have e : lawDist B.x (mix B.toScore.β (ofList τ)) (mix B.toScore.β w) = (∫ t in (0:ℝ)..1, (∑ i, (F (τ i) t - ∑ h, w h * F h t)) ^ 2) / (k:ℝ) ^ 2 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [upto_mix]
      rw [ofList_sum τ fun g => upto B.x (B.toScore.β g) t]
      simp only [F, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have s : ∑ g, w g * ∫ t in (0:ℝ)..1, (F g t - ∑ h, w h * F h t) ^ 2 = lawSpread B.x B.toScore.β w := by
      unfold lawSpread lawDist
      refine sum_congr rfl fun g _ => ?_
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [upto_mix, F, pow_two]
    rw [s] at hτ
    rw [e, div_le_div_iff₀ (by positivity) k0]
    nlinarith [mul_le_mul_of_nonneg_right hτ k0.le]
  generalize ofList τ = v at hv hc hs near
  refine ⟨v, hv, hc, ?_⟩
  have rt : ∀ u, IsBlend u → ρ ≤ B.prev u ∧ B.prev u ≤ 1 - ρ := fun u hu => by
    constructor
    · calc ρ = ∑ g, u g * ρ := by rw [← sum_mul, hu.2, one_mul]
        _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (rate g).1 (hu.1 g)
    · calc B.prev u ≤ ∑ g, u g * (1 - ρ) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (rate g).2 (hu.1 g)
        _ = _ := by rw [← sum_mul, hu.2, one_mul]
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have rv := rt v hv; have rw' := rt w hw
  have w0 : 0 < B.prev w := by linarith
  have w1 : B.prev w < 1 := by linarith
  have id := quantisation_identity A B hAB hw w0 w1 (fun v hv _ _ => H v hv) hv hs (by linarith) (by linarith)
  have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  have low : -(1 / 2) ≤ B.auroc w - A.auroc w := by
    have we := win_energy A B hw (hprev w) rfl w0 w1
    have eA := energy_le_prod A hw; rw [hprev] at eA
    have eB := (energy_le_rate B hw).1
    have P : 0 < B.prev w * (1 - B.prev w) := mul_pos w0 (sub_pos.2 w1)
    rw [we, le_div_iff₀ (by linarith)]; linarith
  set t := B.auroc w - A.auroc w
  set L := t - (B.auroc v - A.auroc v)
  set d := lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w)
  have up : 2 * (B.prev v * (1 - B.prev v)) * L ≤ d := by
    rw [id]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * t) (sq_nonneg (B.prev v - B.prev w))]
  have L0 : 0 ≤ L := sub_nonneg.2 (H v hv)
  have r1 : 0 < 1 - ρ := by linarith
  have P : ρ * (1 - ρ) ≤ B.prev v * (1 - B.prev v) := by nlinarith [mul_nonneg (sub_nonneg.2 rv.1) (sub_nonneg.2 rv.2)]
  have main : 2 * (ρ * (1 - ρ)) * L ≤ lawSpread B.x B.toScore.β w / k := by nlinarith [mul_le_mul_of_nonneg_right P L0]
  have c0 : 0 < 2 * (ρ * (1 - ρ)) := by have := mul_pos ρ0 r1; linarith
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ k0] at main
  linarith

/-- **The loss is at most twice the squared distance**, also if `B` never wins. Let `w` be a best blend with outcome rate `1 / 2`. Any other outcome rate is moved to `1 / 2` by the tilt (`at_maximiser`). -/
theorem loss_twice_distance (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {w : ι → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2)
    (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w) {v : ι → ℝ} (hv : IsBlend v) (hs : ∀ g, w g = 0 → v g = 0) (v0 : 0 < B.prev v) (v1 : B.prev v < 1) :
    (B.auroc w - A.auroc w) - (B.auroc v - A.auroc v) ≤ 2 * lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have id := quantisation_identity A B hAB hw (by rw [half]; norm_num) (by rw [half]; norm_num) H hv hs v0 v1
  have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  have low : -(1 / 2) ≤ B.auroc v - A.auroc v := by
    have we := win_energy A B hv (hprev v) rfl v0 v1
    have eA := energy_le_prod A hv; rw [hprev] at eA
    have eB := (energy_le_rate B hv).1
    have P : 0 < B.prev v * (1 - B.prev v) := mul_pos v0 (sub_pos.2 v1)
    rw [we, le_div_iff₀ (by linarith)]; linarith
  rw [half] at id dA
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * (B.auroc v - A.auroc v)) (sq_nonneg (B.prev v - 1 / 2))]

end BlendAudit
