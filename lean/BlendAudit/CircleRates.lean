import BlendAudit.CircleWin

/-!
# Ordered groups at any outcome rate

The blends that come from the shifts have mean `w`. So a linear function of the blend can be added at no cost, and `w` need not be a maximiser. This gives a bound for stochastically ordered groups
at every outcome rate. If the groups are ordered by likelihood ratio, the change of the outcome rate keeps the order, and the bound is `D + 1 / (6 k²)` at every outcome rate.
-/

open Finset MeasureTheory

namespace BlendAudit

section general
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The energy around `w`, with a linear term that is written as a sum over the groups. -/
lemma energy_expand (x : S → ℝ) (f : ι → S → ℝ) (v w : ι → ℝ) :
    energy x (mix f v) = energy x (mix f w) + ∑ g, (v g - w g) * (∫ t in (0:ℝ)..1, upto x (f g) t * (1 - 2 * upto x (mix f w) t)) - lawDist x (mix f v) (mix f w) := by
  have nw := nice_upto x (mix f w)
  have nd := (nice_upto x (mix f v)).sub nw
  have nh : Nice fun t => 1 - 2 * upto x (mix f w) t := (Nice.const 1).sub ((Nice.const 2).mul nw)
  have e : ∑ g, (v g - w g) * (∫ t in (0:ℝ)..1, upto x (f g) t * (1 - 2 * upto x (mix f w) t)) =
      ∫ t in (0:ℝ)..1, (upto x (mix f v) t - upto x (mix f w) t) * (1 - 2 * upto x (mix f w) t) := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun g _ => ((Nice.const (v g - w g)).mul ((nice_upto x (f g)).mul nh)).integrable]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [upto_mix x f v, upto_mix x f w, ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun g _ => by ring
  rw [e, energy, energy, lawDist, ← intervalIntegral.integral_add (nice_energy x (mix f w)).integrable (nd.mul nh).integrable,
    ← intervalIntegral.integral_sub ((nice_energy x (mix f w)).add (nd.mul nh)).integrable (nd.mul nd).integrable]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- What `B` lacks, around any blend `w`. -/
lemma lack_expand (A : Model ι S) (B : Model ι T) (D : ℝ) (w : ι → ℝ) : ∃ L : ι → ℝ, ∀ v, lack A B D v = lack A B D w + ∑ g, (v g - w g) * L g +
    lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - lawDist A.x (mix A.toScore.β v) (mix A.toScore.β w) - 2 * D * (B.prev v - B.prev w) ^ 2 := by
  refine ⟨fun g => 2 * D * (1 - 2 * B.prev w) * (∑ s, B.pos g s) - (∫ t in (0:ℝ)..1, upto B.toScore.x (B.toScore.β g) t * (1 - 2 * upto B.toScore.x (mix B.toScore.β w) t)) +
    ∫ t in (0:ℝ)..1, upto A.toScore.x (A.toScore.β g) t * (1 - 2 * upto A.toScore.x (mix A.toScore.β w) t), fun v => ?_⟩
  have p : B.prev v - B.prev w = ∑ g, (v g - w g) * ∑ s, B.pos g s := by simp only [Model.prev, ← sum_sub_distrib, sub_mul]
  have s : ∀ (c : ℝ) (a b d : ι → ℝ), ∑ g, (v g - w g) * (c * a g - b g + d g) = c * ∑ g, (v g - w g) * a g - ∑ g, (v g - w g) * b g + ∑ g, (v g - w g) * d g := fun c a b d => by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
  rw [s, ← p, lack, lack, energy_expand B.toScore.x B.toScore.β v w, energy_expand A.toScore.x A.toScore.β v w]
  change _ = _ + lawDist B.toScore.x _ _ - lawDist A.toScore.x _ _ - _
  ring

/-- The distance up to any constant is at least the distance minus the square of the difference of the rates. -/
lemma dist_near (B : Model ι T) {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w) (c : ℝ) :
    lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - (B.prev v - B.prev w) ^ 2 ≤ ∫ t in (0:ℝ)..1, (upto B.x (mix B.toScore.β v) t - upto B.x (mix B.toScore.β w) t - c) ^ 2 := by
  have nv := nice_upto B.toScore.x (mix B.toScore.β v); have nw := nice_upto B.toScore.x (mix B.toScore.β w)
  have nd := nv.sub nw
  have mean : ∫ t in (0:ℝ)..1, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) = B.prev w - B.prev v := by
    rw [intervalIntegral.integral_sub nv.integrable nw.integrable, mean_upto B hv, mean_upto B hw]; ring
  have ex : ∫ t in (0:ℝ)..1, (upto B.x (mix B.toScore.β v) t - upto B.x (mix B.toScore.β w) t - c) ^ 2 =
      lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - 2 * c * (B.prev w - B.prev v) + c ^ 2 := by
    have : ∀ t, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t - c) ^ 2 =
        ((upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) * (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) -
          2 * c * (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t)) + c ^ 2 := fun t => by ring
    show ∫ t in (0:ℝ)..1, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t - c) ^ 2 = _
    simp only [this]
    rw [intervalIntegral.integral_add (((nd.mul nd).sub ((Nice.const _).mul nd)).integrable) (Nice.const _).integrable,
      intervalIntegral.integral_sub (nd.mul nd).integrable ((Nice.const _).mul nd).integrable, intervalIntegral.integral_const_mul, mean]
    simp [lawDist]; rfl
  rw [ex]; nlinarith [sq_nonneg (c - (B.prev w - B.prev v))]

/-- If `B` wins by at most `D` on `v`, it lacks nothing negative there, also at the rates zero and one. -/
lemma lack_nonneg_at (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {D : ℝ} {v : ι → ℝ} (hv : IsBlend v)
    (Hv : 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) : 0 ≤ lack A B D v := by
  have hprev : A.prev v = B.prev v := sum_congr rfl fun g _ => by rw [hAB g]
  have r0 : 0 ≤ B.prev v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (B.rate_nonneg g)
  have r1 : B.prev v ≤ 1 := by
    rw [← sub_nonneg, B.one_sub_prev hv]
    exact sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sum_nonneg fun s _ => B.neg_nonneg g s)
  obtain ⟨a0, a1, a2⟩ := energy_le_rate A hv
  obtain ⟨b0, b1, b2⟩ := energy_le_rate B hv
  rw [hprev] at a1 a2
  rcases r0.eq_or_lt with z | p0
  · rw [lack, ← z]; rw [← z] at a1 b1; linarith
  rcases r1.eq_or_lt with o | p1
  · rw [lack, o]; rw [o] at a2 b2; linarith
  rw [lack_eq A B hAB D hv p0 p1]
  exact mul_nonneg (by have := mul_pos p0 (sub_pos.2 p1); linarith) (sub_nonneg.2 (Hv p0 p1))

end general

variable {N : ℕ} {S T : Type*} [Fintype S] [Fintype T]

/-- **Groups in cyclic order, any outcome rate of the blend.** No maximiser is needed. With `p` the outcome rate of `w` the bound is `D + 1 / (24 k² p (1 - p))`. -/
theorem circle_order_rate (A : Model (Fin (N + 1)) S) (B : Model (Fin (N + 1)) T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (z : Fin (N + 1) → ℝ)
    (down : ∀ (i : Fin N) t, upto B.x (B.toScore.β i.succ) t + z i.succ ≤ upto B.x (B.toScore.β i.castSucc) t + z i.castSucc)
    (close : ∀ t, upto B.x (B.toScore.β 0) t + z 0 ≤ upto B.x (B.toScore.β (Fin.last N)) t + z (Fin.last N) + 1)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D) (few : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    {w : Fin (N + 1) → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) :
    B.auroc w - A.auroc w ≤ D + 1 / (24 * k ^ 2 * (B.prev w * (1 - B.prev w))) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨L, hL⟩ := lack_expand A B D w
  obtain ⟨v, c, hv, hc, -, hE⟩ := circle_quantise_along B.x B.toScore.β z down close hw hk L
  have low := lack_nonneg_at A B hAB hv (few v hv hc)
  rw [hL v, lack_eq A B hAB D hw h0 h1] at low
  have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  have dB := dist_near B hv hw c
  have P : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (sub_pos.2 h1)
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have main : 2 * (B.prev w * (1 - B.prev w)) * (B.auroc w - A.auroc w - D) ≤ 1 / (12 * k ^ 2) := by
    nlinarith [mul_nonneg hD (sq_nonneg (B.prev v - B.prev w))]
  have e : 1 / (24 * (k:ℝ) ^ 2 * (B.prev w * (1 - B.prev w))) = 1 / (12 * k ^ 2) / (2 * (B.prev w * (1 - B.prev w))) := by field_simp; norm_num
  have : B.auroc w - A.auroc w - D ≤ 1 / (12 * k ^ 2) / (2 * (B.prev w * (1 - B.prev w))) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [e]; linarith

/-- The laws of a score increase in likelihood ratio along the list: a later group has relatively more mass at higher values. -/
def LikelihoodOrdered (B : Model (Fin (N + 1)) T) : Prop :=
  ∀ g h : Fin (N + 1), g ≤ h → ∀ s r, B.x s < B.x r → B.toScore.β h s * B.toScore.β g r ≤ B.toScore.β g s * B.toScore.β h r

/-- Likelihood ratio order implies stochastic order. -/
lemma LikelihoodOrdered.upto_le {B : Model (Fin (N + 1)) T} (H : LikelihoodOrdered B) {g h : Fin (N + 1)} (hgh : g ≤ h) (t : ℝ) :
    upto B.x (B.toScore.β h) t ≤ upto B.x (B.toScore.β g) t := by
  have rest : ∀ i, 1 - upto B.x (B.toScore.β i) t = ∑ r, B.toScore.β i r * (1 - step (B.x r) t) := fun i => by
    have m : ∑ r, B.toScore.β i r = 1 := B.toScore.mass i
    simp only [mul_sub, mul_one, sum_sub_distrib, m, upto]
  have key : upto B.x (B.toScore.β h) t * (1 - upto B.x (B.toScore.β g) t) ≤ upto B.x (B.toScore.β g) t * (1 - upto B.x (B.toScore.β h) t) := by
    rw [rest, rest, upto, upto, sum_mul_sum, sum_mul_sum]
    refine sum_le_sum fun s _ => sum_le_sum fun r _ => ?_
    by_cases hs : B.x s ≤ t
    · by_cases hr : B.x r ≤ t
      · simp [step, hr]
      · simpa [step, hs, hr] using H g h hgh s r (by linarith)
    · simp [step, hs]
  linarith

/-- The change of the outcome rate keeps the likelihood ratio order. -/
lemma LikelihoodOrdered.tilt {B : Model (Fin (N + 1)) T} (H : LikelihoodOrdered B) {c : ℝ} (hc : 0 < c) : LikelihoodOrdered (B.tilt c hc) := by
  have e : ∀ i s, (B.tilt c hc).toScore.β i s = (1 - B.x s + c * B.x s) / B.weigh c i * B.toScore.β i s := fun i s => by
    have a := B.calibrated i s
    show c * B.pos i s / B.weigh c i + B.neg i s / B.weigh c i = (1 - B.x s + c * B.x s) / B.weigh c i * (B.pos i s + B.neg i s)
    have z := (B.weigh_pos hc i).ne'
    field_simp
    linear_combination (c - 1) * a
  intro g h hgh s r hsr
  have lt : B.x s < B.x r := (tilt_lt hc (B.x_nonneg s) (B.x_le_one s) (B.x_nonneg r) (B.x_le_one r)).1 hsr
  have base := H g h hgh s r lt
  have ps := tilt_den hc (B.x_nonneg s) (B.x_le_one s); have pr := tilt_den hc (B.x_nonneg r) (B.x_le_one r)
  have wg := B.weigh_pos hc g; have wh := B.weigh_pos hc h
  rw [e, e, e, e]
  have := mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ (1 - B.x s + c * B.x s) * (1 - B.x r + c * B.x r) / (B.weigh c g * B.weigh c h))
  calc _ = (1 - B.x s + c * B.x s) * (1 - B.x r + c * B.x r) / (B.weigh c g * B.weigh c h) * (B.toScore.β h s * B.toScore.β g r) := by field_simp
    _ ≤ _ := this
    _ = _ := by field_simp

/-- **Ordered groups at every outcome rate.** The laws of `B` increase in likelihood ratio along the list. If `B` wins by at most `D ≥ 0` on every blend of at most `k` groups, it wins by at most
`D + 1 / (6 k²)` on every blend. -/
theorem likelihood_order_law (A : Model (Fin (N + 1)) S) (B : Model (Fin (N + 1)) T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (order : LikelihoodOrdered B)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D) (few : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    {w : Fin (N + 1) → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : B.auroc w - A.auroc w ≤ D + 1 / (6 * k ^ 2) := by
  set c := (1 - B.prev w) / B.prev w with hcdef
  have hc : 0 < c := div_pos (by linarith) h0
  have same : ∀ g, A.weigh c g = B.weigh c g := fun g => by rw [A.weigh_eq, B.weigh_eq, hAB g]
  have bk : ∀ v, A.back c v = B.back c v := fun v => by funext g; simp only [Model.back, same]
  obtain ⟨u, hu, eu⟩ := B.exists_forth hc hw
  have half : (B.tilt c hc).prev u = 1 / 2 := by
    have a := B.tilt_prev hc hu
    have b := B.tilt_prev' hc hu
    rw [eu] at a b
    have e : c * B.prev w = 1 - B.prev w := by rw [hcdef]; field_simp
    have : (B.tilt c hc).prev u = 1 - (B.tilt c hc).prev u := by rw [b, a, ← e]; ring
    linarith
  have ord := order.tilt hc
  have key := circle_order_rate (A.tilt c hc) (B.tilt c hc) (fun g => by simp only [Model.tilt, ← sum_div, ← mul_sum, same, hAB g]) (fun _ => 0)
    (fun i t => by simpa using ord.upto_le (Fin.castSucc_le_succ i) t)
    (fun t => by
      have a := upto_nonneg (x := (B.tilt c hc).x) ((B.tilt c hc).toScore.β_nonneg (Fin.last N)) t
      have b := (BlendAudit.upto_le (x := (B.tilt c hc).x) ((B.tilt c hc).toScore.β_nonneg 0) t).trans ((B.tilt c hc).mass 0).le
      linarith)
    hk hD (fun v hv hs p0 p1 => by
      have W := B.back_pos hc hv
      rw [B.tilt_auroc hc hv, A.tilt_auroc hc hv, bk]
      refine few _ (B.back_blend hc hv) (by rw [B.supp_back hc hv]; exact hs) ?_ ?_
      · rw [B.tilt_prev hc hv] at p0
        exact (pos_iff_pos_of_mul_pos p0).1 (mul_pos hc W)
      · have q := sub_pos.2 p1
        rw [B.tilt_prev' hc hv] at q
        exact sub_pos.1 ((pos_iff_pos_of_mul_pos q).1 W)) hu (by rw [half]; norm_num) (by rw [half]; norm_num)
  rw [half, B.tilt_auroc hc hu, A.tilt_auroc hc hu, bk, eu] at key
  refine key.trans (le_of_eq ?_)
  have : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  congr 1; field_simp; norm_num

end BlendAudit
