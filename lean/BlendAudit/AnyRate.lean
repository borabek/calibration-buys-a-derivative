import BlendAudit.CircleRates
import BlendAudit.EqualPartsUpper
import BlendAudit.OwnLevels
import BlendAudit.SpreadGain

/-!
# Reductions at every outcome rate, and small tools

If all groups have outcome rates strictly between zero and one, a best blend exists, and the tilt moves its outcome rate to one half. So a bound for the best blend at rate one half holds for all rates,
also if B never wins.
-/

open Finset MeasureTheory

namespace BlendAudit

section reduction
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

lemma strict_rate (B : Model ι T) (r0 : ∀ g, 0 < ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s < 1) {v : ι → ℝ} (hv : IsBlend v) : 0 < B.prev v ∧ B.prev v < 1 := by
  obtain ⟨g, hg⟩ : ∃ g, 0 < v g := by
    by_contra c; push Not at c
    have : ∀ g, v g = 0 := fun g => le_antisymm (c g) (hv.1 g)
    have := hv.2; simp_all
  have e : 1 - B.prev v = ∑ g, v g * (1 - ∑ s, B.pos g s) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hv.2]; rfl
  constructor
  · exact lt_of_lt_of_le (mul_pos hg (r0 g)) (single_le_sum (f := fun g => v g * ∑ s, B.pos g s) (fun i _ => mul_nonneg (hv.1 i) (r0 i).le) (mem_univ g))
  · have : 0 < 1 - B.prev v := by
      rw [e]; exact lt_of_lt_of_le (mul_pos hg (sub_pos.2 (r1 g))) (single_le_sum (f := fun g => v g * (1 - ∑ s, B.pos g s)) (fun i _ => mul_nonneg (hv.1 i) (sub_pos.2 (r1 i)).le) (mem_univ g))
    linarith

/-- **To the best blend at rate one half.** -/
theorem at_maximiser (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (r0 : ∀ g, 0 < ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s < 1) {k : ℕ} {D C : ℝ}
    (few : ∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v - A.auroc v ≤ D)
    (base : ∀ (c : ℝ) (hc : 0 < c), (∀ g, ∑ s, (A.tilt c hc).pos g s = ∑ s, (B.tilt c hc).pos g s) → (∀ v, IsBlend v → 0 < (B.tilt c hc).prev v ∧ (B.tilt c hc).prev v < 1) →
      ∀ u, IsBlend u → (B.tilt c hc).prev u = 1 / 2 → (∀ v, IsBlend v → (B.tilt c hc).auroc v - (A.tilt c hc).auroc v ≤ (B.tilt c hc).auroc u - (A.tilt c hc).auroc u) →
      (∀ v, IsBlend v → (supp v).card ≤ k → (B.tilt c hc).auroc v - (A.tilt c hc).auroc v ≤ D) → (B.tilt c hc).auroc u - (A.tilt c hc).auroc u ≤ D + C)
    {w : ι → ℝ} (hw : IsBlend w) : B.auroc w - A.auroc w ≤ D + C := by
  haveI : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c
    have := hw.2; simp at this
  obtain ⟨g0, h0⟩ := Finite.exists_min fun g => ∑ s, B.pos g s
  obtain ⟨g1, h1⟩ := Finite.exists_max fun g => ∑ s, B.pos g s
  obtain ⟨m, hm, best⟩ := exists_best A B hAB (ρ := min (∑ s, B.pos g0 s) (1 - ∑ s, B.pos g1 s)) (lt_min (r0 g0) (sub_pos.2 (r1 g1))) (fun g => (min_le_left _ _).trans (h0 g))
    (fun g => by have := min_le_right (∑ s, B.pos g0 s) (1 - ∑ s, B.pos g1 s); have := h1 g; linarith) hw
  refine (best w hw).trans ?_
  obtain ⟨p0, p1⟩ := strict_rate B r0 r1 hm
  set c := (1 - B.prev m) / B.prev m with hcdef
  have hc : 0 < c := div_pos (by linarith) p0
  have same : ∀ g, A.weigh c g = B.weigh c g := fun g => by rw [A.weigh_eq, B.weigh_eq, hAB g]
  have bk : ∀ v, A.back c v = B.back c v := fun v => by funext g; simp only [Model.back, same]
  obtain ⟨u, hu, eu⟩ := B.exists_forth hc hm
  have win : ∀ v, IsBlend v → (B.tilt c hc).auroc v - (A.tilt c hc).auroc v = B.auroc (B.back c v) - A.auroc (B.back c v) := fun v hv => by
    rw [B.tilt_auroc hc hv, A.tilt_auroc hc hv, bk]
  have key := base c hc (fun g => by simp only [Model.tilt, ← sum_div, ← mul_sum, same, hAB g]) (fun v hv => by
      have W := B.back_pos hc hv
      have q := strict_rate B r0 r1 (B.back_blend hc hv)
      have a := B.tilt_prev hc hv; have b := B.tilt_prev' hc hv
      have x1 := mul_pos (mul_pos hc W) q.1; have x2 := mul_pos W (sub_pos.2 q.2)
      constructor <;> linarith) u hu (by
      have a := B.tilt_prev hc hu
      have b := B.tilt_prev' hc hu
      rw [eu] at a b
      have e : c * B.prev m = 1 - B.prev m := by rw [hcdef]; field_simp
      have : (B.tilt c hc).prev u = 1 - (B.tilt c hc).prev u := by rw [b, a, ← e]; ring
      linarith) (fun v hv => by rw [win v hv, win u hu, eu]; exact best _ (B.back_blend hc hv)) fun v hv hs => by
    rw [win v hv]; exact few _ (B.back_blend hc hv) (by rw [B.supp_back hc hv]; exact hs)
  rwa [win u hu, eu] at key

/-- **From the circle to the hidden win.** If `k` groups always imitate a law on `[0,1]` with a variance of the difference of at most `Q`, no win hides more than `2 Q`. -/
theorem circle_reduction (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (r0 : ∀ g, 0 < ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s < 1) {k : ℕ} {D Q : ℝ} (hD : 0 ≤ D)
    (quantise : ∀ (x : T → ℝ) (β : ι → T → ℝ), (∀ s, 0 ≤ x s ∧ x s ≤ 1) → (∀ g s, 0 ≤ β g s) → (∀ g, ∑ s, β g s = 1) → ∀ w, IsBlend w →
      ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (∀ g, w g = 0 → v g = 0) ∧ lawVar x (mix β v) (mix β w) ≤ Q)
    (few : ∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v - A.auroc v ≤ D) {w : ι → ℝ} (hw : IsBlend w) : B.auroc w - A.auroc w ≤ D + 2 * Q := by
  refine at_maximiser A B hAB r0 r1 few (fun c hc same rate u hu half best few => ?_) hw
  set A' := A.tilt c hc
  set B' := B.tilt c hc
  obtain ⟨v, hv, hk, hs, hQ⟩ := quantise B'.toScore.x B'.toScore.β (fun s => ⟨B'.x_nonneg s, B'.x_le_one s⟩) (fun g s => B'.toScore.β_nonneg g s) (fun g => B'.mass g) u hu
  have rv := rate v hv
  have id := quantisation_identity A' B' same hu (by rw [half]; norm_num) (by rw [half]; norm_num) (fun v hv _ _ => best v hv) hv hs rv.1 rv.2
  have hprev : ∀ v, A'.prev v = B'.prev v := fun v => sum_congr rfl fun g _ => by rw [same g]
  have dA := rate_le_dist A' hv hu
  rw [hprev, hprev] at dA
  have e : lawVar B'.toScore.x (mix B'.toScore.β v) (mix B'.toScore.β u) = lawDist B'.x (mix B'.toScore.β v) (mix B'.toScore.β u) - (B'.prev v - B'.prev u) ^ 2 := by
    have nv := nice_upto B'.toScore.x (mix B'.toScore.β v); have nw := nice_upto B'.toScore.x (mix B'.toScore.β u)
    unfold lawVar lawDist
    rw [intervalIntegral.integral_sub nv.integrable nw.integrable, mean_upto B' hv, mean_upto B' hu]
    have e2 : (1 - B'.prev v - (1 - B'.prev u)) ^ 2 = (B'.prev v - B'.prev u) ^ 2 := by ring
    rw [e2]; simp only [sq]; rfl
  rw [e] at hQ
  have fv := few v hv hk
  rw [half] at id hQ dA
  set t := B'.auroc u - A'.auroc u
  set d := B'.auroc v - A'.auroc v
  by_contra no; push Not at no
  have P : 0 < B'.prev v * (1 - B'.prev v) := mul_pos rv.1 (sub_pos.2 rv.2)
  have h1 : 2 * (B'.prev v * (1 - B'.prev v)) * (t - D) ≤ 2 * (B'.prev v * (1 - B'.prev v)) * (t - d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 2 * (B'.prev v * (1 - B'.prev v)) * (t - D) + 2 * t * (B'.prev v - 1 / 2) ^ 2 = 1 / 2 * (t - D) + 2 * D * (B'.prev v - 1 / 2) ^ 2 := by ring
  have h3 : 0 ≤ 2 * D * (B'.prev v - 1 / 2) ^ 2 := by positivity
  linarith

/-- **Ordered groups at every outcome rate, for every bound.** The laws of `B` increase in likelihood ratio along the list. If `B` wins by at most `D` on every blend of at most `m + 1` groups, where `D`
may be negative, it wins by at most `D + 1 / (6 m²)` on every blend. -/
theorem ordered_every_rate {N : ℕ} (A : Model (Fin (N + 1)) S) (B : Model (Fin (N + 1)) T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (r0 : ∀ g, 0 < ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s < 1)
    (order : LikelihoodOrdered B) {m : ℕ} (hm : 1 ≤ m) {D : ℝ} (few : ∀ v, IsBlend v → (supp v).card ≤ m + 1 → B.auroc v - A.auroc v ≤ D) {w : Fin (N + 1) → ℝ} (hw : IsBlend w) :
    B.auroc w - A.auroc w ≤ D + 1 / (6 * m ^ 2) := by
  refine at_maximiser A B hAB r0 r1 few (fun c hc same rate u hu half best few => ?_) hw
  obtain ⟨v, hv, hc', -, -, h⟩ := ordered_law (A.tilt c hc) (B.tilt c hc) same (fun g h gh t => (order.tilt hc).upto_le gh t) hu half (fun v hv _ _ => best v hv) hm
  linarith [few v hv hc']

end reduction

/-! ### The circle -/

/-- **Lower bound on the circle.** For `n` points at equal distances no blend of at most `k` groups has a variance below `(1 - k² / n²) / (12 k²)`. -/
theorem circle_lower {k n : ℕ} (hk : 0 < k) (kn : k ≤ n) {v : Fin n → ℝ} (hv : IsBlend v) (hs : (supp v).card ≤ k) :
    (1 - k ^ 2 / n ^ 2) * (1 / (12 * k ^ 2)) ≤ lawVar (below (evenLen n)) (mix (pointGroup n) v) (mix (pointGroup n) (evenLen n)) := by
  have n0 : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨g, B⟩ := Common.exists_list hk n0 kn hv hs
  set r : ℝ := n / k with hr
  have nk : (n:ℝ) = k * r := by rw [hr]; field_simp
  have r0 : 0 < r := by positivity
  set t := 1 / n * ∑ s : Fin n, (Common.liftG n0 v ((s:ℕ) + 1) - ((s:ℕ) + 1))
  have h1 := Common.lawVar_lift n0 v hv.2 (g 0) t
  have h2 := Common.excess_eq B nk t
  have h3 : 0 ≤ Common.excess k r t (Common.liftG n0 v) g := sum_nonneg fun j _ => by have := B.run_pos j; positivity
  rw [h2, sub_self] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < (n:ℝ) ^ 3)
  rw [h1, nk]
  have : (k * r) ^ 3 * ((1 - (k:ℝ) ^ 2 / (k * r) ^ 2) * (1 / (12 * k ^ 2))) = k * r * (r ^ 2 - 1) / 12 := by field_simp
  rw [this]; linarith

section one
variable {ι S : Type*} [Fintype ι] [Fintype S]

lemma integral_step_id {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∫ t in (0:ℝ)..1, step a t * (2 * t - 1) = a * (1 - a) := by
  have meas : Measurable fun t => step a t * (2 * t - 1) := (Nice.step a).1.mul (by fun_prop)
  have ii : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → u ≤ v → IntervalIntegrable (fun t => step a t * (2 * t - 1)) volume u v := fun u v hu hv huv => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have a1 : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.norm_eq_abs]; unfold step; split_ifs
    · rwa [one_mul]
    · simp
  have z : ∫ t in (0:ℝ)..a, step a t * (2 * t - 1) = 0 := by
    have : ∫ t in (0:ℝ)..a, step a t * (2 * t - 1) = ∫ _t in (0:ℝ)..a, (0:ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with t ht h
      rw [Set.uIoc_of_le h0] at h
      simp only [step, if_neg (not_le.2 (lt_of_le_of_ne h.2 ht)), zero_mul]
    rw [this]; simp
  have o : ∫ t in a..1, step a t * (2 * t - 1) = a * (1 - a) := by
    have : ∫ t in a..1, step a t * (2 * t - 1) = ∫ t in a..1, (2 * t - 1) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le h1] at ht; simp only [step, if_pos ht.1, one_mul]
    rw [this, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_id]
    simp; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 a le_rfl h1 h0) (ii a 1 h0 le_rfl h1), z, o, zero_add]

/-- **One group.** For every family and every blend `w` the groups of `w` have a mean variance of at most `1/12`. -/
theorem circle_one (x : S → ℝ) (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (β : ι → S → ℝ) (b0 : ∀ g s, 0 ≤ β g s) (b1 : ∀ g, ∑ s, β g s = 1) {w : ι → ℝ} (hw : IsBlend w) :
    ∑ g, w g * lawVar x (β g) (mix β w) ≤ 1 / 12 := by
  set μ := mix β w with hμ
  have μ1 : ∑ s, μ s = 1 := by
    simp only [hμ, mix]; rw [sum_comm]; simp only [← mul_sum, b1, mul_one]; exact hw.2
  have nst : ∀ s, Nice fun t => step (x s) t := fun s => Nice.step _
  have nG : ∀ b : S → ℝ, Nice fun t => upto x b t := fun b => nice_upto x b
  have mean : ∀ b : S → ℝ, ∫ t in (0:ℝ)..1, upto x b t = ∑ s, b s * (1 - x s) := fun b => by
    unfold upto
    rw [intervalIntegral.integral_finsetSum fun s _ => ((Nice.const (b s)).mul (nst s)).integrable]
    exact sum_congr rfl fun s _ => by rw [intervalIntegral.integral_const_mul, integral_step (hx s).1 (hx s).2]
  have form : ∀ b c : S → ℝ, lawVar x b c = ∫ t in (0:ℝ)..1, ((upto x b t - upto x c t) - (∑ s, b s * (1 - x s) - ∑ s, c s * (1 - x s))) ^ 2 := fun b c => by
    set m := ∑ s, b s * (1 - x s) - ∑ s, c s * (1 - x s) with hm
    have nd := (nG b).sub (nG c)
    have i1 : ∫ t in (0:ℝ)..1, (upto x b t - upto x c t) = m := by rw [intervalIntegral.integral_sub (nG b).integrable (nG c).integrable, mean, mean]
    have e : ∀ t, ((upto x b t - upto x c t) - m) ^ 2 = ((upto x b t - upto x c t) * (upto x b t - upto x c t) - 2 * m * (upto x b t - upto x c t)) + m ^ 2 := fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add ((nd.mul nd).sub ((Nice.const _).mul nd)).integrable (Nice.const _).integrable, intervalIntegral.integral_sub (nd.mul nd).integrable ((Nice.const _).mul nd).integrable,
      intervalIntegral.integral_const_mul, i1]
    unfold lawVar; rw [i1]; simp only [sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  set m := ∑ s, μ s * (1 - x s) with hm
  -- at each place the square of a mean is at most the mean of the squares
  have point : ∀ t, ∑ g, w g * ((upto x (β g) t - upto x μ t) - (∑ s, β g s * (1 - x s) - m)) ^ 2 ≤ ∑ s, μ s * (step (x s) t - (1 - x s)) ^ 2 - (upto x μ t - m) ^ 2 := fun t => by
    set a := fun s => step (x s) t - (1 - x s) with ha
    have ea : ∀ b : S → ℝ, ∑ s, b s * a s = upto x b t - ∑ s, b s * (1 - x s) := fun b => by simp only [ha, mul_sub, sum_sub_distrib]; rfl
    set c := ∑ s, μ s * a s with hc
    have c' : c = ∑ g, w g * ∑ s, β g s * a s := by
      simp only [hc, hμ, mix, sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun s _ => by ring
    have jensen : ∀ g, (∑ s, β g s * a s) ^ 2 ≤ ∑ s, β g s * a s ^ 2 := fun g => by
      set y := ∑ s, β g s * a s
      have : 0 ≤ ∑ s, β g s * (a s - y) ^ 2 := sum_nonneg fun s _ => mul_nonneg (b0 g s) (sq_nonneg _)
      have e : ∑ s, β g s * (a s - y) ^ 2 = ∑ s, β g s * a s ^ 2 - 2 * y * ∑ s, β g s * a s + y ^ 2 * ∑ s, β g s := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
      rw [e, b1] at this; nlinarith
    have e1 : ∀ g, w g * ((upto x (β g) t - upto x μ t) - (∑ s, β g s * (1 - x s) - m)) ^ 2 = w g * (∑ s, β g s * a s) ^ 2 - 2 * c * (w g * ∑ s, β g s * a s) + c ^ 2 * w g := fun g => by
      have : (upto x (β g) t - upto x μ t) - (∑ s, β g s * (1 - x s) - m) = ∑ s, β g s * a s - c := by rw [hc, ea, ea]; ring
      rw [this]; ring
    have e2 : ∑ s, μ s * a s ^ 2 = ∑ g, w g * ∑ s, β g s * a s ^ 2 := by
      simp only [hμ, mix, sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun s _ => by ring
    have e3 : (upto x μ t - m) ^ 2 = c ^ 2 := by rw [hc, ea]
    rw [sum_congr rfl fun g _ => e1 g, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← c', hw.2, e3, e2]
    have := sum_le_sum fun g (_ : g ∈ univ) => mul_le_mul_of_nonneg_left (jensen g) (hw.1 g)
    linarith
  have nsq : ∀ (f : ℝ → ℝ), Nice f → Nice fun t => f t ^ 2 := fun f hf => by simpa only [sq] using hf.mul hf
  have nL : ∀ g, Nice fun t => w g * ((upto x (β g) t - upto x μ t) - (∑ s, β g s * (1 - x s) - m)) ^ 2 := fun g => (Nice.const _).mul (nsq _ (((nG _).sub (nG _)).sub (Nice.const _)))
  have nR : ∀ s, Nice fun t => μ s * (step (x s) t - (1 - x s)) ^ 2 := fun s => (Nice.const _).mul (nsq _ ((nst s).sub (Nice.const _)))
  have nF : Nice fun t => (upto x μ t - m) ^ 2 := nsq _ ((nG μ).sub (Nice.const _))
  have left : ∑ g, w g * lawVar x (β g) μ = ∫ t in (0:ℝ)..1, ∑ g, w g * ((upto x (β g) t - upto x μ t) - (∑ s, β g s * (1 - x s) - m)) ^ 2 := by
    rw [intervalIntegral.integral_finsetSum fun g _ => (nL g).integrable]
    exact sum_congr rfl fun g _ => by rw [form, intervalIntegral.integral_const_mul]
  have one : ∀ s, ∫ t in (0:ℝ)..1, (step (x s) t - (1 - x s)) ^ 2 = x s * (1 - x s) := fun s => by
    have e : ∀ t, (step (x s) t - (1 - x s)) ^ 2 = (1 - 2 * (1 - x s)) * step (x s) t + (1 - x s) ^ 2 := fun t => by unfold step; split_ifs <;> ring
    simp only [e]
    rw [intervalIntegral.integral_add ((Nice.const _).mul (nst s)).integrable (Nice.const _).integrable, intervalIntegral.integral_const_mul, integral_step (hx s).1 (hx s).2]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  have right : ∫ t in (0:ℝ)..1, (∑ s, μ s * (step (x s) t - (1 - x s)) ^ 2 - (upto x μ t - m) ^ 2) = ∑ s, μ s * (x s * (1 - x s)) - ∫ t in (0:ℝ)..1, (upto x μ t - m) ^ 2 := by
    rw [intervalIntegral.integral_sub (Nice.sum univ fun s _ => nR s).integrable nF.integrable, intervalIntegral.integral_finsetSum fun s _ => (nR s).integrable]
    congr 1; exact sum_congr rfl fun s _ => by rw [intervalIntegral.integral_const_mul, one]
  have nid : Nice fun t : ℝ => upto x μ t * 1 := (nG μ).mul (Nice.const 1)
  have lin : ∀ s, IntervalIntegrable (fun t => step (x s) t * (2 * t - 1)) volume 0 1 := fun s => (nst s).integrable.mul_continuousOn (by fun_prop)
  have Fi : IntervalIntegrable (fun t => upto x μ t * (2 * t - 1)) volume 0 1 := (nG μ).integrable.mul_continuousOn (by fun_prop)
  have cross : ∫ t in (0:ℝ)..1, upto x μ t * (2 * t - 1) = ∑ s, μ s * (x s * (1 - x s)) := by
    have : ∀ t, upto x μ t * (2 * t - 1) = ∑ s, μ s * (step (x s) t * (2 * t - 1)) := fun t => by unfold upto; rw [sum_mul]; exact sum_congr rfl fun s _ => by ring
    simp only [this]
    rw [intervalIntegral.integral_finsetSum fun s _ => (lin s).const_mul _]
    exact sum_congr rfl fun s _ => by rw [intervalIntegral.integral_const_mul, integral_step_id (hx s).1 (hx s).2]
  have pos : 0 ≤ ∫ t in (0:ℝ)..1, ((upto x μ t - m) - (t - 1 / 2)) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have poly : ∫ t in (0:ℝ)..1, ((2 * t - 1) * m + (t - 1 / 2) ^ 2) = 1 / 12 := by
    have e : ∀ t : ℝ, (2 * t - 1) * m + (t - 1 / 2) ^ 2 = t ^ 2 + (2 * m - 1) * t + (1 / 4 - m) := fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_id, integral_pow]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring
  have exp : ∫ t in (0:ℝ)..1, ((upto x μ t - m) - (t - 1 / 2)) ^ 2 = (∫ t in (0:ℝ)..1, (upto x μ t - m) ^ 2) - ∑ s, μ s * (x s * (1 - x s)) + 1 / 12 := by
    have e : ∀ t, ((upto x μ t - m) - (t - 1 / 2)) ^ 2 = ((upto x μ t - m) ^ 2 - upto x μ t * (2 * t - 1)) + ((2 * t - 1) * m + (t - 1 / 2) ^ 2) := fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (nF.integrable.sub Fi) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_sub nF.integrable Fi, cross, poly]
  rw [exp] at pos
  rw [left]
  refine (intervalIntegral.integral_mono_on zero_le_one (Nice.sum univ fun g _ => nL g).integrable ((Nice.sum univ fun s _ => nR s).sub nF).integrable fun t _ => point t).trans ?_
  rw [right]; linarith

end one

/-! ### Few draws, and levels -/

section draws
variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A few draws keep most of the gain.** Some blend of at most `k` groups loses at most the difference of the two spreads divided by `k`. -/
theorem few_groups_gain (a b : ι → H) {k : ℕ} (hk : 1 ≤ k) {w : ι → ℝ} (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ ‖blendVec a w‖ ^ 2 - ‖blendVec b w‖ ^ 2 - (groupSpread b w - groupSpread a w) / k ≤ ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 := by
  have mean : ∀ (c : ι → H) (x : ι → ℝ) (t : ℝ), ∑ g, w g * ‖blendVec c (nudge w x t g)‖ ^ 2 = ‖blendVec c x‖ ^ 2 + t ^ 2 * groupSpread c w := fun c x t => by
    have e : ∀ g, blendVec c (nudge w x t g) = blendVec c x + t • (c g - blendVec c w) := fun g => by
      classical
      have : ∀ h, nudge w x t g h • c h = x h • c h + (t • (if h = g then c h else 0) - t • (w h • c h)) := fun h => by
        simp only [nudge]; split_ifs <;> module
      simp only [blendVec, this, sum_add_distrib, sum_sub_distrib, ← smul_sum, sum_ite_eq', mem_univ, if_true, smul_sub]
    have z : ∑ g, w g * inner ℝ (blendVec c x) (c g - blendVec c w) = 0 := by
      have : ∑ g, w g • (c g - blendVec c w) = 0 := by
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw.2, one_smul]; simp [blendVec]
      calc _ = inner ℝ (blendVec c x) (∑ g, w g • (c g - blendVec c w)) := by rw [inner_sum]; exact sum_congr rfl fun g _ => by rw [inner_smul_right]
        _ = 0 := by rw [this, inner_zero_right]
    have p : ∀ g, w g * ‖blendVec c (nudge w x t g)‖ ^ 2 = w g * ‖blendVec c x‖ ^ 2 + 2 * t * (w g * inner ℝ (blendVec c x) (c g - blendVec c w)) + t ^ 2 * (w g * ‖c g - blendVec c w‖ ^ 2) := fun g => by
      rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    simp only [p, sum_add_distrib, ← mul_sum, ← sum_mul, hw.2, z, groupSpread]; ring
  exact draw_blend hw (fun v => ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2) (V := groupSpread b w - groupSpread a w) (fun x t => by
    have : ∑ g, w g * (‖blendVec a (nudge w x t g)‖ ^ 2 - ‖blendVec b (nudge w x t g)‖ ^ 2) = ∑ g, w g * ‖blendVec a (nudge w x t g)‖ ^ 2 - ∑ g, w g * ‖blendVec b (nudge w x t g)‖ ^ 2 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
    simp only [this, mean]
    linarith) hk

end draws

/-- The cost of the levels `x 0 ≤ … ≤ x k` at the height `u`: the product of the distances to its two neighbours. -/
noncomputable def levelCost (k : ℕ) (x : ℕ → ℝ) (u : ℝ) : ℝ := ∑ i ∈ range k, max 0 ((u - x i) * (x (i + 1) - u))

/-- **What levels can give.** For every law on the choice of `k - 1` levels in `[0,1]` some height has a mean cost of at least `1 / (6 k²)`. -/
theorem levels_lower {k : ℕ} (hk : 0 < k) {T : Type*} [Fintype T] {ρ : T → ℝ} (hρ : IsBlend ρ) (x : T → ℕ → ℝ) (x0 : ∀ t, x t 0 = 0) (x1 : ∀ t, x t k = 1) (mono : ∀ t, Monotone (x t)) :
    ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ 1 / (6 * (k:ℝ) ^ 2) ≤ ∑ t, ρ t * levelCost k (x t) u := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have cont : ∀ a b : ℝ, Continuous fun u : ℝ => max 0 ((u - a) * (b - u)) := fun a b => by fun_prop
  have cl : ∀ t, Continuous (levelCost k (x t)) := fun t => continuous_finsetSum _ fun i _ => cont _ _
  have cell : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (b - a) ^ 3 / 6 ≤ ∫ u in (0:ℝ)..1, max 0 ((u - a) * (b - u)) := fun a b a0 ab b1 => by
    have ii : ∀ p q : ℝ, IntervalIntegrable (fun u => max 0 ((u - a) * (b - u))) volume p q := fun p q => (cont a b).intervalIntegrable _ _
    have nn : ∀ p q : ℝ, p ≤ q → 0 ≤ ∫ u in p..q, max 0 ((u - a) * (b - u)) := fun p q pq => intervalIntegral.integral_nonneg pq fun u _ => le_max_left _ _
    have mid : ∫ u in a..b, (u - a) * (b - u) ≤ ∫ u in a..b, max 0 ((u - a) * (b - u)) :=
      intervalIntegral.integral_mono_on ab (by apply Continuous.intervalIntegrable; fun_prop) (ii _ _) fun u _ => le_max_right _ _
    have val : ∫ u in a..b, (u - a) * (b - u) = (b - a) ^ 3 / 6 := by
      have e : ∀ u : ℝ, (u - a) * (b - u) = (a + b) * u - u ^ 2 - a * b := fun u => by ring
      simp only [e]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by simp), intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      simp only [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 a) (ii a 1), ← intervalIntegral.integral_add_adjacent_intervals (ii a b) (ii b 1)]
    linarith [nn 0 a a0, nn b 1 b1]
  have each : ∀ t, 1 / (6 * (k:ℝ) ^ 2) ≤ ∫ u in (0:ℝ)..1, levelCost k (x t) u := fun t => by
    unfold levelCost
    rw [intervalIntegral.integral_finsetSum fun i _ => (cont _ _).intervalIntegrable _ _]
    have tel : ∑ i ∈ range k, (x t (i + 1) - x t i) = 1 := by rw [sum_range_sub, x0, x1, sub_zero]
    calc 1 / (6 * (k:ℝ) ^ 2) = ∑ i ∈ range k, (3 * (x t (i + 1) - x t i) / k ^ 2 - 2 / k ^ 3) / 6 := by
          rw [← sum_div, sum_sub_distrib, ← sum_div, ← mul_sum, tel]; simp only [sum_const, card_range, nsmul_eq_mul]; field_simp; norm_num
      _ ≤ _ := sum_le_sum fun i hi => by
          have hi := mem_range.1 hi
          refine le_trans ?_ (cell _ _ (by rw [← x0 t]; exact mono t (Nat.zero_le _)) (mono t (Nat.le_succ i)) (by rw [← x1 t]; exact mono t hi))
          set d := x t (i + 1) - x t i with hd
          have d0 : 0 ≤ d := sub_nonneg.2 (mono t (Nat.le_succ i))
          have q0 : 0 < 1 / (k:ℝ) := by positivity
          have : 0 ≤ (d - 1 / k) ^ 2 * (d + 2 * (1 / k)) := by positivity
          have e : (d - 1 / (k:ℝ)) ^ 2 * (d + 2 * (1 / k)) = d ^ 3 - (3 * d / k ^ 2 - 2 / k ^ 3) := by field_simp; ring
          rw [e] at this; linarith
  by_contra no
  push Not at no
  have c1 : Continuous fun u => ∑ t, ρ t * levelCost k (x t) u := continuous_finsetSum _ fun t _ => continuous_const.mul (cl t)
  obtain ⟨z, hz, top⟩ := isCompact_Icc.exists_isMaxOn ⟨(0:ℝ), Set.left_mem_Icc.2 zero_le_one⟩ c1.continuousOn
  have lt := no z hz.1 hz.2
  have up : ∫ u in (0:ℝ)..1, ∑ t, ρ t * levelCost k (x t) u ≤ ∑ t, ρ t * levelCost k (x t) z := by
    have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (c1.intervalIntegrable 0 1) ((continuous_const : Continuous fun _ : ℝ => ∑ t, ρ t * levelCost k (x t) z).intervalIntegrable 0 1) fun u hu => top hu
    simpa using this
  have low : 1 / (6 * (k:ℝ) ^ 2) ≤ ∫ u in (0:ℝ)..1, ∑ t, ρ t * levelCost k (x t) u := by
    rw [intervalIntegral.integral_finsetSum fun t _ => ((cl t).intervalIntegrable _ _).const_mul (ρ t)]
    simp only [intervalIntegral.integral_const_mul]
    calc 1 / (6 * (k:ℝ) ^ 2) = ∑ t, ρ t * (1 / (6 * (k:ℝ) ^ 2)) := by rw [← sum_mul, hρ.2, one_mul]
      _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hρ.1 t)
  linarith

/-- **One level.** For every law on one level some height has a mean cost of at least `1/16`, and the level `1/2` never costs more. -/
theorem one_level {T : Type*} [Fintype T] {ρ : T → ℝ} (hρ : IsBlend ρ) (l : T → ℝ) (l0 : ∀ t, 0 ≤ l t) (l1 : ∀ t, l t ≤ 1) :
    (∃ u, 0 ≤ u ∧ u ≤ 1 ∧ 1 / 16 ≤ ∑ t, ρ t * (max 0 (u * (l t - u)) + max 0 ((u - l t) * (1 - u)))) ∧ ∀ u : ℝ, max 0 (u * (1 / 2 - u)) + max 0 ((u - 1 / 2) * (1 - u)) ≤ 1 / 16 := by
  constructor
  · have pair : ∀ t, 1 / 8 ≤ (max 0 (1 / 4 * (l t - 1 / 4)) + max 0 ((1 / 4 - l t) * (1 - 1 / 4))) + (max 0 (3 / 4 * (l t - 3 / 4)) + max 0 ((3 / 4 - l t) * (1 - 3 / 4))) := fun t => by
      have a := l0 t; have b := l1 t
      have m1 := le_max_left 0 (1 / 4 * (l t - 1 / 4)); have m2 := le_max_right 0 (1 / 4 * (l t - 1 / 4))
      have m3 := le_max_left 0 ((1 / 4 - l t) * (1 - 1 / 4)); have m4 := le_max_right 0 ((1 / 4 - l t) * (1 - 1 / 4))
      have m5 := le_max_left 0 (3 / 4 * (l t - 3 / 4)); have m6 := le_max_right 0 (3 / 4 * (l t - 3 / 4))
      have m7 := le_max_left 0 ((3 / 4 - l t) * (1 - 3 / 4)); have m8 := le_max_right 0 ((3 / 4 - l t) * (1 - 3 / 4))
      rcases le_total (l t) (1 / 4) with h | h
      · linarith
      rcases le_total (l t) (3 / 4) with h' | h' <;> linarith
    have sum : 1 / 8 ≤ ∑ t, ρ t * (max 0 (1 / 4 * (l t - 1 / 4)) + max 0 ((1 / 4 - l t) * (1 - 1 / 4))) + ∑ t, ρ t * (max 0 (3 / 4 * (l t - 3 / 4)) + max 0 ((3 / 4 - l t) * (1 - 3 / 4))) := by
      rw [← sum_add_distrib]
      calc (1:ℝ) / 8 = ∑ t, ρ t * (1 / 8) := by rw [← sum_mul, hρ.2, one_mul]
        _ ≤ _ := sum_le_sum fun t _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (pair t) (hρ.1 t)
    rcases le_total (1 / 16) (∑ t, ρ t * (max 0 (1 / 4 * (l t - 1 / 4)) + max 0 ((1 / 4 - l t) * (1 - 1 / 4)))) with h | h
    · exact ⟨1 / 4, by norm_num, by norm_num, h⟩
    · exact ⟨3 / 4, by norm_num, by norm_num, by linarith⟩
  · intro u
    rcases le_total u (1 / 2) with h | h
    · have e : max 0 ((u - 1 / 2) * (1 - u)) = 0 := max_eq_left (by nlinarith)
      rw [e, add_zero]; exact max_le (by norm_num) (by nlinarith [sq_nonneg (u - 1 / 4)])
    · have e : max 0 (u * (1 / 2 - u)) = 0 := max_eq_left (by nlinarith)
      rw [e, zero_add]; exact max_le (by norm_num) (by nlinarith [sq_nonneg (u - 3 / 4)])

end BlendAudit
