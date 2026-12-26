import BlendAudit.FreeLaw

/-!
# Levels with a free constant

Match the distribution function of `B` at `k` shifted levels up to a constant that may depend on the blend. This takes `k - 1` equations in place of `k`. The constant costs nothing: it enters the
energy through the mean, the mean is the outcome rate, and the outcome rate is the same for both scores. So if `B` wins by at most `D ≥ 0` on every blend of at most `k` groups, it wins by at
most `D + 1 / (3 k²)` on every blend, for every `k ≥ 1` and at any outcome rates.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The shifted level number `i - 1`. -/
noncomputable def lev (k : ℕ) (ϑ : ℝ) (i : ℕ) : ℝ := (ϑ + i - 1) / k

lemma lev_mono {k : ℕ} {ϑ : ℝ} {i j : ℕ} (h : i ≤ j) : lev k ϑ i ≤ lev k ϑ j := by
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- In the cell of `y` the product is a hump. -/
lemma lev_cell {k : ℕ} (hk : 1 ≤ k) {ϑ y : ℝ} (i : ℕ) (h1 : lev k ϑ i ≤ y) (h2 : y ≤ lev k ϑ (i + 1)) :
    (y - lev k ϑ i) * (lev k ϑ (i + 1) - y) = hump (k * y - ϑ) / (k:ℝ) ^ 2 := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [lev, div_le_iff₀ k0] at h1
  rw [lev, le_div_iff₀ k0] at h2
  push_cast at h2
  set r := y * k - (ϑ + i - 1) with hr
  have e : hump (k * y - ϑ) = r * (1 - r) := by
    have e1 : k * y - ϑ = r + ((i:ℤ) - 1 : ℤ) := by rw [hr]; push_cast; ring
    rw [hump, e1, Int.fract_add_intCast]
    rcases (by linarith : r ≤ 1).eq_or_lt with h | h
    · rw [h]; simp
    · rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩]
  rw [e, hr, lev, lev]; push_cast; field_simp; ring

/-- A blend with the right differences between the levels lies in the same cells as `w`, up to its constant. -/
lemma shifted_cell {x : S → ℝ} {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (h1 : ∑ s, b s = 1) {m : ℕ} {ϑ : ℝ} {τ θ : Fin (m + 1) → ℝ} (hθ : ∀ j, 0 ≤ θ j ∧ θ j ≤ 1) {σ : ℝ}
    (h : ∀ j : Fin (m + 1), split x b (τ j) (θ j) - σ = lev (m + 1) ϑ (j.val + 1)) (t : ℝ) :
    lev (m + 1) ϑ (idx τ t) ≤ upto x b t - σ ∧ upto x b t - σ ≤ lev (m + 1) ϑ (idx τ t + 1) := by
  have m0 : (0:ℝ) < m + 1 := by positivity
  have a1 : ∀ j, split x b (τ j) (θ j) ≤ upto x b (τ j) := fun j => by
    rw [split]; nlinarith [lower_le_upto (x := x) hb (τ j), hθ j]
  have a2 : ∀ j, lower x b (τ j) ≤ split x b (τ j) (θ j) := fun j => by
    rw [split]; nlinarith [lower_le_upto (x := x) hb (τ j), hθ j]
  have top : ∀ j, split x b (τ j) (θ j) ≤ 1 := fun j => (a1 j).trans ((upto_le hb _).trans h1.le)
  have bot : ∀ j, 0 ≤ split x b (τ j) (θ j) := fun j => (lower_nonneg hb _).trans (a2 j)
  have f := h 0; have l := h (Fin.last m)
  have f' := bot 0; have l' := top (Fin.last m)
  simp only [Fin.val_zero, Fin.val_last, lev] at f l
  refine cell_core (n := m + 1) _ (lev (m + 1) ϑ) (fun i j hij _ => lev_mono hij) ?_ ?_ (fun j hj => ?_) fun j hj => ?_
  · have u := upto_nonneg (x := x) hb t
    have e : lev (m + 1) ϑ 0 = (ϑ + ((m:ℝ) + 1) - 1) / (m + 1) - 1 := by rw [lev]; push_cast; field_simp; ring
    push_cast at l
    rw [e]; linarith
  · have u := (upto_le (x := x) hb t).trans h1.le
    have e : lev (m + 1) ϑ (m + 1 + 1) = (ϑ + ((0:ℝ) + 1) - 1) / (m + 1) + 1 := by rw [lev]; push_cast; field_simp; ring
    push_cast at f
    rw [e]; linarith
  · rw [← h j]; linarith [a1 j, upto_mono (x := x) hb (show τ j ≤ t by simpa using hj)]
  · rw [← h j]; linarith [a2 j, upto_le_lower (x := x) hb (show t < τ j by simpa using hj)]

/-- Both scores have the same mean on every combination of groups. -/
lemma same_mean (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (v : ι → ℝ) :
    ∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β v) t = ∫ t in (0:ℝ)..1, upto B.toScore.x (mix B.toScore.β v) t := by
  classical
  have one : ∀ g, ∫ t in (0:ℝ)..1, upto A.toScore.x (A.toScore.β g) t = ∫ t in (0:ℝ)..1, upto B.toScore.x (B.toScore.β g) t := fun g => by
    have hu : IsBlend fun i => if i = g then (1:ℝ) else 0 := ⟨fun i => by positivity, by simp⟩
    have a := mean_upto A hu; have b := mean_upto B hu
    have e : A.prev (fun i => if i = g then (1:ℝ) else 0) = B.prev fun i => if i = g then (1:ℝ) else 0 := sum_congr rfl fun i _ => by rw [hAB i]
    rw [e, ← b] at a
    simpa only [upto_mix, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] using a
  simp only [upto_mix]
  rw [intervalIntegral.integral_finsetSum fun g _ => ((Nice.const (v g)).mul (nice_upto A.toScore.x (A.toScore.β g))).integrable,
    intervalIntegral.integral_finsetSum fun g _ => ((Nice.const (v g)).mul (nice_upto B.toScore.x (B.toScore.β g))).integrable]
  exact sum_congr rfl fun g _ => by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, one]

/-- `m` equations, and a convex function that is below the energy gap when they hold and loses at most `1 / (6 (m + 1)²)` at `w`. -/
theorem circle_energy (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w) (m : ℕ) :
    ∃ (R : Fin m → ι → ℝ) (G : (ι → ℝ) → ℝ), ConvexOn ℝ Set.univ G ∧
      energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) - 1 / (6 * ((m:ℝ) + 1) ^ 2) ≤ G w ∧
      ∀ v, IsBlend v → (∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g) → G v ≤ energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) := by
  have := B.toScore.nonempty hw
  have k1 : 1 ≤ m + 1 := by omega
  have k0 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hb := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg B.toScore.β_nonneg hv.1
  let F := fun v : ι → ℝ => upto B.toScore.x (mix B.toScore.β v)
  let H := fun v : ι → ℝ => upto A.toScore.x (mix A.toScore.β v)
  have nF : ∀ v, Nice (F v) := fun v => nice_upto _ _
  have nH : ∀ v, Nice (H v) := fun v => nice_upto _ _
  obtain ⟨ϑ, t0, t1, hϑ⟩ := exists_shift (f := fun t => (m + 1 : ℕ) * F w t) (measurable_const.mul (nF w).1)
  let Q : ℕ → ℝ := fun i => max 0 (min 1 (lev (m + 1) ϑ i))
  have eQ : ∀ j : Fin (m + 1), Q (j.val + 1) = lev (m + 1) ϑ (j.val + 1) := fun j => by
    have a : 0 ≤ lev (m + 1) ϑ (j.val + 1) := by rw [lev]; push_cast; exact div_nonneg (by have : (0:ℝ) ≤ j.val := Nat.cast_nonneg _; linarith) k0.le
    have b : lev (m + 1) ϑ (j.val + 1) ≤ 1 := by
      have : (j.val:ℝ) ≤ m := by exact_mod_cast (by have := j.2; omega : j.val ≤ m)
      rw [lev]; push_cast; rw [div_le_one k0]; linarith
    simp only [Q]; rw [min_eq_right b, max_eq_right a]
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := B.toScore.x) (n := m + 1) (hb hw) Q (fun j _ => le_max_left _ _)
    (fun j _ => by rw [B.toScore.sum_β hw]; exact max_le zero_le_one (min_le_left _ _))
  let s0 : ι → ℝ := fun g => split B.toScore.x (B.toScore.β g) (τ 0) (θ 0)
  let σ : (ι → ℝ) → ℝ := fun v => ∑ g, v g * s0 g - lev (m + 1) ϑ 1 
  have σw : σ w = 0 := by
    have := hR 0
    rw [eQ 0, split_mix] at this
    simp only [σ, s0, this, Fin.val_zero, zero_add, sub_self]
  have σc : ∀ (a b : ℝ) (x y : ι → ℝ), a + b = 1 → σ (a • x + b • y) = a * σ x + b * σ y := fun a b x y hab => by
    obtain rfl : b = 1 - a := by linarith
    simp only [σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sub, mul_sum, mul_assoc]; ring
  let c : ℝ → ℕ → ℝ := fun t i => lev (m + 1) ϑ (idx τ t + i)
  have nc : ∀ i, Nice fun t => c t i := fun i => by
    let P : ℕ → ℝ := fun n => lev (m + 1) ϑ (min n (m + 1 + i))
    have hm : Measurable fun t => idx τ t := by
      have e : (fun t => idx τ t) = fun t => ∑ j, if τ j ≤ t then 1 else 0 := by funext t; rw [idx, card_filter]
      rw [e]
      exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine ⟨(measurable_from_top (f := fun n => lev (m + 1) ϑ (n + i))).comp hm, |lev (m + 1) ϑ 0| + |lev (m + 1) ϑ (m + 1 + i)|, fun t => ?_⟩
    have l := lev_mono (k := m + 1) (ϑ := ϑ) (Nat.zero_le (idx τ t + i))
    have u := lev_mono (k := m + 1) (ϑ := ϑ) (show idx τ t + i ≤ m + 1 + i by have := idx_le τ t; omega)
    exact abs_le.2 ⟨by linarith [neg_abs_le (lev (m + 1) ϑ 0), abs_nonneg (lev (m + 1) ϑ (m + 1 + i))], by linarith [le_abs_self (lev (m + 1) ϑ (m + 1 + i)), abs_nonneg (lev (m + 1) ϑ 0)]⟩
  let g := fun (v : ι → ℝ) (t : ℝ) => ((F v t - F v t * F v t) - (H v t - H v t * H v t)) - (F v t - σ v - c t 0) * (c t 1 - (F v t - σ v))
  have nC : ∀ v, Nice fun t => (F v t - σ v - c t 0) * (c t 1 - (F v t - σ v)) := fun v =>
    (((nF v).sub (Nice.const _)).sub (nc 0)).mul ((nc 1).sub ((nF v).sub (Nice.const _)))
  have nD : ∀ v, Nice fun t => (F v t - F v t * F v t) - (H v t - H v t * H v t) := fun v => (nice_energy _ _).sub (nice_energy _ _)
  have nG : ∀ v, Nice (g v) := fun v => (nD v).sub (nC v)
  have cell : ∀ v, IsBlend v → (∀ j : Fin (m + 1), split B.toScore.x (mix B.toScore.β v) (τ j) (θ j) - σ v = lev (m + 1) ϑ (j.val + 1)) → ∀ t,
      c t 0 ≤ F v t - σ v ∧ F v t - σ v ≤ c t 1 := fun v hv h t => shifted_cell (hb hv) (B.toScore.sum_β hv) hθ h t
  have hRw : ∀ j : Fin (m + 1), split B.toScore.x (mix B.toScore.β w) (τ j) (θ j) - σ w = lev (m + 1) ϑ (j.val + 1) := fun j => by rw [σw, sub_zero, hR j, eQ j]
  refine ⟨fun j g => split B.toScore.x (B.toScore.β g) (τ j.succ) (θ j.succ) - s0 g, fun v => ∫ t in (0:ℝ)..1, g v t, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun v _ z _ a b ha hb' hab => ?_⟩
    simp only [smul_eq_mul]
    set ς := σ v - σ z with hς
    have nd : Nice fun t => H v t - H z t - ς := ((nH v).sub (nH z)).sub (Nice.const _)
    have nf : Nice fun t => (H v t - H z t) - (F v t - F z t) := ((nH v).sub (nH z)).sub ((nF v).sub (nF z))
    have zero : ∫ t in (0:ℝ)..1, ((H v t - H z t) - (F v t - F z t)) = 0 := by
      rw [intervalIntegral.integral_sub ((nH v).sub (nH z)).integrable ((nF v).sub (nF z)).integrable, intervalIntegral.integral_sub (nH v).integrable (nH z).integrable,
        intervalIntegral.integral_sub (nF v).integrable (nF z).integrable, same_mean A B hAB v, same_mean A B hAB z]; ring
    have key : a * (∫ t in (0:ℝ)..1, g v t) + b * (∫ t in (0:ℝ)..1, g z t) - ∫ t in (0:ℝ)..1, g (a • v + b • z) t =
        a * b * (∫ t in (0:ℝ)..1, (H v t - H z t - ς) * (H v t - H z t - ς)) + 2 * (a * b * ς) * ∫ t in (0:ℝ)..1, ((H v t - H z t) - (F v t - F z t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((Nice.const a).mul (nG v)).integrable ((Nice.const b).mul (nG z)).integrable,
        ← intervalIntegral.integral_sub (((Nice.const a).mul (nG v)).add ((Nice.const b).mul (nG z))).integrable (nG _).integrable,
        ← intervalIntegral.integral_add ((Nice.const (a * b)).mul (nd.mul nd)).integrable ((Nice.const (2 * (a * b * ς))).mul nf).integrable]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [g, F, H]
      rw [upto_comb, upto_comb, σc a b v z hab, hς]
      obtain rfl : b = 1 - a := by linarith
      ring
    rw [zero, mul_zero, add_zero] at key
    have : 0 ≤ ∫ t in (0:ℝ)..1, (H v t - H z t - ς) * (H v t - H z t - ς) := intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _
    nlinarith [mul_nonneg (mul_nonneg ha hb') this]
  · rw [energy_sub]
    show _ ≤ ∫ t in (0:ℝ)..1, g w t
    simp only [g]
    rw [intervalIntegral.integral_sub (nD w).integrable (nC w).integrable]
    have c1 : ∫ t in (0:ℝ)..1, (F w t - σ w - c t 0) * (c t 1 - (F w t - σ w)) = ∫ t in (0:ℝ)..1, hump ((m + 1 : ℕ) * F w t - ϑ) / ((m + 1 : ℕ):ℝ) ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have := cell w hw hRw t
      have e := lev_cell k1 (idx τ t) this.1 this.2
      rw [σw, sub_zero] at e ⊢; exact e
    have c2 : ∫ t in (0:ℝ)..1, hump ((m + 1 : ℕ) * F w t - ϑ) / ((m + 1 : ℕ):ℝ) ^ 2 ≤ 1 / (6 * ((m:ℝ) + 1) ^ 2) := by
      rw [intervalIntegral.integral_div]
      refine (div_le_div_of_nonneg_right hϑ (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp
    rw [c1]
    simp only [F, H] at c2 ⊢
    linarith
  · intro v hv hrow
    have hRv : ∀ j : Fin (m + 1), split B.toScore.x (mix B.toScore.β v) (τ j) (θ j) - σ v = lev (m + 1) ϑ (j.val + 1) := fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [split_mix]; simp [σ, s0]
      · have a := hrow i
        have b := hRw i.succ; have b0 := hRw 0
        simp only [mul_sub, sum_sub_distrib] at a
        rw [split_mix] at b b0 ⊢
        rw [σw, sub_zero] at b b0
        rw [← b]; simp only [σ, s0] at a ⊢
        simp only [Fin.val_zero, zero_add] at b0
        linarith
    rw [energy_sub]
    refine intervalIntegral.integral_mono_on zero_le_one (nG v).integrable (nD v).integrable fun t _ => ?_
    have := cell v hv hRv t
    have := mul_nonneg (sub_nonneg.mpr this.1) (sub_nonneg.mpr this.2)
    simp only [g, F, H] at this ⊢
    linarith

/-- **The hidden win on a circle.** If `B` wins by at most `D ≥ 0` on every blend of at most `k` groups, it wins by at most `D + 1 / (3 k²)` on every blend, at any outcome rates. -/
theorem hidden_win_circle (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D)
    (few : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : B.auroc w - A.auroc w ≤ D + 1 / (3 * (k:ℝ) ^ 2) := by
  refine at_one_half A B hAB few (fun A B hAB w hw half few => ?_) w hw h0 h1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨R, G, hG, g1, g2⟩ := circle_energy A B hAB w hw m
  let M := fun v : ι → ℝ => ∑ g, v g * ∑ s, B.pos g s
  have linM : ∀ (a b : ℝ) (x y : ι → ℝ), M (a • x + b • y) = a * M x + b * M y := fun a b x y => by
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hG' : ConvexOn ℝ Set.univ fun v => G v - 2 * D * (M v - M v * M v) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    have g := hG.2 hx hy ha hb hab
    simp only [smul_eq_mul] at g ⊢
    rw [linM]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hD (sq_nonneg (M x - M y)))]
  obtain ⟨v, hv, hc, hrow, hGv⟩ := exists_sparse_rows' R _ hG' w hw
  by_contra hlt
  push Not at hlt
  have win := win_energy A B hw (hprev w) rfl (by rw [half]; norm_num) (by rw [half]; norm_num)
  rw [half] at win
  have eM : ∀ v, M v = B.prev v := fun v => rfl
  simp only [eM, half] at hGv
  have gv := g2 v hv hrow
  have e3 : 1 / (3 * ((m + 1 : ℕ):ℝ) ^ 2) = 2 * (1 / (6 * ((m:ℝ) + 1) ^ 2)) := by push_cast; field_simp; norm_num
  rw [e3] at hlt
  have pos : 0 < energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) - 2 * D * (B.prev v - B.prev v * B.prev v) := by
    have ew : energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) = 1 / 2 * (B.auroc w - A.auroc w) := by rw [win]; ring
    rw [ew] at g1; nlinarith
  obtain ⟨-, b1, b2⟩ := energy_le_rate B hv
  obtain ⟨a0, -, -⟩ := energy_le_rate A hv
  have r0 : 0 ≤ B.prev v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (B.rate_nonneg g)
  have r1 : B.prev v ≤ 1 := by
    rw [← sub_nonneg, B.one_sub_prev hv]
    exact sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sum_nonneg fun s _ => B.neg_nonneg g s)
  have p0 : 0 < B.prev v := by
    rcases r0.lt_or_eq with h | h
    · exact h
    · rw [← h] at pos b1; linarith
  have p1 : B.prev v < 1 := by
    rcases r1.lt_or_eq with h | h
    · exact h
    · rw [h] at pos b2; linarith
  have top := few v hv (by simpa using hc) p0 p1
  rw [win_energy A B hv (hprev v) rfl p0 p1, div_le_iff₀ (by have := mul_pos p0 (sub_pos.2 p1); linarith)] at top
  nlinarith

end BlendAudit
