import BlendAudit.RatesUpper
import BlendAudit.VisitsShares

/-!
# Any shares, and rates that are comparable at every visit

The events of every visit are weighted so that on the blend half of the mass are events. The mass of a group is then no longer one, and it enters as a second, constant law. So the halving lemma for shares
applies with every visit counted twice.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The energy of laws whose mass depends on the group. -/
noncomputable def massEnergy (x : S → ℝ) (γ : ι → S → ℝ) (z v : ι → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ((∑ g, v g * z g) * upto x (mix γ v) t - upto x (mix γ v) t * upto x (mix γ v) t)

lemma nice_massEnergy (x : S → ℝ) (γ : ι → S → ℝ) (z v : ι → ℝ) : Nice fun t => (∑ g, v g * z g) * upto x (mix γ v) t - upto x (mix γ v) t * upto x (mix γ v) t :=
  ((Nice.const _).mul (nice_upto _ _)).sub ((nice_upto _ _).mul (nice_upto _ _))

/-- The pairs won after weighting are the pairs won before, times a number, whatever the mass `U` is. -/
lemma tilt_won_free (M : Model ι S) {p U : ℝ} (p0 : 0 < p) (p1 : p < 1) (U0 : 0 < U) {u v : ι → ℝ} (hu : IsBlend u) (bk : M.back (Model.odds p) u = v)
    (Z : ∑ g, u g / M.weigh (Model.odds p) g = 1 / (2 * (1 - p) * U)) : (M.tilt (Model.odds p) (Model.odds_pos p0 p1)).won u = M.won v / (4 * (p * (1 - p)) * U ^ 2) := by
  have q := sub_pos.2 p1
  have c0 := Model.odds_pos p0 p1
  have num : Model.odds p * (1 / (2 * (1 - p) * U)) * (1 / (2 * (1 - p) * U)) = 1 / (4 * (p * (1 - p)) * U ^ 2) := by rw [Model.odds]; field_simp; norm_num
  have cr : ∀ s t, credit ((M.tilt (Model.odds p) c0).x s) ((M.tilt (Model.odds p) c0).x t) = credit (M.x s) (M.x t) := fun s t => tilt_credit c0 (M.x_nonneg s) (M.x_le_one s) (M.x_nonneg t) (M.x_le_one t)
  have e : ∀ P N c : ℝ, Model.odds p * (1 / (2 * (1 - p) * U)) * P * (1 / (2 * (1 - p) * U) * N) * c = P * N * c / (4 * (p * (1 - p)) * U ^ 2) := fun P N c => by
    calc _ = Model.odds p * (1 / (2 * (1 - p) * U)) * (1 / (2 * (1 - p) * U)) * (P * N * c) := by ring
      _ = _ := by rw [num]; ring
  simp only [Model.won, M.tilt_pos_mix c0 hu, M.tilt_neg_mix c0 hu, bk, Z, cr, e, sum_div]

/-- The energy after weighting. -/
lemma tilt_energy_free (M : Model ι S) {p U : ℝ} (p0 : 0 < p) (p1 : p < 1) (U0 : 0 < U) {u v z : ι → ℝ} (hz : ∑ g, v g * z g = U) (h : ∀ g, u g = v g * (M.weigh (Model.odds p) g / (2 * (1 - p))) / U) (x : S → ℝ) :
    energy x (mix (M.tilt (Model.odds p) (Model.odds_pos p0 p1)).toScore.β u) = massEnergy x (M.even p) z v / U ^ 2 := by
  have e : ∀ t, upto x (mix (M.tilt (Model.odds p) (Model.odds_pos p0 p1)).toScore.β u) t = upto x (mix (M.even p) v) t / U := fun t => by
    rw [upto_mix, upto_mix, sum_div]
    refine sum_congr rfl fun g _ => ?_
    have : upto x (M.even p g) t = M.weigh (Model.odds p) g / (2 * (1 - p)) * upto x ((M.tilt (Model.odds p) (Model.odds_pos p0 p1)).toScore.β g) t := by
      simp only [upto, mul_sum]; exact sum_congr rfl fun s _ => by rw [M.even_tilt p0 p1]; ring
    rw [this, h]; ring
  unfold energy massEnergy
  rw [hz, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [e]; field_simp

/-- **The pairs won, read off the weighted laws,** on every blend, whatever its event rate is. -/
lemma won_even_free (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {v : ι → ℝ} (hv : IsBlend v) :
    2 * (B.won v - A.won v) = 4 * (p * (1 - p)) * (massEnergy (fun s => tiltMap (Model.odds p) (B.x s)) (B.even p) (fun g => ∑ s, B.even p g s) v -
      massEnergy (fun s => tiltMap (Model.odds p) (A.x s)) (A.even p) (fun g => ∑ s, B.even p g s) v) := by
  have q := sub_pos.2 p1
  have c0 := Model.odds_pos p0 p1
  have same : ∀ g, A.weigh (Model.odds p) g = B.weigh (Model.odds p) g := fun g => by rw [A.weigh_eq, B.weigh_eq, hAB g]
  have zz : ∀ g, ∑ s, B.even p g s = B.weigh (Model.odds p) g / (2 * (1 - p)) := fun g => by
    simp only [B.even_tilt p0 p1]; rw [← mul_sum]
    have : ∑ s, (B.tilt (Model.odds p) (Model.odds_pos p0 p1)).toScore.β g s = 1 := (B.tilt _ (Model.odds_pos p0 p1)).toScore.mass g
    rw [this, mul_one]
  set U := ∑ g, v g * (∑ s, B.even p g s) with hU
  have wp := fun g => B.weigh_pos c0 g
  have U0 : 0 < U := by
    refine lt_of_le_of_ne (sum_nonneg fun g _ => mul_nonneg (hv.1 g) (by rw [zz]; exact (div_pos (wp g) (by linarith)).le)) fun h => ?_
    have a := (sum_eq_zero_iff_of_nonneg fun g _ => mul_nonneg (hv.1 g) (by rw [zz]; exact (div_pos (wp g) (by linarith)).le)).1 h.symm
    have b : ∀ g, v g = 0 := fun g => (mul_eq_zero.1 (a g (mem_univ g))).resolve_right (by rw [zz]; exact (div_pos (wp g) (by linarith)).ne')
    have := hv.2; simp [b] at this
  obtain ⟨u, hu'⟩ : ∃ u : ι → ℝ, ∀ g, u g = v g * (B.weigh (Model.odds p) g / (2 * (1 - p))) / U := ⟨_, fun _ => rfl⟩
  have hu : IsBlend u := ⟨fun g => by rw [hu']; exact div_nonneg (mul_nonneg (hv.1 g) (div_pos (wp g) (by linarith)).le) U0.le, by
    simp only [hu']; rw [← sum_div]; simp only [← zz]; exact div_self U0.ne'⟩
  have dv : ∀ g, u g / B.weigh (Model.odds p) g = v g * (1 / (2 * (1 - p) * U)) := fun g => by have := (wp g).ne'; rw [hu']; field_simp
  have Z : ∑ g, u g / B.weigh (Model.odds p) g = 1 / (2 * (1 - p) * U) := by rw [sum_congr rfl fun g _ => dv g, ← sum_mul, hv.2, one_mul]
  have back : B.back (Model.odds p) u = v := by
    funext g; rw [Model.back, Z, dv]; field_simp
  have ZA : ∑ g, u g / A.weigh (Model.odds p) g = 1 / (2 * (1 - p) * U) := by rw [← Z]; exact sum_congr rfl fun g _ => by rw [same]
  have backA : A.back (Model.odds p) u = v := by rw [← back]; funext g; simp only [Model.back, same]
  have key := won_energy (A.tilt (Model.odds p) c0) (B.tilt (Model.odds p) c0) (fun g => by simp only [Model.tilt, ← sum_div, ← mul_sum, same, hAB g]) hu
  rw [tilt_won_free B p0 p1 U0 hu back Z, tilt_won_free A p0 p1 U0 hu backA ZA, tilt_energy_free B p0 p1 U0 hU.symm hu', tilt_energy_free A p0 p1 U0 hU.symm fun g => by rw [hu', same]] at key
  have pq := (mul_pos p0 q).ne'
  have key' : 2 * (B.won v - A.won v) / (4 * (p * (1 - p)) * U ^ 2) =
      (massEnergy (B.tilt (Model.odds p) c0).toScore.x (B.even p) (fun g => ∑ s, B.even p g s) v - massEnergy (A.tilt (Model.odds p) c0).toScore.x (A.even p) (fun g => ∑ s, B.even p g s) v) / U ^ 2 := by
    rw [sub_div, ← key]; ring
  rw [div_eq_div_iff (by positivity) (by positivity)] at key'
  have : U ^ 2 ≠ 0 := by positivity
  refine mul_right_cancel₀ this (key'.trans ?_)
  show _ = 4 * (p * (1 - p)) * (massEnergy (B.tilt (Model.odds p) c0).toScore.x _ _ v - massEnergy (A.tilt (Model.odds p) c0).toScore.x _ _ v) * U ^ 2
  ring

/-- The cost of a move for one visit, centred by the mass. -/
noncomputable def centredSq (x : T → ℝ) (γ : ι → T → ℝ) (z y : ι → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (signedAt x γ t y - (∑ g, y g * z g) / 2) * (signedAt x γ t y - (∑ g, y g * z g) / 2)

lemma nice_centred (x : T → ℝ) (γ : ι → T → ℝ) (z y : ι → ℝ) : Nice fun t => (signedAt x γ t y - (∑ g, y g * z g) / 2) * (signedAt x γ t y - (∑ g, y g * z g) / 2) :=
  ((nice_signed x γ y).sub (Nice.const _)).mul ((nice_signed x γ y).sub (Nice.const _))

/-- A convex function touches the difference of two energies with masses. -/
lemma touching_free (xA : S → ℝ) (α : ι → S → ℝ) (xB : T → ℝ) (γ : ι → T → ℝ) (z x : ι → ℝ) :
    ∃ G : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ G ∧ G x = massEnergy xB γ z x - massEnergy xA α z x ∧
      ∀ v, G v = massEnergy xB γ z v - massEnergy xA α z v + centredSq xB γ z fun g => v g - x g := by
  let μ := fun v : ι → ℝ => ∑ g, v g * z g
  let fA := fun v : ι → ℝ => upto xA (mix α v)
  let fB := fun v : ι → ℝ => upto xB (mix γ v)
  have nA : ∀ v, Nice (fA v) := fun v => nice_upto _ _
  have nB : ∀ v, Nice (fB v) := fun v => nice_upto _ _
  let c : (ι → ℝ) → ℝ → ℝ := fun v t => ((μ v * fB v t - fB v t * fB v t) - (μ v * fA v t - fA v t * fA v t)) + ((fB v t - fB x t) - (μ v - μ x) / 2) * ((fB v t - fB x t) - (μ v - μ x) / 2)
  have ncen : ∀ v, Nice fun t => ((fB v t - fB x t) - (μ v - μ x) / 2) * ((fB v t - fB x t) - (μ v - μ x) / 2) := fun v => (((nB v).sub (nB x)).sub (Nice.const _)).mul (((nB v).sub (nB x)).sub (Nice.const _))
  have nc : ∀ v, Nice (c v) := fun v => ((nice_massEnergy xB γ z v).sub (nice_massEnergy xA α z v)).add (ncen v)
  have sq : ∀ v, ∫ t in (0:ℝ)..1, c v t = massEnergy xB γ z v - massEnergy xA α z v + centredSq xB γ z fun g => v g - x g := fun v => by
    have e : centredSq xB γ z (fun g => v g - x g) = ∫ t in (0:ℝ)..1, ((fB v t - fB x t) - (μ v - μ x) / 2) * ((fB v t - fB x t) - (μ v - μ x) / 2) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have a : signedAt xB γ t (fun g => v g - x g) = fB v t - fB x t := by
        show ∑ g, (v g - x g) * upto xB (γ g) t = _
        simp only [fB, upto_mix, sub_mul, sum_sub_distrib]
      have b : ∑ g, (v g - x g) * z g = μ v - μ x := by simp only [μ, sub_mul, sum_sub_distrib]
      simp only [a, b]
    rw [e, massEnergy, massEnergy, ← intervalIntegral.integral_sub (nice_massEnergy _ _ _ _).integrable (nice_massEnergy _ _ _ _).integrable,
      ← intervalIntegral.integral_add ((nice_massEnergy _ _ _ _).sub (nice_massEnergy _ _ _ _)).integrable (ncen v).integrable]
  refine ⟨fun v => ∫ t in (0:ℝ)..1, c v t, ⟨convex_univ, fun y _ w _ a b ha hb hab => ?_⟩, ?_, sq⟩
  · simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((Nice.const a).mul (nc y)).integrable ((Nice.const b).mul (nc w)).integrable]
    refine intervalIntegral.integral_mono_on zero_le_one (nc _).integrable (((Nice.const a).mul (nc y)).add ((Nice.const b).mul (nc w))).integrable fun t _ => ?_
    have eB : fB (a • y + b • w) t = a * fB y t + b * fB w t := upto_comb ..
    have eA : fA (a • y + b • w) t = a * fA y t + b * fA w t := upto_comb ..
    have eμ : μ (a • y + b • w) = a * μ y + b * μ w := by
      simp only [μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    simp only [c]; rw [eA, eB, eμ]
    obtain rfl : b = 1 - a := by linarith
    have := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (fA y t - fA w t - (μ y - μ w) / 2))
    generalize fA y t = p1 at *; generalize fA w t = p2 at *; generalize fB y t = q1 at *; generalize fB w t = q2 at *; generalize fB x t = q3 at *
    generalize μ y = m1 at *; generalize μ w = m2 at *; generalize μ x = m3 at *
    linear_combination this
  · show ∫ t in (0:ℝ)..1, c x t = _
    have e : (fun g => x g - x g) = (0 : ι → ℝ) := by funext g; simp
    rw [sq, e]; simp [centredSq]

/-- The centred cost of a visit is at most two plain costs of laws with mass one. -/
lemma centred_le (x : T → ℝ) (x1 : ∀ s, x s ≤ 1) (γ : ι → T → ℝ) {R : ℝ} (R0 : 0 < R) (y : ι → ℝ) :
    centredSq x γ (fun g => ∑ s, γ g s) y ≤ 2 * R ^ 2 * signedSq (Sum.elim x fun _ : Unit => 1) (fun g => Sum.elim (fun s => γ g s / R) fun _ => 1 - (∑ s, γ g s) / R) y +
      R ^ 2 / 2 * signedSq (Sum.elim (fun _ : T => 0) fun _ : Unit => 1) (fun g => Sum.elim (fun s => γ g s / R) fun _ => 1 - (∑ s, γ g s) / R) y := by
  set β' : ι → T ⊕ Unit → ℝ := fun g => Sum.elim (fun s => γ g s / R) fun _ => 1 - (∑ s, γ g s) / R with hβ
  have nn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff, measure_singleton]
  have e1 : signedSq (Sum.elim x fun _ : Unit => 1) β' y = ∫ t in (0:ℝ)..1, (signedAt x γ t y / R) * (signedAt x γ t y / R) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [nn] with t ht h
    rw [Set.uIoc_of_le zero_le_one] at h
    have one : step 1 t = 0 := if_neg (not_le.2 (lt_of_le_of_ne h.2 ht))
    have : signedAt (Sum.elim x fun _ : Unit => 1) β' t y = signedAt x γ t y / R := by
      show ∑ g, y g * upto _ (β' g) t = (∑ g, y g * upto x (γ g) t) / R
      rw [sum_div]
      refine sum_congr rfl fun g _ => ?_
      have : upto (Sum.elim x fun _ : Unit => 1) (β' g) t = upto x (γ g) t / R := by
        unfold upto; rw [Fintype.sum_sum_type]
        simp only [hβ, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton, one, mul_zero, add_zero]
        rw [sum_div]; exact sum_congr rfl fun s _ => by ring
      rw [this]; ring
    rw [this]
  have e2 : signedSq (Sum.elim (fun _ : T => 0) fun _ : Unit => 1) β' y = ((∑ g, y g * ∑ s, γ g s) / R) * ((∑ g, y g * ∑ s, γ g s) / R) := by
    have : signedSq (Sum.elim (fun _ : T => 0) fun _ : Unit => 1) β' y = ∫ _t in (0:ℝ)..1, ((∑ g, y g * ∑ s, γ g s) / R) * ((∑ g, y g * ∑ s, γ g s) / R) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [nn] with t ht h
      rw [Set.uIoc_of_le zero_le_one] at h
      have one : step 1 t = 0 := if_neg (not_le.2 (lt_of_le_of_ne h.2 ht))
      have zero : step 0 t = 1 := if_pos h.1.le
      have : signedAt (Sum.elim (fun _ : T => 0) fun _ : Unit => 1) β' t y = (∑ g, y g * ∑ s, γ g s) / R := by
        show ∑ g, y g * upto _ (β' g) t = _
        rw [sum_div]
        refine sum_congr rfl fun g _ => ?_
        have : upto (Sum.elim (fun _ : T => 0) fun _ : Unit => 1) (β' g) t = (∑ s, γ g s) / R := by
          unfold upto; rw [Fintype.sum_sum_type]
          simp only [hβ, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton, one, zero, mul_zero, add_zero, mul_one]
          rw [sum_div]
        rw [this]; ring
      rw [this]
    rw [this]; simp
  rw [e1, e2, ← intervalIntegral.integral_const_mul]
  have ns := nice_signed x γ y
  have nd : Nice fun t => 2 * R ^ 2 * (signedAt x γ t y / R * (signedAt x γ t y / R)) := by
    have : Nice fun t => signedAt x γ t y / R := by simpa only [div_eq_mul_inv] using ns.mul (Nice.const R⁻¹)
    exact (Nice.const _).mul (this.mul this)
  set M := ∑ g, y g * ∑ s, γ g s
  have c : ∫ _t in (0:ℝ)..1, R ^ 2 / 2 * (M / R * (M / R)) = R ^ 2 / 2 * (M / R * (M / R)) := by simp
  rw [← c, ← intervalIntegral.integral_add nd.integrable (Nice.const _).integrable]
  refine intervalIntegral.integral_mono_on zero_le_one (nice_centred x γ _ y).integrable (nd.add (Nice.const _)).integrable fun t _ => ?_
  have h1 : 2 * R ^ 2 * (signedAt x γ t y / R * (signedAt x γ t y / R)) + R ^ 2 / 2 * (M / R * (M / R)) = 2 * signedAt x γ t y ^ 2 + M ^ 2 / 2 := by field_simp
  rw [h1]
  change (signedAt x γ t y - M / 2) * (signedAt x γ t y - M / 2) ≤ _
  nlinarith [sq_nonneg (signedAt x γ t y + M / 2)]

/-- **Rare events, any shares.** Let the odds of the event at each visit lie within a factor `R` of each other. With `σ j = m j √(p j (1 - p j))` for the rates `p` on the blend `w` and any set `O` of visits, the hidden
win is at most `4194304 R² ((∑_O σ)² + k ∑_{not O} σ²) / (k² ∑ σ²)`. No constant depends on the rates. -/
theorem visits_shares_odds {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (O : Finset (Fin J)) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D R : ℝ} (hD : 0 ≤ D) (hR : 1 ≤ R)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, 0 < (B j).prev w ∧ (B j).prev w < 1) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w)
    (odds : ∀ j g h, (∑ s, (B j).pos g s) * (1 - ∑ s, (B j).pos h s) ≤ R * ((∑ s, (B j).pos h s) * (1 - ∑ s, (B j).pos g s))) :
    pooled m B w - pooled m A w ≤ D + 4194304 * R ^ 2 * (((∑ j ∈ O, m j * √((B j).pairs w)) ^ 2 + k * ∑ j ∈ Oᶜ, m j ^ 2 * (B j).pairs w) / ∑ j, m j ^ 2 * (B j).pairs w) / (k:ℝ) ^ 2 := by
  classical
  have R0 : 0 < R := by linarith
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let p : Fin J → ℝ := fun j => (B j).prev w
  have pp : ∀ j, 0 < (B j).pairs w := fun j => mul_pos (rate j).1 (sub_pos.2 (rate j).2)
  let σ : Fin J → ℝ := fun j => m j * √((B j).pairs w)
  have σ0 : ∀ j, 0 ≤ σ j := fun j => mul_nonneg (m0 j) (Real.sqrt_nonneg _)
  have σ2 : ∀ j, σ j ^ 2 = m j ^ 2 * (B j).pairs w := fun j => by simp only [σ]; rw [mul_pow, Real.sq_sqrt (pp j).le]
  have σne : ∃ j, σ j ≠ 0 := by
    by_contra c; push Not at c
    exact N0.ne' (sum_eq_zero fun j _ => by rw [← σ2, c j]; ring)
  simp only [← σ2] at N0 ⊢
  change pooled m B w - pooled m A w ≤ D + 4194304 * R ^ 2 * (((∑ j ∈ O, σ j) ^ 2 + k * ∑ j ∈ Oᶜ, σ j ^ 2) / ∑ j, σ j ^ 2) / (k:ℝ) ^ 2
  set Q := ∑ j, σ j ^ 2 with hQ
  set E := ∑ j ∈ Oᶜ, σ j ^ 2 with hE
  set P := (∑ j ∈ O, σ j) ^ 2 with hP
  have E0 : 0 ≤ E := sum_nonneg fun j _ => sq_nonneg _
  have P0 : 0 ≤ P := sq_nonneg _
  let γ : Fin J → ι → T → ℝ := fun j => (B j).even (p j)
  let xB : Fin J → T → ℝ := fun j s => tiltMap (Model.odds (p j)) ((B j).x s)
  let z : Fin J → ι → ℝ := fun j g => ∑ s, γ j g s
  have γ0 : ∀ j g s, 0 ≤ γ j g s := fun j => (B j).even_nonneg (rate j).1 (rate j).2
  have xB1 : ∀ j s, xB j s ≤ 1 := fun j s => ((B j).tilt_range (rate j).1 (rate j).2 s).2
  have zR : ∀ j g, z j g ≤ R := fun j g => by
    obtain ⟨p0, p1⟩ := rate j
    have q := sub_pos.2 p1
    have r0 := (B j).rate_nonneg; have r1 := (B j).rate_le_one
    have a : ∑ s, (B j).pos g s ≤ R * p j := by
      calc _ = ∑ h, w h * ∑ s, (B j).pos g s := by rw [← sum_mul, hw.2, one_mul]
        _ ≤ ∑ h, w h * (R * ∑ s, (B j).pos h s) := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by nlinarith [odds j g h, mul_nonneg (mul_nonneg (r0 g) (r0 h)) (sub_nonneg.2 hR)]) (hw.1 h)
        _ = _ := by simp only [p, Model.prev]; rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
    have b : 1 - ∑ s, (B j).pos g s ≤ R * (1 - p j) := by
      calc _ = ∑ h, w h * (1 - ∑ s, (B j).pos g s) := by rw [← sum_mul, hw.2, one_mul]
        _ ≤ ∑ h, w h * (R * (1 - ∑ s, (B j).pos h s)) := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by
            nlinarith [odds j h g, mul_nonneg (mul_nonneg (sub_nonneg.2 (r1 g)) (sub_nonneg.2 (r1 h))) (sub_nonneg.2 hR)]) (hw.1 h)
        _ = _ := by
          have : ∑ h, w h * (R * (1 - ∑ s, (B j).pos h s)) = R * (∑ h, w h - ∑ h, w h * ∑ s, (B j).pos h s) := by
            rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun h _ => by ring
          rw [this, hw.2]; rfl
    show ∑ s, (B j).even (p j) g s ≤ R
    rw [(B j).even_mass p0 p1]
    have a' : (∑ s, (B j).pos g s) / (2 * p j) ≤ R / 2 := by rw [div_le_div_iff₀ (by simp only [p]; linarith) two_pos]; linarith
    have b' : (1 - ∑ s, (B j).pos g s) / (2 * (1 - p j)) ≤ R / 2 := by rw [div_le_div_iff₀ (by simp only [p]; linarith) two_pos]; linarith
    linarith
  let F : (ι → ℝ) → ℝ := fun v => 2 * (∑ j, m j ^ 2 * (B j).won v - ∑ j, m j ^ 2 * (A j).won v) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs v
  let cost : (ι → ℝ) → ℝ := fun y => ∑ j, 4 * σ j ^ 2 * centredSq (xB j) (γ j) (z j) y
  let ε : Fin J → (ι → ℝ) → ℝ := fun j v => massEnergy (xB j) (γ j) (z j) v - massEnergy (fun s => tiltMap (Model.odds (p j)) ((A j).x s)) ((A j).even (p j)) (z j) v
  have form : ∀ v, IsBlend v → F v = ∑ j, 4 * σ j ^ 2 * ε j v - 2 * D * ∑ j, m j ^ 2 * (B j).pairs v := fun v hv => by
    simp only [F]; congr 1
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := won_even_free (A j) (B j) (hAB j) (rate j).1 (rate j).2 hv
    rw [← mul_sub, mul_left_comm, this, σ2]; simp only [ε, Model.pairs, p, xB, γ, z]; ring
  have touch : Touches F cost := fun x hx => by
    choose G g1 g2 g3 using fun j => touching_free (fun s => tiltMap (Model.odds (p j)) ((A j).x s)) ((A j).even (p j)) (xB j) (γ j) (z j) x
    refine ⟨fun v => ∑ j, 4 * σ j ^ 2 * G j v - 2 * D * ∑ j, m j ^ 2 * (B j).pairs v, ⟨convex_univ, fun y _ u _ a b ha hb hab => ?_⟩, ?_, fun v hv => ?_⟩
    · have i1 : ∑ j, 4 * σ j ^ 2 * G j (a • y + b • u) ≤ a * ∑ j, 4 * σ j ^ 2 * G j y + b * ∑ j, 4 * σ j ^ 2 * G j u := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have := (g1 j).2 (Set.mem_univ y) (Set.mem_univ u) ha hb hab
        simp only [smul_eq_mul] at this
        calc _ ≤ 4 * σ j ^ 2 * (a * G j y + b * G j u) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have i2 : a * ∑ j, m j ^ 2 * (B j).pairs y + b * ∑ j, m j ^ 2 * (B j).pairs u ≤ ∑ j, m j ^ 2 * (B j).pairs (a • y + b • u) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have l : (B j).prev (a • y + b • u) = a * (B j).prev y + b * (B j).prev u := by
          simp only [Model.prev, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
        have : a * (B j).pairs y + b * (B j).pairs u ≤ (B j).pairs (a • y + b • u) := by
          simp only [Model.pairs]; rw [l]
          obtain rfl : b = 1 - a := by linarith
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((B j).prev y - (B j).prev u))]
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (m j))]
      simp only [smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left i2 (by linarith : 0 ≤ 2 * D)]
    · simp only [form x hx, g2]; rfl
    · refine le_of_eq ?_
      rw [form v hv]
      simp only [g3, mul_add, sum_add_distrib, cost, ε]; ring
  let c : ℕ → ℝ := fun n => 16384 * R ^ 2 * (P + n * E)
  have cheap : CheapHalf cost c := fun L hL => by
    let β' : Fin J ⊕ Fin J → L → T ⊕ Unit → ℝ := fun j g => Sum.elim (fun s => γ (Sum.elim id id j) g s / R) fun _ => 1 - (∑ s, γ (Sum.elim id id j) g s) / R
    let x' : Fin J ⊕ Fin J → T ⊕ Unit → ℝ := Sum.elim (fun j => Sum.elim (xB j) fun _ => 1) fun _ => Sum.elim (fun _ => 0) fun _ => 1
    let σ' : Fin J ⊕ Fin J → ℝ := Sum.elim σ σ
    obtain ⟨U, dimU, hU⟩ := half_shares (ι := L) (by rwa [Fintype.card_coe]) x'
      (by rintro (j | j) (s | s) <;> simp [x', xB1]) β'
      (by
        rintro j g (s | s)
        · exact div_nonneg (γ0 _ _ _) R0.le
        · exact sub_nonneg.2 ((div_le_one R0).2 (zR _ _)))
      (fun j g => by simp only [β', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton, ← sum_div]; ring) σ'
      (by rintro (j | j); exacts [σ0 j, σ0 j]) (by obtain ⟨j, hj⟩ := σne; exact ⟨.inl j, hj⟩) (O.disjSum O)
    rw [Fintype.card_coe] at dimU hU
    refine ⟨U, dimU, fun y y0 yU => ⟨(hU _ yU).1, ?_⟩⟩
    have h := (hU _ yU).2
    have L0 : (0:ℝ) < L.card := by exact_mod_cast hL
    have com : (O.disjSum O)ᶜ = Oᶜ.disjSum Oᶜ := by ext (j | j) <;> simp
    have s1 : ∑ j ∈ O.disjSum O, σ' j = 2 * ∑ j ∈ O, σ j := by rw [sum_disjSum]; simp only [σ', Sum.elim_inl, Sum.elim_inr]; ring
    have s2 : ∑ j ∈ (O.disjSum O)ᶜ, σ' j ^ 2 = 2 * E := by rw [com, sum_disjSum]; simp only [σ', Sum.elim_inl, Sum.elim_inr, hE]; ring
    rw [s1, s2, Fintype.sum_sum_type] at h
    set Y := ∑ i : L, y i ^ 2 with hY
    have Y0 : 0 ≤ Y := sum_nonneg fun i _ => sq_nonneg _
    set X1 := ∑ j, σ' (.inl j) ^ 2 * signedSq (x' (.inl j)) (β' (.inl j)) (fun i : L => y i) with hX1
    set X2 := ∑ j, σ' (.inr j) ^ 2 * signedSq (x' (.inr j)) (β' (.inr j)) (fun i : L => y i) with hX2
    have h : X1 + X2 ≤ 512 * ((2 * ∑ j ∈ O, σ j) ^ 2 + L.card * (2 * E)) / L.card * Y := h
    have X20 : 0 ≤ X2 := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (signedSq_nonneg _ _ _)
    have up : cost y ≤ 8 * R ^ 2 * (X1 + X2) := by
      have : cost y ≤ 8 * R ^ 2 * X1 + 2 * R ^ 2 * X2 := by
        simp only [cost, hX1, hX2, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have a := centred_le (xB j) (xB1 j) (γ j) R0 y
        rw [signedSq_on _ _ L y0, signedSq_on _ _ L y0] at a
        calc _ ≤ 4 * σ j ^ 2 * _ := mul_le_mul_of_nonneg_left a (by positivity)
          _ = _ := by simp only [σ', x', β', Sum.elim_inl, Sum.elim_inr, id]; ring
      nlinarith [mul_nonneg (sq_nonneg R) X20]
    refine (up.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
    have : 8 * R ^ 2 * (512 * ((2 * ∑ j ∈ O, σ j) ^ 2 + L.card * (2 * E)) / L.card * Y) = 4096 * R ^ 2 * (4 * P + 2 * (L.card * E)) / L.card * Y := by rw [hP]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ L0.le) Y0
    simp only [c]
    nlinarith [mul_nonneg (sq_nonneg R) (mul_nonneg L0.le E0)]
  have one : 1 ≤ (P + k * E) / Q := by
    rw [one_le_div N0, hQ, ← sum_add_sum_compl O, ← hE]
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have : ∑ j ∈ O, σ j ^ 2 ≤ P := sum_sq_le_sq_sum_of_nonneg fun j _ => σ0 j
    nlinarith [mul_le_mul_of_nonneg_right k1 E0]
  by_cases h7 : 7 ≤ k
  · obtain ⟨v, hv, hc, le⟩ := merge_rounds touch (c := c) (fun n => by simp only [c]; positivity)
      (fun a b h => by
        have : (a:ℝ) ≤ b := by exact_mod_cast h
        simp only [c]; gcongr) cheap h7 (fun n hkn => by
        have : (k:ℝ) ≤ n := by exact_mod_cast hkn
        simp only [c]; nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg R) P0)]) w hw
    have zero : F v ≤ 0 := pooled_nonpos m A B hAB hv (H v hv hc)
    have fw : F w = 2 * (∑ j, m j ^ 2 * (B j).won w - ∑ j, m j ^ 2 * (A j).won w) - 2 * D * Q := by simp only [F, hQ, σ2]
    have Nw : ∑ j, m j ^ 2 * (B j).pairs w = Q := by simp only [hQ, σ2]
    rw [pooled_diff m A B hAB, Nw, div_le_iff₀ N0]
    have e : 512 * (c k / (k:ℝ) ^ 2) = 2 * (4194304 * R ^ 2 * ((P + k * E) / Q) / (k:ℝ) ^ 2 * Q) := by simp only [c]; field_simp; ring
    rw [fw, e] at le
    linarith
  · have a := (pooled_mem m B hw).2
    have b := (pooled_mem m A hw).1
    have k7 : (k:ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
    have big : (1:ℝ) ≤ 4194304 * R ^ 2 * ((P + k * E) / Q) / (k:ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have k2 : (k:ℝ) ^ 2 ≤ 36 := by nlinarith
      have r2 : (1:ℝ) ≤ R ^ 2 := by nlinarith
      nlinarith [mul_le_mul r2 one zero_le_one (by positivity)]
    linarith

end BlendAudit
