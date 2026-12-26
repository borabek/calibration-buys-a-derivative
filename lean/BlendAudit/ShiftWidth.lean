import BlendAudit.AnyRate
import BlendAudit.BoundedShifts

/-!
# Small shifts with the constant 1/6

The change of a distribution function between two matched levels is at most the distance to the nearer level, and the mean square of this distance is `1/12`. So the law of small shifts holds with
`W² / (24 p (1 - p) m²)`, and with `W² / (6 m²)` if all groups have the same outcome rate.
-/

open Finset MeasureTheory

namespace BlendAudit

lemma near_fract (y ϑ : ℝ) : near (y - Int.fract ϑ) = near (y - ϑ) := by
  have : y - Int.fract ϑ = y - ϑ + (⌊ϑ⌋ : ℤ) := by rw [Int.fract]; ring
  rw [this]; simpa using (near_periodic.int_mul ⌊ϑ⌋) (y - ϑ)

/-- Some shift is at least as good as the mean. -/
lemma exists_near_level {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ ϑ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∫ t in (0:ℝ)..1, near (f t - ϑ) ≤ 1 / 12 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hm : Measurable (Function.uncurry fun ϑ t : ℝ => near (f t - ϑ)) :=
    measurable_near.comp ((hf.comp measurable_snd).sub measurable_fst)
  have hi : Integrable (Function.uncurry fun ϑ t : ℝ => near (f t - ϑ)) (μ.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (by norm_num) (near_bounds (f z.2 - z.1)).1, (near_bounds _).2⟩
  obtain ⟨ϑ, h⟩ := exists_le_integral hi.integral_prod_left
  have e : ∫ ϑ, ∫ t, near (f t - ϑ) ∂μ ∂μ = 1 / 12 := by
    rw [integral_integral_swap hi]
    have : ∀ t, ∫ ϑ, near (f t - ϑ) ∂μ = 1 / 12 := fun t => by
      rw [← integral_near_shift (f t), intervalIntegral.integral_of_le zero_le_one]
    simp [this]
  refine ⟨Int.fract ϑ, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  simp only [near_fract]
  rw [intervalIntegral.integral_of_le zero_le_one, ← e]
  exact h

/-- In a cell a number that is at most both distances to the ends is at most the distance to the nearest shifted level. -/
lemma shl_near {m : ℕ} {ϑ : ℝ} (hm : 1 ≤ m) (i : ℕ) {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h1 : shl m ϑ i ≤ y) (h2 : y ≤ shl m ϑ (i + 1)) (z0 : 0 ≤ z)
    (hz1 : z ≤ y - shl m ϑ i) (hz2 : z ≤ shl m ϑ (i + 1) - y) : z * z ≤ near (m * y - ϑ) / (m:ℝ) ^ 2 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set n := ⌊m * y - ϑ + 1 / 2⌋ with hn
  set l := (ϑ + n) / (m:ℝ) with hl
  have e : near (m * y - ϑ) / (m:ℝ) ^ 2 = (y - l) * (y - l) := by rw [near_eq, ← hn, hl]; field_simp; ring
  rw [e]
  have key : z ≤ |y - l| := by
    rcases le_or_gt n ((i:ℤ) - 1) with c | c
    · -- the lower end is not below the level
      have c' : (n:ℝ) ≤ i - 1 := by exact_mod_cast c
      have : l ≤ (ϑ + i - 1) / m := div_le_div_of_nonneg_right (by linarith) m0.le
      have : min 1 l ≤ shl m ϑ i := min_le_min le_rfl (this.trans (le_max_right _ _))
      rcases le_total l 1 with q | q
      · rw [min_eq_right q] at this; exact (by linarith : z ≤ y - l).trans (le_abs_self _)
      · rw [min_eq_left q] at this; exact (by linarith : z ≤ 0).trans (abs_nonneg _)
    · have c' : (i:ℝ) ≤ n := by exact_mod_cast (by omega : (i:ℤ) ≤ n)
      have : (ϑ + (i + 1 : ℕ) - 1) / m ≤ l := div_le_div_of_nonneg_right (by push_cast; linarith) m0.le
      have : shl m ϑ (i + 1) ≤ max 0 l := (min_le_right _ _).trans (max_le_max le_rfl this)
      rcases le_total 0 l with q | q
      · rw [max_eq_right q] at this; rw [abs_sub_comm]; exact (by linarith : z ≤ l - y).trans (le_abs_self _)
      · rw [max_eq_left q] at this; exact (by linarith : z ≤ 0).trans (abs_nonneg _)
  calc z * z ≤ |y - l| * |y - l| := mul_le_mul key key z0 (abs_nonneg _)
    _ = _ := abs_mul_abs_self _

section laws
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Rows that control a change of the weights by its room `ω`: with `m` rows the signed distribution function has squared norm at most `W² / (12 m²)`, where `W = ∑ ω`. -/
lemma width_rows_near (B : Score ι T) {ω : ι → ℝ} (ω0 : ∀ g, 0 ≤ ω g) (W0 : 0 < ∑ g, ω g) (m : ℕ) (hm : 1 ≤ m) :
    ∃ R : Fin m → ι → ℝ, ∀ y : ι → ℝ, (∀ g, |y g| ≤ ω g) → ∑ g, y g = 0 → (∀ j, ∑ g, y g * R j g = 0) →
      ∫ t in (0:ℝ)..1, upto B.x (mix B.β y) t * upto B.x (mix B.β y) t ≤ (∑ g, ω g) ^ 2 / (12 * (m:ℝ) ^ 2) := by
  set W := ∑ g, ω g with hW
  let ρ : ι → ℝ := fun g => ω g / W
  have hρ : IsBlend ρ := ⟨fun g => div_nonneg (ω0 g) W0.le, by simp only [ρ]; rw [← sum_div, ← hW, div_self W0.ne']⟩
  have := B.nonempty hρ
  have hb := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg B.β_nonneg hv.1
  obtain ⟨ϑ, t0, t1, hϑ⟩ := exists_near_level (f := fun t => m * upto B.x (mix B.β ρ) t) (measurable_const.mul (nice_upto B.x (mix B.β ρ)).1)
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := B.x) (n := m) (hb hρ) (shl m ϑ) (fun j _ => shl_nonneg j) (fun j _ => by rw [B.sum_β hρ]; exact shl_le_one j)
  have cell : ∀ v, IsBlend v → Reach B.x (mix B.β v) τ θ (shl m ϑ) → ∀ t, shl m ϑ (idx τ t) ≤ upto B.x (mix B.β v) t ∧ upto B.x (mix B.β v) t ≤ shl m ϑ (idx τ t + 1) := fun v hv h t =>
    (h.cell hθ (hb hv) (fun i j hij _ => shl_mono i j hij) (shl_zero t1) ((B.sum_β hv).trans (shl_top hm t0).symm) t).1
  refine ⟨fun j g => split B.x (B.β g) (τ j) (θ j), fun y hy hs hrow => ?_⟩
  -- the room plus and minus the change are blends too, and all three sit in one cell
  have twin : ∀ c : ℝ, (c = 1 ∨ c = -1) → IsBlend (fun g => ρ g + c * (y g / W)) ∧ Reach B.x (mix B.β fun g => ρ g + c * (y g / W)) τ θ (shl m ϑ) := fun c hc => by
    refine ⟨⟨fun g => ?_, ?_⟩, fun j => ?_⟩
    · have := abs_le.1 (hy g)
      have e : ρ g + c * (y g / W) = (ω g + c * y g) / W := by simp only [ρ]; ring
      show 0 ≤ ρ g + c * (y g / W)
      rw [e]; refine div_nonneg ?_ W0.le
      rcases hc with rfl | rfl <;> linarith
    · rw [sum_add_distrib, hρ.2, ← mul_sum, ← sum_div, hs]; simp
    · rw [← hR j, split_mix, split_mix]
      have : ∑ g, (y g / W) * split B.x (B.β g) (τ j) (θ j) = 0 := by
        have := hrow j
        rw [← zero_div W, ← this, sum_div]; exact sum_congr rfl fun g _ => by ring
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at this ⊢
      rw [this]; simp
  have val : ∀ c t, upto B.x (mix B.β fun g => ρ g + c * (y g / W)) t = upto B.x (mix B.β ρ) t + c * (upto B.x (mix B.β y) t / W) := fun c t => by
    simp only [upto_mix, add_mul, sum_add_distrib, sum_div, mul_sum]
    congr 1; exact sum_congr rfl fun g _ => by ring
  have nh : Nice fun t => W ^ 2 * (near (m * upto B.x (mix B.β ρ) t - ϑ) / (m:ℝ) ^ 2) := by
    have : Nice fun t => near (m * upto B.x (mix B.β ρ) t - ϑ) :=
      ⟨measurable_near.comp ((measurable_const.mul (nice_upto B.x (mix B.β ρ)).1).sub_const _),
        1, fun t => abs_le.mpr ⟨le_trans (by norm_num) (near_bounds _).1, (near_bounds _).2⟩⟩
    simpa [div_eq_mul_inv] using (Nice.const (W ^ 2)).mul (this.mul (Nice.const ((m:ℝ) ^ 2)⁻¹))
  refine (intervalIntegral.integral_mono_on zero_le_one ((nice_upto _ _).mul (nice_upto _ _)).integrable nh.integrable fun t _ => ?_).trans ?_
  · have a := cell _ hρ hR t
    have b := cell _ (twin 1 (.inl rfl)).1 (twin 1 (.inl rfl)).2 t
    have c := cell _ (twin (-1) (.inr rfl)).1 (twin (-1) (.inr rfl)).2 t
    rw [val] at b c
    set z := upto B.x (mix B.β y) t / W with hz
    have e : upto B.x (mix B.β y) t = W * z := by rw [hz]; field_simp
    have sq : z * z ≤ near (m * upto B.x (mix B.β ρ) t - ϑ) / (m:ℝ) ^ 2 := by
      have y0 := upto_nonneg (x := B.x) (hb hρ) t; have y1 := (upto_le (x := B.x) (hb hρ) t).trans (B.sum_β hρ).le
      rcases le_total 0 z with h0 | h0
      · exact shl_near hm (idx τ t) y0 y1 a.1 a.2 h0 (by linarith) (by linarith)
      · have := shl_near hm (idx τ t) (z := -z) y0 y1 a.1 a.2 (by linarith) (by linarith) (by linarith)
        rwa [neg_mul_neg] at this
    rw [e]
    calc W * z * (W * z) = W ^ 2 * (z * z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sq (sq_nonneg W)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    have m0 : (0:ℝ) < m := by exact_mod_cast hm
    calc _ ≤ W ^ 2 * (1 / 12 / (m:ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp

/-- The lifted win keeps the square of the change of the outcome rate. -/
lemma lifted_rate_strong (A : Score ι S) (B : Score ι T) (x v z : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lifted A B x (a • v + b • z) + a * b * ((∫ t in (0:ℝ)..1, upto A.x (mix A.β v) t) - ∫ t in (0:ℝ)..1, upto A.x (mix A.β z) t) ^ 2 ≤ a * lifted A B x v + b * lifted A B x z := by
  have nv := nice_upto A.x (mix A.β v); have nz := nice_upto A.x (mix A.β z)
  have nd := nv.sub nz
  have nn : 0 ≤ (∫ t in (0:ℝ)..1, (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) ^ 2) - (∫ t in (0:ℝ)..1, (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t)) ^ 2 := by
    set c := ∫ t in (0:ℝ)..1, (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) with hc
    have p : 0 ≤ ∫ t in (0:ℝ)..1, (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t - c) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have e : ∀ t, (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t - c) ^ 2 = ((upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) * (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) - 2 * c * (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t)) + c ^ 2 := fun t => by ring
    simp only [e] at p
    rw [intervalIntegral.integral_add ((nd.mul nd).sub ((Nice.const _).mul nd)).integrable (Nice.const _).integrable, intervalIntegral.integral_sub (nd.mul nd).integrable ((Nice.const _).mul nd).integrable, intervalIntegral.integral_const_mul, ← hc] at p
    simp only [sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at p ⊢
    linarith
  have id : lifted A B x (a • v + b • z) = a * lifted A B x v + b * lifted A B x z - a * b * ∫ t in (0:ℝ)..1, (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) ^ 2 := by
    have n2 : Nice fun t => (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) ^ 2 := by simpa only [sq] using nd.mul nd
    simp only [lifted]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((Nice.const a).mul (nice_lifted A B x v)).integrable ((Nice.const b).mul (nice_lifted A B x z)).integrable,
      ← intervalIntegral.integral_sub (((Nice.const a).mul (nice_lifted A B x v)).add ((Nice.const b).mul (nice_lifted A B x z))).integrable ((Nice.const (a * b)).mul n2).integrable]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [upto_comb, upto_comb]
    obtain rfl : b = 1 - a := by linarith
    ring
  rw [id, ← intervalIntegral.integral_sub nv.integrable nz.integrable]
  nlinarith [mul_nonneg (mul_nonneg ha hb) nn]

/-- A polytope step at any outcome rate: whatever the rows are, if blends that match them stay within `C`, the hidden win is at most `C / (2 p (1 - p))`. -/
lemma lifted_vertex (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {w v : ι → ℝ} (hw : IsBlend w) (hv : IsBlend v) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) {D C : ℝ}
    (cost : ∫ t in (0:ℝ)..1, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) * (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) ≤ C)
    (up : lifted A.toScore B.toScore w w - 2 * D * (B.prev w - B.prev w ^ 2) ≤ lifted A.toScore B.toScore w v - 2 * D * (B.prev v - B.prev v ^ 2))
    (few : 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) : B.auroc w - A.auroc w ≤ D + C / (2 * (B.prev w * (1 - B.prev w))) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have hP : 0 < 2 * (B.prev w * (1 - B.prev w)) := by have := mul_pos p0 (sub_pos.2 p1); linarith
  have start : lifted A.toScore B.toScore w w = energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) := by rw [lifted_eq]; simp
  have win := win_energy A B hw (hprev w) rfl p0 p1
  have ew : energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) = 2 * (B.prev w * (1 - B.prev w)) * (B.auroc w - A.auroc w) := by rw [win]; field_simp
  rw [start, lifted_eq, ew] at up
  have small : energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) - 2 * D * (B.prev v - B.prev v ^ 2) ≤ 0 := by
    obtain ⟨-, b1, b2⟩ := energy_le_rate B hv
    obtain ⟨a0, -, -⟩ := energy_le_rate A hv
    have r0 : 0 ≤ B.prev v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (B.rate_nonneg g)
    have r1 : B.prev v ≤ 1 := by have := (energy_le_rate B hv).1; linarith
    rcases r0.eq_or_lt with q | q
    · rw [← q] at b1 ⊢; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, mul_zero, sub_zero]; linarith
    rcases r1.eq_or_lt with q' | q'
    · rw [q'] at b2 ⊢; norm_num at b2 ⊢; linarith
    · have f := few q q'
      have wv := win_energy A B hv (hprev v) rfl q q'
      have P : 0 < 2 * (B.prev v * (1 - B.prev v)) := by have := mul_pos q (sub_pos.2 q'); linarith
      have ev : energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) = 2 * (B.prev v * (1 - B.prev v)) * (B.auroc v - A.auroc v) := by rw [wv]; field_simp
      rw [ev]; nlinarith [mul_le_mul_of_nonneg_left f P.le]
  have : B.auroc w - A.auroc w - D ≤ C / (2 * (B.prev w * (1 - B.prev w))) := by
    rw [le_div_iff₀ hP]; nlinarith
  linarith

lemma lifted_rate_convex (A : Model ι S) (B : Score ι T) (x : ι → ℝ) {D : ℝ} (hD : -(1 / 2) ≤ D) :
    ConvexOn ℝ Set.univ fun v => lifted A.toScore B x v - 2 * D * ((∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β v) t) - (∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β v) t) ^ 2) := by
  set M := fun v : ι → ℝ => ∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β v) t with hM
  have nH := fun v : ι → ℝ => nice_upto A.toScore.x (mix A.toScore.β v)
  have linM : ∀ (a b : ℝ) (x y : ι → ℝ), M (a • x + b • y) = a * M x + b * M y := fun a b x y => by
    simp only [M]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((Nice.const a).mul (nH x)).integrable ((Nice.const b).mul (nH y)).integrable]
    exact intervalIntegral.integral_congr fun t _ => upto_comb ..
  refine ⟨convex_univ, fun v _ z _ a b ha hb hab => ?_⟩
  have g := lifted_rate_strong A.toScore B x v z ha hb hab
  change _ + a * b * (M v - M z) ^ 2 ≤ _ at g
  show lifted A.toScore B x (a • v + b • z) - 2 * D * (M (a • v + b • z) - M (a • v + b • z) ^ 2) ≤ a • (lifted A.toScore B x v - 2 * D * (M v - M v ^ 2)) + b • (lifted A.toScore B x z - 2 * D * (M z - M z ^ 2))
  simp only [smul_eq_mul]
  rw [linM]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg (by linarith : 0 ≤ 1 + 2 * D) (sq_nonneg (M v - M z)))]

/-- **The law of small shifts, any outcome rates.** Let `W` be the sum of the lengths of all ranges and let `B` win by at most `D ≥ -1/2` on every allowed blend with at most `m + 1` groups strictly between
their limits. Then it wins by at most `D + W² / (24 p (1 - p) m²)` on every allowed blend with outcome rate `p`. -/
theorem small_shifts (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g) (W0 : 0 < ∑ g, (hi g - lo g))
    {m : ℕ} (hm : 1 ≤ m) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (few : ∀ v, IsBlend v → (∀ g, lo g ≤ v g) → (∀ g, v g ≤ hi g) → (between lo hi v).card ≤ m + 1 → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    {w : ι → ℝ} (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) :
    B.auroc w - A.auroc w ≤ D + (∑ g, (hi g - lo g)) ^ 2 / (24 * (B.prev w * (1 - B.prev w)) * (m:ℝ) ^ 2) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨R, hR⟩ := width_rows_near B.toScore (ω := fun g => hi g - lo g) (fun g => by linarith [h1 g, h2 g]) W0 m hm
  let ℓ : Unit ⊕ Fin m → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun _ => total) fun j => lin (R j)
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ _ (lifted_rate_convex A B.toScore w hD) w h1 h2
  have hs : ∑ g, v g = ∑ g, w g := by have := v3 (.inl ()); simpa [ℓ] using this
  have hv : IsBlend v := ⟨fun g => (l0 g).trans (v1 g), hs.trans hw.2⟩
  have cost := hR (v - w) (fun g => abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith [v1 g, h2 g], by simp only [Pi.sub_apply]; linarith [v2 g, h1 g]⟩)
    (by simp [sum_sub_distrib, hs]) fun j => by
      have : ∑ g, v g * R j g = ∑ g, w g * R j g := by have := v3 (.inr j); simpa [ℓ] using this
      simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, this, sub_self]
  have e : ∀ t, upto B.toScore.x (mix B.toScore.β (v - w)) t = upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t := fun t => by
    simp only [upto_mix, Pi.sub_apply, sub_mul, sum_sub_distrib]
  simp only [e] at cost
  simp only [mean_upto A hw, mean_upto A hv, hprev] at v6
  have key := lifted_vertex A B hAB hw hv p0 p1 (D := D) cost (by nlinarith) fun a b => few v hv v1 v2 (v5.trans (by simp; omega)) a b
  refine key.trans (le_of_eq ?_)
  rw [div_div]; congr 2; ring

/-- **The law of small shifts at one common outcome rate.** The bound is `W² / (6 m²)`, whatever the rate is. -/
theorem small_shifts_common (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (hp : ∀ g, ∑ s, B.pos g s = p)
    {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g) (W0 : 0 < ∑ g, (hi g - lo g)) {m : ℕ} (hm : 1 ≤ m) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (few : ∀ v, IsBlend v → (∀ g, lo g ≤ v g) → (∀ g, v g ≤ hi g) → (between lo hi v).card ≤ m + 1 → B.auroc v - A.auroc v ≤ D)
    {w : ι → ℝ} (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) : B.auroc w - A.auroc w ≤ D + (∑ g, (hi g - lo g)) ^ 2 / (6 * (m:ℝ) ^ 2) := by
  set c := (1 - p) / p with hcdef
  have hc : 0 < c := div_pos (by linarith) p0
  have cp : c * p = 1 - p := by rw [hcdef]; field_simp
  have same : ∀ g, A.weigh c g = B.weigh c g := fun g => by rw [A.weigh_eq, B.weigh_eq, hAB g]
  have wB : ∀ g, B.weigh c g = 2 * (1 - p) := fun g => by rw [B.weigh_eq, hp, cp]; ring
  have q0 : (2 * (1 - p)) ≠ 0 := by linarith
  have bB : ∀ v, IsBlend v → B.back c v = v := fun v hv => by
    funext g; simp only [Model.back, wB, ← sum_div, hv.2]; field_simp
  have bA : ∀ v, IsBlend v → A.back c v = v := fun v hv => by
    rw [← bB v hv]; funext g; simp only [Model.back, same, wB, ← sum_div, hv.2]; field_simp
  have win : ∀ v, IsBlend v → (B.tilt c hc).auroc v - (A.tilt c hc).auroc v = B.auroc v - A.auroc v := fun v hv => by
    rw [B.tilt_auroc hc hv, A.tilt_auroc hc hv, bA v hv, bB v hv]
  have half : ∀ v, IsBlend v → (B.tilt c hc).prev v = 1 / 2 := fun v hv => by
    have : ∀ g, ∑ s, (B.tilt c hc).pos g s = 1 / 2 := fun g => by
      simp only [Model.tilt, wB, ← sum_div, ← mul_sum, hp, cp]
      have : 1 - p ≠ 0 := by linarith
      field_simp
    simp only [Model.prev, this, ← sum_mul, hv.2, one_mul]
  have key := small_shifts (A.tilt c hc) (B.tilt c hc) (fun g => by simp only [Model.tilt, ← sum_div, ← mul_sum, same, hAB g]) l0 W0 hm hD
    (fun v hv a b h _ _ => by rw [win v hv]; exact few v hv a b h) hw h1 h2 (by rw [half w hw]; norm_num) (by rw [half w hw]; norm_num)
  rw [win w hw, half w hw] at key
  refine key.trans (le_of_eq ?_)
  have : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp; ring

end laws

/-- **Many models.** `win i j v` is the amount by which model `i` beats model `j` on the blend `v`. If every win on the blends that are checked carries over to all blends up to `β`, the model with the least
audited regret `r j` has a regret within `β` of every other one. The length of the list plays no part. -/
theorem many_models {J V : Type*} (win : J → J → V → ℝ) (all few : Set V) (sub : few ⊆ all) {β : ℝ} (law : ∀ i j D, 0 ≤ D → (∀ v ∈ few, win i j v ≤ D) → ∀ v ∈ all, win i j v ≤ D + β)
    {r : J → ℝ} (r0 : ∀ j, 0 ≤ r j) (audit : ∀ j, IsLUB {x | ∃ i, ∃ v ∈ few, x = win i j v} (r j)) {j : J} (best : ∀ i, r j ≤ r i) :
    (∀ i, ∀ v ∈ all, win i j v ≤ r j + β) ∧ ∀ (j' : J) (R : ℝ), (∀ i, ∀ v ∈ all, win i j' v ≤ R) → ∀ i, ∀ v ∈ all, win i j v ≤ R + β := by
  have one : ∀ i, ∀ v ∈ all, win i j v ≤ r j + β := fun i => law i j _ (r0 j) fun v hv => (audit j).1 ⟨i, v, hv, rfl⟩
  refine ⟨one, fun j' R hR i v hv => (one i v hv).trans ?_⟩
  have : r j' ≤ R := (audit j').2 (by rintro x ⟨i, v, hv, rfl⟩; exact hR i v (sub hv))
  linarith [best j']

end BlendAudit
