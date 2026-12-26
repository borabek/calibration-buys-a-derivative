import BlendAudit.SharpUpper

/-!
# The hidden win does not depend on the outcome rate

Multiply the mass of the positives by the same number `c > 0` in every group. Scores stay calibrated after one increasing map, and no blend changes its AUROC. So a blend may be
assumed to have outcome rate `1/2`. Together with a convexity argument that leaves the outcome rate free, this gives bounds without any outcome rate: if `B` wins by at most
`D ≥ 0` on all blends of at most `k` groups, it wins by at most `D + 1 / (2 k²)` and by at most `D + 1 / (3 (k - 1)²)` on every blend.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The map of the scores. -/
noncomputable def tiltMap (c x : ℝ) : ℝ := c * x / (1 - x + c * x)

lemma tilt_den {c x : ℝ} (hc : 0 < c) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < 1 - x + c * x := by
  rcases h1.lt_or_eq with h | h
  · have := mul_nonneg hc.le h0; linarith
  · rw [h]; linarith

lemma tilt_lt {c x y : ℝ} (hc : 0 < c) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) : tiltMap c x < tiltMap c y ↔ x < y := by
  rw [tiltMap, tiltMap, div_lt_div_iff₀ (tilt_den hc x0 x1) (tilt_den hc y0 y1)]
  constructor <;> intro h <;> nlinarith

lemma tilt_eq {c x y : ℝ} (hc : 0 < c) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) : tiltMap c x = tiltMap c y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases lt_trichotomy x y with l | l | l
  · exact absurd h ((tilt_lt hc x0 x1 y0 y1).2 l).ne
  · exact l
  · exact absurd h ((tilt_lt hc y0 y1 x0 x1).2 l).ne'

lemma tilt_credit {c x y : ℝ} (hc : 0 < c) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) : credit (tiltMap c x) (tiltMap c y) = credit x y := by
  simp only [credit, tilt_lt hc y0 y1 x0 x1, tilt_eq hc x0 x1 y0 y1]

namespace Model

/-- The mass of a group after the change. -/
noncomputable def weigh (M : Model ι S) (c : ℝ) (g : ι) : ℝ := ∑ s, (c * M.pos g s + M.neg g s)

lemma rate_nonneg (M : Model ι S) (g : ι) : 0 ≤ ∑ s, M.pos g s := sum_nonneg fun s _ => M.pos_nonneg g s

lemma weigh_eq (M : Model ι S) (c : ℝ) (g : ι) : M.weigh c g = 1 - ∑ s, M.pos g s + c * ∑ s, M.pos g s := by
  have := M.mass g
  rw [sum_add_distrib] at this
  rw [weigh, sum_add_distrib, ← mul_sum]; linarith

lemma rate_le_one (M : Model ι S) (g : ι) : ∑ s, M.pos g s ≤ 1 := by
  have h := M.mass g
  rw [sum_add_distrib] at h
  linarith [sum_nonneg fun s (_ : s ∈ univ) => M.neg_nonneg g s]

lemma weigh_pos (M : Model ι S) {c : ℝ} (hc : 0 < c) (g : ι) : 0 < M.weigh c g := by
  rw [weigh_eq]; exact tilt_den hc (M.rate_nonneg g) (M.rate_le_one g)

/-- **The tilted problem** is calibrated again. -/
noncomputable def tilt (M : Model ι S) (c : ℝ) (hc : 0 < c) : Model ι S where
  x s := tiltMap c (M.x s)
  pos g s := c * M.pos g s / M.weigh c g
  neg g s := M.neg g s / M.weigh c g
  x_nonneg s := div_nonneg (mul_nonneg hc.le (M.x_nonneg s)) (tilt_den hc (M.x_nonneg s) (M.x_le_one s)).le
  x_le_one s := by
    rw [tiltMap, div_le_one (tilt_den hc (M.x_nonneg s) (M.x_le_one s))]; linarith [M.x_le_one s]
  pos_nonneg g s := div_nonneg (mul_nonneg hc.le (M.pos_nonneg g s)) (M.weigh_pos hc g).le
  neg_nonneg g s := div_nonneg (M.neg_nonneg g s) (M.weigh_pos hc g).le
  mass g := by
    simp only [← add_div, ← sum_div]
    exact div_self (M.weigh_pos hc g).ne'
  calibrated g s := by
    have d := (tilt_den hc (M.x_nonneg s) (M.x_le_one s)).ne'
    have z := (M.weigh_pos hc g).ne'
    have e := M.calibrated g s
    rw [tiltMap]
    field_simp
    linear_combination e

/-- A blend of the tilted groups, read as a blend of the old ones. -/
noncomputable def back (M : Model ι S) (c : ℝ) (v : ι → ℝ) (g : ι) : ℝ := v g / M.weigh c g / ∑ h, v h / M.weigh c h

lemma back_pos (M : Model ι S) {c : ℝ} (hc : 0 < c) {v : ι → ℝ} (hv : IsBlend v) : 0 < ∑ h, v h / M.weigh c h := by
  refine sum_pos_of_ne_zero (fun h => v h / M.weigh c h) (fun h => div_nonneg (hv.1 h) (M.weigh_pos hc h).le) fun h0 => ?_
  have : ∀ h, v h = 0 := fun h => by
    have := congrFun h0 h
    simpa [(M.weigh_pos hc h).ne'] using this
  have := hv.2
  simp_all

lemma back_blend (M : Model ι S) {c : ℝ} (hc : 0 < c) {v : ι → ℝ} (hv : IsBlend v) : IsBlend (M.back c v) :=
  ⟨fun g => div_nonneg (div_nonneg (hv.1 g) (M.weigh_pos hc g).le) (M.back_pos hc hv).le, by
    simp only [back, ← sum_div]; exact div_self (M.back_pos hc hv).ne'⟩

lemma supp_back (M : Model ι S) {c : ℝ} (hc : 0 < c) {v : ι → ℝ} (hv : IsBlend v) : supp (M.back c v) = supp v := by
  ext g
  simp [supp, back, (M.weigh_pos hc g).ne', (M.back_pos hc hv).ne']

lemma one_sub_prev (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w) : 1 - M.prev w = ∑ g, w g * ∑ s, M.neg g s := by
  rw [← hw.2, prev, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  have h := M.mass g
  rw [sum_add_distrib] at h
  linear_combination -(w g) * h

section
variable (M : Model ι S) {c : ℝ} (hc : 0 < c) {v : ι → ℝ} (hv : IsBlend v)
include hc hv

lemma tilt_pos_mix (s : S) : ∑ g, v g * (M.tilt c hc).pos g s = c * (∑ h, v h / M.weigh c h) * ∑ g, M.back c v g * M.pos g s := by
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have a := (M.back_pos hc hv).ne'
  have b := (M.weigh_pos hc g).ne'
  simp only [tilt, back]; field_simp

lemma tilt_neg_mix (s : S) : ∑ g, v g * (M.tilt c hc).neg g s = (∑ h, v h / M.weigh c h) * ∑ g, M.back c v g * M.neg g s := by
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have a := (M.back_pos hc hv).ne'
  have b := (M.weigh_pos hc g).ne'
  simp only [tilt, back]; field_simp

lemma tilt_prev : (M.tilt c hc).prev v = c * (∑ h, v h / M.weigh c h) * M.prev (M.back c v) := by
  have e : ∀ (N : Model ι S) (u : ι → ℝ), N.prev u = ∑ s, ∑ g, u g * N.pos g s := fun N u => by
    simp only [prev, mul_sum]; exact sum_comm
  rw [e, e, mul_sum]
  exact sum_congr rfl fun s _ => M.tilt_pos_mix hc hv s

lemma tilt_prev' : 1 - (M.tilt c hc).prev v = (∑ h, v h / M.weigh c h) * (1 - M.prev (M.back c v)) := by
  have e : ∀ (N : Model ι S) (u : ι → ℝ), ∑ g, u g * ∑ s, N.neg g s = ∑ s, ∑ g, u g * N.neg g s := fun N u => by
    simp only [mul_sum]; exact sum_comm
  rw [one_sub_prev _ hv, one_sub_prev _ (M.back_blend hc hv), e, e, mul_sum]
  exact sum_congr rfl fun s _ => M.tilt_neg_mix hc hv s

/-- **No blend changes its AUROC.** -/
theorem tilt_auroc : (M.tilt c hc).auroc v = M.auroc (M.back c v) := by
  have a := M.back_pos hc hv
  rw [auroc, auroc, M.tilt_prev' hc hv, M.tilt_prev hc hv]
  simp only [M.tilt_pos_mix hc hv, M.tilt_neg_mix hc hv]
  have : ∀ s t, credit ((M.tilt c hc).x s) ((M.tilt c hc).x t) = credit (M.x s) (M.x t) := fun s t =>
    tilt_credit hc (M.x_nonneg s) (M.x_le_one s) (M.x_nonneg t) (M.x_le_one t)
  simp only [this]
  have e : ∑ s, ∑ t, c * (∑ h, v h / M.weigh c h) * (∑ g, M.back c v g * M.pos g s) * ((∑ h, v h / M.weigh c h) * ∑ g, M.back c v g * M.neg g t) * credit (M.x s) (M.x t) =
      c * (∑ h, v h / M.weigh c h) * (∑ h, v h / M.weigh c h) * ∑ s, ∑ t, (∑ g, M.back c v g * M.pos g s) * (∑ g, M.back c v g * M.neg g t) * credit (M.x s) (M.x t) := by
    simp only [mul_sum (s := (univ : Finset S))]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  rw [e, show c * (∑ h, v h / M.weigh c h) * M.prev (M.back c v) * ((∑ h, v h / M.weigh c h) * (1 - M.prev (M.back c v))) =
    c * (∑ h, v h / M.weigh c h) * (∑ h, v h / M.weigh c h) * (M.prev (M.back c v) * (1 - M.prev (M.back c v))) by ring]
  exact mul_div_mul_left _ _ (by positivity)

end

/-- Every blend of the old groups comes from a blend of the tilted ones. -/
lemma exists_forth (M : Model ι S) {c : ℝ} (hc : 0 < c) {w : ι → ℝ} (hw : IsBlend w) : ∃ v, IsBlend v ∧ M.back c v = w := by
  have p : 0 < ∑ h, w h * M.weigh c h := by
    refine sum_pos_of_ne_zero (fun h => w h * M.weigh c h) (fun h => mul_nonneg (hw.1 h) (M.weigh_pos hc h).le) fun h0 => ?_
    have : ∀ h, w h = 0 := fun h => by
      have := congrFun h0 h
      simpa [(M.weigh_pos hc h).ne'] using this
    have := hw.2
    simp_all
  refine ⟨fun g => w g * M.weigh c g / ∑ h, w h * M.weigh c h, ⟨fun g => div_nonneg (mul_nonneg (hw.1 g) (M.weigh_pos hc g).le) p.le, by
    rw [← sum_div]; exact div_self p.ne'⟩, ?_⟩
  have e : ∀ g, w g * M.weigh c g / (∑ h, w h * M.weigh c h) / M.weigh c g = w g / ∑ h, w h * M.weigh c h := fun g => by
    have := (M.weigh_pos hc g).ne'
    field_simp
  funext g
  simp only [back, e]
  rw [← sum_div, hw.2]
  field_simp

end Model
end BlendAudit
