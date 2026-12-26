import BlendAudit.FreeLaw

/-!
# The hidden win is a quantisation error

Let `w` maximise the AUROC win of `B` over `A`, both calibrated in every group, and let `t` be that win. For every blend `v` of groups that `w` uses,
`2 p (1 - p) (t - win v)` equals the squared distance between the laws of `B` on `v` and on `w`, minus the same for `A`, minus `2 t (p - q)²`.
Here `p` and `q` are the outcome rates of `v` and `w`, and distances are those of distribution functions in `L²`.
The square of `p - q` would drop out of the difference of the two distances, so centring the distribution functions changes nothing.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Squared `L²` distance between two distribution functions. -/
noncomputable def lawDist (x b c : S → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (upto x b t - upto x c t) * (upto x b t - upto x c t)

/-- The energy is a quadratic polynomial on every line. -/
lemma energy_line (x : S → ℝ) (f : ι → S → ℝ) (v w : ι → ℝ) :
    ∃ L : ℝ, ∀ s : ℝ, energy x (mix f fun g => w g + s * (v g - w g)) = energy x (mix f w) + s * L - s ^ 2 * lawDist x (mix f v) (mix f w) := by
  refine ⟨∫ t in (0:ℝ)..1, (upto x (mix f v) t - upto x (mix f w) t) * (1 - 2 * upto x (mix f w) t), fun s => ?_⟩
  have e : ∀ t, upto x (mix f fun g => w g + s * (v g - w g)) t = upto x (mix f w) t + s * (upto x (mix f v) t - upto x (mix f w) t) := fun t => by
    simp only [upto, mix, ← sum_sub_distrib, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring
  have nd : Nice fun t => upto x (mix f v) t - upto x (mix f w) t := (nice_upto x _).sub (nice_upto x _)
  have n1 := (nice_energy x (mix f w)).integrable
  have n2 := (nd.mul ((Nice.const 1).sub ((Nice.const 2).mul (nice_upto x (mix f w))))).integrable
  have n3 := (nd.mul nd).integrable
  rw [energy, energy, lawDist, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add n1 (n2.const_mul s),
    ← intervalIntegral.integral_sub (n1.add (n2.const_mul s)) (n3.const_mul (s ^ 2))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [e]; ring

/-- A quadratic without constant term that is nonnegative on both sides of zero has no linear term. -/
lemma no_linear_term {L K η : ℝ} (hη : 0 < η) (h : ∀ s, -η ≤ s → s ≤ η → 0 ≤ s * L + s ^ 2 * K) : L = 0 := by
  by_contra hL
  set r := min η (|L| / (2 * (|K| + 1))) with hr
  have hL' := abs_pos.2 hL
  have hK := abs_nonneg K
  have r0 : 0 < r := lt_min hη (by positivity)
  have r1 : r ≤ η := min_le_left _ _
  have r2 : r * (2 * (|K| + 1)) ≤ |L| := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have small : r ^ 2 * K ≤ r * (|L| / 2) := by
    have : r ^ 2 * K ≤ r ^ 2 * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (sq_nonneg r)
    nlinarith
  rcases lt_or_gt_of_ne hL with n | p
  · have := h r (by linarith) r1
    rw [abs_of_neg n] at small; nlinarith [mul_pos r0 (neg_pos.2 n)]
  · have := h (-r) (by linarith) (by linarith)
    rw [abs_of_pos p] at small; nlinarith [mul_pos r0 p]

/-- What `B` lacks from winning by `t`, in units of energy. -/
noncomputable def lack (A : Model ι S) (B : Model ι T) (t : ℝ) (v : ι → ℝ) : ℝ :=
  2 * t * (B.prev v * (1 - B.prev v)) - (energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v))

variable (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
include hAB

lemma lack_eq (t : ℝ) {v : ι → ℝ} (hv : IsBlend v) (h0 : 0 < B.prev v) (h1 : B.prev v < 1) :
    lack A B t v = 2 * (B.prev v * (1 - B.prev v)) * (t - (B.auroc v - A.auroc v)) := by
  have hP : 0 < B.prev v * (1 - B.prev v) := mul_pos h0 (sub_pos.2 h1)
  have hprev : A.prev v = B.prev v := sum_congr rfl fun g _ => by rw [hAB g]
  rw [win_energy A B hv hprev rfl h0 h1, lack]
  field_simp

/-- If `t` bounds the win on every blend, nothing is lacking a negative amount, also where everybody has the same outcome. -/
lemma lack_nonneg {t : ℝ} (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ t) {v : ι → ℝ} (hv : IsBlend v) : 0 ≤ lack A B t v := by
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
  rw [lack_eq A B hAB t hv p0 p1]
  exact mul_nonneg (by have := mul_pos p0 (sub_pos.2 p1); linarith) (sub_nonneg.2 (H v hv p0 p1))

omit hAB in
lemma lack_line (t : ℝ) (v w : ι → ℝ) : ∃ L : ℝ, ∀ s : ℝ, lack A B t (fun g => w g + s * (v g - w g)) = lack A B t w + s * L +
    s ^ 2 * (lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - lawDist A.x (mix A.toScore.β v) (mix A.toScore.β w) - 2 * t * (B.prev v - B.prev w) ^ 2) := by
  obtain ⟨LA, hA⟩ := energy_line A.toScore.x A.toScore.β v w
  obtain ⟨LB, hB⟩ := energy_line B.toScore.x B.toScore.β v w
  have e : ∀ s : ℝ, B.prev (fun g => w g + s * (v g - w g)) = B.prev w + s * (B.prev v - B.prev w) := fun s => by
    simp only [Model.prev, ← sum_sub_distrib, mul_sum (s := (univ : Finset ι)), ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by ring
  refine ⟨2 * t * ((B.prev v - B.prev w) * (1 - 2 * B.prev w)) - LB + LA, fun s => ?_⟩
  rw [lack, lack, hA, hB, e]
  change _ = _ + _ + s ^ 2 * (lawDist B.toScore.x _ _ - lawDist A.toScore.x _ _ - _)
  ring

/-- **The quantisation identity.** -/
theorem quantisation_identity {w : ι → ℝ} (hw : IsBlend w) (w0 : 0 < B.prev w) (w1 : B.prev w < 1)
    (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {v : ι → ℝ} (hv : IsBlend v) (hs : ∀ g, w g = 0 → v g = 0) (v0 : 0 < B.prev v) (v1 : B.prev v < 1) :
    2 * (B.prev v * (1 - B.prev v)) * ((B.auroc w - A.auroc w) - (B.auroc v - A.auroc v)) =
      lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - lawDist A.x (mix A.toScore.β v) (mix A.toScore.β w) -
        2 * (B.auroc w - A.auroc w) * (B.prev v - B.prev w) ^ 2 := by
  classical
  set t := B.auroc w - A.auroc w with ht
  obtain ⟨L, hL⟩ := lack_line A B t v w
  have z : lack A B t w = 0 := by rw [lack_eq A B hAB t hw w0 w1, ← ht, sub_self, mul_zero]
  have ne : (univ.filter fun g => w g ≠ 0).Nonempty := by
    by_contra hne
    have : ∀ g, w g = 0 := fun g => by
      by_contra hg; exact hne ⟨g, by simp [hg]⟩
    have := hw.2; simp_all
  obtain ⟨g₀, m0, mn⟩ := exists_min_image _ w ne
  have pos : 0 < w g₀ := lt_of_le_of_ne (hw.1 g₀) (Ne.symm (by simpa using m0))
  have v_le : ∀ g, v g ≤ 1 := fun g => by rw [← hv.2]; exact single_le_sum (fun i _ => hv.1 i) (mem_univ g)
  have w_le : ∀ g, w g ≤ 1 := fun g => by rw [← hw.2]; exact single_le_sum (fun i _ => hw.1 i) (mem_univ g)
  have blend : ∀ s, -(w g₀) ≤ s → s ≤ w g₀ → IsBlend fun g => w g + s * (v g - w g) := fun s s1 s2 => by
    refine ⟨fun g => ?_, by rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hv.2, hw.2]; ring⟩
    by_cases hg : w g = 0
    · simp [hg, hs g hg]
    have k : w g₀ ≤ w g := mn g (by simp [hg])
    have a := hv.1 g; have b := v_le g; have c := w_le g; have d := w_le g₀
    rcases le_total 0 s with n | n
    · nlinarith [mul_nonneg n a, mul_nonneg (sub_nonneg.2 (s2.trans d)) (hw.1 g)]
    · nlinarith [mul_nonneg (neg_nonneg.2 n) (hw.1 g), mul_nonneg (neg_nonneg.2 n) (sub_nonneg.2 b)]
  have L0 := no_linear_term pos fun s s1 s2 => by
    have := lack_nonneg A B hAB H (blend s s1 s2)
    rw [hL s, z, zero_add] at this; exact this
  have one := hL 1
  have ev : (fun g => w g + 1 * (v g - w g)) = v := by funext g; ring
  rw [ev, z, L0, lack_eq A B hAB t hv v0 v1] at one
  rw [one]; ring

/-- Consequence for a winner: the loss is at most the distance of the law of `B` alone. -/
theorem loss_le_distance {w : ι → ℝ} (hw : IsBlend w) (w0 : 0 < B.prev w) (w1 : B.prev w < 1) (win : 0 ≤ B.auroc w - A.auroc w)
    (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {v : ι → ℝ} (hv : IsBlend v) (hs : ∀ g, w g = 0 → v g = 0) (v0 : 0 < B.prev v) (v1 : B.prev v < 1) :
    2 * (B.prev v * (1 - B.prev v)) * ((B.auroc w - A.auroc w) - (B.auroc v - A.auroc v)) ≤ lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) := by
  rw [quantisation_identity A B hAB hw w0 w1 H hv hs v0 v1]
  have : 0 ≤ lawDist A.x (mix A.toScore.β v) (mix A.toScore.β w) := intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _
  nlinarith [mul_nonneg win (sq_nonneg (B.prev v - B.prev w))]

/-- **Who can be in a maximiser.** Two groups that a maximiser uses are at least as far apart for `B` as for `A`, with room for the outcome rates. -/
theorem maximiser_pairs [DecidableEq ι] {w : ι → ℝ} (hw : IsBlend w) (w0 : 0 < B.prev w) (w1 : B.prev w < 1)
    (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {i j : ι} (hij : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0) {v : ι → ℝ} (hv : v = fun g => w g + ((if g = i then 1 else 0) - if g = j then 1 else 0)) :
    2 * (B.auroc w - A.auroc w) * (B.prev v - B.prev w) ^ 2 + lawDist A.x (mix A.toScore.β v) (mix A.toScore.β w) ≤ lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) := by
  set t := B.auroc w - A.auroc w with ht
  obtain ⟨L, hL⟩ := lack_line A B t v w
  have z : lack A B t w = 0 := by rw [lack_eq A B hAB t hw w0 w1, ← ht, sub_self, mul_zero]
  have pi : 0 < w i := lt_of_le_of_ne (hw.1 i) (Ne.symm hi)
  have pj : 0 < w j := lt_of_le_of_ne (hw.1 j) (Ne.symm hj)
  have pos : 0 < min (w i) (w j) := lt_min pi pj
  have blend : ∀ s, -(min (w i) (w j)) ≤ s → s ≤ min (w i) (w j) → IsBlend fun g => w g + s * (v g - w g) := fun s s1 s2 => by
    have a := min_le_left (w i) (w j); have b := min_le_right (w i) (w j)
    refine ⟨fun g => ?_, ?_⟩
    · have := hw.1 g
      simp only [hv]
      by_cases gi : g = i
      · subst gi; simp [hij]; linarith
      · by_cases gj : g = j
        · subst gj; simp [gi]; linarith
        · simp [gi, gj, this]
    · simp only [hv, add_sub_cancel_left, sum_add_distrib, ← mul_sum, sum_sub_distrib, hw.2]
      simp
  have line : ∀ s, -(min (w i) (w j)) ≤ s → s ≤ min (w i) (w j) → 0 ≤ s * L + s ^ 2 * _ := fun s s1 s2 => by
    have := lack_nonneg A B hAB H (blend s s1 s2)
    rw [hL s, z, zero_add] at this; exact this
  have L0 := no_linear_term pos line
  have one := line _ (by linarith) le_rfl
  rw [L0, mul_zero, zero_add] at one
  have := nonneg_of_mul_nonneg_right one (by positivity)
  linarith

end BlendAudit
