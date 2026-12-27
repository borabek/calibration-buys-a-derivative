import BlendAudit.SmoothLimit
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Steps in the space of square integrable functions
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace BlendAudit

/-- The step at `x`, that is the indicator of `(x, 1]`. -/
noncomputable def stepVec (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 (measurableSet_Ioc (a := x) (b := 1)) (by simp) (1:ℝ)

lemma stepVec_inner {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : ⟪stepVec x, stepVec y⟫ = 1 - max x y := by
  unfold stepVec
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Ioc_inter_Ioc, min_self, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by have := max_le hx hy; linarith)]

lemma stepVec_steps : Steps stepVec := fun a ha b hb a' ha' b' hb' => by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, stepVec_inner ha.2 ha'.2, stepVec_inner ha.2 hb'.2, stepVec_inner hb.2 ha'.2, stepVec_inner hb.2 hb'.2]; ring

lemma stepVec_norm {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : ‖stepVec a‖ ≤ 1 := by
  have : ‖stepVec a‖ ^ 2 ≤ 1 := by rw [← real_inner_self_eq_norm_sq, stepVec_inner ha.2 ha.2, max_self]; linarith [ha.1]
  nlinarith [norm_nonneg (stepVec a)]

variable {P L : Type*}

/-- A smooth family of laws: the smooth part `G i t` is the mass at the score zero. -/
noncomputable def SmoothFamily.lift (f : SmoothFamily P L ℝ) : SmoothFamily P L (Lp ℝ 2 (volume : Measure ℝ)) :=
  { w := f.w, q := f.q, x := f.x, dx := f.dx, G := fun i t => f.G i t • stepVec 0, Q := f.Q, w0 := f.w0, w1 := f.w1, wlip := f.wlip, q0 := f.q0, q1 := f.q1, qlip := f.qlip, mem := f.mem, mono := f.mono, der := f.der,
    dcont := f.dcont, dbd := f.dbd, meet := f.meet,
    Glip := fun i s hs t ht => by
      rw [← sub_smul, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (stepVec_norm (by simp))).trans (f.Glip i s hs t ht) }

end BlendAudit
