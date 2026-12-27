import BlendAudit.StepVectors
import BlendAudit.ScoreLoss

/-!
# The loss of few groups in a smooth family

The groups are finitely many curves. In the group `(i, t)` the score B has the values `x i j t` with the masses `q i j t`, the value zero with the mass `G i t` and the value one otherwise. The score A
is any calibrated score with the same outcome rates whose law depends continuously on `t`. If a blend with a positive density has the best win, then blends of `k` groups come within
`I ^ 3 / (24 p (1 - p) k ^ 2)`, up to a smaller term.
-/

open MeasureTheory Set ProbabilityTheory unitInterval
open scoped RealInnerProductSpace

namespace BlendAudit

variable {P L : Type*} [Fintype P] [Fintype L] [MeasurableSpace P] [MeasurableSingletonClass P]

namespace SmoothFamily

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : SmoothFamily P L E)

omit [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] in
lemma law_cont {e : ℝ → E} (he : Steps e) (eb : ∀ a ∈ Icc (0:ℝ) 1, ‖e a‖ ≤ 1) (i : P) : ContinuousOn (fun t => f.law e (i, t)) (Icc 0 1) := by
  have cu := f.curve he eb i zero_le_one le_rfl le_rfl (X := fun _ => f.Q) fun j t ht => f.dbd i j t ht
  have c : Continuous (lawCurve e (fun j t => f.q i j (blockClip 0 1 t)) (fun j t => f.x i j (blockClip 0 1 t)) fun t => f.G i (blockClip 0 1 t)) := by
    unfold lawCurve; exact (continuous_finsetSum _ fun j _ => (cu.cq j).smul (cu.cx j)).add cu.cG
  refine c.continuousOn.congr fun t ht => ?_
  simp only [SmoothFamily.law, lawCurve]; rw [clip_self ht]

/-- The blend with the density `w`. -/
noncomputable def full : Measure (P × I) := ∑ i, (volume.withDensity fun t : I => ENNReal.ofReal (f.w i t)).map (Prod.mk i)

omit [Fintype P] [Fintype L] [MeasurableSpace P] [MeasurableSingletonClass P] in
lemma sub_cont {g : ℝ → ℝ} (h : ContinuousOn g (Icc 0 1)) : Continuous fun t : I => g t := continuousOn_iff_continuous_restrict.1 h

omit [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] in
lemma part_finite (i : P) : IsFiniteMeasure ((volume : Measure I).withDensity fun t : I => ENNReal.ofReal (f.w i t)) :=
  isFiniteMeasure_withDensity_ofReal ((sub_cont (f.wcont i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2

lemma full_int {φ : P × I → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, |φ g| ≤ C) {ψ : P → ℝ → ℝ} (h : ∀ i (t : I), φ (i, t) = ψ i t) : ∫ g, φ g ∂f.full = ∑ i, ∫ t in (0:ℝ)..1, f.w i t * ψ i t := by
  have fin := f.part_finite
  have mk : ∀ i : P, Measurable (Prod.mk i : I → P × I) := fun i => measurable_prodMk_left
  unfold full
  rw [integral_finsetSum_measure fun i _ => (integrable_const C).mono' hφ.aestronglyMeasurable (.of_forall hC)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have mw : Measurable fun t : I => f.w i t := (sub_cont (f.wcont i)).measurable
  rw [integral_map (mk i).aemeasurable hφ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal (.of_forall fun t => ENNReal.ofReal_lt_top)]
  have e : ∀ t : I, (ENNReal.ofReal (f.w i t)).toReal • φ (i, t) = (fun s : ℝ => f.w i s * ψ i s) t := fun t => by
    simp only; rw [ENNReal.toReal_ofReal (f.w0 i t t.2), h, smul_eq_mul]
  simp only [e]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc fun s : ℝ => f.w i s * ψ i s

lemma full_prob (one : ∑ i, ∫ t in (0:ℝ)..1, f.w i t = 1) : IsProbabilityMeasure f.full := by
  have fin := f.part_finite
  have : IsFiniteMeasure f.full := by unfold full; infer_instance
  have h := f.full_int (φ := fun _ => 1) measurable_const (C := 1) (by simp) (ψ := fun _ _ => 1) (by simp)
  simp only [mul_one, one] at h
  refine ⟨?_⟩
  have h2 : f.full.real univ = 1 := by simpa using h
  rw [measureReal_def] at h2
  exact (ENNReal.toReal_eq_one_iff _).1 h2

end general

variable (f : SmoothFamily P L ℝ)

/-- The law of the score B in a group. -/
noncomputable def atoms (g : P × I) : Measure I :=
  ∑ j, ENNReal.ofReal (f.q g.1 j g.2) • Measure.dirac (⟨f.x g.1 j g.2, f.mem g.1 j g.2 g.2.2⟩ : I) + ENNReal.ofReal (f.G g.1 g.2) • Measure.dirac 0 + ENNReal.ofReal (1 - ∑ j, f.q g.1 j g.2 - f.G g.1 g.2) • Measure.dirac 1

omit [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] in
lemma Gcont (i : P) : ContinuousOn (f.G i) (Icc 0 1) := lip_on (f.Q0 i) fun s hs t ht => f.Glip i s hs t ht

/-- The score B. -/
noncomputable def score : Kernel (P × I) I where
  toFun := f.atoms
  measurable' := by
    have : Countable P := Finite.to_countable
    refine measurable_from_prod_countable_right fun i => ?_
    have mq : ∀ j, Measurable fun t : I => ENNReal.ofReal (f.q i j t) := fun j => (sub_cont (f.qcont i j)).measurable.ennreal_ofReal
    have mx : ∀ j, Measurable fun t : I => (⟨f.x i j t, f.mem i j t t.2⟩ : I) := fun j => (sub_cont (f.xcont i j)).measurable.subtype_mk
    have mG : Measurable fun t : I => f.G i t := (sub_cont (f.Gcont i)).measurable
    refine Measure.measurable_of_measurable_coe _ fun s ms => ?_
    simp only [atoms, Measure.coe_add, Measure.coe_smul, Measure.coe_finsetSum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine ((Finset.measurable_fun_sum _ fun j _ => (mq j).mul ?_).add (mG.ennreal_ofReal.mul_const _)).add ((((measurable_const.sub (Finset.measurable_fun_sum _ fun j _ => (sub_cont (f.qcont i j)).measurable)).sub mG).ennreal_ofReal).mul_const _)
    simp only [Measure.dirac_apply' _ ms]
    exact (measurable_const.indicator ms).comp (mx j)

variable {f}

lemma score_int (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) {φ : I → ℝ} (g : P × I) :
    ∫ s, φ s ∂f.score g = ∑ j, f.q g.1 j g.2 * φ ⟨f.x g.1 j g.2, f.mem g.1 j g.2 g.2.2⟩ + f.G g.1 g.2 * φ 0 + (1 - ∑ j, f.q g.1 j g.2 - f.G g.1 g.2) * φ 1 := by
  change ∫ s, φ s ∂f.atoms g = _
  have id : ∀ (c : ℝ) (y : I), Integrable φ (ENNReal.ofReal c • Measure.dirac y) := fun c y => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have is : Integrable φ (∑ j, ENNReal.ofReal (f.q g.1 j g.2) • Measure.dirac (⟨f.x g.1 j g.2, f.mem g.1 j g.2 g.2.2⟩ : I)) := integrable_finsetSum_measure.2 fun j _ => id _ _
  have s1 := sum1 g.1 g.2 g.2.2
  rw [atoms, integral_add_measure (is.add_measure (id _ _)) (id _ _), integral_add_measure is (id _ _), integral_finsetSum_measure fun j _ => id _ _]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (G0 _ _ g.2.2), ENNReal.toReal_ofReal (by linarith)]
  congr 2; exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.toReal_ofReal (f.q0 _ _ _ g.2.2)]

lemma score_markov (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) : IsMarkovKernel f.score := ⟨fun g => ⟨by
  have h := score_int G0 sum1 (φ := fun _ => 1) g
  have fin : IsFiniteMeasure (f.score g) := by
    change IsFiniteMeasure (f.atoms g); unfold atoms
    have fd : ∀ (c : ℝ) (y : I), IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac y) := fun c y => Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  have h2 : (f.score g).real univ = 1 := by
    have : ∫ _s : I, (1:ℝ) ∂f.score g = (f.score g).real univ := by simp
    rw [← this, h]; simp only [mul_one]; ring
  rw [measureReal_def] at h2; exact (ENNReal.toReal_eq_one_iff _).1 h2⟩⟩

lemma score_cont (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) {φ : I → ℝ} (hφ : Continuous φ) (i : P) : Continuous fun t : I => ∫ s, φ s ∂f.score (i, t) := by
  simp only [score_int G0 sum1]
  have cq := fun j => sub_cont (f.qcont i j)
  have cG := sub_cont (f.Gcont i)
  have cx : ∀ j, Continuous fun t : I => φ ⟨f.x i j t, f.mem i j t t.2⟩ := fun j => hφ.comp ((sub_cont (f.xcont i j)).subtype_mk _)
  exact ((continuous_finsetSum _ fun j _ => (cq j).mul (cx j)).add (cG.mul continuous_const)).add (((continuous_const.sub (continuous_finsetSum _ fun j _ => cq j)).sub cG).mul continuous_const)

/-- The vectors of the groups give the kernel. -/
lemma vec_two (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) (g h : P × I) :
    ⟪f.lift.law stepVec (g.1, g.2), f.lift.law stepVec (h.1, h.2)⟫ = 1 - two f.score g h := by
  have one : ∀ y : I, ⟪stepVec y, f.lift.law stepVec (h.1, h.2)⟫ = 1 - ∫ s', max (y:ℝ) s' ∂f.score h := fun y => by
    rw [score_int G0 sum1]
    simp only [law, lawCurve, lift, inner_add_right, inner_sum, real_inner_smul_right]
    rw [stepVec_inner y.2.2 zero_le_one, Finset.sum_congr rfl fun j _ => by rw [stepVec_inner y.2.2 (f.mem h.1 j h.2 h.2.2).2]]
    simp only [Icc.coe_zero, Icc.coe_one, max_eq_left y.2.1, max_eq_right y.2.2, mul_sub, mul_one, Finset.sum_sub_distrib]; ring
  rw [two, big, score_int G0 sum1 g]
  have m1 : ∫ s', max (((1:I):ℝ)) s' ∂f.score h = 1 := by
    have := score_markov G0 sum1
    have e : ∀ s' : I, max (((1:I):ℝ)) s' = 1 := fun s' => max_eq_left s'.2.2
    simp only [e]; simp
  rw [m1]
  have o0 := one 0
  have oj := fun j => one ⟨f.x g.1 j g.2, f.mem g.1 j g.2 g.2.2⟩
  simp only [Icc.coe_zero] at o0
  set V := f.lift.law stepVec (h.1, h.2)
  have : ⟪f.lift.law stepVec (g.1, g.2), V⟫ = ∑ j, f.q g.1 j g.2 * ⟪stepVec (f.x g.1 j g.2), V⟫ + f.G g.1 g.2 * ⟪stepVec 0, V⟫ := by
    simp only [law, lawCurve, lift, inner_add_left, sum_inner, real_inner_smul_left]
  rw [this, o0, Finset.sum_congr rfl fun j _ => by rw [oj j]]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Icc.coe_zero]; ring

set_option maxHeartbeats 1000000 in
/-- At the best blend with a positive density the linear term vanishes in every group. -/
lemma linear_zero (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) (wpos : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, 0 < f.w i t)
    (one : ∑ i, ∫ t in (0:ℝ)..1, f.w i t = 1) (A : Kernel (P × I) I) [IsMarkovKernel A] (rates : ∀ g, ∫ s, (s:ℝ) ∂A g = ∫ s, (s:ℝ) ∂f.score g)
    (cA : ∀ φ : I → ℝ, Continuous φ → ∀ i, Continuous fun t : I => ∫ s, φ s ∂A (i, t)) (p0 : 0 < lawPrev f.score f.full) (p1 : lawPrev f.score f.full < 1)
    (best : ∀ v : Measure (P × I), IsProbabilityMeasure v → 0 < lawPrev f.score v → lawPrev f.score v < 1 → lawWin f.score A v ≤ lawWin f.score A f.full) (g : P × I) :
    ∫ h, psi A f.score (fun g => ∫ s, (s:ℝ) ∂f.score g) (lawWin f.score A f.full) g h ∂f.full = 0 := by
  have mB := score_markov G0 sum1
  have mW := f.full_prob one
  obtain ⟨W, hW⟩ : ∃ W, W = f.full := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = f.score := ⟨_, rfl⟩
  have sB : ∀ φ : I → ℝ, Continuous φ → ∀ i, Continuous fun t : I => ∫ s, φ s ∂B (i, t) := fun φ hφ i => by rw [hB]; exact score_cont G0 sum1 hφ i
  have fi := @full_int P L _ _ _ _ _ _ _ f
  rw [← hW] at mW p0 p1 best fi ⊢; rw [← hB] at mB p0 p1 best rates ⊢
  set p := lawPrev B W with hp
  let r : P × I → ℝ := fun g => ∫ s, (s:ℝ) ∂B g
  have hA : ∀ g, ∫ s, (s:ℝ) ∂A g = r g := rates
  have hBr : ∀ g, ∫ s, (s:ℝ) ∂B g = r g := fun _ => rfl
  set t := lawWin B A W with ht
  -- the linear term vanishes
  let ℓ : P × I → ℝ := fun g => ∫ h, psi A B r t g h ∂W
  have ℓe : ∀ g, ℓ g = big (B g) (B ∘ₘ W) - big (A g) (A ∘ₘ W) - t * (r g + p - 2 * r g * p) := fun g => by
    have := win_form (t := t) hA hBr (Measure.dirac g) W
    rw [integral_dirac] at this
    have d : ∀ K : Kernel (P × I) I, K ∘ₘ Measure.dirac g = K g := fun K => Measure.dirac_bind K.measurable g
    simp only [ℓ, this, lawPrev, d]; rfl
  have ℓc : ∀ i, Continuous fun s : I => ℓ (i, s) := fun i => by
    simp only [ℓe]
    have cr : Continuous fun s : I => r (i, s) := sB _ (by fun_prop) i
    have c1 : Continuous fun s : I => big (B (i, s)) (B ∘ₘ W) := sB _ (max_cont _) i
    have c2 : Continuous fun s : I => big (A (i, s)) (A ∘ₘ W) := cA _ (max_cont _) i
    exact (c1.sub c2).sub (continuous_const.mul ((cr.add continuous_const).sub ((continuous_const.mul cr).mul continuous_const)))
  have ℓn : ∀ g, ℓ g ≤ 0 := fun g => by
    have := linear_nonpos hA hBr W p0 p1 best (Measure.dirac g)
    rwa [integral_dirac] at this
  have ℓm : Measurable ℓ := by
    have : Countable P := Finite.to_countable
    exact measurable_from_prod_countable_right fun i => (ℓc i).measurable
  have ℓb : ∃ C, ∀ g, |ℓ g| ≤ C := by
    choose M hM using fun i => isCompact_univ.exists_bound_of_continuousOn (ℓc i).continuousOn
    exact ⟨∑ i, |M i|, fun g => (hM g.1 g.2 (mem_univ _)).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ g.1)))⟩
  obtain ⟨Cℓ, ℓb⟩ := ℓb
  have ℓ0 : ∀ g, ℓ g = 0 := by
    let ψ : P → ℝ → ℝ := fun i s => ℓ (i, projIcc 0 1 zero_le_one s)
    have cψ : ∀ i, Continuous (ψ i) := fun i => (ℓc i).comp continuous_projIcc
    have h := fi ℓm ℓb (ψ := ψ) fun i s => by simp only [ψ, projIcc_val]
    have z : ∫ g, ℓ g ∂W = 0 := by
      have := win_level (t := t) hA hBr W p0 p1
      rwa [← ht, sub_self, mul_zero] at this
    rw [z] at h
    have neg : ∀ i ∈ (Finset.univ : Finset P), ∫ s in (0:ℝ)..1, f.w i s * ψ i s ≤ 0 := fun i _ => by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => -(f.w i s * ψ i s)) zero_le_one fun s hs => by
        have := mul_nonpos_of_nonneg_of_nonpos (f.w0 i s hs) (ℓn (i, projIcc 0 1 zero_le_one s)); simp only [ψ]; linarith
      rw [intervalIntegral.integral_neg] at this; linarith
    have each := (Finset.sum_eq_zero_iff_of_nonpos neg).1 h.symm
    have inside : ∀ i, EqOn (ψ i) (fun _ => 0) (Icc 0 1) := fun i => by
      have io : EqOn (ψ i) (fun _ => 0) (Ioo 0 1) := fun s hs => by
        by_contra ne
        have lt : ψ i s < 0 := lt_of_le_of_ne (ℓn _) ne
        have := intervalIntegral.integral_pos (f := fun s => -(f.w i s * ψ i s)) zero_lt_one (((f.wcont i).mul (cψ i).continuousOn).neg) (fun u hu => by
          have := mul_nonpos_of_nonneg_of_nonpos (f.w0 i u ⟨hu.1.le, hu.2⟩) (ℓn (i, projIcc 0 1 zero_le_one u)); simp only [ψ]; linarith) ⟨s, Ioo_subset_Icc_self hs, by have := mul_neg_of_pos_of_neg (wpos i s hs) lt; linarith⟩
        rw [intervalIntegral.integral_neg, each i (Finset.mem_univ i)] at this; linarith
      exact io.of_subset_closure (cψ i).continuousOn continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
    intro g
    have := inside g.1 g.2.2
    simpa only [ψ, projIcc_val] using this
  exact ℓ0 g

set_option maxHeartbeats 1000000 in
/-- The squared distance of the vectors is the distance of the laws. -/
lemma vec_dist (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) (one : ∑ i, ∫ t in (0:ℝ)..1, f.w i t = 1) (C : Finset (P × ℝ)) (v : P × ℝ → ℝ) (C01 : ∀ g ∈ C, g.2 ∈ Icc (0:ℝ) 1) (vs : ∑ g ∈ C, v g = 1) (ν : Measure (P × I)) [IsProbabilityMeasure ν]
    (νi : ∀ φ : P × I → ℝ, ∫ g, φ g ∂ν = ∑ g ∈ C, v g * φ (g.1, projIcc 0 1 zero_le_one g.2)) :
    ‖∑ g ∈ C, v g • f.lift.law stepVec g - f.lift.mean stepVec‖ ^ 2 = 2 * big (f.score ∘ₘ ν) (f.score ∘ₘ f.full) - big (f.score ∘ₘ ν) (f.score ∘ₘ ν) - big (f.score ∘ₘ f.full) (f.score ∘ₘ f.full) := by
  have mB := score_markov G0 sum1
  have mW := f.full_prob one
  have vt := vec_two G0 sum1
  have fi := @full_int P L _ _ _ _ _ _ _ f
  obtain ⟨W, hW⟩ : ∃ W, W = f.full := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = f.score := ⟨_, rfl⟩
  rw [← hW] at mW fi ⊢; rw [← hB] at mB vt ⊢
  -- the vectors
  let V : P × I → Lp ℝ 2 (volume : Measure ℝ) := fun g => f.lift.law stepVec (g.1, (g.2:ℝ))
  have VV : ∀ g h, ⟪V g, V h⟫ = 1 - two B g h := vt
  set m := f.lift.mean stepVec with hm
  have vm : ∀ x, ⟪x, m⟫ = ∑ i, ∫ s in (0:ℝ)..1, f.w i s * ⟪x, f.lift.law stepVec (i, s)⟫ := fun x => by
    rw [hm, mean, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ii : IntervalIntegrable (fun s => f.w i s • f.lift.law stepVec (i, s)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (f.wcont i).smul (f.lift.law_cont stepVec_steps (fun a ha => stepVec_norm ha) i)
    have := (innerSL ℝ x).intervalIntegral_comp_comm ii
    simp only [innerSL_apply_apply, real_inner_smul_right] at this
    exact this.symm
  have tw : ∀ g, Measurable (two B g) := fun g => (two_meas B).comp measurable_prodMk_left
  have Vm : ∀ g, ⟪V g, m⟫ = 1 - ∫ h, two B g h ∂W := fun g => by
    rw [vm]
    have h := fi (φ := fun h => 1 - two B g h) (measurable_const.sub (tw g)) (C := 2) (fun h => (abs_sub _ _).trans (by have := two_abs B g h; norm_num; linarith)) (ψ := fun i s => ⟪V g, f.lift.law stepVec (i, s)⟫) fun i s => (VV g (i, s)).symm
    rw [← h, integral_sub (integrable_const _) ((integrable_const (1:ℝ)).mono' (tw g).aestronglyMeasurable (.of_forall (two_abs B g)))]; simp
  have io : Measurable fun g => ∫ h, two B g h ∂W := ((two_meas B).stronglyMeasurable.integral_prod_right (ν := W)).measurable
  have ib : ∀ g, |∫ h, two B g h ∂W| ≤ 1 := fun g => by simpa using norm_integral_le_of_norm_le_const (μ := W) (f := two B g) (C := 1) (.of_forall (two_abs B g))
  have mm : ⟪m, m⟫ = 1 - big (B ∘ₘ W) (B ∘ₘ W) := by
    rw [vm, big_mix]
    have h := fi (φ := fun g => 1 - ∫ h, two B g h ∂W) (measurable_const.sub io) (C := 2) (fun g => (abs_sub _ _).trans (by have := ib g; norm_num; linarith)) (ψ := fun i s => ⟪m, f.lift.law stepVec (i, s)⟫) fun i s => by
      rw [real_inner_comm]; exact (Vm (i, s)).symm
    rw [← h, integral_sub (integrable_const _) ((integrable_const (1:ℝ)).mono' io.aestronglyMeasurable (.of_forall ib))]; simp
  let e : P × ℝ → P × I := fun g => (g.1, projIcc 0 1 zero_le_one g.2)
  set S := ∑ g ∈ C, v g • f.lift.law stepVec g with hS
  have Se : S = ∑ g ∈ C, v g • V (e g) := Finset.sum_congr rfl fun g hg => by
    simp only [V, e]; rw [show ((projIcc 0 1 zero_le_one g.2 : I) : ℝ) = g.2 by rw [projIcc_of_mem _ (C01 g hg)]]
  have SS : ⟪S, S⟫ = 1 - big (B ∘ₘ ν) (B ∘ₘ ν) := by
    rw [big_mix, νi]; simp only [νi]
    rw [Se, sum_inner]
    calc _ = ∑ g ∈ C, v g * (1 - ∑ h ∈ C, v h * two B (e g) (e h)) := Finset.sum_congr rfl fun g _ => by
          rw [real_inner_smul_left, inner_sum]; congr 1
          simp only [real_inner_smul_right, VV, mul_sub, mul_one, Finset.sum_sub_distrib, vs]
      _ = _ := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, vs]; rfl
  have Sm : ⟪S, m⟫ = 1 - big (B ∘ₘ ν) (B ∘ₘ W) := by
    rw [big_mix, νi, Se, sum_inner]
    simp only [real_inner_smul_left, Vm, mul_sub, mul_one, Finset.sum_sub_distrib, vs]; rfl
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, SS, mm, real_inner_comm S m, Sm]; ring

lemma small_number {c y ε : ℝ} (y0 : 0 < y) (ε0 : 0 < ε) : ∃ x : ℝ, 0 < x ∧ x < y ∧ (c + x) / (2 * (y - x)) < c / (2 * y) + ε := by
  have c1 : ContinuousAt (fun x : ℝ => c + x) 0 := by fun_prop
  have c2 : ContinuousAt (fun x : ℝ => 2 * (y - x)) 0 := by fun_prop
  have cc : ContinuousAt (fun x : ℝ => (c + x) / (2 * (y - x))) 0 := c1.div₀ c2 (by simp only [sub_zero]; positivity)
  have : (fun x : ℝ => (c + x) / (2 * (y - x))) 0 < c / (2 * y) + ε := by simp only [add_zero, sub_zero]; linarith
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 (cc.eventually_lt_const this)
  refine ⟨min (d / 2) (y / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), hd ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (min_le_left _ _).trans_lt (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Smooth families.** The score B has finitely many values in every group, which move smoothly with the group. If the blend with the density `w` has the best win, some blends of `k` groups lose at most `I ^ 3 / (24 p (1 - p) k ^ 2)`, up to a smaller term. -/
theorem smooth_families (f : SmoothFamily P L ℝ) (G0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f.G i t) (sum1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∑ j, f.q i j t + f.G i t ≤ 1) (wpos : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, 0 < f.w i t)
    (one : ∑ i, ∫ t in (0:ℝ)..1, f.w i t = 1) (A : Kernel (P × I) I) [IsMarkovKernel A] (rates : ∀ g, ∫ s, (s:ℝ) ∂A g = ∫ s, (s:ℝ) ∂f.score g)
    (cA : ∀ φ : I → ℝ, Continuous φ → ∀ i, Continuous fun t : I => ∫ s, φ s ∂A (i, t)) (p0 : 0 < lawPrev f.score f.full) (p1 : lawPrev f.score f.full < 1)
    (best : ∀ v : Measure (P × I), IsProbabilityMeasure v → 0 < lawPrev f.score v → lawPrev f.score v < 1 → lawWin f.score A v ≤ lawWin f.score A f.full) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ v : Measure (P × I), IsProbabilityMeasure v ∧ (∃ C : Finset (P × I), C.card ≤ k ∧ v (C : Set (P × I))ᶜ = 0) ∧ 0 < lawPrev f.score v ∧ lawPrev f.score v < 1 ∧
      (k:ℝ) ^ 2 * (lawWin f.score A f.full - lawWin f.score A v) ≤ f.I ^ 3 / (24 * (lawPrev f.score f.full * (1 - lawPrev f.score f.full))) + ε := by
  classical
  have mB := score_markov G0 sum1
  have mW := f.full_prob one
  set B := f.score with hB
  set W := f.full with hW
  set p := lawPrev B W with hp
  let r : P × I → ℝ := fun g => ∫ s, (s:ℝ) ∂B g
  have hA : ∀ g, ∫ s, (s:ℝ) ∂A g = r g := rates
  have hBr : ∀ g, ∫ s, (s:ℝ) ∂B g = r g := fun _ => rfl
  set t := lawWin B A W with ht
  have ℓ0 : ∀ g, ∫ h, psi A B r t g h ∂W = 0 := linear_zero G0 sum1 wpos one A rates cA p0 p1 best
  -- the numbers
  set c := f.I ^ 3 / 12 with hc
  have c0 : 0 ≤ c := by have := f.I0; positivity
  have pq : 0 < p * (1 - p) := mul_pos p0 (by linarith)
  obtain ⟨x, x0, x1, hx⟩ := small_number pq (c := c) ε0
  obtain ⟨k₁, hk₁⟩ := few_groups f.lift stepVec_steps (fun a ha => stepVec_norm ha) x0
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((c + x) / x ^ 2)
  refine ⟨max k₁ (max k₂ 1), fun k hk => ?_⟩
  obtain ⟨C, v, cC, C01, v0, vs, err⟩ := hk₁ k ((le_max_left _ _).trans hk)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have k2 : (c + x) / x ^ 2 ≤ k := hk₂.le.trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hk))
  rw [show f.lift.I = f.I from rfl, ← hc] at err
  rw [show ∑ i, ∫ t in (0:ℝ)..1, f.lift.w i t = 1 from one] at vs
  let e : P × ℝ → P × I := fun g => (g.1, projIcc 0 1 zero_le_one g.2)
  let ν : Measure (P × I) := ∑ g ∈ C, ENNReal.ofReal (v g) • Measure.dirac (e g)
  have νi : ∀ φ : P × I → ℝ, ∫ g, φ g ∂ν = ∑ g ∈ C, v g * φ (e g) := fun φ => by
    simp only [ν]; rw [integral_finsetSum_measure fun g _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (v0 g), smul_eq_mul]
  have νP : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => v0 g, vs, ENNReal.ofReal_one]⟩
  have dist := vec_dist G0 sum1 one C v C01 vs ν νi
  set m := f.lift.mean stepVec with hm
  set S := ∑ g ∈ C, v g • f.lift.law stepVec g with hS
  rw [← hB, ← hW] at dist
  set p' := lawPrev B ν with hp'
  have gap : (p' - p) ^ 2 ≤ ‖S - m‖ ^ 2 := by rw [dist]; exact mean_gap (B ∘ₘ ν) (B ∘ₘ W)
  have small : ‖S - m‖ ^ 2 ≤ x ^ 2 := by
    have a1 : c + x ≤ k * x ^ 2 := by rwa [div_le_iff₀ (by positivity)] at k2
    have a2 : (k:ℝ) * x ^ 2 ≤ (k:ℝ) ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    exact le_of_mul_le_mul_left (err.trans (a1.trans a2)) (by positivity)
  have near : |p' - p| ≤ x := abs_le_of_sq_le_sq (gap.trans small) x0.le
  have p'0 : 0 ≤ p' := integral_nonneg fun s : I => s.2.1
  have p'1 : p' ≤ 1 := by
    calc _ ≤ ∫ _s : I, (1:ℝ) ∂(B ∘ₘ ν) := integral_mono (int_cont _ (by fun_prop)) (integrable_const _) fun s => s.2.2
      _ = 1 := by simp
  have pq' : p * (1 - p) - x ≤ p' * (1 - p') := by
    have e : p * (1 - p) - p' * (1 - p') = (p' - p) * (p + p' - 1) := by ring
    have b : |(p' - p) * (p + p' - 1)| ≤ x * 1 := by rw [abs_mul]; exact mul_le_mul near (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) x0.le
    linarith [le_abs_self ((p' - p) * (p + p' - 1))]
  have pq0 : 0 < p' * (1 - p') := by linarith
  have q0 : 0 < p' := by rcases p'0.lt_or_eq with h | h; exacts [h, by rw [← h, zero_mul] at pq0; exact absurd pq0 (lt_irrefl _)]
  have q1 : p' < 1 := by rcases p'1.lt_or_eq with h | h; exacts [h, by rw [h, sub_self, mul_zero] at pq0; exact absurd pq0 (lt_irrefl _)]
  have lin : ∫ g, ∫ h, psi A B r t g h ∂W ∂ν = 0 := by
    rw [show (fun g => ∫ h, psi A B r t g h ∂W) = fun _ => (0:ℝ) from funext ℓ0]; simp
  have loss := law_loss hA hBr W ν p0 p1 q0 q1 lin
  rw [← dist] at loss
  refine ⟨ν, νP, ⟨C.image e, Finset.card_image_le.trans cC, ?_⟩, q0, q1, ?_⟩
  · simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl, indicator_of_notMem, mul_zero]
    simp only [mem_compl_iff, Finset.mem_coe, not_not]; exact Finset.mem_image_of_mem e hg
  · have l1 : (k:ℝ) ^ 2 * (t - lawWin B A ν) ≤ (c + x) / (2 * (p' * (1 - p'))) := by
      rw [le_div_iff₀ (by positivity)]
      calc _ = (k:ℝ) ^ 2 * (2 * (p' * (1 - p')) * (t - lawWin B A ν)) := by ring
        _ ≤ (k:ℝ) ^ 2 * ‖S - m‖ ^ 2 := by gcongr
        _ ≤ _ := err
    have l2 : (c + x) / (2 * (p' * (1 - p'))) ≤ (c + x) / (2 * (p * (1 - p) - x)) := by
      have : 0 < p * (1 - p) - x := by linarith
      gcongr
    have l3 : c / (2 * (p * (1 - p))) = f.I ^ 3 / (24 * (p * (1 - p))) := by rw [hc]; field_simp; ring
    rw [← l3]; linarith

end SmoothFamily

end BlendAudit
