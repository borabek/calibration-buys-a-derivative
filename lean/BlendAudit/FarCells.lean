import BlendAudit.FieldTaylor

/-!
# What a cell with matched moments contributes far away

Two laws have the same moments up to a degree `s` on a convex cell `R` of size `l`. Then the difference of their integrals of a homogeneous function `h (x - y)` over the cell is small, and it falls with the
distance of `x` from the cell.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {d : ℕ}

/-- The two laws agree on all moments of degree at most `s` on the set `R`. -/
def Matches (ρ β : Measure (Fin d → ℝ)) (R : Set (Fin d → ℝ)) (s : ℕ) : Prop := ∀ n : Fin d →₀ ℕ, (∑ i, n i) ≤ s → ∫ y in R, ∏ i, y i ^ n i ∂ρ = ∫ y in R, ∏ i, y i ^ n i ∂β

lemma Matches.mass {ρ β : Measure (Fin d → ℝ)} {R : Set (Fin d → ℝ)} {s : ℕ} (h : Matches ρ β R s) : ρ.real R = β.real R := by
  have := h 0 (by simp); simpa using this

section one
variable {ρ β : Measure (Fin d → ℝ)} [IsFiniteMeasure ρ] [IsFiniteMeasure β] {R : Set (Fin d → ℝ)} {s : ℕ}

omit [IsFiniteMeasure β] in
lemma bounded_int (mR : MeasurableSet R) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y ∈ R, |f y| ≤ B) : IntegrableOn f R ρ :=
  Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable ((ae_restrict_iff' mR).2 (.of_forall hB))

lemma poly_bound (bR : Bornology.IsBounded R) (P : MvPolynomial (Fin d) ℝ) : ∃ B, ∀ y ∈ R, |MvPolynomial.eval y P| ≤ B := by
  obtain ⟨r, hr⟩ := bR.subset_closedBall 0
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin d → ℝ) r).exists_bound_of_continuousOn (MvPolynomial.continuous_eval P).continuousOn
  exact ⟨B, fun y hy => hB y (hr hy)⟩

/-- Laws with the same moments agree on polynomials. -/
lemma Matches.poly (h : Matches ρ β R s) (mR : MeasurableSet R) (bR : Bornology.IsBounded R) {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ s) :
    ∫ y in R, MvPolynomial.eval y P ∂ρ = ∫ y in R, MvPolynomial.eval y P ∂β := by
  have e : ∀ y : Fin d → ℝ, MvPolynomial.eval y P = ∑ n ∈ P.support, P.coeff n * ∏ i, y i ^ n i := fun y => MvPolynomial.eval_eq' y P
  have mono : ∀ n : Fin d →₀ ℕ, ∃ B, ∀ y ∈ R, |∏ i, y i ^ n i| ≤ B := fun n => by
    obtain ⟨B, hB⟩ := poly_bound bR (MvPolynomial.monomial n (1:ℝ))
    refine ⟨B, fun y hy => ?_⟩
    have := hB y hy
    rwa [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp)] at this
  have me : ∀ n : Fin d →₀ ℕ, Measurable fun y : Fin d → ℝ => ∏ i, y i ^ n i := fun n => by fun_prop
  simp only [e]
  rw [integral_finsetSum _ fun n _ => ?_, integral_finsetSum _ fun n _ => ?_]
  · refine sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, integral_const_mul, h n]
    have := (MvPolynomial.le_totalDegree hn).trans hP
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  · obtain ⟨B, hB⟩ := mono n; exact (bounded_int mR (me n) hB).const_mul _
  · obtain ⟨B, hB⟩ := mono n; exact (bounded_int mR (me n) hB).const_mul _

/-- A function that is close to a polynomial has almost the same integral. -/
lemma Matches.close (h : Matches ρ β R s) (mR : MeasurableSet R) (bR : Bornology.IsBounded R) {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ s) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {δ : ℝ}
    (hδ : ∀ y ∈ R, |f y - MvPolynomial.eval y P| ≤ δ) : |∫ y in R, f y ∂ρ - ∫ y in R, f y ∂β| ≤ 2 * δ * β.real R := by
  obtain ⟨B, hB⟩ := poly_bound bR P
  have mP : Measurable fun y : Fin d → ℝ => MvPolynomial.eval y P := (MvPolynomial.continuous_eval P).measurable
  have bf : ∀ y ∈ R, |f y| ≤ δ + B := fun y hy => by
    have := abs_add_le (f y - MvPolynomial.eval y P) (MvPolynomial.eval y P)
    rw [sub_add_cancel] at this; linarith [hδ y hy, hB y hy]
  have one : ∀ (σ : Measure (Fin d → ℝ)) [IsFiniteMeasure σ], |∫ y in R, f y ∂σ - ∫ y in R, MvPolynomial.eval y P ∂σ| ≤ δ * σ.real R := fun σ _ => by
    rw [← integral_sub (bounded_int mR hf bf) (bounded_int mR mP hB), ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hδ
  have a := one ρ
  have b := one β
  rw [h.poly mR bR hP] at a
  rw [h.mass] at a
  set p := ∫ y in R, MvPolynomial.eval y P ∂β
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end one

/-- A function that is smooth away from zero and homogeneous of degree `a`. -/
structure Homog (h : (Fin d → ℝ) → ℝ) (a : ℝ) : Prop where
  smooth : ∀ z, z ≠ 0 → ∀ n : ℕ, ContDiffAt ℝ n h z
  scale : ∀ t : ℝ, 0 < t → ∀ z, h (t • z) = t ^ a * h z

variable {h : (Fin d → ℝ) → ℝ} {a : ℝ}

lemma Homog.meas (H : Homog h a) : Measurable h :=
  measurable_of_continuousOn_compl_singleton 0 fun z hz => ((H.smooth z hz 0).continuousAt).continuousWithinAt

lemma Homog.size (H : Homog h a) (a0 : 0 ≤ a) : ∃ K, 0 < K ∧ ∀ z, |h z| ≤ K * ‖z‖ ^ a := by
  have cont : ContinuousOn h (Metric.sphere (0 : Fin d → ℝ) 1) := fun z hz => ((H.smooth z (fun e => by rw [e] at hz; simp at hz) 0).continuousAt).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_bound_of_continuousOn cont
  refine ⟨|K| + |h 0| + 1, by positivity, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_lt_of_le a0 with rfl | a1
    · simp; linarith [abs_nonneg K]
    · have := H.scale 2 two_pos 0
      rw [smul_zero] at this
      have two : (1:ℝ) < 2 ^ a := Real.one_lt_rpow (by norm_num) a1
      have : h 0 = 0 := by
        have : (2 ^ a - 1) * h 0 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by linarith)
      rw [this]; simp [Real.zero_rpow a1.ne']
  · have n := norm_pos_iff.2 hz
    have e : h z = ‖z‖ ^ a * h (‖z‖⁻¹ • z) := by rw [← H.scale _ n, smul_smul, mul_inv_cancel₀ n.ne', one_smul]
    have b := hK (‖z‖⁻¹ • z) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [e, abs_mul, abs_of_pos (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.norm_eq_abs] at b; linarith [le_abs_self K, abs_nonneg (h 0)]

/-- Taylor's formula on the shell `1 ≤ ‖z‖ ≤ 2`. -/
lemma Homog.shell (H : Homog h a) (s : ℕ) : ∃ K, 0 < K ∧ ∀ c u : Fin d → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, 1 ≤ ‖c + t • u‖ ∧ ‖c + t • u‖ ≤ 2) →
    |h (c + u) - ∑ k ∈ range (s + 1), (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k h c (fun _ => u)| ≤ K * ‖u‖ ^ (s + 1) := by
  let A : Set (Fin d → ℝ) := Metric.closedBall 0 2 \ Metric.ball 0 1
  have cA : IsCompact A := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have nz : ∀ z ∈ A, z ≠ 0 := fun z hz e => hz.2 (by rw [e]; exact Metric.mem_ball_self one_pos)
  have cont : ContinuousOn (iteratedFDeriv ℝ (s + 1) h) A := fun z hz => by
    have := (H.smooth z (nz z hz) (s + 1)).continuousAt_iteratedFDeriv le_rfl
    exact this.continuousWithinAt
  obtain ⟨K, hK⟩ := cA.exists_bound_of_continuousOn cont
  refine ⟨|K| + 1, by positivity, fun c u hu => ?_⟩
  have mem : ∀ t ∈ Set.Icc (0:ℝ) 1, c + t • u ∈ A := fun t ht => ⟨by rw [mem_closedBall_zero_iff]; exact (hu t ht).2, by rw [mem_ball_zero_iff, not_lt]; exact (hu t ht).1⟩
  have T := map_add_eq_sum_add_integral_iteratedFDeriv (f := h) (x := c) (y := u) (n := s) fun t ht => by have := H.smooth _ (nz _ (mem t ht)) (s + 1); push_cast at this; exact this
  simp only [smul_eq_mul] at T
  rw [T, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
  have B : ‖∫ t in (0:ℝ)..1, (1 - t) ^ s * iteratedFDeriv ℝ (s + 1) h (c + t • u) (fun _ => u)‖ ≤ (|K| + 1) * ‖u‖ ^ (s + 1) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have f2 := (iteratedFDeriv ℝ (s + 1) h (c + t • u)).le_opNorm fun _ => u
    rw [prod_const, card_univ, Fintype.card_fin] at f2
    have f4 : |(1 - t) ^ s| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2])
    rw [norm_mul, Real.norm_eq_abs]
    calc _ ≤ 1 * ((|K| + 1) * ‖u‖ ^ (s + 1)) := by
          refine mul_le_mul f4 (f2.trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_right ((hK _ (mem t ht')).trans (by linarith [le_abs_self K])) (by positivity)
      _ = _ := one_mul _
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at B
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s)))).trans B

/-- The Taylor sum at a point of the cell is a polynomial in the other variable. -/
lemma taylor_poly (s : ℕ) (T : ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℝ) (c : Fin d → ℝ) (r : ℝ) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ s ∧ ∀ y, MvPolynomial.eval y P = ∑ k ∈ range (s + 1), (Nat.factorial k : ℝ)⁻¹ * T k (fun _ => r • (c - y)) := by
  have one : ∀ k, ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ y, MvPolynomial.eval y P = T k (fun _ => r • (c - y)) := fun k => by
    refine ⟨∑ w : Fin k → Fin d, MvPolynomial.C (r ^ k * T k (fun a => Pi.single (w a) 1)) * ∏ a, (MvPolynomial.C (c (w a)) - MvPolynomial.X (w a)), MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_, fun y => ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc _ ≤ ∑ _a : Fin k, 1 := sum_le_sum fun a _ => (MvPolynomial.totalDegree_sub _ _).trans (by simp)
        _ = k := by simp
    · have e : c - y = ∑ j, (c j - y j) • (Pi.single j (1:ℝ) : Fin d → ℝ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
      have a : T k (fun _ => r • (c - y)) = r ^ k * T k (fun _ => c - y) := by
        have := (T k).map_smul_univ (fun _ => r) (fun _ => c - y); simpa using this
      have b : T k (fun _ => c - y) = ∑ w : Fin k → Fin d, (∏ a, (c (w a) - y (w a))) * T k fun a => Pi.single (w a) 1 := by
        conv_lhs => rw [e]
        have := (T k).map_sum (g := fun (_ : Fin k) (j : Fin d) => (c j - y j) • (Pi.single j (1:ℝ) : Fin d → ℝ))
        rw [this]
        refine sum_congr rfl fun w _ => ?_
        have := (T k).map_smul_univ (fun a => c (w a) - y (w a)) (fun a => (Pi.single (w a) (1:ℝ) : Fin d → ℝ)); simpa using this
      rw [a, b, mul_sum, map_sum]
      refine sum_congr rfl fun w _ => ?_
      simp only [map_mul, MvPolynomial.eval_C, map_prod, map_sub, MvPolynomial.eval_X]; ring
  choose P dP hP using one
  refine ⟨∑ k ∈ range (s + 1), MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) * P k, MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_, fun y => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (dP k).trans (by have := mem_range.1 hk; omega)
  · rw [map_sum]; exact sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_C, hP]

/-- **A cell with matched moments.** Let `h` be smooth away from zero and homogeneous of degree `a ≥ 0`, and let two laws have the same moments of degree at most `s` on a convex cell `R` of size at most `l`, where
`a ≤ s + 1`. For every `x` the integrals of `h (x - y)` over the cell differ by at most `C M l ^ a min (1, (l / dist (x, R)) ^ (s + 1 - a))`, with `M` the mass of the cell. The minimum is written as the power
of `l / max l (dist (x, R))`, which also covers the distance zero. -/
theorem far_cell (H : Homog h a) (a0 : 0 ≤ a) {s : ℕ} (hs : a ≤ s + 1) : ∃ C, 0 < C ∧ ∀ (ρ β : Measure (Fin d → ℝ)) [IsFiniteMeasure ρ] [IsFiniteMeasure β] (R : Set (Fin d → ℝ)) (l : ℝ),
    MeasurableSet R → Convex ℝ R → 0 < l → (∀ y ∈ R, ∀ y' ∈ R, ‖y - y'‖ ≤ l) → Matches ρ β R s → ∀ x : Fin d → ℝ,
    |∫ y in R, h (x - y) ∂ρ - ∫ y in R, h (x - y) ∂β| ≤ C * β.real R * l ^ a * (l / max l (Metric.infDist x R)) ^ (s + 1 - a) := by
  obtain ⟨K, K0, hK⟩ := H.size a0
  obtain ⟨L, L0, hL⟩ := H.shell s
  refine ⟨2 * (K * 2 ^ a) + 2 * L, by positivity, fun ρ β _ _ R l mR cR l0 dR M x => ?_⟩
  have M0 : 0 ≤ β.real R := measureReal_nonneg
  rcases R.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  have bR : Bornology.IsBounded R := (Metric.isBounded_closedBall (x := c) (r := l)).subset fun y hy => by rw [mem_closedBall_iff_norm]; exact dR y hy c hc
  have mh : Measurable fun y => h (x - y) := H.meas.comp (measurable_const.sub measurable_id)
  set D := Metric.infDist x R with hD
  rcases le_or_gt D l with near | far
  · rw [max_eq_left near, div_self l0.ne', Real.one_rpow, mul_one]
    have b : ∀ y ∈ R, |h (x - y) - MvPolynomial.eval y (0 : MvPolynomial (Fin d) ℝ)| ≤ K * 2 ^ a * l ^ a := fun y hy => by
      have e : ‖x - y‖ ≤ 2 * l := by
        have a1 := Metric.dist_le_infDist_add_diam (x := x) bR hy
        have a2 : Metric.diam R ≤ l := Metric.diam_le_of_forall_dist_le l0.le fun y hy y' hy' => by rw [dist_eq_norm]; exact dR y hy y' hy'
        rw [dist_eq_norm] at a1; linarith
      rw [map_zero, sub_zero, mul_assoc, ← Real.mul_rpow two_pos.le l0.le]
      exact (hK _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) e a0) K0.le)
    refine (M.close mR bR (by simp) mh b).trans ?_
    have : 0 ≤ 2 * L * β.real R * l ^ a := by positivity
    linarith
  · have D0 : 0 < D := l0.trans far
    rw [max_eq_right far.le]
    obtain ⟨P, dP, hP⟩ := taylor_poly s (fun k => iteratedFDeriv ℝ k h (D⁻¹ • (x - c))) c D⁻¹
    have b : ∀ y ∈ R, |h (x - y) - MvPolynomial.eval y (MvPolynomial.C (D ^ a) * P)| ≤ L * l ^ a * (l / D) ^ (s + 1 - a) := fun y hy => by
      have T := hL (D⁻¹ • (x - c)) (D⁻¹ • (c - y)) fun t ht => by
        have mem : c + t • (y - c) ∈ R := cR.add_smul_sub_mem hc hy ht
        have e : D⁻¹ • (x - c) + t • D⁻¹ • (c - y) = D⁻¹ • (x - (c + t • (y - c))) := by ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        have a1 : D ≤ ‖x - (c + t • (y - c))‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem mem
        have a2 : ‖x - (c + t • (y - c))‖ ≤ 2 * D := by
          have b1 := Metric.dist_le_infDist_add_diam (x := x) bR mem
          have b2 : Metric.diam R ≤ l := Metric.diam_le_of_forall_dist_le l0.le fun y hy y' hy' => by rw [dist_eq_norm]; exact dR y hy y' hy'
          rw [dist_eq_norm] at b1; linarith
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg D0.le]
        exact ⟨by rwa [le_inv_mul_iff₀ D0, mul_one], by rw [inv_mul_le_iff₀ D0]; linarith⟩
      have e1 : D⁻¹ • (x - c) + D⁻¹ • (c - y) = D⁻¹ • (x - y) := by rw [← smul_add]; congr 1; abel
      have e2 : h (x - y) = D ^ a * h (D⁻¹ • (x - y)) := by rw [← H.scale _ D0, smul_smul, mul_inv_cancel₀ D0.ne', one_smul]
      rw [e1] at T
      rw [map_mul, MvPolynomial.eval_C, hP, e2, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      have n : ‖D⁻¹ • (c - y)‖ ≤ l / D := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg D0.le, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (dR c hc y hy) (by positivity)
      calc _ ≤ D ^ a * (L * (l / D) ^ (s + 1)) := mul_le_mul_of_nonneg_left (T.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n _) L0.le)) (by positivity)
        _ = _ := by
            have r0 : 0 < l / D := by positivity
            have : (l / D) ^ (s + 1) = (l / D) ^ a * (l / D) ^ (s + 1 - a) := by rw [← Real.rpow_add r0, ← Real.rpow_natCast]; congr 1; push_cast; ring
            rw [this, Real.div_rpow l0.le D0.le]; field_simp
    have deg : (MvPolynomial.C (D ^ a) * P).totalDegree ≤ s := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact dP
    refine (M.close mR bR deg mh b).trans ?_
    have : 0 ≤ 2 * (K * 2 ^ a) * β.real R * l ^ a * (l / D) ^ (s + 1 - a) := by positivity
    linarith

end BlendAudit
