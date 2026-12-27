import BlendAudit.SmoothCells

/-!
# The limit for a smooth family

With `H = ∑ j, q j ^ 2 |x j'|` and `I = ∑ i, ∫ (w ^ 2 H) ^ (1/3)`, blends of `k` groups come within `(I ^ 3 / 12 + o(1)) / k ^ 2` of the full blend, in squared norm.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BlendAudit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P L : Type*} [Fintype P] [Fintype L]

/-- A finite family of continuous functions varies little on short blocks. -/
lemma short_blocks {A : Type*} [Finite A] {g : A → ℝ → ℝ} (cg : ∀ a, ContinuousOn (g a) (Icc 0 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ a, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s - t| ≤ 1 / N → |g a s - g a t| ≤ ρ := by
  rw [eventually_all]; intro a
  have u := isCompact_Icc.uniformContinuousOn_of_continuous (cg a)
  obtain ⟨d, d0, h⟩ := Metric.uniformContinuousOn_iff.1 u ρ ρ0
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const d0] with N hN s hs t ht st
  exact (h s hs t ht (st.trans_lt hN)).le

namespace SmoothFamily

variable (f : SmoothFamily P L E)

/-- The strength of the steps. -/
noncomputable def H (i : P) (t : ℝ) : ℝ := ∑ j, f.q i j t ^ 2 * |f.dx i j t|

/-- The density of cells. -/
noncomputable def cells (i : P) (t : ℝ) : ℝ := (f.w i t ^ 2 * f.H i t) ^ (1 / 3 : ℝ)

/-- The constant of the family. -/
noncomputable def I : ℝ := ∑ i, ∫ t in (0:ℝ)..1, f.cells i t

omit [Fintype P] in
lemma H0 (i : P) (t : ℝ) : 0 ≤ f.H i t := Finset.sum_nonneg fun j _ => by positivity
omit [Fintype P] in
lemma cells0 (i : P) (t : ℝ) : 0 ≤ f.cells i t := Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (f.H0 i t)) _
omit [Fintype P] in
lemma cells3 (i : P) (t : ℝ) : f.cells i t ^ 3 = f.w i t ^ 2 * f.H i t := by
  rw [cells, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (sq_nonneg _) (f.H0 i t))]; norm_num

omit [Fintype P] in
lemma lip_on {g : ℝ → ℝ} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |g s - g t| ≤ C * |s - t|) : ContinuousOn g (Icc 0 1) :=
  (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun s hs t ht => by rw [Real.coe_toNNReal _ C0]; exact h s hs t ht).continuousOn

omit [Fintype P] in
lemma wcont (i : P) : ContinuousOn (f.w i) (Icc 0 1) := lip_on (f.Q0 i) (f.wlip i)
omit [Fintype P] in
lemma qcont (i : P) (j : L) : ContinuousOn (f.q i j) (Icc 0 1) := lip_on (f.Q0 i) (f.qlip i j)
omit [Fintype P] in
lemma xcont (i : P) (j : L) : ContinuousOn (f.x i j) (Icc 0 1) := fun t ht => (f.der i j t ht).continuousWithinAt
omit [Fintype P] in
lemma Hcont (i : P) : ContinuousOn (f.H i) (Icc 0 1) := by
  unfold H; exact continuousOn_finsetSum _ fun j _ => ((f.qcont i j).pow 2).mul (f.dcont i j).abs
omit [Fintype P] in
lemma cells_cont (i : P) : ContinuousOn (f.cells i) (Icc 0 1) := by
  unfold cells; exact (((f.wcont i).pow 2).mul (f.Hcont i)).rpow_const fun t _ => .inr (by norm_num)

lemma I0 : 0 ≤ f.I := Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg zero_le_one fun t _ => f.cells0 i t

omit [Fintype P] in
lemma xlip (i : P) (j : L) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : |f.x i j s - f.x i j t| ≤ f.Q * |s - t| := by
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f.x i j) (f' := f.dx i j) (C := f.Q) (fun t ht => f.der i j t ht) (fun t ht => f.dbd i j t ht) ht hs
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

/-- Groups in which two places are close. -/
def close (c : ℝ) (i : P) (j j' : L) : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ |f.x i j t - f.x i j' t| ≤ c}

omit [Fintype P] in
lemma close_meas (c : ℝ) (i : P) (j j' : L) : MeasurableSet (f.close c i j j') := by
  have : ContinuousOn (fun t => |f.x i j t - f.x i j' t|) (Icc 0 1) := ((f.xcont i j).sub (f.xcont i j')).abs
  exact (this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := c))).measurableSet

omit [Fintype P] in
lemma close_small (i : P) {j j' : L} (h : j ≠ j') : Tendsto (fun N : ℕ => (volume (f.close (4 * f.Q * (1 / N)) i j j')).toReal) atTop (𝓝 0) := by
  have q0 := f.Q0 i
  have anti : Antitone fun N : ℕ => f.close (4 * f.Q * (1 / ((N:ℝ) + 1))) i j j' := fun M N MN t ht => ⟨ht.1, ht.2.trans (by gcongr)⟩
  have lim := tendsto_measure_iInter_atTop (μ := volume) (fun N : ℕ => (f.close_meas (4 * f.Q * (1 / ((N:ℝ) + 1))) i j j').nullMeasurableSet) anti ⟨0, ((measure_mono (fun t ht => ht.1 : f.close _ i _ _ ⊆ Icc (0:ℝ) 1)).trans_lt (measure_Icc_lt_top (a := (0:ℝ)) (b := 1))).ne⟩
  have e : ⋂ N : ℕ, f.close (4 * f.Q * (1 / ((N:ℝ) + 1))) i j j' ⊆ {t | t ∈ Icc (0:ℝ) 1 ∧ f.x i j t = f.x i j' t} := fun t ht => by
    rw [mem_iInter] at ht
    refine ⟨(ht 0).1, sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))⟩
    have : Tendsto (fun N : ℕ => 4 * f.Q * (1 / ((N:ℝ) + 1))) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * f.Q)
    exact ge_of_tendsto' this fun N => (ht N).2
  rw [measure_mono_null e (f.meet i j j' h)] at lim
  have lim' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine lim'.congr fun N => ?_
  simp only [Function.comp]; push_cast; rfl

variable {f}

/-- Few blocks contain a meeting of two places. -/
lemma bad_blocks {N : ℕ} (N0 : 0 < N) [DecidableEq P] [DecidableEq L] (bad : Finset (P × Fin N)) (hbad : ∀ β ∈ bad, ∃ j j', j ≠ j' ∧ |f.x β.1 j (left N β.2) - f.x β.1 j' (left N β.2)| < 2 * f.Q * (1 / N)) :
    (bad.card : ℝ) * (1 / N) ≤ ∑ i, ∑ p ∈ (Finset.univ : Finset (L × L)).filter (fun p => p.1 ≠ p.2), (volume (f.close (4 * f.Q * (1 / N)) i p.1 p.2)).toReal := by
  have nn : (0:ℝ) < N := by exact_mod_cast N0
  let T : P → L × L → Finset (Fin N) := fun i p => Finset.univ.filter fun m => |f.x i p.1 (left N m) - f.x i p.2 (left N m)| < 2 * f.Q * (1 / N)
  have one : ∀ i p, ((T i p).card : ℝ) * (1 / N) ≤ (volume (f.close (4 * f.Q * (1 / N)) i p.1 p.2)).toReal := fun i p => by
    have dis : Pairwise (Function.onFun Disjoint fun m : Fin N => Ioc (left N m) (left N m + 1 / N)) := by
      intro m m' hm
      rcases lt_or_gt_of_ne hm with h | h
      · refine Set.disjoint_left.2 fun t h1 h2 => ?_
        have : ((m : ℕ) : ℝ) + 1 ≤ (m' : ℕ) := by exact_mod_cast h
        have : left N m + 1 / N ≤ left N m' := by unfold left; rw [← add_div]; gcongr
        linarith [h1.2, h2.1]
      · refine Set.disjoint_left.2 fun t h1 h2 => ?_
        have : ((m' : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast h
        have : left N m' + 1 / N ≤ left N m := by unfold left; rw [← add_div]; gcongr
        linarith [h2.2, h1.1]
    have sub : ⋃ m ∈ T i p, Ioc (left N m) (left N m + 1 / N) ⊆ f.close (4 * f.Q * (1 / N)) i p.1 p.2 := by
      refine iUnion₂_subset fun m hm t ht => ?_
      have b := left_mem N0 m
      have hm' := (Finset.mem_filter.1 hm).2
      have tI : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have aI : left N m ∈ Icc (0:ℝ) 1 := ⟨b.1, by linarith [b.2, (by positivity : 0 < 1 / (N:ℝ))]⟩
      have q0 := f.Q0 i
      have d : |t - left N m| ≤ 1 / N := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      have l1 := (f.xlip i p.1 tI aI).trans (mul_le_mul_of_nonneg_left d q0)
      have l2 := (f.xlip i p.2 tI aI).trans (mul_le_mul_of_nonneg_left d q0)
      refine ⟨tI, ?_⟩
      rw [abs_le] at l1 l2 ⊢; rw [abs_lt] at hm'
      constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, hm'.1, hm'.2]
    have v := measure_mono (μ := volume) sub
    rw [measure_biUnion_finset (fun a _ b _ h => dis h) fun _ _ => measurableSet_Ioc] at v
    simp only [Real.volume_Ioc, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul] at v
    have fin : volume (f.close (4 * f.Q * (1 / N)) i p.1 p.2) ≠ ⊤ := ((measure_mono (fun t ht => ht.1 : f.close _ i _ _ ⊆ Icc (0:ℝ) 1)).trans_lt (measure_Icc_lt_top (a := (0:ℝ)) (b := 1))).ne
    have := ENNReal.toReal_mono fin v
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  have cov : bad ⊆ Finset.univ.biUnion fun i => ((Finset.univ : Finset (L × L)).filter fun p => p.1 ≠ p.2).biUnion fun p => (T i p).image fun m => (i, m) := fun β hβ => by
    obtain ⟨j, j', h, k⟩ := hbad β hβ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image]
    exact ⟨β.1, (j, j'), h, β.2, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact k, rfl⟩
  have c : (bad.card : ℝ) ≤ ∑ i, ∑ p ∈ (Finset.univ : Finset (L × L)).filter (fun p => p.1 ≠ p.2), ((T i p).card : ℝ) := by
    have := (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_image_le)))
    exact_mod_cast this
  calc _ ≤ (∑ i, ∑ p ∈ (Finset.univ : Finset (L × L)).filter (fun p => p.1 ≠ p.2), ((T i p).card : ℝ)) * (1 / N) := by gcongr
    _ = ∑ i, ∑ p ∈ (Finset.univ : Finset (L × L)).filter (fun p => p.1 ≠ p.2), ((T i p).card : ℝ) * (1 / N) := by simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => one i p

variable [CompleteSpace E]

set_option maxHeartbeats 1000000 in
/-- **Few groups for a smooth family.** -/
theorem few_groups (f : SmoothFamily P L E) {e : ℝ → E} (he : Steps e) (eb : ∀ a ∈ Icc (0:ℝ) 1, ‖e a‖ ≤ 1) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (C : Finset (P × ℝ)) (v : P × ℝ → ℝ), C.card ≤ k ∧ (∀ g ∈ C, g.2 ∈ Icc (0:ℝ) 1) ∧ (∀ g, 0 ≤ v g) ∧ ∑ g ∈ C, v g = ∑ i, ∫ t in (0:ℝ)..1, f.w i t ∧
      (k:ℝ) ^ 2 * ‖∑ g ∈ C, v g • f.law e g - f.mean e‖ ^ 2 ≤ f.I ^ 3 / 12 + ε := by
  classical
  by_cases hP : Nonempty P
  swap
  · rw [not_nonempty_iff] at hP
    refine ⟨0, fun k _ => ⟨∅, 0, by simp, by simp, by simp, by simp, ?_⟩⟩
    have := f.I0
    simp only [mean, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_zero]; rw [zero_pow two_ne_zero, mul_zero]; positivity
  obtain ⟨i₁⟩ := hP
  have Q0 := f.Q0 i₁
  have I0 := f.I0
  set cP : ℝ := (Fintype.card P : ℝ) with hcP
  set cL : ℝ := (Fintype.card L : ℝ) with hcL
  -- the small number
  obtain ⟨η, η0, η1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (1 + η) ^ 2 * ((f.I + 2 * cP * η) ^ 3 / 12) < f.I ^ 3 / 12 + ε / 4 := by
    have c : ContinuousAt (fun η : ℝ => (1 + η) ^ 2 * ((f.I + 2 * cP * η) ^ 3 / 12)) 0 := by fun_prop
    have : (fun η : ℝ => (1 + η) ^ 2 * ((f.I + 2 * cP * η) ^ 3 / 12)) 0 < f.I ^ 3 / 12 + ε / 4 := by simp only; norm_num; linarith
    obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 (c.eventually_lt_const this)
    refine ⟨min (d / 2) 1, by positivity, min_le_right _ _, hd ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨F0, F00, hF0⟩ : ∃ F0 : ℝ, 0 ≤ F0 ∧ ∀ i, ∀ t ∈ Icc (0:ℝ) 1, f.cells i t ≤ F0 := by
    choose M hM using fun i => isCompact_Icc.exists_bound_of_continuousOn (f.cells_cont i)
    refine ⟨∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i t ht => ?_⟩
    exact (le_abs_self _).trans ((hM i t ht).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
  set Φ₁ := f.I + 2 * cP * η with hΦ₁
  have Φ₁0 : 0 ≤ Φ₁ := by positivity
  set Cq := 1 + f.Q ^ 2 * cL * ((2 * f.Q + f.Q ^ 2) * f.Q + (1 + f.Q) ^ 2) with hCq
  have Cq0 : 0 < Cq := by positivity
  set τ := η ^ 3 / Cq with hτ
  have τ0 : 0 < τ := by positivity
  set D₁ := (1 + η) * ((1 + 1 / η) * (f.Q * f.S₁ * (Φ₁ / η)) ^ 2 * cP) + (1 + 1 / η) * (cP * f.Q * f.S₂ * (Φ₁ / η)) ^ 2 with hD₁
  set D₂ := (1 + η) ^ 2 * (cL * (Φ₁ ^ 2 / 12 * (F0 + 1))) with hD₂
  have S10 : 0 ≤ f.S₁ := by unfold S₁; positivity
  have S20 : 0 ≤ f.S₂ := by unfold S₂; positivity
  have D₁0 : 0 ≤ D₁ := by positivity
  have D₂0 : 0 ≤ D₂ := by positivity
  let vol : ℕ → ℝ := fun N => ∑ i, ∑ p ∈ (Finset.univ : Finset (L × L)).filter (fun p => p.1 ≠ p.2), (volume (f.close (4 * f.Q * (1 / N)) i p.1 p.2)).toReal
  have volt : Tendsto vol atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset P) fun i _ => tendsto_finsetSum ((Finset.univ : Finset (L × L)).filter fun p => p.1 ≠ p.2) fun p hp => f.close_small i (Finset.mem_filter.1 hp).2
    simp only [Finset.sum_const_zero] at this; exact this
  -- the number of blocks
  obtain ⟨N, hN0, hNτ, hN1, hN2, hN3, hN4⟩ : ∃ N : ℕ, 0 < N ∧ (1:ℝ) / N ≤ min τ 1 ∧ (∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s - t| ≤ 1 / N → |f.cells i s - f.cells i t| ≤ η) ∧
      (∀ a : P × L, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s - t| ≤ 1 / N → |f.dx a.1 a.2 s - f.dx a.1 a.2 t| ≤ τ) ∧ D₂ * vol N ≤ ε / 4 ∧ D₁ * (1 / N) ≤ ε / 8 := by
    have t0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have a1 := (t0.eventually_lt_const (lt_min τ0 one_pos))
    have a2 := (by simpa using volt.const_mul D₂ : Tendsto (fun N => D₂ * vol N) atTop (𝓝 0)).eventually_lt_const (by positivity : 0 < ε / 4)
    have a3 := (by simpa using t0.const_mul D₁ : Tendsto (fun N : ℕ => D₁ * (1 / (N:ℝ))) atTop (𝓝 0)).eventually_lt_const (by positivity : 0 < ε / 8)
    obtain ⟨N, h1, h2, h3, h4, h5, h6⟩ := ((eventually_gt_atTop 0).and (a1.and ((short_blocks f.cells_cont η0).and ((short_blocks (g := fun a : P × L => f.dx a.1 a.2) (fun a => f.dcont a.1 a.2) τ0).and (a2.and a3))))).exists
    exact ⟨N, h1, h2.le, h3, h4, h5.le, h6.le⟩
  have nn : (0:ℝ) < N := by exact_mod_cast hN0
  set δ : ℝ := 1 / N with hδ
  have δ0 : 0 < δ := by positivity
  have δτ : δ ≤ τ := hNτ.trans (min_le_left _ _)
  have δ1 : δ ≤ 1 := hNτ.trans (min_le_right _ _)
  let a : P × Fin N → ℝ := fun β => left N β.2
  have block : ∀ β : P × Fin N, ∀ t ∈ Icc (a β) (a β + δ), t ∈ Icc (0:ℝ) 1 ∧ |t - a β| ≤ δ := fun β t ht => by
    have := left_mem hN0 β.2
    exact ⟨⟨by linarith [ht.1, this.1], by linarith [ht.2, this.2]⟩, by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]⟩
  have aI : ∀ β, a β ∈ Icc (0:ℝ) 1 := fun β => (block β _ ⟨le_rfl, by linarith⟩).1
  let φ : P × Fin N → ℝ := fun β => f.cells β.1 (a β) + η
  let X : P × Fin N → L → ℝ := fun β j => min (|f.dx β.1 j (a β)| + τ) f.Q
  let qb : P × Fin N → L → ℝ := fun β j => f.q β.1 j (a β) + f.Q * δ
  let bad : Finset (P × Fin N) := Finset.univ.filter fun β => ∃ j j', j ≠ j' ∧ |f.x β.1 j (a β) - f.x β.1 j' (a β)| < 2 * f.Q * (1 / N)
  have hφ : ∀ β, f.w β.1 (a β) ^ 2 * ∑ j, qb β j ^ 2 * X β j ≤ φ β ^ 3 := fun β => by
    have wq : f.w β.1 (a β) ^ 2 ≤ f.Q ^ 2 := pow_le_pow_left₀ (f.w0 _ _ (aI β)) (f.w1 _ _ (aI β)) 2
    have term : ∀ j, qb β j ^ 2 * X β j ≤ f.q β.1 j (a β) ^ 2 * |f.dx β.1 j (a β)| + ((2 * f.Q + f.Q ^ 2) * f.Q + (1 + f.Q) ^ 2) * τ := fun j => by
      have a1 := f.q0 β.1 j _ (aI β); have a2 := f.q1 β.1 j _ (aI β); have a3 := f.dbd β.1 j _ (aI β); have a4 := abs_nonneg (f.dx β.1 j (a β))
      set u := f.q β.1 j (a β); set y := |f.dx β.1 j (a β)|
      have qb1 : qb β j ≤ 1 + f.Q := by simp only [qb]; exact add_le_add a2 (mul_le_of_le_one_right Q0 δ1)
      have qb0 : 0 ≤ qb β j := by simp only [qb]; positivity
      have s1 : qb β j ^ 2 * X β j ≤ qb β j ^ 2 * (y + τ) := by gcongr; exact min_le_left _ _
      have s2 : qb β j ^ 2 * τ ≤ (1 + f.Q) ^ 2 * τ := by gcongr
      have s3 : qb β j ^ 2 ≤ u ^ 2 + (2 * f.Q + f.Q ^ 2) * τ := by
        have e : qb β j ^ 2 = u ^ 2 + (2 * f.Q * u + f.Q ^ 2 * δ) * δ := by simp only [qb]; ring
        have g1 : 2 * f.Q * u ≤ 2 * f.Q := mul_le_of_le_one_right (by positivity) a2
        have g2 : f.Q ^ 2 * δ ≤ f.Q ^ 2 := mul_le_of_le_one_right (by positivity) δ1
        rw [e]; exact add_le_add le_rfl (mul_le_mul (add_le_add g1 g2) δτ δ0.le (by positivity))
      have s4 : qb β j ^ 2 * y ≤ (u ^ 2 + (2 * f.Q + f.Q ^ 2) * τ) * y := by gcongr
      have s5 : (2 * f.Q + f.Q ^ 2) * τ * y ≤ (2 * f.Q + f.Q ^ 2) * τ * f.Q := by gcongr
      nlinarith
    have total : ∑ j, qb β j ^ 2 * X β j ≤ f.H β.1 (a β) + cL * (((2 * f.Q + f.Q ^ 2) * f.Q + (1 + f.Q) ^ 2) * τ) := by
      refine (Finset.sum_le_sum fun j _ => term j).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    have c3 := f.cells3 β.1 (a β); have c0 := f.cells0 β.1 (a β)
    have ητ : η ^ 3 = Cq * τ := by rw [hτ]; field_simp
    calc _ ≤ f.w β.1 (a β) ^ 2 * (f.H β.1 (a β) + cL * (((2 * f.Q + f.Q ^ 2) * f.Q + (1 + f.Q) ^ 2) * τ)) := by gcongr
      _ = f.cells β.1 (a β) ^ 3 + f.w β.1 (a β) ^ 2 * (cL * (((2 * f.Q + f.Q ^ 2) * f.Q + (1 + f.Q) ^ 2) * τ)) := by rw [c3]; ring
      _ ≤ f.cells β.1 (a β) ^ 3 + f.Q ^ 2 * (cL * (((2 * f.Q + f.Q ^ 2) * f.Q + (1 + f.Q) ^ 2) * τ)) := by gcongr
      _ ≤ f.cells β.1 (a β) ^ 3 + η ^ 3 := by rw [ητ, hCq]; nlinarith
      _ ≤ _ := by simp only [φ]; have : 0 ≤ 3 * f.cells β.1 (a β) ^ 2 * η + 3 * f.cells β.1 (a β) * η ^ 2 := by positivity
                  nlinarith
  have Φle : ∑ β, δ * φ β ≤ Φ₁ := by
    have ii : ∀ β : P × Fin N, IntervalIntegrable (f.cells β.1) volume (a β) (a β + δ) := fun β => by
      refine ((f.cells_cont β.1).mono fun t ht => ?_).intervalIntegrable
      rw [uIcc_of_le (by linarith)] at ht; exact (block β t ht).1
    have one : ∀ β, δ * φ β ≤ (∫ t in (a β)..(a β + δ), f.cells β.1 t) + 2 * η * δ := fun β => by
      have : ∫ _t in (a β)..(a β + δ), (f.cells β.1 (a β) - η) ≤ ∫ t in (a β)..(a β + δ), f.cells β.1 t := intervalIntegral.integral_mono_on (by linarith) (by simp) (ii β) fun t ht => by
        have b := block β t ht
        have := (abs_le.1 (hN1 β.1 t b.1 _ (aI β) b.2)).1; linarith
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at this
      simp only [φ]; linarith
    refine (Finset.sum_le_sum fun β _ => one β).trans_eq ?_
    rw [Finset.sum_add_distrib, ← cut_blocks hN0 f.cells f.cells_cont, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hΦ₁]
    push_cast; rw [hδ, I, hcP]; field_simp
  obtain ⟨V, hV⟩ := fixed_blocks f he eb hN0 (X := X) (qb := qb) (φ := φ) η0 η0 (fun β => by have := f.cells0 β.1 (a β); simp only [φ]; linarith) (fun β j => min_le_right _ _)
    (fun β j t ht => le_min (by
      have b := block β t ht
      have := abs_abs_sub_abs_le_abs_sub (f.dx β.1 j t) (f.dx β.1 j (a β))
      have := (le_abs_self _).trans (this.trans (hN2 (β.1, j) t b.1 _ (aI β) b.2)); linarith) (f.dbd _ _ _ (block β t ht).1))
    (fun β j t ht => by
      have b := block β t ht
      have := (le_abs_self _).trans ((f.qlip β.1 j t b.1 _ (aI β)).trans (mul_le_mul_of_nonneg_left b.2 Q0)); simp only [qb]; linarith) hφ rfl bad
    (fun β hβ i j ij => by
      have nb : 2 * f.Q * δ ≤ |f.x β.1 i (a β) - f.x β.1 j (a β)| := by
        by_contra k; push Not at k
        exact hβ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, j, ij, k⟩)
      have mv : ∀ j, ∀ t ∈ Icc (a β) (a β + δ), |f.x β.1 j t - f.x β.1 j (a β)| ≤ f.Q * δ := fun j t ht => (f.xlip β.1 j (block β t ht).1 (aI β)).trans (mul_le_mul_of_nonneg_left (block β t ht).2 Q0)
      rcases le_total (f.x β.1 i (a β)) (f.x β.1 j (a β)) with o | o
      · rw [abs_of_nonpos (by linarith)] at nb
        exact .inl fun s hs t ht => by have := (abs_le.1 (mv i s hs)).2; have := (abs_le.1 (mv j t ht)).1; linarith
      · rw [abs_of_nonneg (by linarith)] at nb
        exact .inr fun s hs t ht => by have := (abs_le.1 (mv j s hs)).2; have := (abs_le.1 (mv i t ht)).1; linarith)
  have φ0 : ∀ β, 0 ≤ φ β := fun β => add_nonneg (f.cells0 _ _) η0.le
  have Φ0 : 0 ≤ ∑ β, δ * φ β := Finset.sum_nonneg fun β _ => mul_nonneg δ0.le (φ0 β)
  have badle : ∑ β ∈ bad, δ * φ β ≤ (F0 + 1) * vol N := by
    calc _ ≤ ∑ _β ∈ bad, δ * (F0 + 1) := Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (add_le_add (hF0 _ _ (aI β)) η1) δ0.le
      _ = (F0 + 1) * (bad.card * (1 / N)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bad_blocks hN0 bad fun β hβ => (Finset.mem_filter.1 hβ).2) (by positivity)
  have bound : ∀ m : ℕ, 1 ≤ m → (1 + η) * ((1 + η) * ((∑ β, δ * φ β) ^ 3 / 12) + (1 + η) * (cL * ((∑ β, δ * φ β) ^ 2 / 12 * ∑ β ∈ bad, δ * φ β)) + (1 + 1 / η) * (f.Q * f.S₁ * ((∑ β, δ * φ β) / η)) ^ 2 * cP * δ + V / √m) +
      (1 + 1 / η) * (cP * f.Q * f.S₂ * ((∑ β, δ * φ β) / η)) ^ 2 * δ ≤ f.I ^ 3 / 12 + 5 * ε / 8 + (1 + η) * V / √m := fun m _ => by
    have b0 : 0 ≤ ∑ β ∈ bad, δ * φ β := Finset.sum_nonneg fun β _ => mul_nonneg δ0.le (φ0 β)
    have t1 : (1 + η) ^ 2 * ((∑ β, δ * φ β) ^ 3 / 12) ≤ (1 + η) ^ 2 * (Φ₁ ^ 3 / 12) := by gcongr
    have t2 : (1 + η) ^ 2 * (cL * ((∑ β, δ * φ β) ^ 2 / 12 * ∑ β ∈ bad, δ * φ β)) ≤ D₂ * vol N := by
      calc _ ≤ (1 + η) ^ 2 * (cL * (Φ₁ ^ 2 / 12 * ((F0 + 1) * vol N))) := by gcongr
        _ = _ := by rw [hD₂]; ring
    have t3 : (1 + η) * ((1 + 1 / η) * (f.Q * f.S₁ * ((∑ β, δ * φ β) / η)) ^ 2 * cP * δ) + (1 + 1 / η) * (cP * f.Q * f.S₂ * ((∑ β, δ * φ β) / η)) ^ 2 * δ ≤ D₁ * δ := by
      calc _ ≤ (1 + η) * ((1 + 1 / η) * (f.Q * f.S₁ * (Φ₁ / η)) ^ 2 * cP * δ) + (1 + 1 / η) * (cP * f.Q * f.S₂ * (Φ₁ / η)) ^ 2 * δ := by gcongr
        _ = _ := by rw [hD₁]; ring
    have e : (1 + η) * V / √m = (1 + η) * (V / √m) := by ring
    rw [e]; nlinarith
  -- the number of groups
  set n₀ := 3 * Fintype.card (P × Fin N) with hn₀
  have lim : Tendsto (fun m : ℕ => (((m:ℝ) + n₀) / m) ^ 2 * (f.I ^ 3 / 12 + 5 * ε / 8 + (1 + η) * V / √m)) atTop (𝓝 (f.I ^ 3 / 12 + 5 * ε / 8)) := by
    have r1 : Tendsto (fun m : ℕ => ((m:ℝ) + n₀) / m) atTop (𝓝 1) := by
      have : Tendsto (fun m : ℕ => 1 + (n₀:ℝ) / m) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (n₀:ℝ))
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      have : (0:ℝ) < m := by exact_mod_cast hm
      field_simp
    have r2 : Tendsto (fun m : ℕ => (1 + η) * V / √m) atTop (𝓝 0) := (tendsto_const_nhds (x := (1 + η) * V)).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (r1.pow 2).mul (tendsto_const_nhds (x := f.I ^ 3 / 12 + 5 * ε / 8) |>.add r2)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ((lim.eventually_lt_const (by linarith : f.I ^ 3 / 12 + 5 * ε / 8 < f.I ^ 3 / 12 + ε)).and (eventually_ge_atTop 1))
  refine ⟨m₀ + n₀, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + n₀ := ⟨k - n₀, by omega⟩
  obtain ⟨small, m1⟩ := hm₀ m (by omega)
  obtain ⟨C, v, h1, h2, h3, h4, h5⟩ := hV m m1
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  refine ⟨C, v, h1, h2, h3, h4, ?_⟩
  have h6 := h5.trans (bound m m1)
  push_cast
  calc _ = (((m:ℝ) + n₀) / m) ^ 2 * ((m:ℝ) ^ 2 * ‖∑ g ∈ C, v g • f.law e g - f.mean e‖ ^ 2) := by field_simp
    _ ≤ (((m:ℝ) + n₀) / m) ^ 2 * (f.I ^ 3 / 12 + 5 * ε / 8 + (1 + η) * V / √m) := by gcongr
    _ ≤ _ := small.le

end SmoothFamily

end BlendAudit
