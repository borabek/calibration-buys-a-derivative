import BlendAudit.NormalTails
import BlendAudit.AuditNumber

/-!
# Unequal directions

Every group has a vector of independent standard normal numbers, and the win on a blend is a quadratic form of the blend of the vectors. Then the best blend beats the best single group by a number whose mean does not depend on the number of groups.
The search over the groups still gains, by an amount that grows with the number of groups.
-/

open Finset MeasureTheory ProbabilityTheory

namespace BlendAudit

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The win at the point `z`. -/
def quadWin (c : ℝ) (κ l : I → ℝ) (z : I → ℝ) : ℝ := c + ∑ i, (κ i * z i ^ 2 + l i * z i)

/-- Blend of the vectors of the groups. -/
def blendAt (ω : Fin n × I → ℝ) (v : Fin n → ℝ) (i : I) : ℝ := ∑ g, v g * ω (g, i)

/-- `g` is the first group with the largest value of `f`. -/
def FirstBest (f : Fin n → ℝ) (g : Fin n) : Prop := (∀ h, f h ≤ f g) ∧ ∀ h, h < g → f h < f g

lemma firstBest_exists [NeZero n] (f : Fin n → ℝ) : ∃ g, FirstBest f g := by
  classical
  obtain ⟨g₀, -, h₀⟩ := exists_max_image univ f ⟨0, mem_univ _⟩
  let T := univ.filter fun g => f g = f g₀
  have ne : T.Nonempty := ⟨g₀, by simp [T]⟩
  have hm := (mem_filter.1 (T.min'_mem ne)).2
  refine ⟨T.min' ne, fun h => hm ▸ h₀ h (mem_univ _), fun h hh => lt_of_le_of_ne (hm ▸ h₀ h (mem_univ _)) fun e => ?_⟩
  exact absurd (T.min'_le h (mem_filter.2 ⟨mem_univ _, e.trans hm⟩)) (not_le.2 hh)

lemma firstBest_unique {f : Fin n → ℝ} {g h : Fin n} (hg : FirstBest f g) (hh : FirstBest f h) : g = h := by
  rcases lt_trichotomy g h with c | c | c
  · exact absurd (hh.2 g c) (not_lt.2 (hg.1 h))
  · exact c
  · exact absurd (hg.2 h c) (not_lt.2 (hh.1 g))

open Classical in
/-- Pick the value of the first best group. -/
noncomputable def pickG (f a : Fin n → ℝ) : ℝ := ∑ g, if FirstBest f g then a g else 0

lemma pick_eq {f a : Fin n → ℝ} {g : Fin n} (h : FirstBest f g) : pickG f a = a g := by
  classical
  unfold pickG; rw [sum_eq_single g (fun h' _ hn => if_neg fun e => hn (firstBest_unique e h)) fun h => absurd (mem_univ _) h, if_pos h]

lemma measurable_firstBest (g : Fin n) : MeasurableSet {f : Fin n → ℝ | FirstBest f g} := by
  have : {f : Fin n → ℝ | FirstBest f g} = (⋂ h : Fin n, {f : Fin n → ℝ | f h ≤ f g}) ∩ ⋂ h : Fin n, ⋂ (_ : h < g), {f : Fin n → ℝ | f h < f g} := by ext f; simp [FirstBest]
  rw [this]
  exact (MeasurableSet.iInter fun h => measurableSet_le (f := fun f : Fin n → ℝ => f h) (g := fun f : Fin n → ℝ => f g) (measurable_pi_apply h) (measurable_pi_apply g)).inter
    (MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ => measurableSet_lt (f := fun f : Fin n → ℝ => f h) (g := fun f : Fin n → ℝ => f g) (measurable_pi_apply h) (measurable_pi_apply g))

/-! ### Moments -/

lemma normal_int (p : Fin n × I) : Integrable (fun ω => ω p) (normals (Fin n × I)) := integrable_comp_eval (μ := fun _ : Fin n × I => gaussianReal 0 1) (f := id) ((memLp_id_gaussianReal 1).integrable le_rfl)

lemma normal_sq_int (p : Fin n × I) : Integrable (fun ω => ω p ^ 2) (normals (Fin n × I)) := integrable_comp_eval (μ := fun _ : Fin n × I => gaussianReal 0 1) (f := fun x => x ^ 2) (memLp_id_gaussianReal 2).integrable_sq

lemma normal_mean (p : Fin n × I) : ∫ ω, ω p ∂(normals (Fin n × I)) = 0 := by
  rw [integral_comp_eval (μ := fun _ : Fin n × I => gaussianReal 0 1) (f := fun x => x) (by fun_prop)]; exact integral_id_gaussianReal

lemma normal_sq_mean (p : Fin n × I) : ∫ ω, ω p ^ 2 ∂(normals (Fin n × I)) = 1 := by
  rw [integral_comp_eval (μ := fun _ : Fin n × I => gaussianReal 0 1) (f := fun x => x ^ 2) (by fun_prop)]
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  have : (gaussianReal 0 1)[id] = 0 := integral_id_gaussianReal
  rw [this] at h
  simpa using h.symm

lemma int_line {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Ω → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) (a b c : ℝ) : ∫ ω, (a * F ω + b * G ω + c) ∂μ = a * ∫ ω, F ω ∂μ + b * ∫ ω, G ω ∂μ + c := by
  have h1 : Integrable (fun ω => a * F ω) μ := hF.const_mul a
  have h2 : Integrable (fun ω => b * G ω) μ := hG.const_mul b
  have h3 : Integrable (fun ω => a * F ω + b * G ω) μ := h1.add h2
  rw [integral_add h3 (integrable_const c), integral_add h1 h2, integral_const_mul, integral_const_mul]; simp

lemma int_lines {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : I → Ω → ℝ} (hF : ∀ i, Integrable (F i) μ) (hG : ∀ i, Integrable (G i) μ) (c : ℝ) (κ l : I → ℝ) :
    ∫ ω, (c + ∑ i, (κ i * F i ω + l i * G i ω)) ∂μ = c + ∑ i, (κ i * ∫ ω, F i ω ∂μ + l i * ∫ ω, G i ω ∂μ) := by
  have h : ∀ i, Integrable (fun ω => κ i * F i ω + l i * G i ω) μ := fun i => ((hF i).const_mul _).add ((hG i).const_mul _)
  rw [integral_add (integrable_const c) (integrable_finsetSum _ fun i _ => h i), integral_finsetSum _ fun i _ => h i]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by simpa using int_line (hF i) (hG i) (κ i) (l i) 0

/-- The choice does not depend on the value: the mean of the picked value is the common mean. -/
lemma pick_mean [NeZero n] {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → A} {W : Ω → B} (ind : IndepFun U W μ) (mU : Measurable U) (mW : Measurable W)
    (f : Fin n → A → ℝ) (mf : ∀ g, Measurable (f g)) (a : Fin n → B → ℝ) (ma : ∀ g, Measurable (a g)) (ia : ∀ g, Integrable (fun ω => a g (W ω)) μ) {s : ℝ} (hs : ∀ g, ∫ ω, a g (W ω) ∂μ = s) :
    Integrable (fun ω => pickG (fun g => f g (U ω)) fun g => a g (W ω)) μ ∧ ∫ ω, pickG (fun g => f g (U ω)) (fun g => a g (W ω)) ∂μ = s := by
  classical
  let E : Fin n → A → ℝ := fun g u => if FirstBest (fun g => f g u) g then 1 else 0
  have mE : ∀ g, Measurable (E g) := fun g => Measurable.ite ((measurable_firstBest g).preimage (measurable_pi_iff.2 mf)) measurable_const measurable_const
  have e : ∀ ω, pickG (fun g => f g (U ω)) (fun g => a g (W ω)) = ∑ g, E g (U ω) * a g (W ω) := fun ω => sum_congr rfl fun g _ => by simp only [E]; split_ifs <;> simp
  have bd : ∀ g u, ‖E g u‖ ≤ 1 := fun g u => by simp only [E]; split_ifs <;> simp
  have iE : ∀ g, Integrable (fun ω => E g (U ω)) μ := fun g => Integrable.of_bound ((mE g).comp mU).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => bd g _)
  have iP : ∀ g, Integrable (fun ω => E g (U ω) * a g (W ω)) μ := fun g => (ia g).bdd_mul ((mE g).comp mU).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => bd g _)
  simp only [e]
  refine ⟨integrable_finsetSum _ fun g _ => iP g, ?_⟩
  rw [integral_finsetSum _ fun g _ => iP g]
  have : ∀ g, ∫ ω, E g (U ω) * a g (W ω) ∂μ = (∫ ω, E g (U ω) ∂μ) * s := fun g => by
    rw [← hs g]
    exact (ind.comp (mE g) (ma g)).integral_fun_mul_eq_mul_integral ((mE g).comp mU).aestronglyMeasurable ((ma g).comp mW).aestronglyMeasurable
  simp only [this]
  rw [← sum_mul, ← integral_finsetSum _ fun g _ => iE g]
  have one : ∀ ω, ∑ g, E g (U ω) = 1 := fun ω => by
    obtain ⟨g, hg⟩ := firstBest_exists fun g => f g (U ω)
    have := pick_eq (a := fun _ => (1:ℝ)) hg
    simpa [pickG, E] using this
  simp [one]

/-! ### Blends against single groups -/

lemma blendAt_group (ω : Fin n × I → ℝ) (g : Fin n) (i : I) : blendAt ω (Pi.single g 1) i = ω (g, i) := by
  classical
  unfold blendAt; rw [sum_eq_single g (fun h _ hn => by simp [hn]) fun h => absurd (mem_univ _) h]; simp

/-- Independent blocks of the normal numbers. -/
lemma blocks_indep [DecidableEq I] (T : Finset I) : IndepFun (fun (ω : Fin n × I → ℝ) (p : ((univ : Finset (Fin n)) ×ˢ T : Finset (Fin n × I))) => ω p) (fun ω (p : ((univ : Finset (Fin n)) ×ˢ Tᶜ : Finset (Fin n × I))) => ω p) (normals (Fin n × I)) :=
  (normals_indep (Fin n × I)).indepFun_finset _ _ (disjoint_product.2 (Or.inr disjoint_compl_right)) fun p => measurable_pi_apply p

/-- **Unequal directions, blends.** The best blend beats the best group by at most a random number whose mean is `∑ (|κ| + l² / (4 |κ|))` over the directions with `κ < 0`. This does not depend on the number of groups. -/
theorem unequal_blend [NeZero n] (c : ℝ) (κ l : I → ℝ) :
    ∃ Y : (Fin n × I → ℝ) → ℝ, Integrable Y (normals (Fin n × I)) ∧ (∀ ω v, IsBlend v → ∃ g, quadWin c κ l (blendAt ω v) ≤ quadWin c κ l (fun i => ω (g, i)) + Y ω) ∧
      ∫ ω, Y ω ∂(normals (Fin n × I)) = ∑ i ∈ univ.filter (fun i => κ i < 0), (|κ i| + l i ^ 2 / (4 * |κ i|)) := by
  classical
  let T : Finset I := univ.filter fun i => ¬ κ i < 0
  have Tc : Tᶜ = univ.filter fun i => κ i < 0 := by ext i; simp [T]
  -- the convex part of the win, and the squares that are lost
  let F : (I → ℝ) → ℝ := fun z => c + ∑ i ∈ T, (κ i * z i ^ 2 + l i * z i) + ∑ i ∈ Tᶜ, l i ^ 2 / (4 * |κ i|)
  let L : (I → ℝ) → ℝ := fun z => ∑ i ∈ Tᶜ, |κ i| * (z i - l i / (2 * |κ i|)) ^ 2
  have split : ∀ z, quadWin c κ l z = F z - L z := fun z => by
    have : ∑ i ∈ Tᶜ, (κ i * z i ^ 2 + l i * z i) = ∑ i ∈ Tᶜ, l i ^ 2 / (4 * |κ i|) - L z := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun i hi => ?_
      have hk : κ i < 0 := by rw [Tc] at hi; exact (mem_filter.1 hi).2
      rw [abs_of_neg hk]; have : κ i ≠ 0 := hk.ne; field_simp; ring
    simp only [quadWin, F, ← sum_add_sum_compl T, this]; ring
  have L0 : ∀ z, 0 ≤ L z := fun z => sum_nonneg fun i _ => by positivity
  have conv : ∀ (ω : Fin n × I → ℝ) v, IsBlend v → F (blendAt ω v) ≤ ∑ g, v g * F (fun i => ω (g, i)) := fun ω v hv => by
    have one : ∀ i ∈ T, κ i * blendAt ω v i ^ 2 + l i * blendAt ω v i ≤ ∑ g, v g * (κ i * ω (g, i) ^ 2 + l i * ω (g, i)) := fun i hi => by
      have k0 : 0 ≤ κ i := not_lt.1 (mem_filter.1 hi).2
      have cs : blendAt ω v i ^ 2 ≤ ∑ g, v g * ω (g, i) ^ 2 := by
        have : 0 ≤ ∑ g, v g * (ω (g, i) - blendAt ω v i) ^ 2 := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sq_nonneg _)
        have e : ∑ g, v g * (ω (g, i) - blendAt ω v i) ^ 2 = ∑ g, v g * ω (g, i) ^ 2 - 2 * blendAt ω v i * (∑ g, v g * ω (g, i)) + blendAt ω v i ^ 2 * ∑ g, v g := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
        have d : ∑ g, v g * ω (g, i) = blendAt ω v i := rfl
        rw [e, d, hv.2] at this; linarith
      have e : ∑ g, v g * (κ i * ω (g, i) ^ 2 + l i * ω (g, i)) = κ i * ∑ g, v g * ω (g, i) ^ 2 + l i * blendAt ω v i := by
        simp only [blendAt, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
      rw [e]; have := mul_le_mul_of_nonneg_left cs k0; linarith
    have e : ∑ g, v g * F (fun i => ω (g, i)) = c + ∑ i ∈ T, (∑ g, v g * (κ i * ω (g, i) ^ 2 + l i * ω (g, i))) + ∑ i ∈ Tᶜ, l i ^ 2 / (4 * |κ i|) := by
      simp only [F, mul_add, sum_add_distrib, ← sum_mul, hv.2, one_mul]
      congr 2; rw [← sum_add_distrib]; simp only [mul_sum, ← sum_add_distrib]; exact sum_comm
    rw [e]; have := sum_le_sum one; simp only [F]; linarith
  -- the choice looks only at the convex part
  let a : Fin n → (((univ : Finset (Fin n)) ×ˢ Tᶜ : Finset (Fin n × I)) → ℝ) → ℝ := fun g w => ∑ i ∈ Tᶜ.attach, |κ i.1| * (w ⟨(g, i.1), mem_product.2 ⟨mem_univ _, i.2⟩⟩ - l i.1 / (2 * |κ i.1|)) ^ 2
  let f : Fin n → (((univ : Finset (Fin n)) ×ˢ T : Finset (Fin n × I)) → ℝ) → ℝ := fun g w => c + ∑ i ∈ T.attach, (κ i.1 * w ⟨(g, i.1), mem_product.2 ⟨mem_univ _, i.2⟩⟩ ^ 2 + l i.1 * w ⟨(g, i.1), mem_product.2 ⟨mem_univ _, i.2⟩⟩) + ∑ i ∈ Tᶜ, l i ^ 2 / (4 * |κ i|)
  have fe : ∀ g (ω : Fin n × I → ℝ), f g (fun p => ω p) = F fun i => ω (g, i) := fun g ω => by
    simp only [f, F]; congr 2; exact sum_attach T fun i => κ i * ω (g, i) ^ 2 + l i * ω (g, i)
  have ae : ∀ g (ω : Fin n × I → ℝ), a g (fun p => ω p) = L fun i => ω (g, i) := fun g ω => sum_attach Tᶜ fun i => |κ i| * (ω (g, i) - l i / (2 * |κ i|)) ^ 2
  have ex : ∀ (g : Fin n) i (ω : Fin n × I → ℝ), |κ i| * (ω (g, i) - l i / (2 * |κ i|)) ^ 2 = |κ i| * ω (g, i) ^ 2 - |κ i| * (2 * (l i / (2 * |κ i|))) * ω (g, i) + |κ i| * (l i / (2 * |κ i|)) ^ 2 := fun g i ω => by ring
  have i1 : ∀ (g : Fin n) i, Integrable (fun ω : Fin n × I → ℝ => |κ i| * (ω (g, i) - l i / (2 * |κ i|)) ^ 2) (normals (Fin n × I)) := fun g i => by
    simp only [ex]; exact (((normal_sq_int _).const_mul _).sub ((normal_int _).const_mul _)).add (integrable_const _)
  obtain ⟨iY, mY⟩ := pick_mean (n := n) (blocks_indep (n := n) T) (by fun_prop) (by fun_prop) f (fun g => by simp only [f]; fun_prop) a (fun g => by simp only [a]; fun_prop)
    (fun g => by simp only [ae, L]; exact integrable_finsetSum _ fun i _ => i1 g i) (s := ∑ i ∈ univ.filter (fun i => κ i < 0), (|κ i| + l i ^ 2 / (4 * |κ i|))) fun g => by
      simp only [ae, L]
      rw [integral_finsetSum _ fun i _ => i1 g i, Tc]
      refine sum_congr rfl fun i hi => ?_
      have hk : |κ i| ≠ 0 := abs_ne_zero.2 (mem_filter.1 hi).2.ne
      have q := int_line (normal_sq_int (g, i)) (normal_int (g, i)) |κ i| (-(|κ i| * (2 * (l i / (2 * |κ i|))))) (|κ i| * (l i / (2 * |κ i|)) ^ 2)
      rw [normal_sq_mean, normal_mean] at q
      calc _ = ∫ ω : Fin n × I → ℝ, (|κ i| * ω (g, i) ^ 2 + -(|κ i| * (2 * (l i / (2 * |κ i|)))) * ω (g, i) + |κ i| * (l i / (2 * |κ i|)) ^ 2) ∂(normals (Fin n × I)) := by congr 1; funext ω; ring
        _ = _ := by rw [q]; field_simp; ring
  refine ⟨_, iY, fun ω v hv => ?_, mY⟩
  obtain ⟨g, hg⟩ := firstBest_exists fun g => f g fun p => ω p
  refine ⟨g, ?_⟩
  rw [pick_eq hg, ae, split, split]
  have : ∑ h, v h * F (fun i => ω (h, i)) ≤ F fun i => ω (g, i) := by
    calc _ ≤ ∑ h, v h * F (fun i => ω (g, i)) := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by rw [← fe, ← fe]; exact hg.1 h) (hv.1 h)
      _ = _ := by rw [← sum_mul, hv.2, one_mul]
  have := conv ω v hv; have := L0 (blendAt ω v)
  linarith

/-! ### The gain of the search -/

/-- Changing all signs keeps the law. -/
lemma normals_neg (ι : Type*) [Fintype ι] : (normals ι).map (fun ω i => -ω i) = normals ι := by
  have h : ∀ _ : ι, AEMeasurable (fun x : ℝ => -x) (gaussianReal 0 1) := fun _ => by fun_prop
  have := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) h
  rw [normals, this]; congr 1; funext i
  rw [gaussianReal_map_neg]; simp

/-- **Unequal directions, the search.** Take the group with the largest square in one direction `j`. Its mean win is that of a fixed group plus `κ_j (θ - 1)`, where `θ` is the mean of the largest of `n` squares. -/
theorem unequal_search [NeZero n] [DecidableEq I] (c : ℝ) (κ l : I → ℝ) (j : I) :
    ∃ W : (Fin n × I → ℝ) → ℝ, Integrable W (normals (Fin n × I)) ∧ (∀ ω, ∃ g, W ω = quadWin c κ l fun i => ω (g, i)) ∧
      ∀ g₀ : Fin n, ∫ ω, W ω ∂(normals (Fin n × I)) - ∫ ω, quadWin c κ l (fun i => ω (g₀, i)) ∂(normals (Fin n × I)) =
        κ j * (∫ ω, (univ.sup' ⟨0, mem_univ _⟩ fun g : Fin n => ω (g, j) ^ 2) ∂(normals (Fin n × I)) - 1) := by
  classical
  let μ := normals (Fin n × I)
  let sq : (Fin n × I → ℝ) → Fin n → ℝ := fun ω g => ω (g, j) ^ 2
  let P : (Fin n → (Fin n × I → ℝ) → ℝ) → (Fin n × I → ℝ) → ℝ := fun a ω => pickG (sq ω) fun g => a g ω
  have mS : ∀ g : Fin n, Measurable fun ω : Fin n × I → ℝ => if FirstBest (sq ω) g then (1:ℝ) else 0 := fun g =>
    Measurable.ite ((measurable_firstBest g).preimage (by simp only [sq]; fun_prop)) measurable_const measurable_const
  have Pe : ∀ a ω, P a ω = ∑ g, (if FirstBest (sq ω) g then (1:ℝ) else 0) * a g ω := fun a ω => sum_congr rfl fun g _ => by split_ifs <;> simp
  have Pi' : ∀ a : Fin n → (Fin n × I → ℝ) → ℝ, (∀ g, Integrable (a g) μ) → Integrable (P a) μ := fun a ha => by
    rw [show P a = fun ω => ∑ g, (if FirstBest (sq ω) g then (1:ℝ) else 0) * a g ω from funext (Pe a)]
    exact integrable_finsetSum _ fun g _ => (ha g).bdd_mul (mS g).aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun ω => by split_ifs <;> simp)
  -- other directions keep their mean
  have other : ∀ i, i ≠ j → ∀ φ : ℝ → ℝ, Measurable φ → (∀ g : Fin n, Integrable (fun ω : Fin n × I → ℝ => φ (ω (g, i))) μ) → ∀ s, (∀ g : Fin n, ∫ ω, φ (ω (g, i)) ∂μ = s) → ∫ ω, P (fun g ω => φ (ω (g, i))) ω ∂μ = s := fun i hi φ mφ iφ s hs =>
    (pick_mean (n := n) (blocks_indep (n := n) {j}) (by fun_prop) (by fun_prop) (fun g w => w ⟨(g, j), by simp⟩ ^ 2) (fun g => by fun_prop) (fun g w => φ (w ⟨(g, i), by simp [hi]⟩)) (fun g => mφ.comp (measurable_pi_apply _)) iφ hs).2
  -- the sign in direction `j` is symmetric
  have sym : ∫ ω, P (fun g ω => ω (g, j)) ω ∂μ = 0 := by
    have mp : MeasurePreserving (fun (ω : Fin n × I → ℝ) p => -ω p) μ μ := ⟨by fun_prop, normals_neg _⟩
    have aem : AEStronglyMeasurable (P fun g ω => ω (g, j)) μ := (Pi' _ fun g => normal_int _).1
    have h := integral_map (μ := μ) mp.measurable.aemeasurable (f := P fun g ω => ω (g, j)) (by rw [mp.map_eq]; exact aem)
    rw [mp.map_eq] at h
    have : ∀ ω, P (fun g ω => ω (g, j)) (fun p => -ω p) = -P (fun g ω => ω (g, j)) ω := fun ω => by
      have : sq (fun p => -ω p) = sq ω := by funext g; simp [sq]
      simp only [P, this, pickG, ← sum_neg_distrib]; exact sum_congr rfl fun g _ => by split_ifs <;> simp
    simp only [this] at h; rw [integral_neg] at h; linarith
  have top : ∀ ω, P (fun g ω => ω (g, j) ^ 2) ω = univ.sup' ⟨0, mem_univ _⟩ fun g : Fin n => ω (g, j) ^ 2 := fun ω => by
    obtain ⟨g, hg⟩ := firstBest_exists (sq ω)
    have e : P (fun g ω => ω (g, j) ^ 2) ω = ω (g, j) ^ 2 := pick_eq hg
    rw [e]; exact le_antisymm (le_sup' (fun g : Fin n => ω (g, j) ^ 2) (mem_univ g)) (sup'_le _ _ fun h _ => hg.1 h)
  have qi : ∀ g : Fin n, Integrable (fun ω : Fin n × I → ℝ => quadWin c κ l fun i => ω (g, i)) μ := fun g => by
    unfold quadWin; exact (integrable_const _).add (integrable_finsetSum _ fun i _ => ((normal_sq_int _).const_mul _).add ((normal_int _).const_mul _))
  refine ⟨P fun g ω => quadWin c κ l fun i => ω (g, i), Pi' _ qi, fun ω => ?_, fun g₀ => ?_⟩
  · obtain ⟨g, hg⟩ := firstBest_exists (sq ω); exact ⟨g, pick_eq hg⟩
  have lin : ∀ ω, P (fun g ω => quadWin c κ l fun i => ω (g, i)) ω = c + ∑ i, (κ i * P (fun g ω => ω (g, i) ^ 2) ω + l i * P (fun g ω => ω (g, i)) ω) := fun ω => by
    obtain ⟨g, hg⟩ := firstBest_exists (sq ω)
    have e : ∀ a : Fin n → (Fin n × I → ℝ) → ℝ, P a ω = a g ω := fun a => pick_eq hg
    simp only [e]; rfl
  have i2 : ∀ i, Integrable (P fun g ω => ω (g, i) ^ 2) μ := fun i => Pi' _ fun g => normal_sq_int _
  have i1 : ∀ i, Integrable (P fun g ω => ω (g, i)) μ := fun i => Pi' _ fun g => normal_int _
  have e1 : ∫ ω, P (fun g ω => quadWin c κ l fun i => ω (g, i)) ω ∂μ = c + ∑ i, (κ i * ∫ ω, P (fun g ω => ω (g, i) ^ 2) ω ∂μ + l i * ∫ ω, P (fun g ω => ω (g, i)) ω ∂μ) := by
    simp only [lin]; exact int_lines i2 i1 c κ l
  have e2 : ∫ ω, quadWin c κ l (fun i => ω (g₀, i)) ∂μ = c + ∑ i, κ i := by
    have := int_lines (fun i => normal_sq_int (g₀, i)) (fun i => normal_int (g₀, i)) c κ l
    simp only [normal_sq_mean, normal_mean, mul_one, mul_zero, add_zero] at this
    exact this
  change ∫ ω, P (fun g ω => quadWin c κ l fun i => ω (g, i)) ω ∂μ - ∫ ω, quadWin c κ l (fun i => ω (g₀, i)) ∂μ = _
  rw [e1, e2, add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single j (fun i _ hi => ?_) fun h => absurd (mem_univ _) h]
  · rw [sym]; simp only [top]; ring
  · rw [other i hi (fun x => x ^ 2) (by fun_prop) (fun g => normal_sq_int _) 1 fun g => normal_sq_mean _, other i hi (fun x => x) measurable_id (fun g => normal_int _) 0 fun g => normal_mean _]; ring

end BlendAudit
