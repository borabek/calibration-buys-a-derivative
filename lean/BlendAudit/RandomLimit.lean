import BlendAudit.LimitValue

/-!
# The limit of the best win in the random model

There are `n` groups. Group `g` has two independent vectors with independent normal coordinates, the first with variance `r / m` and the second with variance `1 / m`, in `m` coordinates. The win of a blend `v` is `|∑ v_g a_g|² - |∑ v_g b_g|²`.
If `m / log n → l`, the best win of the blends of at most `k` groups tends in probability to `limitWin r l k`, the best win of all blends to `limitAll r l`, and the least number of groups for a share of the best win to `limitFewest r l η`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Topology Set
open scoped RealInnerProductSpace ENNReal

namespace BlendAudit

variable {n m : ℕ}

/-- The win of a blend in the random model. The vectors are `a_g = √(r/m) x(g, ·)` and `b_g = y(g, ·) / √m`. -/
noncomputable def modelWin (r : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) (v : Fin n → ℝ) : ℝ :=
  r * ((∑ l, (∑ g, v g * x (.inl g, l)) ^ 2) / m) - (∑ l, (∑ g, v g * x (.inr g, l)) ^ 2) / m

/-- The best win of the blends of at most `k` groups. -/
noncomputable def bestFew (r : ℝ) (k : ℕ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : ℝ := sSup (modelWin r x '' fewBlends (Fin n) k)

/-- The best win of all blends. -/
noncomputable def bestAll (r : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : ℝ := sSup (modelWin r x '' stdSimplex ℝ (Fin n))

/-- The least number of groups whose best blend reaches the share `1 - η` of the best win. -/
noncomputable def fewest (r η : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : ℕ := sInf {k | 1 ≤ k ∧ (1 - η) * bestAll r x ≤ bestFew r k x}

lemma gram_quad {ι : Type*} [Fintype ι] (x : ι × Fin m → ℝ) (v : ι → ℝ) : v ⬝ᵥ empCov (m := m) x *ᵥ v = (∑ l, (∑ g, v g * x (g, l)) ^ 2) / m := by
  have : ∀ l, (∑ g, v g * x (g, l)) ^ 2 = ∑ g, ∑ h, v g * (x (g, l) * x (h, l) * v h) := fun l => by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  simp only [this, dotProduct, mulVec, empCov, of_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

lemma modelWin_eq (r : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) (v : Fin n → ℝ) : modelWin r x v = pairWin r (unjoin (empCov (m := m) x)) v := by
  have e1 : (unjoin (empCov (m := m) x)).1 = empCov (m := m) fun z : Fin n × Fin m => x (.inl z.1, z.2) := rfl
  have e2 : (unjoin (empCov (m := m) x)).2 = empCov (m := m) fun z : Fin n × Fin m => x (.inr z.1, z.2) := rfl
  rw [pairWin_eq, e1, e2, gram_quad, gram_quad]; rfl

lemma split_tuple {k : ℕ} (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) (a : Fin k → Fin n) :
    unjoin (tupleGram (dbl a) x) = ((unjoin (empCov (m := m) x)).1.submatrix a a, (unjoin (empCov (m := m) x)).2.submatrix a a) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> rfl

/-- A blend on a tuple. -/
lemma modelWin_tuple {k : ℕ} (r : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) (a : Fin k → Fin n) (t : Fin k → ℝ) :
    modelWin r x (fun g => ∑ i, if a i = g then t i else 0) = pairWin r (unjoin (tupleGram (dbl a) x)) t := by
  rw [modelWin_eq, split_tuple]
  generalize unjoin (empCov (m := m) x) = p
  have a1 := quad_tuple a p.1 t
  have a2 := quad_tuple a p.2 t
  have b1 := pairWin_eq r p (fun g => ∑ i, if a i = g then t i else 0)
  have b2 := pairWin_eq r (p.1.submatrix a a, p.2.submatrix a a) t
  rw [b1, b2, a1, a2]

lemma modelWin_cont (r : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : Continuous (modelWin r x) := by
  have : modelWin r x = fun v => pairWin r (unjoin (empCov (m := m) x)) v := funext (modelWin_eq r x)
  rw [this]; exact pairWin_right r _

lemma all_bdd (r : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : BddAbove (modelWin r x '' stdSimplex ℝ (Fin n)) := ((isCompact_stdSimplex ℝ _).image (modelWin_cont r x)).bddAbove

lemma few_sub (k : ℕ) : fewBlends (Fin n) k ⊆ stdSimplex ℝ (Fin n) := fun _ h => h.1

lemma few_bdd (r : ℝ) (k : ℕ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : BddAbove (modelWin r x '' fewBlends (Fin n) k) := (all_bdd r x).mono (image_mono (few_sub k))

lemma few_ne (n0 : 0 < n) {k : ℕ} (k0 : 0 < k) : (fewBlends (Fin n) k).Nonempty :=
  ⟨_, few_mono k0 (tuple_blend (fun _ : Fin 1 => (⟨0, n0⟩ : Fin n)) (single_mem_stdSimplex ℝ 0))⟩

lemma few_le_all (n0 : 0 < n) (r : ℝ) {k : ℕ} (k0 : 0 < k) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : bestFew r k x ≤ bestAll r x :=
  csSup_le_csSup (all_bdd r x) ((few_ne n0 k0).image _) (image_mono (few_sub k))

/-! ### Events that become certain -/

/-- An event whose probability tends to one. -/
def Likely (m : ℕ → ℕ) (E : ∀ n, Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (m n)))) : Prop := Tendsto (fun n => model (Fin n ⊕ Fin n) (m n) (E n)ᶜ) atTop (𝓝 0)

variable {μ : ℕ → ℕ} {E F : ∀ n, Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (μ n)))}

lemma Likely.mono (h : Likely μ E) (i : ∀ᶠ n in atTop, E n ⊆ F n) : Likely μ F :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => bot_le) (i.mono fun _ h => measure_mono (compl_subset_compl.2 h))

lemma Likely.inter (h : Likely μ E) (h' : Likely μ F) : Likely μ fun n => E n ∩ F n := by
  have := Tendsto.add h h'; rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le) fun n => ?_
  simp only [compl_inter]; exact measure_union_le _ _

lemma likely_forall {β : Type*} (s : Finset β) {G : β → ∀ n, Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (μ n)))} (h : ∀ b ∈ s, Likely μ (G b)) : Likely μ fun n => {x | ∀ b ∈ s, x ∈ G b n} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Likely]
  | insert b s hb ih =>
    refine ((h b (Finset.mem_insert_self _ _)).inter (ih fun c hc => h c (Finset.mem_insert_of_mem hc))).mono (.of_forall fun n x hx => ?_)
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hx.1
    · exact hx.2 c hc

lemma likely_of_one (mE : ∀ n, MeasurableSet (E n)) (h : Tendsto (fun n => (model (Fin n ⊕ Fin n) (μ n) (E n)).toReal) atTop (𝓝 1)) : Likely μ E := by
  have t : Tendsto (fun n => ENNReal.ofReal (1 - (model (Fin n ⊕ Fin n) (μ n) (E n)).toReal)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h.const_sub 1); simpa using this
  refine t.congr fun n => ?_
  rw [prob_compl_eq_one_sub (mE n), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Strictly admissible pairs come close to the best win. -/
lemma strict_pair {l : ℝ} (l0 : 0 < l) (r : ℝ) {k : ℕ} (k0 : 0 < k) {ε : ℝ} (ε0 : 0 < ε) : ∃ q : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ, q.1.PosDef ∧ q.2.PosDef ∧
    (∀ T : Finset (Fin k), T.Nonempty → l * (defect (· ∈ T) q.1 + defect (· ∈ T) q.2) / 2 < T.card) ∧ ∃ v ∈ stdSimplex ℝ (Fin k), limitWin r l k - ε < pairWin r q v := by
  obtain ⟨_, ⟨⟨p, v⟩, ⟨hp, hv⟩, rfl⟩, big⟩ := exists_lt_of_lt_csSup (limit_nonempty r l0 k0) (show limitWin r l k - ε < limitWin r l k by linarith)
  simp only at big
  let q : ℝ → Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ := fun s => ((1 - s) • p.1 + s • 1, (1 - s) • p.2 + s • 1)
  have q0 : q 0 = p := by simp only [q, sub_zero, one_smul, zero_smul, add_zero]
  have cq1 : Continuous q := by simp only [q]; fun_prop
  have cq : Continuous fun s => pairWin r (q s) v := (pairWin_left r v).comp cq1
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), limitWin r l k - ε < pairWin r (q s) v := by
    refine nhdsWithin_le_nhds ((cq.tendsto 0).eventually_const_lt ?_)
    rw [q0]; exact big
  obtain ⟨s, hs, s0, s1⟩ := (near.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have pos : ∀ {A : Matrix (Fin k) (Fin k) ℝ}, A.PosDef → ((1 - s) • A + s • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := fun h => (h.smul (by linarith)).add (PosDef.one.smul s0)
  refine ⟨q s, pos hp.1, pos hp.2.1, fun T hT => ?_, v, hv, hs⟩
  have c0 : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  have d1 := defect_mix (T := (· ∈ T)) hp.1 s0.le s1.le
  have d2 := defect_mix (T := (· ∈ T)) hp.2.1 s0.le s1.le
  have d3 := mul_le_mul_of_nonneg_left (hp.2.2 T) (sub_nonneg.2 s1.le)
  have d4 : defect (· ∈ T) (q s).1 + defect (· ∈ T) (q s).2 ≤ (1 - s) * (2 * T.card / l) := by simp only [q]; linarith
  have d5 := mul_le_mul_of_nonneg_left d4 l0.le
  have e : l * ((1 - s) * (2 * T.card / l)) = (1 - s) * (2 * T.card) := by field_simp
  rw [e] at d5
  nlinarith [mul_pos s0 c0]

/-! ### The best win of few groups -/

variable {l : ℝ} (l0 : 0 < l) (lim : Tendsto (fun n : ℕ => (μ n : ℝ) / Real.log n) atTop (𝓝 l))
include l0 lim

lemma few_upper (r : ℝ) {k : ℕ} (k0 : 0 < k) {ε : ℝ} (ε0 : 0 < ε) : Likely μ fun _ => {x | bestFew r k x ≤ limitWin r l k + ε} := by
  let O : Set (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) := {p | ∀ v ∈ stdSimplex ℝ (Fin k), pairWin r p v < limitWin r l k + ε}
  have oO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]; intro p hp
    exact (isCompact_stdSimplex ℝ (Fin k)).eventually_forall_of_forall_eventually fun v hv => ((pairWin_cont r).continuousAt (x := (p, v))).eventually_lt continuousAt_const (hp v hv)
  have sub : admissible (Fin k) l ⊆ O := fun p hp v hv => (le_limit hp hv).trans_lt (by linarith)
  have h := no_outside l0 lim oO sub
  refine Likely.mono (E := fun n => {x | ∃ a : Fin k → Fin n, Function.Injective a ∧ unjoin (tupleGram (dbl a) x) ∉ O}ᶜ) (by simpa only [Likely, compl_compl] using h) ?_
  filter_upwards [eventually_ge_atTop k] with n hn x hx
  change bestFew r k x ≤ _
  unfold bestFew
  refine csSup_le ((few_ne (k0.trans_le hn) k0).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha, t, ht, rfl⟩ := blend_tuple (by simpa using hn) hv
  rw [modelWin_tuple]
  have : unjoin (tupleGram (dbl a) x) ∈ O := by by_contra h'; exact hx ⟨a, ha, h'⟩
  exact (this t ht).le

/-- An open set of pairs around a cheap pair is reached by some tuple. -/
lemma pair_occurs {k : ℕ} (k0 : 0 < k) {q : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ} (p1 : q.1.PosDef) (p2 : q.2.PosDef)
    (cheap : ∀ T : Finset (Fin k), T.Nonempty → l * (defect (· ∈ T) q.1 + defect (· ∈ T) q.2) / 2 < T.card) {V : Set (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)} (oV : IsOpen V) (hq : q ∈ V) :
    Likely μ fun n => {x | ∃ a : Fin k → Fin n, unjoin (tupleGram (dbl a) x) ∈ V} := by
  have : Nonempty (Fin k) := ⟨⟨0, k0⟩⟩
  have oU : IsOpen (unjoin ⁻¹' V) := oV.preimage split_cont
  have mem : join q ∈ unjoin ⁻¹' V := by
    have : unjoin (join q) = q := rfl
    rw [mem_preimage, this]; exact hq
  have h := cheap_occurs l0 lim (join_pos p1 p2) (fun T hT => by rw [join_defect p1 p2]; exact cheap T hT) (oU.mem_nhds mem)
  have mE : ∀ n, MeasurableSet {x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (μ n)) | ∃ a : Fin k → Fin n, Function.Injective a ∧ tupleGram (dbl a) x ∈ unjoin ⁻¹' V} := fun n => by
    have : {x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (μ n)) | ∃ a : Fin k → Fin n, Function.Injective a ∧ tupleGram (dbl a) x ∈ unjoin ⁻¹' V} = ⋃ a : Fin k → Fin n, ⋃ _ : Function.Injective a, {x | tupleGram (dbl a) x ∈ unjoin ⁻¹' V} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [this]; exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => (gram_meas.comp (pull_meas _)) oU.measurableSet
  exact (likely_of_one mE h).mono (.of_forall fun n x ⟨a, _, hx⟩ => ⟨a, hx⟩)

lemma few_lower (r : ℝ) {k : ℕ} (k0 : 0 < k) {ε : ℝ} (ε0 : 0 < ε) : Likely μ fun _ => {x | limitWin r l k - ε ≤ bestFew r k x} := by
  obtain ⟨q, p1, p2, cheap, v, hv, hq⟩ := strict_pair l0 r k0 ε0
  have oV : IsOpen {p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ | limitWin r l k - ε < pairWin r p v} := isOpen_lt continuous_const (pairWin_left r v)
  refine (pair_occurs l0 lim k0 p1 p2 cheap oV hq).mono (.of_forall fun n x ⟨a, hx⟩ => ?_)
  have hx : limitWin r l k - ε < pairWin r (unjoin (tupleGram (dbl a) x)) v := hx
  rw [← modelWin_tuple] at hx
  exact hx.le.trans (le_csSup (few_bdd r k x) ⟨_, tuple_blend a hv, rfl⟩)

/-- **The best win of at most `k` groups** tends to its limit in probability. -/
theorem few_limit (r : ℝ) {k : ℕ} (k0 : 0 < k) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) {x | ε ≤ |bestFew r k x - limitWin r l k|}) atTop (𝓝 0) := by
  have h := ((few_upper l0 lim r k0 (half_pos ε0)).inter (few_lower l0 lim r k0 (half_pos ε0))).mono (F := fun n => {x | ε ≤ |bestFew r k x - limitWin r l k|}ᶜ) (.of_forall fun n x ⟨h1, h2⟩ => by
    simp only [mem_ofPred_eq] at h1 h2
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]; rw [abs_lt]; constructor <;> linarith)
  simpa only [Likely, compl_compl] using h

/-! ### The best win of all blends -/

lemma all_upper {r : ℝ} (r0 : 0 < r) {ε : ℝ} (ε0 : 0 < ε) : Likely μ fun _ => {x | bestAll r x ≤ limitAll r l + ε} := by
  let C := 2 * (2 / l + 1) + 1
  have C0 : 0 < C := by positivity
  let O : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) := {p | p.2 0 0 < C}
  have oO : IsOpen O := isOpen_lt (continuous_snd.matrix_elem 0 0) continuous_const
  have sub : admissible (Fin 1) l ⊆ O := fun p hp => by
    obtain ⟨a, b, c⟩ := admissible_diag hp 0
    have := excess_big b (by linarith [excess_nonneg a] : logExcess (p.2 0 0) ≤ 2 / l)
    change p.2 0 0 < C; simp only [C]; linarith
  have h1 : Likely μ fun n => {x | ∃ a : Fin 1 → Fin n, Function.Injective a ∧ unjoin (tupleGram (dbl a) x) ∉ O}ᶜ := by simpa only [Likely, compl_compl] using no_outside l0 lim oO sub
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * C / ε)
  have jr : (0:ℝ) < j := lt_trans (by positivity) hj
  have j0 : 0 < j := by exact_mod_cast jr
  have small : C / j ≤ ε / 2 := by rw [div_lt_iff₀ ε0] at hj; rw [div_le_iff₀ jr]; linarith
  refine (h1.inter (few_upper l0 lim r j0 (half_pos ε0))).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n n0 x ⟨hx, hf⟩
  have hf : bestFew r j x ≤ limitWin r l j + ε / 2 := hf
  have G := split_semi (gram_semi (m := μ n) x)
  have dB : ∀ g, (unjoin (empCov (m := μ n) x)).2 g g ≤ C := fun g => by
    by_contra h'
    refine hx ⟨fun _ => g, fun i j _ => Subsingleton.elim i j, fun h'' => h' ?_⟩
    exact le_of_lt (show (unjoin (tupleGram (dbl fun _ : Fin 1 => g) x)).2 0 0 < C from h'')
  change bestAll r x ≤ _
  unfold bestAll
  refine csSup_le ((simplex_ne n0).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, hu, le⟩ := few_enough (r • (unjoin (empCov (m := μ n) x)).1) (unjoin (empCov (m := μ n) x)).2 (G.1.smul r0.le) G.2 hv j0 dB
  have e : modelWin r x v ≤ modelWin r x u + C / j := by rw [modelWin_eq, modelWin_eq]; exact le
  have : modelWin r x u ≤ bestFew r j x := le_csSup (few_bdd r j x) ⟨u, hu, rfl⟩
  linarith [limit_le_all (r := r) r0 l0 j0]

lemma all_lower {r : ℝ} {ε : ℝ} (ε0 : 0 < ε) : Likely μ fun _ => {x | limitAll r l - ε ≤ bestAll r x} := by
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (show limitAll r l - ε / 2 < ⨆ k : ℕ, limitWin r l (k + 1) by change _ < limitAll r l; linarith)
  refine (few_lower l0 lim r k.succ_pos (half_pos ε0)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n n0 x hx
  have hx : limitWin r l (k + 1) - ε / 2 ≤ bestFew r (k + 1) x := hx
  have := few_le_all n0 r k.succ_pos x
  change limitAll r l - ε ≤ bestAll r x; linarith

/-- **The best win of all blends** tends to its limit in probability. -/
theorem all_limit {r : ℝ} (r0 : 0 < r) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) {x | ε ≤ |bestAll r x - limitAll r l|}) atTop (𝓝 0) := by
  have h := ((all_upper l0 lim r0 (half_pos ε0)).inter (all_lower l0 lim (r := r) (half_pos ε0))).mono (F := fun n => {x | ε ≤ |bestAll r x - limitAll r l|}ᶜ) (.of_forall fun n x ⟨h1, h2⟩ => by
    simp only [mem_ofPred_eq] at h1 h2
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]; rw [abs_lt]; constructor <;> linarith)
  simpa only [Likely, compl_compl] using h

/-! ### The least number of groups -/

/-- **The least number of groups for a share of the best win** is the one of the limit, with probability tending to one. -/
theorem fewest_limit {r η : ℝ} (r0 : 0 < r) (h0 : 0 < η) (h1 : η < 1) (ne : ∀ k, 1 ≤ k → limitWin r l k ≠ (1 - η) * limitAll r l) :
    Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) {x | fewest r η x ≠ limitFewest r l η}) atTop (𝓝 0) := by
  have pos := limitAll_pos (l := l) r0 l0
  have some : {k | 1 ≤ k ∧ (1 - η) * limitAll r l ≤ limitWin r l k}.Nonempty := by
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (show (1 - η) * limitAll r l < ⨆ k : ℕ, limitWin r l (k + 1) by change _ < limitAll r l; nlinarith)
    exact ⟨k + 1, by omega, hk.le⟩
  set N := limitFewest r l η with hN
  have mN : 1 ≤ N ∧ (1 - η) * limitAll r l ≤ limitWin r l N := Nat.sInf_mem some
  have below : ∀ k ∈ Finset.Ico 1 N, limitWin r l k < (1 - η) * limitAll r l := fun k hk => by
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 hk
    by_contra h; push Not at h
    exact Nat.notMem_of_lt_sInf b ⟨a, h⟩
  have E1 : Likely μ fun _ => {x | (1 - η) * bestAll r x ≤ bestFew r N x} := by
    have gap : 0 < limitWin r l N - (1 - η) * limitAll r l := by have := lt_of_le_of_ne mN.2 (ne N mN.1).symm; linarith
    refine ((all_upper l0 lim r0 (half_pos gap)).inter (few_lower l0 lim r mN.1 (half_pos gap))).mono (.of_forall fun n x ⟨a, b⟩ => ?_)
    simp only [mem_ofPred_eq] at a b ⊢
    have := mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1.le)
    nlinarith
  have E2 : Likely μ fun _ => {x | ∀ k ∈ Finset.Ico 1 N, bestFew r k x < (1 - η) * bestAll r x} := by
    refine likely_forall (Finset.Ico 1 N) (G := fun k _ => {x | bestFew r k x < (1 - η) * bestAll r x}) fun k hk => ?_
    have gap : 0 < (1 - η) * limitAll r l - limitWin r l k := by linarith [below k hk]
    have k1 := (Finset.mem_Ico.1 hk).1
    refine ((few_upper l0 lim r k1 (half_pos (half_pos gap))).inter (all_lower l0 lim (r := r) (half_pos gap))).mono (.of_forall fun n x ⟨a, b⟩ => ?_)
    simp only [mem_ofPred_eq] at a b ⊢
    have := mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1.le)
    nlinarith
  have h := (E1.inter E2).mono (F := fun n => {x | fewest r η x ≠ N}ᶜ) (.of_forall fun n x ⟨a, b⟩ => by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at a b ⊢
    refine le_antisymm (Nat.sInf_le ⟨mN.1, a⟩) (le_csInf ⟨N, mN.1, a⟩ fun k ⟨k1, hk⟩ => ?_)
    by_contra h'; push Not at h'
    exact absurd hk (not_le.2 (b k (Finset.mem_Ico.2 ⟨k1, h'⟩))))
  simpa only [Likely, compl_compl] using h

end BlendAudit
