import BlendAudit.AuditNumber

/-!
# Independent draws from finite laws

`mean p f` is the mean of `f` when coordinate `i` is drawn from the law `p i`, independently.
The inequality of McDiarmid is proved from Hoeffding's lemma.
-/

open Finset MeasureTheory ProbabilityTheory

namespace BlendAudit

section general
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- Mean over independent draws. -/
noncomputable def mean (p : I → V → ℝ) (f : (I → V) → ℝ) : ℝ := ∑ x, (∏ i, p i (x i)) * f x

open Classical in
/-- Probability over independent draws. -/
noncomputable def prob (p : I → V → ℝ) (E : (I → V) → Prop) : ℝ :=
  mean p fun x => if E x then 1 else 0

variable {p : I → V → ℝ}

lemma mean_prod (p φ : I → V → ℝ) :
    mean p (fun x => ∏ i, φ i (x i)) = ∏ i, ∑ v, p i v * φ i v := by
  rw [prod_univ_sum, Fintype.piFinset_univ, mean]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib]

lemma mean_const (hp : ∀ i, IsBlend (p i)) (c : ℝ) : mean p (fun _ => c) = c := by
  have h := mean_prod p fun _ _ => 1
  simp only [prod_const_one, mul_one, (hp _).2] at h
  rw [mean] at h ⊢
  simp only [mul_one] at h
  rw [← sum_mul, h, one_mul]

omit [DecidableEq I] in
lemma weight_nonneg (hp : ∀ i, IsBlend (p i)) (x : I → V) : 0 ≤ ∏ i, p i (x i) :=
  prod_nonneg fun i _ => (hp i).1 _

lemma mean_mono (hp : ∀ i, IsBlend (p i)) {f g : (I → V) → ℝ} (h : ∀ x, f x ≤ g x) :
    mean p f ≤ mean p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonneg hp x)

lemma mean_add (f g : (I → V) → ℝ) : mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_sub (f g : (I → V) → ℝ) : mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma mean_mul (c : ℝ) (f : (I → V) → ℝ) : mean p (fun x => c * f x) = c * mean p f := by
  rw [mean, mean, mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma mean_sum {J : Type*} (s : Finset J) (f : J → (I → V) → ℝ) :
    mean p (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, mean p (f j) := by
  simp only [mean, mul_sum]; exact sum_comm

lemma prob_mono (hp : ∀ i, IsBlend (p i)) {E E' : (I → V) → Prop} (h : ∀ x, E x → E' x) :
    prob p E ≤ prob p E' := by
  classical
  refine mean_mono hp fun x => ?_
  by_cases h1 : E x
  · simp [h1, h x h1]
  · simp only [h1, ite_false]; split_ifs <;> norm_num

lemma prob_or (hp : ∀ i, IsBlend (p i)) (E E' : (I → V) → Prop) :
    prob p (fun x => E x ∨ E' x) ≤ prob p E + prob p E' := by
  classical
  rw [prob, prob, prob, ← mean_add]
  refine mean_mono hp fun x => ?_
  by_cases h1 : E x <;> by_cases h2 : E' x <;> simp [h1, h2]

/-- Union bound. -/
lemma prob_exists (hp : ∀ i, IsBlend (p i)) {J : Type*} [Fintype J] (E : J → (I → V) → Prop) :
    prob p (fun x => ∃ j, E j x) ≤ ∑ j, prob p (E j) := by
  classical
  simp only [prob]
  rw [← mean_sum]
  refine mean_mono hp fun x => ?_
  have h0 : ∀ j ∈ univ, (0:ℝ) ≤ if E j x then 1 else 0 := fun j _ => by split_ifs <;> norm_num
  by_cases h : ∃ j, E j x
  · obtain ⟨j, hj⟩ := h
    rw [ite_eq_left ⟨j, hj⟩]
    have := single_le_sum h0 (mem_univ j)
    simpa [hj] using this
  · rw [ite_eq_right h]; exact sum_nonneg h0

lemma prob_not (hp : ∀ i, IsBlend (p i)) (E : (I → V) → Prop) :
    prob p (fun x => ¬ E x) = 1 - prob p E := by
  classical
  rw [eq_sub_iff_add_eq, prob, prob, ← mean_add]
  refine (congrArg (mean p) (funext fun x => ?_)).trans (mean_const hp 1)
  by_cases h : E x <;> simp [h]

end general

/-- Hoeffding's lemma for a finite law. -/
lemma hoeffding {V : Type*} [Fintype V] {q : V → ℝ} (hq : IsBlend q) (h : V → ℝ) (c : ℝ)
    (hc : ∀ u v, h u - h v ≤ c) (t : ℝ) :
    ∑ v, q v * Real.exp (t * h v) ≤ Real.exp (t * ∑ v, q v * h v + t ^ 2 * c ^ 2 / 8) := by
  let _ : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have := hq.2
    simp at this
  have hs : ∑ v, ENNReal.ofReal (q v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => hq.1 v, hq.2, ENNReal.ofReal_one]
  let P : PMF V := PMF.ofFintype (fun v => ENNReal.ofReal (q v)) hs
  have int : ∀ f : V → ℝ, ∫ v, f v ∂P.toMeasure = ∑ v, q v * f v := fun f => by
    rw [PMF.integral_eq_sum]
    exact sum_congr rfl fun v _ => by
      simp [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq.1 v)]
  obtain ⟨v₀, -, h0⟩ := exists_min_image univ h univ_nonempty
  have hc0 : 0 ≤ c := by have := hc v₀ v₀; linarith
  have sub := hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := h) (a := h v₀) (b := h v₀ + c)
    (measurable_of_finite h).aemeasurable
    (Filter.Eventually.of_forall fun v => ⟨h0 v (mem_univ v), by have := hc v v₀; linarith⟩)
  have m := sub.mgf_le t
  rw [mgf, int, int] at m
  have e : ∀ v, q v * Real.exp (t * (h v - ∑ v, q v * h v)) =
      q v * Real.exp (t * h v) * Real.exp (-(t * ∑ v, q v * h v)) := fun v => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp only [e, ← sum_mul] at m
  have m2 := mul_le_mul_of_nonneg_right m (Real.exp_pos (t * ∑ v, q v * h v)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at m2
  refine m2.trans (le_of_eq ?_)
  congr 1
  have : ((‖h v₀ + c - h v₀‖₊ / 2) ^ 2 : NNReal) = (c / 2) ^ 2 := by
    push_cast
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hc0]
  rw [this]; ring

/-! ### McDiarmid -/

/-- `f` moves by at most `c i` when only coordinate `i` changes. -/
def Moves {I V : Type*} (f : (I → V) → ℝ) (c : I → ℝ) : Prop :=
  ∀ i x x', (∀ j, j ≠ i → x j = x' j) → f x - f x' ≤ c i

lemma mgf_fin {V : Type*} [Fintype V] (t : ℝ) : ∀ (m : ℕ) (p : Fin m → V → ℝ), (∀ i, IsBlend (p i)) →
    ∀ (f : (Fin m → V) → ℝ) (c : Fin m → ℝ), Moves f c →
      mean p (fun x => Real.exp (t * f x)) ≤
        Real.exp (t * mean p f + t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  intro m
  induction m with
  | zero => intro p _ f c _; simp [mean]
  | succ m ih =>
    intro p hp f c hf
    have split : ∀ F : (Fin (m + 1) → V) → ℝ, mean p F =
        ∑ v, p 0 v * mean (fun i => p i.succ) fun y => F (Fin.cons v y) := fun F => by
      rw [mean, ← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [mean, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv, mul_assoc]
    rw [split, split]
    set g : V → ℝ := fun v => mean (fun i => p i.succ) fun y => f (Fin.cons v y) with hg
    have h1 : ∀ v, mean (fun i => p i.succ) (fun y => Real.exp (t * f (Fin.cons v y))) ≤
        Real.exp (t * g v + t ^ 2 * (∑ i : Fin m, c i.succ ^ 2) / 8) := fun v =>
      ih (fun i => p i.succ) (fun i => hp i.succ) (fun y => f (Fin.cons v y)) (fun i => c i.succ)
        fun i y y' h => hf i.succ _ _ fun j hj => by
          refine Fin.cases ?_ (fun j hj => ?_) j hj
          · intro _; simp
          · simpa using h j fun e => hj (by rw [e])
    have h2 : ∀ u v, g u - g v ≤ c 0 := fun u v => by
      rw [hg]; simp only
      rw [← mean_sub, ← mean_const (fun i => hp (Fin.succ i)) (c 0)]
      refine mean_mono (fun i => hp (Fin.succ i)) fun y => hf 0 _ _ fun j hj => ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp
    calc ∑ v, p 0 v * mean (fun i => p i.succ) (fun y => Real.exp (t * f (Fin.cons v y)))
        ≤ ∑ v, p 0 v * Real.exp (t * g v + t ^ 2 * (∑ i : Fin m, c i.succ ^ 2) / 8) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) ((hp 0).1 v)
      _ = (∑ v, p 0 v * Real.exp (t * g v)) * Real.exp (t ^ 2 * (∑ i : Fin m, c i.succ ^ 2) / 8) := by
          rw [sum_mul]; exact sum_congr rfl fun v _ => by rw [Real.exp_add]; ring
      _ ≤ Real.exp (t * ∑ v, p 0 v * g v + t ^ 2 * c 0 ^ 2 / 8) *
            Real.exp (t ^ 2 * (∑ i : Fin m, c i.succ ^ 2) / 8) :=
          mul_le_mul_of_nonneg_right (hoeffding (hp 0) g (c 0) h2 t) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

section mcdiarmid
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {p : I → V → ℝ}

lemma mgf_moves (hp : ∀ i, IsBlend (p i)) {f : (I → V) → ℝ} {c : I → ℝ} (hf : Moves f c) (t : ℝ) :
    mean p (fun x => Real.exp (t * f x)) ≤
      Real.exp (t * mean p f + t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  let e := Fintype.equivFin I
  have tr : ∀ F : (I → V) → ℝ, mean p F =
      mean (fun j => p (e.symm j)) fun y => F fun i => y (e i) := fun F => by
    rw [mean, mean]
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl V)) _ _ fun x => ?_
    have h1 : ∏ i, p i (x i) = ∏ j, p (e.symm j) (x (e.symm j)) :=
      (Equiv.prod_comp e.symm fun i => p i (x i)).symm
    have h2 : (fun i => (e.arrowCongr (Equiv.refl V)) x (e i)) = x := by
      funext i; simp [Equiv.arrowCongr]
    rw [h1, h2]; simp [Equiv.arrowCongr]
  rw [tr, tr f]
  have := mgf_fin t _ (fun j => p (e.symm j)) (fun j => hp _) (fun y => f fun i => y (e i))
    (fun j => c (e.symm j)) fun j y y' h => by
      have := hf (e.symm j) (fun i => y (e i)) (fun i => y' (e i)) fun i hi =>
        h _ fun he => hi (by rw [← he, e.symm_apply_apply])
      exact this
  rwa [Equiv.sum_comp e.symm fun i => c i ^ 2] at this

/-- **McDiarmid's inequality**, one side. -/
theorem mcdiarmid (hp : ∀ i, IsBlend (p i)) {f : (I → V) → ℝ} {c : I → ℝ} (hf : Moves f c) {C : ℝ}
    (hC : ∑ i, c i ^ 2 ≤ C) (hC0 : 0 < C) {ε : ℝ} (hε : 0 ≤ ε) :
    prob p (fun x => ε ≤ f x - mean p f) ≤ Real.exp (-(2 * ε ^ 2 / C)) := by
  classical
  set t := 4 * ε / C with ht
  have ht0 : 0 ≤ t := by positivity
  calc prob p (fun x => ε ≤ f x - mean p f)
      ≤ mean p fun x => Real.exp (-(t * (mean p f + ε))) * Real.exp (t * f x) := by
        refine mean_mono hp fun x => ?_
        rw [← Real.exp_add]
        split_ifs with h
        · rw [← Real.exp_zero]
          refine Real.exp_le_exp.mpr ?_
          have := mul_nonneg ht0 (sub_nonneg.mpr h)
          linarith
        · exact (Real.exp_pos _).le
    _ = Real.exp (-(t * (mean p f + ε))) * mean p fun x => Real.exp (t * f x) := mean_mul _ _
    _ ≤ Real.exp (-(t * (mean p f + ε))) *
          Real.exp (t * mean p f + t ^ 2 * (∑ i, c i ^ 2) / 8) :=
        mul_le_mul_of_nonneg_left (mgf_moves hp hf t) (Real.exp_pos _).le
    _ ≤ Real.exp (-(2 * ε ^ 2 / C)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left hC (sq_nonneg t)
        have h2 : -(t * ε) + t ^ 2 * C / 8 = -(2 * ε ^ 2 / C) := by rw [ht]; field_simp; ring
        linarith

/-- Both sides. -/
theorem mcdiarmid_abs (hp : ∀ i, IsBlend (p i)) {f : (I → V) → ℝ} {c : I → ℝ} (hf : Moves f c)
    {C : ℝ} (hC : ∑ i, c i ^ 2 ≤ C) (hC0 : 0 < C) {ε : ℝ} (hε : 0 ≤ ε) :
    prob p (fun x => ε ≤ |f x - mean p f|) ≤ 2 * Real.exp (-(2 * ε ^ 2 / C)) := by
  have hf' : Moves (fun x => (-1) * f x) c := fun i x x' h => by
    have := hf i x' x fun j hj => (h j hj).symm
    linarith
  have h1 := mcdiarmid hp hf hC hC0 hε
  have h2 := mcdiarmid hp hf' hC hC0 hε
  rw [mean_mul] at h2
  have h3 : prob p (fun x => ε ≤ |f x - mean p f|) ≤ _ :=
    (prob_mono hp fun x (h : ε ≤ |f x - mean p f|) => (le_abs.mp h).imp id fun h' =>
      (by linarith : ε ≤ (-1) * f x - (-1) * mean p f)).trans (prob_or hp _ _)
  linarith

end mcdiarmid

/-- The finite sum is the usual product measure. -/
lemma prob_eq_measure {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p : I → V → ℝ} (hp : ∀ i, IsBlend (p i)) (E : (I → V) → Prop) :
    (Measure.pi fun i => ∑ v, ENNReal.ofReal (p i v) • Measure.dirac v) {x | E x} =
      ENNReal.ofReal (prob p E) := by
  classical
  have : ∀ i, IsFiniteMeasure (∑ v, ENNReal.ofReal (p i v) • Measure.dirac v) := fun i =>
    ⟨by simp [ENNReal.sum_lt_top]⟩
  have pt : ∀ i v, (∑ u, ENNReal.ofReal (p i u) • Measure.dirac u) {v} = ENNReal.ofReal (p i v) :=
    fun i v => by simp [Set.indicator_apply, eq_comm]
  have h1 : {x | E x} = ((univ.filter E : Finset (I → V)) : Set (I → V)) := by ext; simp
  rw [h1, ← sum_measure_singleton, prob, mean,
    ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (weight_nonneg hp x) (by split_ifs <;> norm_num),
    sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [Measure.pi_singleton, mul_one, ENNReal.ofReal_prod_of_nonneg fun i _ => (hp i).1 _]
    exact prod_congr rfl fun i _ => pt i _
  · simp

end BlendAudit
