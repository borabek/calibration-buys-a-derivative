import BlendAudit.GroupsMatter
import BlendAudit.BestSingle

/-!
# How many groups are enough in a random model

With high probability the best win is not too small: among many groups there are some whose first vectors all point in one direction, and their second vectors are independent of that choice, so they cancel in the mean.
Then groups drawn from the best blend lose only a small share of its win.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BlendAudit

/-! ### Tails -/

/-- A standard normal number is above `√(log n) / 2` with probability at least `1 / (9 n^(1/4))`. -/
lemma normal_above {x : ℝ} (hx : 1 ≤ x) : 1 / (9 * x) ≤ (gaussianReal 0 1).real (Set.Ici √(Real.log x)) := by
  have x0 : 0 < x := by linarith
  have L0 : 0 ≤ Real.log x := Real.log_nonneg hx
  set t := √(Real.log x) with ht
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t2 : t ^ 2 = Real.log x := Real.sq_sqrt L0
  have big : ∀ y ∈ Set.Icc t (t + 1), 1 / (9 * x) ≤ gaussianPDFReal 0 1 y := fun y hy => by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have h1 : (3:ℝ)⁻¹ ≤ (√(2 * Real.pi))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
    have h2 : (3 * x)⁻¹ ≤ Real.exp (-y ^ 2 / 2) := by
      have : -(Real.log x + 1) ≤ -y ^ 2 / 2 := by nlinarith [hy.1, hy.2, sq_nonneg (t - 1)]
      refine le_trans ?_ (Real.exp_le_exp.2 this)
      rw [Real.exp_neg, Real.exp_add, Real.exp_log x0]
      refine inv_anti₀ (by positivity) ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by have := Real.exp_one_lt_d9; linarith) x0.le
    calc 1 / (9 * x) = 3⁻¹ * (3 * x)⁻¹ := by field_simp; norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
  have sub : (gaussianReal 0 1).real (Set.Icc t (t + 1)) ≤ (gaussianReal 0 1).real (Set.Ici t) := measureReal_mono fun y hy => hy.1
  refine le_trans ?_ sub
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun y _ => gaussianPDFReal_nonneg _ _ _)]
  have := setIntegral_mono_on (μ := volume) (f := fun _ => 1 / (9 * x)) (g := gaussianPDFReal 0 1) (s := Set.Icc t (t + 1)) (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc big
  simpa using this

section
variable {n m : ℕ}

/-- One vector: the form is not large, with a bound for few directions too. -/
lemma stretch_big (hm : 1 ≤ m) (b : Bool) (u : Fin n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (gaussNoise n m).real {ω | τ * ∑ g, u g ^ 2 < stretch' (fun i g => ω i (b, g)) u} ≤ Real.exp (-(m * (τ / 4 - 1 / 8))) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set S := ∑ g, u g ^ 2 with hS
  have S0 : 0 ≤ S := by positivity
  rcases S0.eq_or_lt with z | S0
  · have : ∀ g, u g = 0 := fun g => by
      have := (sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg (u g)).1 z.symm g (mem_univ _); simpa using this
    have : {ω : Fin m → Bool × Fin n → ℝ | τ * S < stretch' (fun i g => ω i (b, g)) u} = ∅ := by
      ext ω; simp [stretch', this, ← z]
    rw [this, measureReal_empty]; positivity
  set q := √S with hq
  have q0 : 0 < q := Real.sqrt_pos.2 S0
  have q2 : q ^ 2 = S := Real.sq_sqrt S0.le
  let c : Bool × Fin n → ℝ := fun p => if p.1 = b then u p.2 / q else 0
  have form : ∀ y : Bool × Fin n → ℝ, ∑ p, c p * y p = (∑ g, u g * y (b, g)) / q := fun y => by
    rw [Fintype.sum_prod_type, sum_eq_single b (fun b' _ hb => by simp [c, hb]) fun h => absurd (mem_univ _) h, sum_div]
    exact sum_congr rfl fun g _ => by simp [c]; ring
  have c1 : ∑ p, c p ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, sum_eq_single b (fun b' _ hb => by simp [c, hb]) fun h => absurd (mem_univ _) h]
    simp only [c, if_true, div_pow, ← sum_div, q2]; exact div_self S0.ne'
  have tail := squares_side (noise_indep (n := n) (m := m) (φ := fun y => ∑ p, c p * y p) (by fun_prop)) (fun i => by fun_prop) (noise_law (linear_law c c1)) (s := 1 / 4) (τ := τ) (by norm_num [abs_of_pos]) 1 (Or.inl rfl) (by norm_num)
  refine (measureReal_mono fun ω hω => ?_).trans (tail.trans (le_of_eq (by congr 1; ring)))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have e : stretch' (fun i g => ω i (b, g)) u = S * (∑ i, ((∑ p, c p * ω i p) ^ 2 - 1)) / m := by
    simp only [form, stretch', div_pow, sum_sub_distrib, ← sum_div, q2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← hS]; field_simp
  rw [e, lt_div_iff₀ m0] at hω
  refine le_of_mul_le_mul_left ?_ S0
  nlinarith

/-! ### Independence -/

/-- All numbers of the model are independent. -/
lemma noise_all_indep : iIndepFun (fun (j : Fin m × (Bool × Fin n)) (ω : Fin m → Bool × Fin n → ℝ) => ω j.1 j.2) (gaussNoise n m) := by
  refine iIndepFun_uncurry' (X := fun i p (ω : Fin m → Bool × Fin n → ℝ) => ω i p) (fun i p => by fun_prop) (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id) fun i => ?_
  have h := normals_indep (Bool × Fin n)
  have mp := measurePreserving_eval (fun _ : Fin m => normals (Bool × Fin n)) i
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro T sets hT
  have k := h T hT
  have pull : ∀ E : Set (Bool × Fin n → ℝ), MeasurableSet E → gaussNoise n m ((fun ω => ω i) ⁻¹' E) = normals (Bool × Fin n) E := fun E hE => mp.measure_preimage hE.nullMeasurableSet
  have mE : ∀ p ∈ T, MeasurableSet ((fun x : Bool × Fin n → ℝ => x p) ⁻¹' sets p) := fun p hp => measurable_pi_apply p (hT p hp)
  rw [← pull _ (Finset.measurableSet_biInter T mE)] at k
  rw [prod_congr rfl fun p hp => (pull _ (mE p hp)).symm] at k
  simp only [Set.preimage_iInter] at k; exact k

/-- A choice made without looking at `W` does not make a rare event of `W` more likely. -/
lemma choice_rare {Ω C E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] [MeasurableSpace E] {G : Ω → C} {W : Ω → E} (ind : IndepFun G W μ) (mG : Measurable G)
    (A : C → Set E) (mA : ∀ c, MeasurableSet (A c)) {δ : ℝ} (h : ∀ c, μ.real (W ⁻¹' A c) ≤ δ) : μ.real {ω | W ω ∈ A (G ω)} ≤ δ := by
  have e : {ω | W ω ∈ A (G ω)} = ⋃ c, G ⁻¹' {c} ∩ W ⁻¹' A c := by ext ω; simp
  rw [e]
  have each : ∀ c, μ.real (G ⁻¹' {c} ∩ W ⁻¹' A c) = μ.real (G ⁻¹' {c}) * μ.real (W ⁻¹' A c) := fun c => by
    rw [measureReal_def, ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton c) (mA c), ENNReal.toReal_mul]; rfl
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp only [each]
  refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) measureReal_nonneg).trans ?_
  rw [← sum_mul, sum_measureReal_preimage_singleton _ fun c _ => mG (measurableSet_singleton c)]
  simp

/-! ### Groups that point in one direction -/

/-- One group in each of `s` blocks of `q` neighbouring groups. -/
abbrev Picks (n s q : ℕ) := {c : Fin s → Fin n // ∀ j, (c j).val / q = j.val}

/-- Equal weight on the picked groups. -/
noncomputable def pickBlend {s : ℕ} (c : Fin s → Fin n) (g : Fin n) : ℝ := ∑ j, if c j = g then 1 / (s:ℝ) else 0

lemma pickBlend_sum {s : ℕ} (c : Fin s → Fin n) (y : Fin n → ℝ) : ∑ g, pickBlend c g * y g = (∑ j, y (c j)) / s := by
  simp only [pickBlend, sum_mul]; rw [sum_comm, sum_div]
  exact sum_congr rfl fun j _ => by simp [ite_mul]; ring

lemma pickBlend_blend {s : ℕ} (hs : 1 ≤ s) (c : Fin s → Fin n) : IsBlend (pickBlend c) := by
  refine ⟨fun g => sum_nonneg fun j _ => by split_ifs <;> positivity, ?_⟩
  have := pickBlend_sum c fun _ => 1
  have s0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  simpa [s0] using this

lemma pickBlend_sq {s q : ℕ} (hs : 1 ≤ s) (c : Picks n s q) : ∑ g, pickBlend c.1 g ^ 2 = 1 / s := by
  have inj : Function.Injective c.1 := fun i j h => Fin.ext (by rw [← c.2 i, ← c.2 j, h])
  have s0 : (s:ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have : ∀ j, pickBlend c.1 (c.1 j) = 1 / s := fun j => by
    unfold pickBlend; rw [sum_eq_single j (fun i _ hi => if_neg fun e => hi (inj e)) fun h => absurd (mem_univ _) h, if_pos rfl]
  simp only [sq]; rw [pickBlend_sum]; simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Probability that a whole block misses a level. -/
lemma block_miss (i₀ : Fin m) (T : Finset (Fin n)) (t : ℝ) {p : ℝ} (hp : p ≤ (gaussianReal 0 1).real (Set.Ici t)) :
    (gaussNoise n m).real {ω | ∀ g ∈ T, ω i₀ (true, g) < t} ≤ Real.exp (-(p * T.card)) := by
  classical
  let em : Fin n → Fin m × (Bool × Fin n) := fun g => (i₀, (true, g))
  have inj : Function.Injective em := fun g h e => by simpa [em] using e
  have e : {ω : Fin m → Bool × Fin n → ℝ | ∀ g ∈ T, ω i₀ (true, g) < t} = ⋂ j ∈ T.image em, (fun ω => ω j.1 j.2) ⁻¹' Set.Iio t := by ext ω; simp [em]
  have prob := noise_all_indep.measure_inter_preimage_eq_mul (T.image em) (sets := fun _ => Set.Iio t) fun _ _ => measurableSet_Iio
  have one : ∀ j : Fin m × (Bool × Fin n), (gaussNoise n m).real ((fun ω => ω j.1 j.2) ⁻¹' Set.Iio t) ≤ Real.exp (-p) := fun j => by
    have law := noise_law (n := n) (m := m) (normals_law j.2) j.1
    have : (gaussNoise n m).real ((fun ω => ω j.1 j.2) ⁻¹' Set.Iio t) = (gaussianReal 0 1).real (Set.Iio t) := by
      rw [← law.map_eq, map_measureReal_apply (by fun_prop) measurableSet_Iio]
    rw [this, ← Set.compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    linarith [Real.add_one_le_exp (-p)]
  rw [e, measureReal_def, prob, ENNReal.toReal_prod]
  calc _ ≤ ∏ _j ∈ T.image em, Real.exp (-p) := Finset.prod_le_prod₀ (fun j _ => ENNReal.toReal_nonneg) fun j _ => one j
    _ = _ := by rw [prod_const, card_image_of_injective _ inj, ← Real.exp_nat_mul]; congr 1; ring

/-- A set of `q` groups for each block. -/
lemma block_card {s q : ℕ} (hq : 0 < q) (h : s * q ≤ n) (j : Fin s) : q ≤ (univ.filter fun g : Fin n => g.val / q = j.val).card := by
  have lt : ∀ i : Fin q, j.val * q + i.val < n := fun i => by
    have h1 : (j.val + 1) * q ≤ s * q := Nat.mul_le_mul_right q j.2
    have h2 : (j.val + 1) * q = j.val * q + q := by ring
    omega
  calc q = (univ : Finset (Fin q)).card := by simp
    _ ≤ _ := card_le_card_of_injOn (fun i => ⟨j.val * q + i.val, lt i⟩) (fun i _ => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt i.2, add_zero]) fun i _ i' _ e => by simpa [Fin.ext_iff] using e

/-- **The best win is not too small.** With the stated probability there is a blend with equal weights on `s` groups whose first vector is long and whose second vector is short. -/
lemma good_picks {s q : ℕ} (hs : 1 ≤ s) (hq : 0 < q) (h : s * q ≤ n) (hm : 1 ≤ m) (i₀ : Fin m) (t : ℝ) {p τ : ℝ} (hp : p ≤ (gaussianReal 0 1).real (Set.Ici t)) (p0 : 0 ≤ p) (hτ : 0 ≤ τ) :
    ∃ B : Set (Fin m → Bool × Fin n → ℝ), (gaussNoise n m).real B ≤ s * Real.exp (-(p * q)) + Real.exp (-(m * (τ / 4 - 1 / 8))) ∧
      ∀ ω, ω ∉ B → ∃ c : Picks n s q, (∀ j, t ≤ ω i₀ (true, c.1 j)) ∧ stretch' (fun i g => ω i (false, g)) (pickBlend c.1) ≤ τ * (1 / s) := by
  classical
  have n0 : ∀ j : Fin s, j.val * q < n := fun j => lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right j.2 hq) h
  let c₀ : Picks n s q := ⟨fun j => ⟨j.val * q, n0 j⟩, fun j => Nat.mul_div_cancel _ hq⟩
  let F : (Fin n → Bool) → Picks n s q := fun D => if h : ∃ c : Picks n s q, ∀ j, D (c.1 j) = true then h.choose else c₀
  let S₁ : Finset (Fin m × (Bool × Fin n)) := univ.filter fun j => j.2.1 = true
  let S₂ : Finset (Fin m × (Bool × Fin n)) := univ.filter fun j => j.2.1 = false
  have dis : Disjoint S₁ S₂ := disjoint_filter.2 fun j _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by simp)
  have ind := (noise_all_indep (n := n) (m := m)).indepFun_finset S₁ S₂ dis fun j => by fun_prop
  letI : MeasurableSpace (Picks n s q) := ⊤
  haveI : MeasurableSingletonClass (Picks n s q) := ⟨fun _ => trivial⟩
  let D : (S₁ → ℝ) → Fin n → Bool := fun w g => if t ≤ w ⟨(i₀, (true, g)), by simp [S₁]⟩ then true else false
  let W : (S₂ → ℝ) → Fin m → Fin n → ℝ := fun w i g => w ⟨(i, (false, g)), by simp [S₂]⟩
  have mD : Measurable D := measurable_pi_iff.2 fun g => Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply _)) measurable_const measurable_const
  have mF : Measurable F := measurable_of_finite F
  have mW : Measurable W := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun g => measurable_pi_apply _
  have ind' := ind.comp (mF.comp mD) mW
  let A : Picks n s q → Set (Fin m → Fin n → ℝ) := fun c => {y | τ * (1 / s) < stretch' y (pickBlend c.1)}
  have mA : ∀ c, MeasurableSet (A c) := fun c => measurableSet_lt measurable_const (by unfold stretch'; fun_prop)
  have rare := choice_rare ind' ((mF.comp mD).comp (by fun_prop)) A mA (δ := Real.exp (-(m * (τ / 4 - 1 / 8)))) fun c => by
    have := stretch_big (n := n) hm false (pickBlend c.1) hτ
    rw [pickBlend_sq hs c] at this
    exact this
  let miss : Fin s → Set (Fin m → Bool × Fin n → ℝ) := fun j => {ω | ∀ g ∈ univ.filter (fun g : Fin n => g.val / q = j.val), ω i₀ (true, g) < t}
  have few : (gaussNoise n m).real (⋃ j, miss j) ≤ s * Real.exp (-(p * q)) := by
    refine (measureReal_iUnion_fintype_le miss).trans ((sum_le_sum (g := fun _ => Real.exp (-(p * q))) fun j _ => (block_miss i₀ _ t hp).trans (Real.exp_le_exp.2 (neg_le_neg ?_))).trans (by simp))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast block_card hq h j) p0
  refine ⟨_, (measureReal_union_le _ _).trans (add_le_add few rare), fun ω hω => ?_⟩
  rw [Set.mem_union, not_or] at hω
  obtain ⟨h1, h2⟩ := hω
  have hit : ∀ j : Fin s, ∃ g : Fin n, g.val / q = j.val ∧ t ≤ ω i₀ (true, g) := fun j => by
    have : ω ∉ miss j := fun h => h1 (Set.mem_iUnion.2 ⟨j, h⟩)
    simp only [miss, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at this
    push Not at this; exact this
  choose c c1 c2 using hit
  let d : Fin n → Bool := D fun j => ω j.1.1 j.1.2
  have ex : ∃ c : Picks n s q, ∀ j, d (c.1 j) = true := ⟨⟨c, c1⟩, fun (j : Fin s) => by simpa [d, D] using c2 j⟩
  have Fd : F d = ex.choose := dif_pos ex
  refine ⟨F d, fun j => ?_, not_lt.1 h2⟩
  have := ex.choose_spec j
  rw [← Fd] at this; simpa [d, D] using this

/-! ### The theorem -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- What the good event gives: with a win of at least `r / (4 l)` somewhere and second vectors of bounded length, `64 (1 + l) / (r η)` groups keep the share `1 - η` of every win. -/
lemma share_kept (a b : Fin n → H) {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (hb : ∀ g, ‖b g‖ ^ 2 ≤ 8 * (1 + l) / l) {v₀ : Fin n → ℝ} (h₀ : IsBlend v₀) (win : r / (8 * l) ≤ ‖blendVec a v₀‖ ^ 2 - ‖blendVec b v₀‖ ^ 2) {η : ℝ} (e0 : 0 < η) (e1 : η ≤ 1) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ ⌈64 * (1 + l) / (r * η)⌉₊ ∧ ∀ w, IsBlend w → (1 - η) * (‖blendVec a w‖ ^ 2 - ‖blendVec b w‖ ^ 2) ≤ ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 := by
  classical
  have cont : Continuous fun w : Fin n → ℝ => ‖blendVec a w‖ ^ 2 - ‖blendVec b w‖ ^ 2 := by unfold blendVec; fun_prop
  obtain ⟨w, hw, top⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn ⟨v₀, h₀⟩ cont.continuousOn
  have top : ∀ u, IsBlend u → ‖blendVec a u‖ ^ 2 - ‖blendVec b u‖ ^ 2 ≤ ‖blendVec a w‖ ^ 2 - ‖blendVec b w‖ ^ 2 := fun u hu => top hu
  set k := ⌈64 * (1 + l) / (r * η)⌉₊ with hk
  have kp : 0 < 64 * (1 + l) / (r * η) := by positivity
  have k1 : 1 ≤ k := Nat.ceil_pos.2 kp
  have k0 : (0:ℝ) < k := by exact_mod_cast k1
  have R0 : 0 ≤ 8 * (1 + l) / l := by positivity
  obtain ⟨v, hv, card, loss⟩ := drawn_blend_loss a b (r := √(8 * (1 + l) / l)) (fun g => Real.le_sqrt_of_sq_le (hb g)) k1 w hw
  rw [Real.sq_sqrt R0] at loss
  refine ⟨v, hv, card, fun u hu => ?_⟩
  have W0 := win.trans (top v₀ h₀)
  have W1 : 0 < r / (8 * l) := by positivity
  have small : 8 * (1 + l) / l / k ≤ η * (r / (8 * l)) := by
    rw [div_le_iff₀ k0]
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (64 * (1 + l) / (r * η))) (show 0 ≤ η * (r / (8 * l)) by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num
  have W := top u hu
  nlinarith [mul_le_mul_of_nonneg_left W (sub_nonneg.2 e1), mul_le_mul_of_nonneg_left W0 e0.le]

/-- **A few groups are enough.** Let `0 < r < 1` and `m ≤ n^(1/4)`. For large `n`, with probability at least `1 - 3/n`, for every `η` in `(0, 1]` some blend of at most `64 (1 + l) / (r η)` groups, rounded up, keeps the share `1 - η` of every win. Here `l = m / log n`. -/
theorem groups_enough (hm : 1 ≤ m) {e : Fin m → H} (he : Orthonormal ℝ e) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hmn : m ^ 4 ≤ n) (hn : (20000 / r) ^ 4 ≤ (n:ℝ)) :
    1 - 3 / (n:ℝ) ≤ (gaussNoise n m).real {ω | ∀ η, 0 < η → η ≤ 1 → ∃ v, IsBlend v ∧ (supp v).card ≤ ⌈64 * (1 + m / Real.log n) / (r * η)⌉₊ ∧
      ∀ w, IsBlend w → (1 - η) * noiseWin e r (fun _ => 0) ω w ≤ noiseWin e r (fun _ => 0) ω v} := by
  classical
  have X0 : 20000 < 20000 / r := by rw [lt_div_iff₀ hr]; linarith
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have n0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  -- the fourth root of `n`
  set x := √√(n:ℝ) with hx
  have x4 : x ^ 4 = n := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt n0.le]
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have xX : 20000 / r ≤ x := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) xp (by rw [x4]; exact hn)
  have xr : 20000 ≤ r * x := by rw [div_le_iff₀ hr] at xX; linarith
  have x1 : 20000 < x := X0.trans_le xX
  have x0 : 0 < x := by linarith
  have mx : (m:ℝ) ≤ x := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) xp (by rw [x4]; exact_mod_cast hmn)
  set L := Real.log n with hL
  have Lx : L = 4 * Real.log x := by rw [hL, ← x4, Real.log_pow]; norm_num
  have l1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le x0]; have := Real.exp_one_lt_d9; linarith
  have L4 : L ≤ 4 * x := by have := Real.log_le_sub_one_of_pos x0; linarith
  have L0 : 0 < L := by linarith
  set l := (m:ℝ) / L with hl
  have l0 : 0 < l := by positivity
  have lx : l ≤ x := by rw [hl, div_le_iff₀ L0]; nlinarith
  -- the number of blocks and their length
  set s := ⌈64 * (1 + l) / r⌉₊ with hs
  have s1 : 1 ≤ s := Nat.ceil_pos.2 (by positivity)
  have s0 : (0:ℝ) < s := by exact_mod_cast s1
  have sge : 64 * (1 + l) / r ≤ s := Nat.le_ceil _
  have sle : (s:ℝ) * r ≤ 129 * x := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 64 * (1 + l) / r by positivity)).le
    have h2 : 64 * (1 + l) / r * r = 64 * (1 + l) := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hr.le
    rw [add_mul, h2, one_mul] at h3
    linarith
  have s2 : (s:ℝ) ≤ x ^ 2 := by
    refine le_of_mul_le_mul_right (sle.trans ?_) hr
    nlinarith [mul_le_mul_of_nonneg_left xr x0.le]
  have x2n : x ^ 2 ≤ n := by rw [← x4]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set q := n / s with hq
  have qs : s * q ≤ n := Nat.mul_div_le n s
  have qge : r * x ^ 3 / 258 ≤ (q:ℝ) := by
    have h1 : (n:ℝ) < s * (q + 1) := by
      have := Nat.lt_mul_div_succ n (show 0 < s by omega)
      exact_mod_cast this
    have h2 : (n:ℝ) * r ≤ 129 * x * (q + 1) := by
      calc _ ≤ (s * (q + 1)) * r := mul_le_mul_of_nonneg_right h1.le hr.le
        _ = (s * r) * (q + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right sle (by positivity)
    have h3 : r * x ^ 3 ≤ 129 * (q + 1) := by
      refine le_of_mul_le_mul_left ?_ x0
      rw [← x4] at h2; linarith
    have h4 : 258 ≤ r * x ^ 3 := by
      have : 1 ≤ x ^ 2 := one_le_pow₀ (by linarith)
      calc (258:ℝ) ≤ r * x := by linarith
        _ ≤ r * x * x ^ 2 := le_mul_of_one_le_right (by positivity) this
        _ = _ := by ring
    rw [div_le_iff₀ (by norm_num)]; linarith
  have q0 : 0 < q := by
    have : (0:ℝ) < q := lt_of_lt_of_le (by positivity) qge
    exact_mod_cast this
  have pq : 2 * L ≤ 1 / (9 * x) * q := by
    calc 2 * L ≤ 8 * x := by linarith
      _ ≤ r * x ^ 2 / 2322 := by rw [le_div_iff₀ (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_left xr x0.le]
      _ = 1 / (9 * x) * (r * x ^ 3 / 258) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left qge (by positivity)
  have ex2 : Real.exp (-(2 * L)) = 1 / (n:ℝ) ^ 2 := by
    rw [Real.exp_neg, show 2 * L = ((2:ℕ):ℝ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log n0, one_div]
  set τ := 1 / 2 + 8 / l with hτ
  have τ0 : 0 ≤ τ := by positivity
  have eτ : (m:ℝ) * (τ / 4 - 1 / 8) = 2 * L := by rw [hτ, hl]; field_simp; ring
  obtain ⟨B, PB, good⟩ := good_picks (n := n) s1 q0 qs hm ⟨0, hm⟩ _ (normal_above (x := x) (by linarith)) (by positivity) τ0
  -- all second vectors are bounded
  let C : Fin n → Set (Fin m → Bool × Fin n → ℝ) := fun g => {ω | τ * ∑ h, (Pi.single g 1 : Fin n → ℝ) h ^ 2 < stretch' (fun i g => ω i (false, g)) (Pi.single g 1)}
  have PC : (gaussNoise n m).real (⋃ g, C g) ≤ 1 / n := by
    refine (measureReal_iUnion_fintype_le C).trans ((sum_le_sum fun g _ => stretch_big hm false (Pi.single g 1) τ0).trans (le_of_eq ?_))
    rw [eτ, ex2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have PB' : (gaussNoise n m).real B ≤ 2 / n := by
    refine PB.trans ?_
    rw [eτ, ex2]
    have h1 : (s:ℝ) * Real.exp (-(1 / (9 * x) * q)) ≤ 1 / n := by
      calc _ ≤ (n:ℝ) * (1 / (n:ℝ) ^ 2) := mul_le_mul (s2.trans x2n) (by rw [← ex2]; exact Real.exp_le_exp.2 (neg_le_neg pq)) (Real.exp_pos _).le n0.le
        _ = _ := by field_simp
    have n1 : (1:ℝ) ≤ n := by rw [← x4]; exact one_le_pow₀ (by linarith)
    have h2 : 1 / (n:ℝ) ^ 2 ≤ 1 / n := one_div_le_one_div_of_le n0 (by nlinarith)
    calc _ ≤ 1 / (n:ℝ) + 1 / n := add_le_add h1 h2
      _ = _ := by ring
  have P : 1 - 3 / (n:ℝ) ≤ (gaussNoise n m).real (B ∪ ⋃ g, C g)ᶜ := by
    have h1 : (gaussNoise n m).real (B ∪ ⋃ g, C g) ≤ 3 / n := by
      have h3 : 3 / (n:ℝ) = 2 / n + 1 / n := by ring
      exact (measureReal_union_le _ _).trans (by rw [h3]; exact add_le_add PB' PC)
    have h2 := measureReal_union_le (μ := gaussNoise n m) (B ∪ ⋃ g, C g) (B ∪ ⋃ g, C g)ᶜ
    rw [Set.union_compl_self, probReal_univ] at h2; linarith
  refine P.trans (measureReal_mono fun ω hω η e0 e1 => ?_)
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
  obtain ⟨c, c1, c2⟩ := good ω hω.1
  have bs : ∀ g, ‖groupVec e r (fun _ => 0) ω false g‖ ^ 2 ≤ 8 * (1 + l) / l := fun g => by
    have h1 : ω ∉ C g := fun h => hω.2 (Set.mem_iUnion.2 ⟨g, h⟩)
    have h2 := groupVec_sq hm he hr ω (Pi.single g 1) false
    have h3 : ∑ h, (Pi.single g 1 : Fin n → ℝ) h ^ 2 = 1 := by rw [sum_eq_single g (fun h _ hn => by simp [hn]) fun h => absurd (mem_univ _) h]; simp
    have h4 : ∑ h, (Pi.single g 1 : Fin n → ℝ) h • groupVec e r (fun _ => 0) ω false h = groupVec e r (fun _ => 0) ω false g := by
      rw [sum_eq_single g (fun h _ hn => by simp [hn]) fun h => absurd (mem_univ _) h]; simp
    have h5 := not_lt.1 (fun h : τ * ∑ h, (Pi.single g 1 : Fin n → ℝ) h ^ 2 < stretch' (fun i g => ω i (false, g)) (Pi.single g 1) => h1 h)
    rw [h3] at h2 h5; rw [h4] at h2; rw [h2]
    simp only [size, Bool.false_eq_true, if_false, one_mul]
    have : 8 * (1 + l) / l = 8 / l + 8 := by field_simp
    rw [this]; rw [hτ] at h5; linarith
  have lead : r / (8 * l) ≤ ‖blendVec (groupVec e r (fun _ => 0) ω true) (pickBlend c.1)‖ ^ 2 - ‖blendVec (groupVec e r (fun _ => 0) ω false) (pickBlend c.1)‖ ^ 2 := by
    unfold blendVec
    rw [groupVec_sq hm he hr, groupVec_sq hm he hr, pickBlend_sq s1 c]
    simp only [size, Bool.false_eq_true, if_false, if_true, one_mul]
    have first : 1 / (4 * l) ≤ stretch' (fun i g => ω i (true, g)) (pickBlend c.1) + 1 / s := by
      have : stretch' (fun i g => ω i (true, g)) (pickBlend c.1) + 1 / s = (∑ i, (∑ g, pickBlend c.1 g * ω i (true, g)) ^ 2) / m := by rw [stretch', pickBlend_sq s1 c]; ring
      rw [this]
      have big : √(Real.log x) ≤ ∑ g, pickBlend c.1 g * ω ⟨0, hm⟩ (true, g) := by
        rw [pickBlend_sum c.1 fun g => ω ⟨0, hm⟩ (true, g), le_div_iff₀ s0]
        calc _ = ∑ _j : Fin s, √(Real.log x) := by simp; ring
          _ ≤ _ := sum_le_sum fun j _ => c1 j
      have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) big 2
      rw [Real.sq_sqrt (by linarith)] at sq
      have one := single_le_sum (f := fun i => (∑ g, pickBlend c.1 g * ω i (true, g)) ^ 2) (fun i _ => sq_nonneg _) (mem_univ (⟨0, hm⟩ : Fin m))
      have : 1 / (4 * l) = Real.log x / m := by rw [hl, Lx]; field_simp
      rw [this]; exact div_le_div_of_nonneg_right (sq.trans one) m0.le
    have second : stretch' (fun i g => ω i (false, g)) (pickBlend c.1) + 1 / s ≤ r / (8 * l) := by
      have h1 : stretch' (fun i g => ω i (false, g)) (pickBlend c.1) + 1 / s ≤ (τ + 1) / s := by rw [add_div]; linarith [mul_one_div τ (s:ℝ)]
      have h2 : τ + 1 ≤ 8 * (1 + l) / l := by
        have : 8 * (1 + l) / l = 8 / l + 8 := by field_simp
        rw [this, hτ]; linarith
      refine h1.trans ?_
      rw [div_le_iff₀ s0]
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left sge (show 0 ≤ r / (8 * l) by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp; norm_num
    have := mul_le_mul_of_nonneg_left first hr.le
    have h : r * (1 / (4 * l)) = r / (8 * l) + r / (8 * l) := by field_simp; norm_num
    linarith
  obtain ⟨v, hv, card, keep⟩ := share_kept _ _ hr l0 bs (pickBlend_blend s1 c.1) lead e0 e1
  refine ⟨v, hv, card, fun w hw => ?_⟩
  have := keep w hw
  unfold noiseWin; unfold blendVec at this; linarith

end

end BlendAudit
