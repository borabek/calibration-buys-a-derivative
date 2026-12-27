import BlendAudit.MatrixSlack
import BlendAudit.GaussLarge

/-!
# Which empirical covariance matrices occur among many groups

There are `n` groups with two standard Gaussian vectors in `m` coordinates each, and `m / log n → l`. A matrix that costs more than `2 |T| / l` on some set `T` of its places does not occur for any tuple.
A matrix that costs less on every set occurs for some tuple, by the second moment.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace BlendAudit

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The group of a vector. -/
def grp : K ⊕ K → K := Sum.elim id id

/-- The two vectors of every group of a tuple. -/
def dbl {n : ℕ} (a : K → Fin n) : K ⊕ K → Fin n ⊕ Fin n := Sum.map a a

omit [Fintype K] [DecidableEq K] in
lemma dbl_inj {n : ℕ} {a : K → Fin n} (ha : Function.Injective a) : Function.Injective (dbl a) := ha.sumMap ha

/-- A growth comparison. -/
lemma growth {m : ℕ → ℕ} {l p d : ℝ} (lim : Tendsto (fun n : ℕ => (m n : ℝ) / Real.log n) atTop (𝓝 l)) (h : p < l * d / 2) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ p * Real.exp (-(m n * d / 2))) atTop (𝓝 0) := by
  have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e : Tendsto (fun n : ℕ => Real.log n * (p - (m n : ℝ) / Real.log n * d / 2)) atTop atBot := by
    refine lg.atTop_mul_neg (C := p - l * d / 2) (by linarith) ?_
    exact tendsto_const_nhds.sub ((lim.mul_const d).div_const 2)
  refine (Real.tendsto_exp_atBot.comp e).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have n1 : (1:ℝ) < n := by exact_mod_cast hn
  have lp := Real.log_pos n1
  rw [Function.comp, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]; congr 1; field_simp; ring

lemma m_pos {m : ℕ → ℕ} {l : ℝ} (l0 : 0 < l) (lim : Tendsto (fun n : ℕ => (m n : ℝ) / Real.log n) atTop (𝓝 l)) : ∀ᶠ n in atTop, 0 < m n := by
  filter_upwards [lim.eventually_const_lt l0] with n hn
  rcases Nat.eq_zero_or_pos (m n) with h | h
  · rw [h] at hn; simp at hn
  · exact h

/-- **Expensive matrices do not occur.** -/
theorem no_expensive {m : ℕ → ℕ} {l : ℝ} (l0 : 0 < l) (lim : Tendsto (fun n : ℕ => (m n : ℝ) / Real.log n) atTop (𝓝 l)) (T : Finset K) {S : Matrix (K ⊕ K) (K ⊕ K) ℝ} (hS : S.PosDef) {d : ℝ} (hd : (T.card : ℝ) < l * d / 2) :
    Tendsto (fun n : ℕ => model (Fin n ⊕ Fin n) (m n) {x | ∃ a : K → Fin n, Function.Injective a ∧ d ≤ slope (onSet (fun z => grp z ∈ T) S) (tupleGram (dbl a) x)}) atTop (𝓝 0) := by
  classical
  have g := growth lim hd
  have g' := (ENNReal.tendsto_ofReal g); rw [ENNReal.ofReal_zero] at g'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g' (.of_forall fun _ => bot_le) ?_
  filter_upwards [m_pos l0 lim, eventually_gt_atTop 0] with n mp np
  let E : (K → Fin n) → Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (m n))) := fun a => {x | d ≤ slope (onSet (fun z => grp z ∈ T) S) (tupleGram (dbl a) x)}
  have same : ∀ a b : K → Fin n, (∀ i ∈ T, a i = b i) → E a = E b := fun a b h => by
    ext x; simp only [E, Set.mem_ofPred_eq]
    rw [slope_congr hS (G' := tupleGram (dbl b) x)]
    have k : ∀ i : K ⊕ K, grp i ∈ T → dbl a i = dbl b i := fun i hi => by
      rcases i with i | i <;> simp only [dbl, Sum.map_inl, Sum.map_inr] <;> rw [h i hi]
    intro i j hi hj
    simp only [tupleGram, empCov, of_apply, pull_apply, placeAll, k i hi, k j hj]
  let F : (T → Fin n) → Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (m n))) := fun u => ⋃ a : {a : K → Fin n // Function.Injective a ∧ ∀ i : T, a i = u i}, E a.1
  have bound : ∀ u, model (Fin n ⊕ Fin n) (m n) (F u) ≤ ENNReal.ofReal (Real.exp (-(m n * d / 2))) := fun u => by
    by_cases h : Nonempty {a : K → Fin n // Function.Injective a ∧ ∀ i : T, a i = u i}
    · obtain ⟨a₀⟩ := h
      have : F u ⊆ E a₀.1 := Set.iUnion_subset fun a => (same _ _ fun i hi => (a.2.2 ⟨i, hi⟩).trans (a₀.2.2 ⟨i, hi⟩).symm).le
      exact (measure_mono this).trans (one_tuple mp (onSet_pos hS) (dbl_inj a₀.2.1) d)
    · have : F u = ∅ := by simp only [F]; rw [not_nonempty_iff] at h; exact Set.iUnion_of_empty _
      rw [this, measure_empty]; exact bot_le
  have sub : {x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (m n)) | ∃ a : K → Fin n, Function.Injective a ∧ d ≤ slope (onSet (fun z => grp z ∈ T) S) (tupleGram (dbl a) x)} ⊆ ⋃ u, F u := fun x ⟨a, ha, h⟩ =>
    Set.mem_iUnion.2 ⟨fun i => a i, Set.mem_iUnion.2 ⟨⟨a, ha, fun _ => rfl⟩, h⟩⟩
  calc _ ≤ _ := measure_mono sub
    _ ≤ ∑ u : T → Fin n, ENNReal.ofReal (Real.exp (-(m n * d / 2))) := (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun u _ => bound u)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), Real.rpow_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]; push_cast; rfl

/-! ### The second moment -/

/-- A function with a large mean square is supported on a large set only. -/
lemma second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → ℝ≥0∞} (mX : Measurable X) {A : Set Ω} (hA : MeasurableSet A) (h : ∀ x ∉ A, X x = 0) : (∫⁻ x, X x ∂μ) ^ 2 ≤ (∫⁻ x, X x ^ 2 ∂μ) * μ A := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two mX.aemeasurable (measurable_one.indicator hA).aemeasurable (g := A.indicator (1 : Ω → ℝ≥0∞))
  have e : ∀ x, (X * A.indicator (1 : Ω → ℝ≥0∞)) x = X x := fun x => by
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, h x hx]
  have e2 : ∀ x, A.indicator (1 : Ω → ℝ≥0∞) x ^ (2:ℝ) = A.indicator 1 x := fun x => by by_cases hx : x ∈ A <;> simp [hx]
  simp only [e, e2, lintegral_indicator_one hA] at hh
  have s : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ((∫⁻ x, X x ^ (2:ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ A ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' hh 2
    _ = _ := by rw [mul_pow, s, s]; congr 1; exact lintegral_congr fun x => by rw [← ENNReal.rpow_natCast]; norm_num

lemma agree_count {N : ℕ} (T : Finset K) (f : K → Fin N) : (Finset.univ.filter fun f' : K → Fin N => ∀ i ∈ T, f i = f' i).card = N ^ (Fintype.card K - T.card) := by
  have : (Finset.univ.filter fun f' : K → Fin N => ∀ i ∈ T, f i = f' i) = Fintype.piFinset fun i => if i ∈ T then {f i} else Finset.univ := by
    ext f'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    split_ifs with h <;> simp [h, eq_comm]
  rw [this, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ T then ({f i} : Finset (Fin N)) else Finset.univ).card = if i ∈ T then 1 else N := fun i => by split_ifs <;> simp
  simp only [this]; rw [Finset.prod_ite]; simp [Finset.filter_not, Finset.card_sdiff]

/-- **A bound for the probability that no tuple is good.** -/
theorem hit_prob {n m N : ℕ} (hm : 0 < m) (hN : 0 < N) (hn : Fintype.card K * N ≤ n) {S : Matrix (K ⊕ K) (K ⊕ K) ℝ} (hS : S.PosDef) {U : Set (Matrix (K ⊕ K) (K ⊕ K) ℝ)} (hU : MeasurableSet U) {c : Finset K → ℝ}
    (hc : ∀ T, ∀ G ∈ U, slope (onSet (fun z => grp z ∈ T) S) G ≤ c T) :
    (multivariateGaussian 0 (copies m S) {y | empCov (m := m) y ∈ U}).toReal ^ 2 ≤
      (∑ T : Finset K, Real.exp (m * c T / 2) / (N:ℝ) ^ T.card) * (model (Fin n ⊕ Fin n) m {x | ∃ a : K → Fin n, Function.Injective a ∧ tupleGram (dbl a) x ∈ U}).toReal := by
  classical
  obtain ⟨e⟩ : Nonempty (K × Fin N ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let a : (K → Fin N) → K → Fin n := fun f i => e (i, f i)
  have ai : ∀ f, Function.Injective (a f) := fun f i j h => (Prod.ext_iff.1 (e.injective h)).1
  let X : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m) → ℝ≥0∞ := fun x => ∑ f, tupleHit S U (dbl (a f)) x
  have mh : ∀ f, Measurable (tupleHit (m := m) S U (dbl (a f))) := fun f => hit_meas hm hS hU _
  have mX : Measurable X := Finset.measurable_fun_sum _ fun f _ => mh f
  let A : Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) := {x | ∃ a : K → Fin n, Function.Injective a ∧ tupleGram (dbl a) x ∈ U}
  have mA : MeasurableSet A := by
    have : A = ⋃ a : K → Fin n, ⋃ _ : Function.Injective a, {x | tupleGram (dbl a) x ∈ U} := by ext x; simp [A]
    rw [this]; exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => (gram_meas.comp (pull_meas _)) hU
  have off : ∀ x ∉ A, X x = 0 := fun x hx => Finset.sum_eq_zero fun f _ => by
    rw [tupleHit, Set.indicator_of_notMem fun h => hx ⟨a f, ai f, h⟩, mul_zero]
  have sm := second_moment (model (Fin n ⊕ Fin n) m) mX mA off
  set q := multivariateGaussian 0 (copies m S) {y | empCov (m := m) y ∈ U} with hq
  set k := Fintype.card K with hk
  have mean : ∫⁻ x, X x ∂(model (Fin n ⊕ Fin n) m) = (N:ℝ≥0∞) ^ k * q := by
    simp only [X]; rw [lintegral_finsetSum _ fun f _ => mh f]
    simp only [tupleHit_mean hm hS hU (dbl_inj (ai _))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  -- pairs of tuples
  have pair : ∀ f f', ∫⁻ x, tupleHit S U (dbl (a f)) x * tupleHit S U (dbl (a f')) x ∂(model (Fin n ⊕ Fin n) m) ≤ ENNReal.ofReal (Real.exp (m * c (Finset.univ.filter fun i => f i = f' i) / 2)) := fun f f' => by
    refine hit_two hm hS hU (dbl_inj (ai f)) (dbl_inj (ai f')) (fun z => grp z ∈ Finset.univ.filter fun i => f i = f' i) (fun i j => ?_) (onSet_pos hS) (hc _)
    have b : ∀ i j, a f' i = a f j ↔ i = j ∧ f i = f' i := fun i j => by
      simp only [a, e.injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h.symm⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h.symm⟩
    rcases i with i | i <;> rcases j with j | j <;> simp [dbl, grp, b]
  have sq : ∫⁻ x, X x ^ 2 ∂(model (Fin n ⊕ Fin n) m) ≤ ENNReal.ofReal ((N:ℝ) ^ (2 * k) * ∑ T : Finset K, Real.exp (m * c T / 2) / (N:ℝ) ^ T.card) := by
    have ex : ∀ x, X x ^ 2 = ∑ f, ∑ f', tupleHit S U (dbl (a f)) x * tupleHit S U (dbl (a f')) x := fun x => by rw [_root_.sq, Finset.sum_mul_sum]
    simp only [ex]
    have m2 : ∀ f f', Measurable fun x => tupleHit S U (dbl (a f)) x * tupleHit S U (dbl (a f')) x := fun f f' => (mh f).mul (mh f')
    have m3 : ∀ f, Measurable fun x => ∑ f', tupleHit S U (dbl (a f)) x * tupleHit S U (dbl (a f')) x := fun f => Finset.measurable_fun_sum _ fun f' _ => m2 f f'
    rw [lintegral_finsetSum _ fun f _ => m3 f]
    have ex2 : ∀ f, ∫⁻ x, ∑ f', tupleHit S U (dbl (a f)) x * tupleHit S U (dbl (a f')) x ∂(model (Fin n ⊕ Fin n) m) ≤ ENNReal.ofReal (∑ T : Finset K, (N:ℝ) ^ (k - T.card) * Real.exp (m * c T / 2)) := fun f => by
      rw [lintegral_finsetSum _ fun f' _ => m2 f f']
      refine (Finset.sum_le_sum fun f' _ => pair f f').trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ ∑ f' : K → Fin N, ∑ T : Finset K, if ∀ i ∈ T, f i = f' i then Real.exp (m * c T / 2) else 0 := by
            refine Finset.sum_le_sum fun f' _ => ?_
            have := Finset.single_le_sum (f := fun T : Finset K => if ∀ i ∈ T, f i = f' i then Real.exp (m * c T / 2) else 0) (fun T _ => by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]) (Finset.mem_univ (Finset.univ.filter fun i => f i = f' i))
            rwa [if_pos (by simp)] at this
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, agree_count, nsmul_eq_mul]; push_cast; rfl
    refine (Finset.sum_le_sum fun f _ => ex2 f).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have Tk : T.card ≤ k := Finset.card_le_univ T
    have : (N:ℝ) ^ (2 * k) = N ^ k * N ^ (k - T.card) * N ^ T.card := by rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
    have nz : (N:ℝ) ^ T.card ≠ 0 := by positivity
    rw [this]; push_cast; field_simp; rfl
  rw [mean] at sm
  have fin := sm.trans (mul_le_mul' sq le_rfl)
  have r0 : 0 ≤ ∑ T : Finset K, Real.exp (m * c T / 2) / (N:ℝ) ^ T.card := Finset.sum_nonneg fun T _ => by positivity
  have re := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)) fin
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_pow, ← pow_mul, mul_comm k 2, mul_assoc] at re
  exact le_of_mul_le_mul_left re (by positivity)

lemma close_real {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {U : Set (Matrix ι ι ℝ)} (hU : U ∈ 𝓝 S) (mU : MeasurableSet U) :
    Tendsto (fun m : ℕ => (multivariateGaussian 0 (copies m S) {y | empCov (m := m) y ∈ U}).toReal) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨M, hM⟩ := eventually_atTop.1 (gram_close hS hU (half_pos ε0))
  refine ⟨M, fun m hm => ?_⟩
  have h := hM m hm
  have mm : MeasurableSet {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∈ U} := gram_meas mU
  have e : {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∉ U} = {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∈ U}ᶜ := rfl
  have h1 : (multivariateGaussian 0 (copies m S)).real {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∈ U}ᶜ ≤ ε / 2 := by
    rw [← e, measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [probReal_compl_eq_one_sub mm] at h1
  have h2 : (multivariateGaussian 0 (copies m S)).real {y : EuclideanSpace ℝ (ι × Fin m) | empCov (m := m) y ∈ U} ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, ← measureReal_def, abs_of_nonpos (by linarith)]; linarith

/-- **Cheap matrices occur.** -/
theorem cheap_occurs [Nonempty K] {m : ℕ → ℕ} {l : ℝ} (l0 : 0 < l) (lim : Tendsto (fun n : ℕ => (m n : ℝ) / Real.log n) atTop (𝓝 l)) {S : Matrix (K ⊕ K) (K ⊕ K) ℝ} (hS : S.PosDef)
    (hd : ∀ T : Finset K, T.Nonempty → l * defect (fun z => grp z ∈ T) S / 2 < T.card) {U : Set (Matrix (K ⊕ K) (K ⊕ K) ℝ)} (hU : U ∈ 𝓝 S) :
    Tendsto (fun n : ℕ => (model (Fin n ⊕ Fin n) (m n) {x | ∃ a : K → Fin n, Function.Injective a ∧ tupleGram (dbl a) x ∈ U}).toReal) atTop (𝓝 1) := by
  classical
  have pickc : ∀ T : Finset K, ∃ c : ℝ, (T = ∅ → c = 0) ∧ (T.Nonempty → defect (fun z => grp z ∈ T) S < c ∧ l * c / 2 < T.card) := fun T => by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨0, fun _ => rfl, fun h' => absurd h h'.ne_empty⟩
    · have : defect (fun z => grp z ∈ T) S < 2 * T.card / l := by rw [lt_div_iff₀ l0]; linarith [hd T h]
      obtain ⟨c, c1, c2⟩ := exists_between this
      exact ⟨c, fun h' => absurd h' h.ne_empty, fun _ => ⟨c1, by rw [lt_div_iff₀ l0] at c2; linarith⟩⟩
  choose c c0 cT using pickc
  let V : Set (Matrix (K ⊕ K) (K ⊕ K) ℝ) := interior U ∩ ⋂ T : {T : Finset K // T.Nonempty}, {G | slope (onSet (fun z => grp z ∈ T.1) S) G < c T.1}
  have oV : IsOpen V := isOpen_interior.inter (isOpen_iInter_of_finite fun T => isOpen_lt (slope_cont _) continuous_const)
  have SV : S ∈ V := ⟨mem_interior_iff_mem_nhds.2 hU, Set.mem_iInter.2 fun T => by rw [Set.mem_ofPred_eq, slope_self hS]; exact (cT T.1 T.2).1⟩
  have hc : ∀ T, ∀ G ∈ V, slope (onSet (fun z => grp z ∈ T) S) G ≤ c T := fun T G hG => by
    rcases T.eq_empty_or_nonempty with h | h
    · subst h; rw [c0 ∅ rfl]
      have : onSet (fun z : K ⊕ K => grp z ∈ (∅ : Finset K)) S = 1 := by simp [onSet]
      rw [this, slope]; simp
    · exact (Set.mem_iInter.1 hG.2 ⟨T, h⟩).le
  set k := Fintype.card K with hk
  have k0 : 0 < k := Fintype.card_pos
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have mt : Tendsto m atTop atTop := by
    have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ((lg.atTop_mul_pos l0 lim).congr' ?_)
    filter_upwards [eventually_gt_atTop 1] with n hn
    have := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n); field_simp
  have ql := (close_real hS.posSemidef (oV.mem_nhds SV) oV.measurableSet).comp mt
  have rho : Tendsto (fun n : ℕ => ∑ T : Finset K, Real.exp (m n * c T / 2) / ((n / k : ℕ) : ℝ) ^ T.card) atTop (𝓝 1) := by
    have : (1:ℝ) = ∑ T : Finset K, if T = ∅ then 1 else 0 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun T _ => ?_
    split_ifs with h
    · subst h; simp [c0 ∅ rfl]
    · have hT := cT T (Finset.nonempty_iff_ne_empty.2 h)
      have g := (growth (p := -(T.card : ℝ)) (d := -c T) lim (by linarith [hT.2])).const_mul ((2 * k : ℝ) ^ T.card)
      rw [mul_zero] at g
      refine squeeze_zero' (.of_forall fun n => by positivity) ?_ g
      filter_upwards [eventually_ge_atTop k] with n hn
      have N1 : 1 ≤ n / k := (Nat.one_le_div_iff k0).2 hn
      have nk : (n:ℝ) ≤ 2 * k * (n / k : ℕ) := by
        have := Nat.lt_mul_div_succ n k0
        have : n ≤ 2 * k * (n / k) := by nlinarith
        exact_mod_cast this
      have n0 : (0:ℝ) < n := by exact_mod_cast k0.trans_le hn
      have N0 : (0:ℝ) < (n / k : ℕ) := by exact_mod_cast N1
      rw [Real.rpow_neg n0.le, Real.rpow_natCast, show -(m n * -c T / 2) = m n * c T / 2 by ring, div_eq_mul_inv, mul_comm, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ n0.le (by linarith) _
  have low : Tendsto (fun n : ℕ => (multivariateGaussian 0 (copies (m n) S) {y | empCov (m := m n) y ∈ V}).toReal ^ 2 / ∑ T : Finset K, Real.exp (m n * c T / 2) / ((n / k : ℕ) : ℝ) ^ T.card) atTop (𝓝 1) := by
    have := (ql.pow 2).div rho one_ne_zero
    rw [one_pow, div_one] at this; exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ (.of_forall fun n => by
    have := prob_le_one (μ := model (Fin n ⊕ Fin n) (m n)) (s := {x | ∃ a : K → Fin n, Function.Injective a ∧ tupleGram (dbl a) x ∈ U})
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this))
  filter_upwards [m_pos l0 lim, eventually_ge_atTop k] with n mp hn
  have N1 : 0 < n / k := (Nat.one_le_div_iff k0).2 hn
  have h := hit_prob (n := n) mp N1 (Nat.mul_div_le n k) hS oV.measurableSet hc
  have N2 : (0:ℝ) < (n / k : ℕ) := by exact_mod_cast N1
  have rp : 0 < ∑ T : Finset K, Real.exp (m n * c T / 2) / ((n / k : ℕ) : ℝ) ^ T.card := Finset.sum_pos (fun T _ => div_pos (Real.exp_pos _) (pow_pos N2 _)) Finset.univ_nonempty
  rw [div_le_iff₀ rp, mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x ⟨a, ha, hx⟩ => ⟨a, ha, interior_subset hx.1⟩)) rp.le)

end BlendAudit
