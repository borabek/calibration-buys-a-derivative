import BlendAudit.BalancedSigns
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Half of the directions

`J` visits, `M` groups, and at each visit a law for every group. On a space of about half of all directions `y` the mean over the visits of the squared norm of
`∑ y_i F_i` is at most `512 min(J, M) / M |y|²`.
One visit: `2 b` equations bring the squared norm down to `M / b² |y|²`. All visits: only the trace is added up. The trace of a form on a subspace splits along a chain of subspaces.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

section trace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The operator on a subspace, followed by the projection back to it. -/
noncomputable def compress (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) : V →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ (A ∘ₗ V.subtype)

lemma compress_inner (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) (x y : V) : ⟪compress A V x, y⟫_ℝ = ⟪A x, (y : E)⟫_ℝ := by
  simp [compress]

/-- The trace of a form on a subspace. -/
noncomputable def traceOn (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) : ℝ := LinearMap.trace ℝ V (compress A V)

lemma traceOn_eq (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) : traceOn A V = LinearMap.trace ℝ E (A ∘ₗ V.starProjection.toLinearMap) := by
  rw [traceOn, compress, LinearMap.trace_comp_comm']; rfl

lemma traceOn_split (A : E →ₗ[ℝ] E) {V' V : Submodule ℝ E} (h : V' ≤ V) : traceOn A V = traceOn A V' + traceOn A (V'ᗮ ⊓ V) := by
  have key : V.starProjection.toLinearMap = V'.starProjection.toLinearMap + (V'ᗮ ⊓ V).starProjection.toLinearMap := by
    ext x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (V.add_mem (h (V'.starProjection_apply_mem x)) (Submodule.mem_inf.1 ((V'ᗮ ⊓ V).starProjection_apply_mem x)).2) fun w hw => ?_
    have hb := (Submodule.mem_inf.1 ((V'ᗮ ⊓ V).starProjection_apply_mem x)).1
    have w1 := V'.starProjection_apply_mem w
    have w2 : w - V'.starProjection w ∈ V'ᗮ ⊓ V := Submodule.mem_inf.2 ⟨V'.sub_starProjection_mem_orthogonal w, V.sub_mem hw (h w1)⟩
    have a := V'.starProjection_inner_eq_zero x _ w1
    have b := (V'ᗮ ⊓ V).starProjection_inner_eq_zero x _ w2
    have c := Submodule.inner_left_of_mem_orthogonal w1 hb
    have d := Submodule.inner_right_of_mem_orthogonal (V'.starProjection_apply_mem x) (Submodule.mem_inf.1 w2).1
    have e : w = V'.starProjection w + (w - V'.starProjection w) := by abel
    show ⟪x - (V'.starProjection x + (V'ᗮ ⊓ V).starProjection x), w⟫_ℝ = 0
    rw [inner_sub_left] at a b
    rw [e, inner_add_right, inner_sub_left, inner_sub_left, inner_add_left, inner_add_left]
    linarith
  rw [traceOn_eq, traceOn_eq, traceOn_eq, key, LinearMap.comp_add, map_add]

lemma traceOn_le (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) {c : ℝ} (h : ∀ y ∈ V, ⟪A y, y⟫_ℝ ≤ c * ‖y‖ ^ 2) : traceOn A V ≤ c * finrank ℝ V := by
  rw [traceOn, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V)]
  calc _ ≤ ∑ _i : Fin (finrank ℝ V), c := sum_le_sum fun i _ => by
        rw [real_inner_comm, compress_inner]
        have := h _ (stdOrthonormalBasis ℝ V i).2
        have n1 : ‖(stdOrthonormalBasis ℝ V i : E)‖ = 1 := (stdOrthonormalBasis ℝ V).norm_eq_one i
        rwa [n1, one_pow, mul_one] at this
    _ = _ := by simp [mul_comm]

lemma traceOn_sum {J : Type*} [Fintype J] (A : J → E →ₗ[ℝ] E) (q : J → ℝ) (V : Submodule ℝ E) : traceOn (∑ j, q j • A j) V = ∑ j, q j * traceOn (A j) V := by
  classical
  have e : (∑ j, q j • A j) ∘ₗ V.starProjection.toLinearMap = ∑ j, q j • (A j ∘ₗ V.starProjection.toLinearMap) := by ext x; simp [LinearMap.sum_apply]
  simp only [traceOn_eq, e, map_sum, map_smul, smul_eq_mul]

lemma finrank_inf_ge (V W : Submodule ℝ E) : finrank ℝ V + finrank ℝ W ≤ finrank ℝ (V ⊓ W : Submodule ℝ E) + finrank ℝ E := by
  have := Submodule.finrank_sup_add_finrank_inf_eq V W
  have := Submodule.finrank_le (V ⊔ W); omega

/-- **Chain.** If `2 b` equations bring the form down to `c / b²` for every `b`, then its trace on a space where it is at most `c / a²` is at most `8 c / a`. -/
lemma traceOn_chain (A : E →ₗ[ℝ] E) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ b : ℕ, 1 ≤ b → ∃ W : Submodule ℝ E, finrank ℝ E ≤ finrank ℝ W + 2 * b ∧ ∀ y ∈ W, ⟪A y, y⟫_ℝ ≤ c / (b:ℝ) ^ 2 * ‖y‖ ^ 2) :
    ∀ (n a : ℕ) (V : Submodule ℝ E), 1 ≤ a → finrank ℝ E ≤ 2 ^ n * a → (∀ y ∈ V, ⟪A y, y⟫_ℝ ≤ c / (a:ℝ) ^ 2 * ‖y‖ ^ 2) → traceOn A V ≤ 8 * c / a := by
  intro n
  induction n with
  | zero =>
    intro a V ha hM hV
    have a0 : (0:ℝ) < a := by exact_mod_cast ha
    have hd : (finrank ℝ V : ℝ) ≤ a := by exact_mod_cast (Submodule.finrank_le V).trans (by simpa using hM)
    calc traceOn A V ≤ c / (a:ℝ) ^ 2 * finrank ℝ V := traceOn_le A V hV
      _ ≤ c / (a:ℝ) ^ 2 * a := by gcongr
      _ = c / a := by field_simp
      _ ≤ 8 * c / a := by gcongr; linarith
  | succ n ih =>
    intro a V ha hM hV
    have a0 : (0:ℝ) < a := by exact_mod_cast ha
    obtain ⟨W, hW, hb⟩ := h (2 * a) (by omega)
    have r1 := ih (2 * a) (V ⊓ W) (by omega) (by rw [pow_succ] at hM; linarith) fun y hy => hb y (Submodule.mem_inf.1 hy).2
    have r2 := traceOn_le A ((V ⊓ W)ᗮ ⊓ V) fun y hy => hV y (Submodule.mem_inf.1 hy).2
    have dm := Submodule.finrank_add_inf_finrank_orthogonal (inf_le_left : V ⊓ W ≤ V)
    have dm' := finrank_inf_ge V W
    have hd : (finrank ℝ ((V ⊓ W)ᗮ ⊓ V : Submodule ℝ E) : ℝ) ≤ 4 * a := by exact_mod_cast (by omega : finrank ℝ ((V ⊓ W)ᗮ ⊓ V : Submodule ℝ E) ≤ 4 * a)
    rw [traceOn_split A (inf_le_left : V ⊓ W ≤ V)]
    push_cast at r1
    calc _ ≤ 8 * c / (2 * a) + c / (a:ℝ) ^ 2 * (4 * a) := by
          refine add_le_add r1 (r2.trans ?_); gcongr
      _ = 8 * c / a := by field_simp; ring

/-- **Few large directions.** On a subspace the form is at most `θ` after at most `trace / θ` equations. -/
lemma large_directions (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (h0 : ∀ y, 0 ≤ ⟪A y, y⟫_ℝ) (V : Submodule ℝ E) {τ θ : ℝ} (θ0 : 0 < θ) (hτ : traceOn A V ≤ τ) :
    ∃ U ≤ V, ((finrank ℝ V : ℝ) - finrank ℝ U) * θ ≤ τ ∧ ∀ y ∈ U, ⟪A y, y⟫_ℝ ≤ θ * ‖y‖ ^ 2 := by
  classical
  have hT : (compress A V).IsSymmetric := fun x y => by
    rw [compress_inner, real_inner_comm (compress A V y) x, compress_inner, real_inner_comm]; exact (hA y x).symm
  let b := hT.eigenvectorBasis rfl
  let e := hT.eigenvalues rfl
  have eig : ∀ i, compress A V (b i) = e i • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have e0 : ∀ i, 0 ≤ e i := fun i => by
    have := h0 (b i : E)
    rw [← compress_inner, eig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one] at this; simpa using this
  have tr : traceOn A V = ∑ i, e i := by
    rw [traceOn, LinearMap.trace_eq_sum_inner _ b]
    exact sum_congr rfl fun i _ => by rw [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
  let s : Finset (Fin (finrank ℝ V)) := univ.filter fun i => θ < e i
  have hs : (s.card : ℝ) * θ ≤ τ := by
    calc (s.card : ℝ) * θ = ∑ _i ∈ s, θ := by simp
      _ ≤ ∑ i ∈ s, e i := sum_le_sum fun i hi => (mem_filter.1 hi).2.le
      _ ≤ ∑ i, e i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => e0 i
      _ ≤ τ := tr ▸ hτ
  let L : V →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun i => (innerSL ℝ (b i)).toLinearMap
  have rk : finrank ℝ V ≤ finrank ℝ (LinearMap.ker L) + s.card := by
    have a := LinearMap.finrank_range_add_finrank_ker L
    have b := Submodule.finrank_le (LinearMap.range L)
    simp at b; omega
  refine ⟨(LinearMap.ker L).map V.subtype, Submodule.map_subtype_le V _, ?_, fun y hy => ?_⟩
  · rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).symm]
    have rk' : (finrank ℝ V : ℝ) ≤ finrank ℝ (LinearMap.ker L) + s.card := by exact_mod_cast rk
    have : (finrank ℝ V : ℝ) - finrank ℝ (LinearMap.ker L) ≤ s.card := by linarith
    exact (mul_le_mul_of_nonneg_right this θ0.le).trans hs
  · obtain ⟨v, hv, rfl⟩ := hy
    have hz : ∀ i ∈ s, ⟪b i, v⟫_ℝ = 0 := fun i hi => by have := congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩; simpa [L] using this
    show ⟪A (v : E), (v : E)⟫_ℝ ≤ θ * ‖(v : E)‖ ^ 2
    rw [← compress_inner, ← b.sum_inner_mul_inner (compress A V v) v]
    have nv : ‖(v : E)‖ ^ 2 = ∑ i, ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]; rfl
    rw [nv, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hT v (b i), eig, real_inner_smul_right, real_inner_comm]
    by_cases hi : i ∈ s
    · simp [hz i hi]
    · have : e i ≤ θ := by simpa [s] using hi
      rw [real_inner_comm v (b i)]
      nlinarith [mul_self_nonneg ⟪b i, v⟫_ℝ]

end trace

section visit
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- The mass that a law has in the last stretch of length `h`, in the mean over the place. -/
lemma window (x b : S → ℝ) (hb : ∀ s, 0 ≤ b s) (h1 : ∑ s, b s = 1) {h : ℝ} (h0 : 0 ≤ h) :
    ∫ t in (0:ℝ)..1, (upto x b t - upto x b (t - h)) ≤ h := by
  have n := nice_upto x b
  have n' : Nice fun t => upto x b (t - h) := ⟨n.1.comp (measurable_id.sub_const h), by obtain ⟨C, hC⟩ := n.2; exact ⟨C, fun t => hC _⟩⟩
  rw [intervalIntegral.integral_sub n.integrable n'.integrable, intervalIntegral.integral_comp_sub_right (fun t => upto x b t) h]
  have ii : ∀ a c : ℝ, IntervalIntegrable (fun t => upto x b t) volume a c := fun a c => by
    obtain ⟨C, hC⟩ := n.2
    exact (intervalIntegrable_const (c := C)).mono_fun n.1.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by simpa using (hC t).trans (le_abs_self C))
  rw [intervalIntegral.integral_interval_sub_interval_comm (ii _ _) (ii _ _) (ii _ _)]
  have a : 0 ≤ ∫ t in (0 - h)..0, upto x b t := intervalIntegral.integral_nonneg (by linarith) fun t _ => upto_nonneg hb t
  have c : ∫ t in (1 - h)..1, upto x b t ≤ h := by
    calc _ ≤ ∫ _t in (1 - h)..1, (1:ℝ) := intervalIntegral.integral_mono_on (by linarith) (ii _ _) (by simp) fun t _ => (upto_le hb t).trans h1.le
      _ = h := by simp
  rw [intervalIntegral.integral_symm (0 - h) 0, intervalIntegral.integral_symm (1 - h) 1]
  linarith

/-- **One visit.** With `2 b` equations the signed sum of `N` laws has squared norm at most `N / b² |y|²`. -/
lemma visit_cut (x : S → ℝ) (hx1 : ∀ s, x s ≤ 1) (β : ι → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) (mass : ∀ i, ∑ s, β i s = 1) (b : ℕ) (hb : 1 ≤ b) :
    ∃ τ : Fin b ⊕ Fin b → ℝ, ∀ y : ι → ℝ, (∀ j, signedAt x β (τ j) y = 0) → signedSq x β y ≤ Fintype.card ι / (b:ℝ) ^ 2 * ∑ i, y i ^ 2 := by
  classical
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  let μ : S → ℝ := fun s => ∑ i, β i s
  have μ0 : ∀ s, 0 ≤ μ s := fun s => sum_nonneg fun i _ => hβ i s
  have μu : ∀ t, upto x μ t = ∑ i, upto x (β i) t := fun t => by simp only [upto, μ, sum_mul]; exact sum_comm
  have μ1 : upto x μ 1 = N := by rw [μu, sum_congr rfl fun i _ => (upto_total x (β i) hx1).trans (mass i)]; simp [hN]
  have mle : ∀ t, upto x μ t ≤ N := fun t => by rw [μu]; simpa [hN] using sum_le_sum fun i (_ : i ∈ univ) => (upto_le (x := x) (hβ i) t).trans (mass i).le
  by_cases hz : N = 0
  · refine ⟨fun _ => 0, fun y _ => ?_⟩
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by rw [hN] at hz; exact_mod_cast hz)
    simp [signedSq, signedAt, hz]
  have Np : 0 < N := lt_of_le_of_ne N0 (Ne.symm hz)
  have lev : ∀ j : Fin b, ∃ τ, ((j.val + 1 : ℕ) : ℝ) * (N / b) ≤ upto x μ τ ∧ ∀ t, t < τ → upto x μ t < ((j.val + 1 : ℕ) : ℝ) * (N / b) := fun j => by
    refine exists_shift_level x μ0 (by positivity) (T := 1) ?_
    rw [μ1]
    have : ((j.val + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast j.2
    calc _ ≤ (b:ℝ) * (N / b) := by gcongr
      _ = N := by field_simp
  choose σ hσ hσ' using lev
  let τ : Fin b ⊕ Fin b → ℝ := Sum.elim (fun j => (j.val : ℝ) / b) σ
  refine ⟨τ, fun y hy => ?_⟩
  have mono : ∀ i {s t : ℝ}, s ≤ t → upto x (β i) s ≤ upto x (β i) t := fun i s t h => upto_mono (hβ i) h
  -- the last cut before `t`
  have point : ∀ t ∈ Set.Icc (0:ℝ) 1, signedAt x β t y * signedAt x β t y ≤ N / b * ∑ i, y i ^ 2 * (upto x (β i) t - upto x (β i) (t - 1 / b)) := fun t ht => by
    have p0 : ∃ j : Fin b, (j.val : ℝ) / b ≤ t ∧ t - 1 / b ≤ (j.val : ℝ) / b := by
      have fl := Nat.floor_le (mul_nonneg ht.1 b0.le)
      have lt := Nat.lt_floor_add_one (t * b)
      by_cases h : ⌊t * b⌋₊ < b
      · refine ⟨⟨_, h⟩, (div_le_iff₀ b0).2 fl, ?_⟩
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ b0]; exact lt.le
      · refine ⟨⟨b - 1, by omega⟩, ?_, ?_⟩
        · rw [div_le_iff₀ b0]; refine le_trans ?_ fl; exact_mod_cast (by omega : b - 1 ≤ ⌊t * b⌋₊)
        · have e : (((b - 1 : ℕ) : ℝ)) = b - 1 := by push_cast [Nat.cast_sub hb]; ring
          show t - 1 / b ≤ ((b - 1 : ℕ) : ℝ) / b
          rw [e, sub_div, div_self b0.ne']; linarith [ht.2]
    obtain ⟨p, p1, p2⟩ := p0
    obtain ⟨c, hc, hm⟩ := exists_max_image (univ.filter fun j => τ j ≤ t) τ ⟨.inl p, by simpa [τ] using p1⟩
    have hct : τ c ≤ t := by simpa using hc
    have near : t - 1 / b ≤ τ c := p2.trans (hm (.inl p) (by simpa [τ] using p1))
    have small : ∑ i, (upto x (β i) t - upto x (β i) (τ c)) ≤ N / b := by
      rw [sum_sub_distrib, ← μu, ← μu]
      by_cases ne : (univ.filter fun j : Fin b => σ j ≤ t).Nonempty
      · obtain ⟨j, hj, hj'⟩ := exists_max_image _ (fun j => j.val) ne
        have hjt : σ j ≤ t := by simpa using hj
        have up : ((j.val + 1 : ℕ) : ℝ) * (N / b) ≤ upto x μ (τ c) := (hσ j).trans (upto_mono μ0 (hm (.inr j) (by simpa [τ] using hjt)))
        by_cases hn : j.val + 1 < b
        · have nt : t < σ ⟨j.val + 1, hn⟩ := by
            by_contra h; push Not at h
            have := hj' ⟨j.val + 1, hn⟩ (by simp [h]); simp at this
          have := hσ' _ t nt
          push_cast at this up; linarith
        · have : ((j.val + 1 : ℕ) : ℝ) = b := by exact_mod_cast (by have := j.2; omega : j.val + 1 = b)
          rw [this, mul_div_cancel₀ _ b0.ne'] at up
          have := mle t; have : 0 ≤ N / b := by positivity
          linarith
      · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at ne
        have := hσ' ⟨0, by omega⟩ t (not_le.1 (ne (mem_univ _)))
        have := upto_nonneg (x := x) μ0 (τ c)
        simp at *; linarith
    set d : ι → ℝ := fun i => upto x (β i) t - upto x (β i) (τ c) with hd
    have d0 : ∀ i, 0 ≤ d i := fun i => sub_nonneg.2 (mono i hct)
    have e : signedAt x β t y = ∑ i, y i * d i := by
      have a : ∑ i, y i * upto x (β i) (τ c) = 0 := hy c
      show ∑ i, y i * upto x (β i) t = _
      simp only [hd, mul_sub, sum_sub_distrib, a, sub_zero]
    have cs : (∑ i, y i * d i) ^ 2 ≤ (∑ i, d i) * ∑ i, y i ^ 2 * d i :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => d0 i) (fun i _ => mul_nonneg (sq_nonneg _) (d0 i)) fun i _ => le_of_eq (by ring)
    rw [e, ← sq]
    refine cs.trans ((mul_le_mul_of_nonneg_right small (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (d0 i))).trans ?_)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
    linarith [mono i near]
  have nw : ∀ i, Nice fun t => upto x (β i) t - upto x (β i) (t - 1 / b) := fun i =>
    (nice_upto x (β i)).sub ⟨(nice_upto x (β i)).1.comp (measurable_id.sub_const _), by obtain ⟨C, hC⟩ := (nice_upto x (β i)).2; exact ⟨C, fun t => hC _⟩⟩
  have ns : Nice fun t => N / b * ∑ i, y i ^ 2 * (upto x (β i) t - upto x (β i) (t - 1 / b)) := (Nice.const _).mul (Nice.sum _ fun i _ => (Nice.const _).mul (nw i))
  calc signedSq x β y ≤ ∫ t in (0:ℝ)..1, N / b * ∑ i, y i ^ 2 * (upto x (β i) t - upto x (β i) (t - 1 / b)) :=
        intervalIntegral.integral_mono_on zero_le_one ((nice_signed x β y).mul (nice_signed x β y)).integrable ns.integrable point
    _ = N / b * ∑ i, y i ^ 2 * ∫ t in (0:ℝ)..1, (upto x (β i) t - upto x (β i) (t - 1 / b)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => ((Nice.const _).mul (nw i)).integrable]
        simp only [intervalIntegral.integral_const_mul]
    _ ≤ N / b * ∑ i, y i ^ 2 * (1 / b) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
        exact window x (β i) (hβ i) (mass i) (by positivity)
    _ = _ := by rw [← sum_mul]; field_simp

lemma signedSq_nonneg (x : S → ℝ) (β : ι → S → ℝ) (y : ι → ℝ) : 0 ≤ signedSq x β y :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _

lemma signedPolar_comm (x : S → ℝ) (β : ι → S → ℝ) (y z : ι → ℝ) : signedPolar x β y z = signedPolar x β z y :=
  intervalIntegral.integral_congr fun t _ => mul_comm _ _

/-- Without equations the squared norm is at most `N |y|²`. -/
lemma signedSq_le (x : S → ℝ) (β : ι → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) (mass : ∀ i, ∑ s, β i s = 1) (y : ι → ℝ) : signedSq x β y ≤ Fintype.card ι * ∑ i, y i ^ 2 := by
  calc signedSq x β y ≤ ∫ _t in (0:ℝ)..1, (Fintype.card ι : ℝ) * ∑ i, y i ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one ((nice_signed x β y).mul (nice_signed x β y)).integrable (by simp) fun t _ => by
          have cs : (∑ i, y i * upto x (β i) t) ^ 2 ≤ (∑ _i : ι, (1:ℝ)) * ∑ i, (y i * upto x (β i) t) ^ 2 :=
            sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one) (fun i _ => sq_nonneg _) fun i _ => le_of_eq (by ring)
          show (∑ i, y i * upto x (β i) t) * (∑ i, y i * upto x (β i) t) ≤ _
          rw [← sq]; refine cs.trans ?_
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          have a := upto_nonneg (x := x) (hβ i) t
          have b := (upto_le (x := x) (hβ i) t).trans (mass i).le
          rw [mul_pow]; nlinarith [sq_nonneg (y i), mul_nonneg a (sub_nonneg.2 b), mul_nonneg a a]
    _ = _ := by simp

/-- The operator of one visit. -/
noncomputable def visitOp [DecidableEq ι] (x : S → ℝ) (β : ι → S → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun y := WithLp.toLp 2 fun i => signedPolar x β (Pi.single i 1) y.ofLp
  map_add' y z := by ext i; simp
  map_smul' c y := by ext i; simp

lemma visitOp_inner [DecidableEq ι] (x : S → ℝ) (β : ι → S → ℝ) (y z : EuclideanSpace ℝ ι) : ⟪visitOp x β y, z⟫_ℝ = signedPolar x β y.ofLp z.ofLp := by
  have e : z.ofLp = ∑ i, z.ofLp i • (Pi.single i (1:ℝ) : ι → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e, map_sum]
  simp only [map_smul, smul_eq_mul, PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by rw [signedPolar_comm]; simp [visitOp]

/-- **Half of the directions.** For `J` visits and `N` groups, on a space of `N / 2 - 1` directions with sum zero the weighted mean of the squared norms is at most
`512 min(J, N) / N |y|²`. -/
theorem half_directions {J : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ Fintype.card ι) (x : Fin J → S → ℝ) (hx1 : ∀ j s, x j s ≤ 1) (β : Fin J → ι → S → ℝ)
    (hβ : ∀ j i s, 0 ≤ β j i s) (mass : ∀ j i, ∑ s, β j i s = 1) (q : Fin J → ℝ) (q0 : ∀ j, 0 ≤ q j) (q1 : ∑ j, q j = 1) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ ι), Fintype.card ι ≤ 2 * finrank ℝ U + 2 ∧ ∀ y ∈ U, ∑ i, y.ofLp i = 0 ∧
      ∑ j, q j * signedSq (x j) (β j) y.ofLp ≤ 512 * (min J (Fintype.card ι) : ℕ) / Fintype.card ι * ∑ i, y.ofLp i ^ 2 := by
  classical
  set N := Fintype.card ι with hNdef
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have fr : finrank ℝ (EuclideanSpace ℝ ι) = N := finrank_euclideanSpace
  let A : Fin J → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := fun j => visitOp (x j) (β j)
  have form : ∀ j y, ⟪A j y, y⟫_ℝ = signedSq (x j) (β j) y.ofLp := fun j y => visitOp_inner _ _ _ _
  have nrm : ∀ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 = ∑ i, y.ofLp i ^ 2 := fun y => by rw [EuclideanSpace.norm_sq_eq]; simp
  have ker_ge : ∀ {K : Type} [Fintype K] (ℓ : K → (ι → ℝ) →ₗ[ℝ] ℝ), ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), N ≤ finrank ℝ W + Fintype.card K ∧ ∀ y ∈ W, ∀ k, ℓ k y.ofLp = 0 := fun {K} _ ℓ => by
    let L : EuclideanSpace ℝ ι →ₗ[ℝ] (K → ℝ) := LinearMap.pi fun k => (ℓ k).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
    refine ⟨LinearMap.ker L, ?_, fun y hy k => congrFun (LinearMap.mem_ker.1 hy) k⟩
    have a := LinearMap.finrank_range_add_finrank_ker L
    have b := Submodule.finrank_le (LinearMap.range L)
    simp only [finrank_fintype_fun_eq_card] at b; omega
  have cut : ∀ j (b : ℕ), 1 ≤ b → ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ (EuclideanSpace ℝ ι) ≤ finrank ℝ W + 2 * b ∧ ∀ y ∈ W, ⟪A j y, y⟫_ℝ ≤ (N:ℝ) / (b:ℝ) ^ 2 * ‖y‖ ^ 2 := fun j b hb => by
    obtain ⟨τ, hτ⟩ := visit_cut (x j) (hx1 j) (β j) (hβ j) (mass j) b hb
    obtain ⟨W, w1, w2⟩ := ker_ge fun k => signedAt (x j) (β j) (τ k)
    refine ⟨W, by rw [fr]; simpa [two_mul] using w1, fun y hy => ?_⟩
    rw [form, nrm]; exact hτ _ (w2 y hy)
  let B := ∑ j, q j • A j
  have formB : ∀ y, ⟪B y, y⟫_ℝ = ∑ j, q j * signedSq (x j) (β j) y.ofLp := fun y => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, real_inner_smul_left, form]
  have symA : ∀ j, (A j).IsSymmetric := fun j y z => by
    rw [visitOp_inner, real_inner_comm, visitOp_inner, signedPolar_comm]
  have symB : B.IsSymmetric := fun y z => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact sum_congr rfl fun j _ => by rw [symA j y z]
  have posB : ∀ y, 0 ≤ ⟪B y, y⟫_ℝ := fun y => by rw [formB]; exact sum_nonneg fun j _ => mul_nonneg (q0 j) (signedSq_nonneg _ _ _)
  -- a space on which the mean of the traces is small
  obtain ⟨V, a, ha, hV, tr, ratio⟩ : ∃ (V : Submodule ℝ (EuclideanSpace ℝ ι)) (a : ℕ), 1 ≤ a ∧ 3 * N ≤ 4 * finrank ℝ V ∧ (∀ j, traceOn (A j) V ≤ 8 * N / a) ∧
      32 / (a:ℝ) ≤ 512 * (min J N : ℕ) / N := by
    by_cases h : 8 * J ≤ N
    · have hq : 1 ≤ N / (8 * J) := (Nat.one_le_div_iff (by omega)).2 h
      choose W hW hb using fun j => cut j (N / (8 * J)) hq
      have dims : ∀ s : Finset (Fin J), N ≤ finrank ℝ (s.inf W : Submodule ℝ (EuclideanSpace ℝ ι)) + s.card * (2 * (N / (8 * J))) := fun s => by
        induction s using Finset.induction_on with
        | empty => rw [inf_empty, finrank_top, fr]; omega
        | insert j s hj ih =>
          rw [inf_insert, card_insert_of_notMem hj]
          have a := finrank_inf_ge (W j) (s.inf W)
          have b := hW j
          rw [fr] at a b
          rw [add_mul]; omega
      refine ⟨univ.inf W, N / (8 * J), hq, ?_, fun j => ?_, ?_⟩
      · have d := dims univ
        rw [card_univ, Fintype.card_fin] at d
        have : J * (2 * (N / (8 * J))) * 4 ≤ N := by have := Nat.mul_div_le N (8 * J); nlinarith
        omega
      · refine traceOn_chain (A j) N0.le (cut j) N (N / (8 * J)) _ hq ?_ fun y hy => hb j y ((Finset.inf_le (mem_univ j) : univ.inf W ≤ W j) hy)
        rw [fr]; calc N ≤ 2 ^ N := Nat.lt_two_pow_self.le
          _ ≤ 2 ^ N * (N / (8 * J)) := Nat.le_mul_of_pos_right _ hq
      · have lt : N < 16 * J * (N / (8 * J)) := by
          have := Nat.lt_div_mul_add (a := N) (show 0 < 8 * J by omega)
          nlinarith
        have a0 : (0:ℝ) < (N / (8 * J) : ℕ) := by exact_mod_cast hq
        have lt' : (N:ℝ) ≤ 16 * J * (N / (8 * J) : ℕ) := by exact_mod_cast lt.le
        rw [min_eq_left (by omega : J ≤ N), div_le_div_iff₀ a0 N0]; nlinarith
    · refine ⟨⊤, 1, le_rfl, by rw [finrank_top, fr]; omega, fun j => ?_, ?_⟩
      · refine traceOn_chain (A j) N0.le (cut j) N 1 _ le_rfl (by rw [fr]; simpa using Nat.lt_two_pow_self.le) fun y _ => ?_
        rw [form, nrm]; simpa using signedSq_le (x j) (β j) (hβ j) (mass j) y.ofLp
      · have : (N:ℝ) ≤ 16 * (min J N : ℕ) := by exact_mod_cast (by omega : N ≤ 16 * min J N)
        rw [Nat.cast_one, div_one, le_div_iff₀ N0]; linarith
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have trB : traceOn B V ≤ 8 * N / a := by
    rw [traceOn_sum]
    calc _ ≤ ∑ j, q j * (8 * N / a) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tr j) (q0 j)
      _ = _ := by rw [← sum_mul, q1, one_mul]
  obtain ⟨U, -, u2, u3⟩ := large_directions B symB posB V (θ := 32 / a) (by positivity) trB
  have u2' : 4 * finrank ℝ V ≤ 4 * finrank ℝ U + N := by
    have : ((finrank ℝ V : ℝ) - finrank ℝ U) * 32 ≤ 8 * N := by
      have e : ((finrank ℝ V : ℝ) - finrank ℝ U) * (32 / a) = ((finrank ℝ V : ℝ) - finrank ℝ U) * 32 / a := by ring
      rw [e] at u2; exact (div_le_div_iff_of_pos_right a0).1 u2
    have : (4 * finrank ℝ V : ℝ) ≤ 4 * finrank ℝ U + N := by linarith
    exact_mod_cast this
  obtain ⟨W, w1, w2⟩ := ker_ge fun _ : Unit => (∑ i, LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
  refine ⟨U ⊓ W, ?_, fun y hy => ⟨by simpa using w2 y (Submodule.mem_inf.1 hy).2 (), ?_⟩⟩
  · have := finrank_inf_ge U W
    rw [fr] at this; simp at w1; omega
  · rw [← formB, ← nrm]
    exact (u3 y (Submodule.mem_inf.1 hy).1).trans (mul_le_mul_of_nonneg_right ratio (sq_nonneg _))

/-- **Half of the directions, with shares.** Let visit `j` count with the square of its share `m j`. For every set `V` of visits half of the directions have a cost of at most
`512 ((∑_V m)² + N ∑_{not V} m²) / N` for each unit of the squared length. -/
theorem half_shares {J : Type*} [Fintype J] [DecidableEq J] (hN : 1 ≤ Fintype.card ι) (x : J → S → ℝ) (hx1 : ∀ j s, x j s ≤ 1) (β : J → ι → S → ℝ)
    (hβ : ∀ j i s, 0 ≤ β j i s) (mass : ∀ j i, ∑ s, β j i s = 1) (m : J → ℝ) (m0 : ∀ j, 0 ≤ m j) (hm : ∃ j, m j ≠ 0) (O : Finset (J)) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ ι), Fintype.card ι ≤ 2 * finrank ℝ U + 2 ∧ ∀ y ∈ U, ∑ i, y.ofLp i = 0 ∧
      ∑ j, m j ^ 2 * signedSq (x j) (β j) y.ofLp ≤ 512 * ((∑ j ∈ O, m j) ^ 2 + Fintype.card ι * ∑ j ∈ Oᶜ, m j ^ 2) / Fintype.card ι * ∑ i, y.ofLp i ^ 2 := by
  classical
  set N := Fintype.card ι with hNdef
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have fr : finrank ℝ (EuclideanSpace ℝ ι) = N := finrank_euclideanSpace
  let A : J → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := fun j => visitOp (x j) (β j)
  have form : ∀ j y, ⟪A j y, y⟫_ℝ = signedSq (x j) (β j) y.ofLp := fun j y => visitOp_inner _ _ _ _
  have nrm : ∀ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 = ∑ i, y.ofLp i ^ 2 := fun y => by rw [EuclideanSpace.norm_sq_eq]; simp
  have ker_ge : ∀ {K : Type} [Fintype K] (ℓ : K → (ι → ℝ) →ₗ[ℝ] ℝ), ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), N ≤ finrank ℝ W + Fintype.card K ∧ ∀ y ∈ W, ∀ k, ℓ k y.ofLp = 0 := fun {K} _ ℓ => by
    let L : EuclideanSpace ℝ ι →ₗ[ℝ] (K → ℝ) := LinearMap.pi fun k => (ℓ k).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
    refine ⟨LinearMap.ker L, ?_, fun y hy k => congrFun (LinearMap.mem_ker.1 hy) k⟩
    have a := LinearMap.finrank_range_add_finrank_ker L
    have b := Submodule.finrank_le (LinearMap.range L)
    simp only [finrank_fintype_fun_eq_card] at b; omega
  have cut : ∀ j (b : ℕ), 1 ≤ b → ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ (EuclideanSpace ℝ ι) ≤ finrank ℝ W + 2 * b ∧ ∀ y ∈ W, ⟪A j y, y⟫_ℝ ≤ (N:ℝ) / (b:ℝ) ^ 2 * ‖y‖ ^ 2 := fun j b hb => by
    obtain ⟨τ, hτ⟩ := visit_cut (x j) (hx1 j) (β j) (hβ j) (mass j) b hb
    obtain ⟨W, w1, w2⟩ := ker_ge fun k => signedAt (x j) (β j) (τ k)
    refine ⟨W, by rw [fr]; simpa [two_mul] using w1, fun y hy => ?_⟩
    rw [form, nrm]; exact hτ _ (w2 y hy)
  let B := ∑ j, m j ^ 2 • A j
  have formB : ∀ y, ⟪B y, y⟫_ℝ = ∑ j, m j ^ 2 * signedSq (x j) (β j) y.ofLp := fun y => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, real_inner_smul_left, form]
  have symA : ∀ j, (A j).IsSymmetric := fun j y z => by
    rw [visitOp_inner, real_inner_comm, visitOp_inner, signedPolar_comm]
  have symB : B.IsSymmetric := fun y z => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact sum_congr rfl fun j _ => by rw [symA j y z]
  have posB : ∀ y, 0 ≤ ⟪B y, y⟫_ℝ := fun y => by rw [formB]; exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (signedSq_nonneg _ _ _)
  set σ := ∑ j ∈ O, m j with hσ
  set R := ∑ j ∈ Oᶜ, m j ^ 2 with hR
  have σ0 : 0 ≤ σ := sum_nonneg fun j _ => m0 j
  have R0 : 0 ≤ R := sum_nonneg fun j _ => sq_nonneg _
  have le1 : ∀ j ∈ O, m j ≤ σ := fun j hj => single_le_sum (fun i _ => m0 i) hj
  have Φ0 : 0 < σ ^ 2 + N * R := by
    obtain ⟨j, hj⟩ := hm
    have hj : 0 < m j := lt_of_le_of_ne (m0 j) (Ne.symm hj)
    by_cases h : j ∈ O
    · have : 0 < σ := hj.trans_le (le1 j h)
      positivity
    · have : 0 < R := (by positivity : 0 < m j ^ 2).trans_le (single_le_sum (f := fun j => m j ^ 2) (fun i _ => sq_nonneg _) (mem_compl.2 h))
      positivity
  -- the budget of a visit is proportional to its share
  let a : J → ℕ := fun j => ⌊N * m j / (8 * σ)⌋₊
  have down : ∀ j (V : Submodule ℝ (EuclideanSpace ℝ ι)), traceOn (A j) V ≤ 8 * N := fun j V => by
    have := traceOn_chain (A j) N0.le (cut j) N 1 V le_rfl (by rw [fr]; simpa using Nat.lt_two_pow_self.le) fun y _ => by
      rw [form, nrm]; simpa using signedSq_le (x j) (β j) (hβ j) (mass j) y.ofLp
    simpa using this
  have cut' : ∀ j, ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), N ≤ finrank ℝ W + 2 * a j ∧ (1 ≤ a j → ∀ y ∈ W, ⟪A j y, y⟫_ℝ ≤ (N:ℝ) / (a j:ℝ) ^ 2 * ‖y‖ ^ 2) := fun j => by
    by_cases h : 1 ≤ a j
    · obtain ⟨W, w1, w2⟩ := cut j (a j) h; exact ⟨W, by rwa [fr] at w1, fun _ => w2⟩
    · exact ⟨⊤, by rw [finrank_top, fr]; omega, fun h' => absurd h' h⟩
  choose W hW hb using cut'
  have dims : ∀ s : Finset (J), N ≤ finrank ℝ (s.inf W : Submodule ℝ (EuclideanSpace ℝ ι)) + ∑ j ∈ s, 2 * a j := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [inf_empty, finrank_top, fr]; omega
    | insert j s hj ih =>
      rw [inf_insert, sum_insert hj]
      have a := finrank_inf_ge (W j) (s.inf W)
      have b := hW j
      rw [fr] at a; omega
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := O.inf W
  have hV : 3 * N ≤ 4 * finrank ℝ V := by
    have d := dims O
    have b : (∑ j ∈ O, 2 * a j) * 4 ≤ N := by
      have : ((∑ j ∈ O, 2 * a j : ℕ) : ℝ) * 4 ≤ N := by
        push_cast
        rw [← mul_sum]
        rcases σ0.eq_or_lt with z | z
        · have : ∀ j, a j = 0 := fun j => by simp [a, ← z]
          simp [this]
        · have h1 : ∑ j ∈ O, (a j : ℝ) ≤ ∑ j ∈ O, N * m j / (8 * σ) := sum_le_sum fun j _ => Nat.floor_le (by have := m0 j; positivity)
          have h2 : ∑ j ∈ O, N * m j / (8 * σ) = N / 8 := by rw [← sum_div, ← mul_sum, ← hσ]; field_simp
          linarith
      exact_mod_cast this
    show 3 * N ≤ 4 * finrank ℝ (O.inf W : Submodule ℝ (EuclideanSpace ℝ ι))
    omega
  have trO : ∀ j ∈ O, m j ^ 2 * traceOn (A j) V ≤ 128 * (σ * m j) := fun j hj => by
    rcases (m0 j).eq_or_lt with z | z
    · rw [← z]; simp
    have s0 : 0 < σ := z.trans_le (le1 j hj)
    by_cases h : 1 ≤ a j
    · have a0 : (0:ℝ) < a j := by exact_mod_cast h
      have t : traceOn (A j) V ≤ 8 * N / a j := by
        refine traceOn_chain (A j) N0.le (cut j) N (a j) _ h ?_ fun y hy => hb j h y ((Finset.inf_le hj : O.inf W ≤ W j) hy)
        rw [fr]; calc N ≤ 2 ^ N := Nat.lt_two_pow_self.le
          _ ≤ 2 ^ N * a j := Nat.le_mul_of_pos_right _ h
      have lt := Nat.lt_floor_add_one ((N:ℝ) * m j / (8 * σ))
      have lt : (N:ℝ) * m j / (8 * σ) < a j + 1 := lt
      have one : (1:ℝ) ≤ a j := by exact_mod_cast h
      rw [div_lt_iff₀ (by positivity)] at lt
      have lt' : (N:ℝ) * m j ≤ 16 * σ * a j := by nlinarith
      calc m j ^ 2 * traceOn (A j) V ≤ m j ^ 2 * (8 * N / a j) := mul_le_mul_of_nonneg_left t (sq_nonneg _)
        _ = 8 * m j * (N * m j) / a j := by ring
        _ ≤ _ := by rw [div_le_iff₀ a0]; nlinarith [mul_le_mul_of_nonneg_left lt' (by positivity : 0 ≤ 8 * m j)]
    · have z' : a j = 0 := by omega
      have lt := (Nat.floor_eq_zero.1 z' : (N:ℝ) * m j / (8 * σ) < 1)
      rw [div_lt_one (by positivity)] at lt
      calc m j ^ 2 * traceOn (A j) V ≤ m j ^ 2 * (8 * N) := mul_le_mul_of_nonneg_left (down j V) (sq_nonneg _)
        _ = 8 * m j * (N * m j) := by ring
        _ ≤ 8 * m j * (8 * σ) := mul_le_mul_of_nonneg_left lt.le (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg σ0 z.le]
  have trB : traceOn B V ≤ 128 * (σ ^ 2 + N * R) := by
    rw [traceOn_sum, ← sum_add_sum_compl O]
    have h1 : ∑ j ∈ O, m j ^ 2 * traceOn (A j) V ≤ 128 * σ ^ 2 := (sum_le_sum trO).trans (le_of_eq (by rw [← mul_sum, ← mul_sum, ← hσ]; ring))
    have h2 : ∑ j ∈ Oᶜ, m j ^ 2 * traceOn (A j) V ≤ 8 * N * R := by
      calc _ ≤ ∑ j ∈ Oᶜ, m j ^ 2 * (8 * N) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (down j V) (sq_nonneg _)
        _ = _ := by rw [← sum_mul, ← hR]; ring
    nlinarith [mul_nonneg N0.le R0]
  obtain ⟨U, -, u2, u3⟩ := large_directions B symB posB V (θ := 512 * (σ ^ 2 + N * R) / N) (by positivity) trB
  have u2' : 4 * finrank ℝ V ≤ 4 * finrank ℝ U + N := by
    have : ((finrank ℝ V : ℝ) - finrank ℝ U) * 4 ≤ N := by
      have e : ((finrank ℝ V : ℝ) - finrank ℝ U) * (512 * (σ ^ 2 + N * R) / N) = 128 * (σ ^ 2 + N * R) * (((finrank ℝ V : ℝ) - finrank ℝ U) * 4 / N) := by ring
      rw [e] at u2
      have := le_of_mul_le_mul_left (u2.trans_eq (mul_one _).symm) (by positivity)
      rwa [div_le_one N0] at this
    have : (4 * finrank ℝ V : ℝ) ≤ 4 * finrank ℝ U + N := by linarith
    exact_mod_cast this
  obtain ⟨W, w1, w2⟩ := ker_ge fun _ : Unit => (∑ i, LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
  refine ⟨U ⊓ W, ?_, fun y hy => ⟨by simpa using w2 y (Submodule.mem_inf.1 hy).2 (), ?_⟩⟩
  · have := finrank_inf_ge U W
    rw [fr] at this; simp at w1; omega
  · rw [← formB, ← nrm]
    exact u3 y (Submodule.mem_inf.1 hy).1

end visit
end BlendAudit
