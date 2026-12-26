import BlendAudit.HalfSpace

/-!
# Laws with any mass, and scales

The count of dimensions for laws whose masses differ from group to group, and a cut of the line into pieces that are treated one by one.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

section law
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- The mass in the last stretch of length `h`, for a law of any mass. -/
lemma window_mass (x b : S → ℝ) (hb : ∀ s, 0 ≤ b s) {h : ℝ} (h0 : 0 ≤ h) : ∫ t in (0:ℝ)..1, (upto x b t - upto x b (t - h)) ≤ h * ∑ s, b s := by
  by_cases z : ∑ s, b s = 0
  · have : ∀ s, b s = 0 := fun s => (sum_eq_zero_iff_of_nonneg fun s _ => hb s).1 z s (mem_univ s)
    simp [upto, this]
  · have p : 0 < ∑ s, b s := lt_of_le_of_ne (sum_nonneg fun s _ => hb s) (Ne.symm z)
    have := window x (fun s => b s / ∑ r, b r) (fun s => div_nonneg (hb s) p.le) (by rw [← sum_div]; exact div_self z) h0
    have e : ∀ t, upto x (fun s => b s / ∑ r, b r) t = upto x b t / ∑ r, b r := fun t => by simp only [upto, sum_div]; exact sum_congr rfl fun s _ => by ring
    simp only [e, ← sub_div] at this
    rwa [intervalIntegral.integral_div, div_le_iff₀ p] at this

/-- With `2 b` equations the signed sum of laws has squared norm at most `N H / b² |y|²`, where `N` is the total mass and `H` the largest one. -/
lemma mass_cut (x : S → ℝ) (hx1 : ∀ s, x s ≤ 1) (β : ι → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) {N H : ℝ} (hN : ∑ i, ∑ s, β i s ≤ N) (hH : ∀ i, ∑ s, β i s ≤ H) (b : ℕ) (hb : 1 ≤ b) :
    ∃ τ : Fin b ⊕ Fin b → ℝ, ∀ y : ι → ℝ, (∀ j, signedAt x β (τ j) y = 0) → signedSq x β y ≤ N * H / (b:ℝ) ^ 2 * ∑ i, y i ^ 2 := by
  classical
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  let μ : S → ℝ := fun s => ∑ i, β i s
  have μ0 : ∀ s, 0 ≤ μ s := fun s => sum_nonneg fun i _ => hβ i s
  have μu : ∀ t, upto x μ t = ∑ i, upto x (β i) t := fun t => by simp only [upto, μ, sum_mul]; exact sum_comm
  have m0 : ∀ i, 0 ≤ ∑ s, β i s := fun i => sum_nonneg fun s _ => hβ i s
  set P := ∑ i, ∑ s, β i s with hP
  have μ1 : upto x μ 1 = P := by rw [μu]; exact sum_congr rfl fun i _ => upto_total x (β i) hx1
  have mle : ∀ t, upto x μ t ≤ P := fun t => by rw [μu]; exact sum_le_sum fun i (_ : i ∈ univ) => upto_le (x := x) (hβ i) t
  have P0 : 0 ≤ P := sum_nonneg fun i _ => m0 i
  have goal : ∀ y : ι → ℝ, P * ∑ i, y i ^ 2 * ∑ s, β i s ≤ N * H * ∑ i, y i ^ 2 := fun y => by
    have a : ∑ i, y i ^ 2 * ∑ s, β i s ≤ H * ∑ i, y i ^ 2 := by rw [mul_sum]; exact sum_le_sum fun i _ => by nlinarith [hH i, sq_nonneg (y i)]
    have a0 : 0 ≤ ∑ i, y i ^ 2 * ∑ s, β i s := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (m0 i)
    calc _ ≤ N * (H * ∑ i, y i ^ 2) := mul_le_mul hN a a0 (P0.trans hN)
      _ = _ := by ring
  by_cases hz : P = 0
  · refine ⟨fun _ => 0, fun y _ => ?_⟩
    have a : ∀ i, ∑ s, β i s = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => m0 i).1 hz i (mem_univ i)
    have b' : ∀ i s, β i s = 0 := fun i s => (sum_eq_zero_iff_of_nonneg fun s _ => hβ i s).1 (a i) s (mem_univ s)
    have e : signedSq x β y = 0 := by
      have : ∀ t, signedAt x β t y = 0 := fun t => by show ∑ i, y i * upto x (β i) t = 0; simp [upto, b']
      simp [signedSq, this]
    have := goal y
    rw [hz, zero_mul] at this
    rw [e, div_mul_eq_mul_div]; positivity
  have Pp : 0 < P := lt_of_le_of_ne P0 (Ne.symm hz)
  have lev : ∀ j : Fin b, ∃ τ, ((j.val + 1 : ℕ) : ℝ) * (P / b) ≤ upto x μ τ ∧ ∀ t, t < τ → upto x μ t < ((j.val + 1 : ℕ) : ℝ) * (P / b) := fun j => by
    refine exists_shift_level x μ0 (by positivity) (T := 1) ?_
    rw [μ1]
    have : ((j.val + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast j.2
    calc _ ≤ (b:ℝ) * (P / b) := by gcongr
      _ = P := by field_simp
  choose σ hσ hσ' using lev
  let τ : Fin b ⊕ Fin b → ℝ := Sum.elim (fun j => (j.val : ℝ) / b) σ
  refine ⟨τ, fun y hy => ?_⟩
  have mono : ∀ i {s t : ℝ}, s ≤ t → upto x (β i) s ≤ upto x (β i) t := fun i s t h => upto_mono (hβ i) h
  have point : ∀ t ∈ Set.Icc (0:ℝ) 1, signedAt x β t y * signedAt x β t y ≤ P / b * ∑ i, y i ^ 2 * (upto x (β i) t - upto x (β i) (t - 1 / b)) := fun t ht => by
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
    have small : ∑ i, (upto x (β i) t - upto x (β i) (τ c)) ≤ P / b := by
      rw [sum_sub_distrib, ← μu, ← μu]
      by_cases ne : (univ.filter fun j : Fin b => σ j ≤ t).Nonempty
      · obtain ⟨j, hj, hj'⟩ := exists_max_image _ (fun j => j.val) ne
        have hjt : σ j ≤ t := by simpa using hj
        have up : ((j.val + 1 : ℕ) : ℝ) * (P / b) ≤ upto x μ (τ c) := (hσ j).trans (upto_mono μ0 (hm (.inr j) (by simpa [τ] using hjt)))
        by_cases hn : j.val + 1 < b
        · have nt : t < σ ⟨j.val + 1, hn⟩ := by
            by_contra h; push Not at h
            have := hj' ⟨j.val + 1, hn⟩ (by simp [h]); simp at this
          have := hσ' _ t nt
          push_cast at this up; linarith
        · have : ((j.val + 1 : ℕ) : ℝ) = b := by exact_mod_cast (by have := j.2; omega : j.val + 1 = b)
          rw [this, mul_div_cancel₀ _ b0.ne'] at up
          have := mle t; have : 0 ≤ P / b := by positivity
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
  have ns : Nice fun t => P / b * ∑ i, y i ^ 2 * (upto x (β i) t - upto x (β i) (t - 1 / b)) := (Nice.const _).mul (Nice.sum _ fun i _ => (Nice.const _).mul (nw i))
  calc signedSq x β y ≤ ∫ t in (0:ℝ)..1, P / b * ∑ i, y i ^ 2 * (upto x (β i) t - upto x (β i) (t - 1 / b)) :=
        intervalIntegral.integral_mono_on zero_le_one ((nice_signed x β y).mul (nice_signed x β y)).integrable ns.integrable point
    _ = P / b * ∑ i, y i ^ 2 * ∫ t in (0:ℝ)..1, (upto x (β i) t - upto x (β i) (t - 1 / b)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => ((Nice.const _).mul (nw i)).integrable]
        simp only [intervalIntegral.integral_const_mul]
    _ ≤ P / b * ∑ i, y i ^ 2 * (1 / b * ∑ s, β i s) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
        exact window_mass x (β i) (hβ i) (by positivity)
    _ = (P * ∑ i, y i ^ 2 * ∑ s, β i s) / (b:ℝ) ^ 2 := by
        have : ∀ i, y i ^ 2 * (1 / (b:ℝ) * ∑ s, β i s) = 1 / b * (y i ^ 2 * ∑ s, β i s) := fun i => by ring
        simp only [this, ← mul_sum]; field_simp
    _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (goal y) (by positivity)

/-- **Many forms at once.** Every form gets its own number `a e` of equations. What is left after further equations `ℓ` and the few largest directions is small. -/
theorem many_directions {E K : Type*} [Fintype E] [Fintype K] (x : E → S → ℝ) (hx1 : ∀ e s, x e s ≤ 1) (β : E → ι → S → ℝ) (hβ : ∀ e i s, 0 ≤ β e i s)
    (N H : E → ℝ) (hN : ∀ e, ∑ i, ∑ s, β e i s ≤ N e) (hH : ∀ e i, ∑ s, β e i s ≤ H e) (H0 : ∀ e, 0 ≤ H e) (q : E → ℝ) (q0 : ∀ e, 0 ≤ q e) (a : E → ℕ) (ha : ∀ e, 1 ≤ a e)
    (ℓ : K → (ι → ℝ) →ₗ[ℝ] ℝ) {τ θ : ℝ} (θ0 : 0 < θ) (tr : ∑ e, q e * (8 * (N e * H e) / a e) ≤ τ) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ ι), (Fintype.card ι : ℝ) ≤ finrank ℝ U + (∑ e, 2 * a e : ℕ) + Fintype.card K + τ / θ ∧
      ∀ y ∈ U, (∀ k, ℓ k y.ofLp = 0) ∧ ∑ e, q e * signedSq (x e) (β e) y.ofLp ≤ θ * ∑ i, y.ofLp i ^ 2 := by
  classical
  set n := Fintype.card ι with hn
  have N0 : ∀ e, 0 ≤ N e := fun e => (sum_nonneg fun i _ => sum_nonneg fun s _ => hβ e i s).trans (hN e)
  have fr : finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  let A : E → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := fun e => visitOp (x e) (β e)
  have form : ∀ e y, ⟪A e y, y⟫_ℝ = signedSq (x e) (β e) y.ofLp := fun e y => visitOp_inner _ _ _ _
  have nrm : ∀ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 = ∑ i, y.ofLp i ^ 2 := fun y => by rw [EuclideanSpace.norm_sq_eq]; simp
  have ker_ge : ∀ {K : Type _} [Fintype K] (ℓ : K → (ι → ℝ) →ₗ[ℝ] ℝ), ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), n ≤ finrank ℝ W + Fintype.card K ∧ ∀ y ∈ W, ∀ k, ℓ k y.ofLp = 0 := fun {K} _ ℓ => by
    let L : EuclideanSpace ℝ ι →ₗ[ℝ] (K → ℝ) := LinearMap.pi fun k => (ℓ k).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
    refine ⟨LinearMap.ker L, ?_, fun y hy k => congrFun (LinearMap.mem_ker.1 hy) k⟩
    have a := LinearMap.finrank_range_add_finrank_ker L
    have b := Submodule.finrank_le (LinearMap.range L)
    simp only [finrank_fintype_fun_eq_card] at b; omega
  have cut : ∀ e (b : ℕ), 1 ≤ b → ∃ W : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ (EuclideanSpace ℝ ι) ≤ finrank ℝ W + 2 * b ∧ ∀ y ∈ W, ⟪A e y, y⟫_ℝ ≤ N e * H e / (b:ℝ) ^ 2 * ‖y‖ ^ 2 := fun e b hb => by
    obtain ⟨τ, hτ⟩ := mass_cut (x e) (hx1 e) (β e) (hβ e) (hN e) (hH e) b hb
    let L : EuclideanSpace ℝ ι →ₗ[ℝ] (Fin b ⊕ Fin b → ℝ) := LinearMap.pi fun k => (signedAt (x e) (β e) (τ k)).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
    refine ⟨LinearMap.ker L, ?_, fun y hy => ?_⟩
    · have a := LinearMap.finrank_range_add_finrank_ker L
      have b := Submodule.finrank_le (LinearMap.range L)
      simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at b; omega
    · rw [form, nrm]; exact hτ _ fun k => congrFun (LinearMap.mem_ker.1 hy) k
  let B := ∑ e, q e • A e
  have formB : ∀ y, ⟪B y, y⟫_ℝ = ∑ e, q e * signedSq (x e) (β e) y.ofLp := fun y => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, real_inner_smul_left, form]
  have symA : ∀ e, (A e).IsSymmetric := fun e y z => by
    rw [visitOp_inner, real_inner_comm, visitOp_inner, signedPolar_comm]
  have symB : B.IsSymmetric := fun y z => by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact sum_congr rfl fun e _ => by rw [symA e y z]
  have posB : ∀ y, 0 ≤ ⟪B y, y⟫_ℝ := fun y => by rw [formB]; exact sum_nonneg fun e _ => mul_nonneg (q0 e) (signedSq_nonneg _ _ _)
  choose W hW hb using fun e => cut e (a e) (ha e)
  have dims : ∀ s : Finset E, n ≤ finrank ℝ (s.inf W : Submodule ℝ (EuclideanSpace ℝ ι)) + ∑ e ∈ s, 2 * a e := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [inf_empty, finrank_top, fr]; omega
    | insert e s he ih =>
      rw [inf_insert, sum_insert he]
      have a := finrank_inf_ge (W e) (s.inf W)
      have b := hW e
      rw [fr] at a b; omega
  have trB : traceOn B (univ.inf W) ≤ τ := by
    rw [traceOn_sum]
    refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (q0 e)).trans tr
    refine traceOn_chain (A e) (mul_nonneg (N0 e) (H0 e)) (cut e) n (a e) _ (ha e) ?_ fun y hy => hb e y ((Finset.inf_le (mem_univ e) : univ.inf W ≤ W e) hy)
    rw [fr]; calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ n * a e := Nat.le_mul_of_pos_right _ (ha e)
  obtain ⟨U, -, u2, u3⟩ := large_directions B symB posB (univ.inf W) θ0 trB
  obtain ⟨V, v1, v2⟩ := ker_ge ℓ
  refine ⟨U ⊓ V, ?_, fun y hy => ⟨v2 y (Submodule.mem_inf.1 hy).2, ?_⟩⟩
  · have a1 := finrank_inf_ge U V
    rw [fr] at a1
    have a2 := dims univ
    have b1 : (finrank ℝ U : ℝ) + finrank ℝ V ≤ finrank ℝ (U ⊓ V : Submodule ℝ (EuclideanSpace ℝ ι)) + n := by exact_mod_cast a1
    have b2 : (n : ℝ) ≤ finrank ℝ (univ.inf W : Submodule ℝ (EuclideanSpace ℝ ι)) + (∑ e, 2 * a e : ℕ) := by exact_mod_cast a2
    have b3 : (n : ℝ) ≤ finrank ℝ V + Fintype.card K := by exact_mod_cast v1
    have b4 := (le_div_iff₀ θ0).2 u2
    linarith
  · rw [← formB, ← nrm]; exact u3 y (Submodule.mem_inf.1 hy).1

/-! ### Pieces of the line -/

/-- The part of a law strictly between `a` and `a + l`, moved to the unit interval. -/
noncomputable def pieceAt (x : S → ℝ) (a l : ℝ) (s : S) : ℝ := if a < x s ∧ x s < a + l then (x s - a) / l else 0
noncomputable def pieceOf (x : S → ℝ) (b : S → ℝ) (a l : ℝ) (s : S) : ℝ := if a < x s ∧ x s < a + l then b s else 0

omit [Fintype S] in
lemma pieceAt_le (x : S → ℝ) {a l : ℝ} (hl : 0 < l) (s : S) : pieceAt x a l s ≤ 1 := by
  unfold pieceAt; split_ifs with h
  · rw [div_le_one hl]; linarith [h.2]
  · exact zero_le_one

omit [Fintype S] in
lemma pieceOf_nonneg {x b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (a l : ℝ) (s : S) : 0 ≤ pieceOf x b a l s := by
  unfold pieceOf; split_ifs; exacts [hb s, le_rfl]

lemma upto_piece (x b : S → ℝ) {a l r : ℝ} (hl : 0 < l) (r0 : 0 ≤ r) (r1 : r < 1) : upto (pieceAt x a l) (pieceOf x b a l) r = upto x b (a + l * r) - upto x b a := by
  have lr : l * r < l := by nlinarith
  have lr0 : 0 ≤ l * r := mul_nonneg hl.le r0
  rw [upto, upto, upto, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold pieceAt pieceOf step
  by_cases h : a < x s ∧ x s < a + l
  · have e : (x s - a) / l ≤ r ↔ x s ≤ a + l * r := by rw [div_le_iff₀ hl]; constructor <;> intro k <;> linarith
    simp only [h, and_self, ite_true, e, not_le.2 h.1, ite_false, mul_zero, sub_zero]
  · simp only [h, ite_false, zero_mul]
    by_cases h1 : x s ≤ a
    · simp [h1, h1.trans (by linarith : a ≤ a + l * r)]
    · have : ¬ x s ≤ a + l * r := fun k => h ⟨not_le.1 h1, by linarith⟩
      simp [h1, this]

/-- If the signed sum vanishes at the start of a piece, its square over the piece is the square of the piece. -/
lemma signedSq_piece (x : S → ℝ) (β : ι → S → ℝ) {a l : ℝ} (hl : 0 < l) (y : ι → ℝ) (h : signedAt x β a y = 0) :
    ∫ t in a..(a + l), signedAt x β t y * signedAt x β t y = l * signedSq (pieceAt x a l) (fun i => pieceOf x (β i) a l) y := by
  have e := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun t => signedAt x β t y * signedAt x β t y) l a
  rw [mul_zero, add_zero, mul_one] at e
  rw [← e, signedSq]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have : signedAt (pieceAt x a l) (fun i => pieceOf x (β i) a l) r y = signedAt x β (a + l * r) y := by
    show ∑ i, y i * upto (pieceAt x a l) (pieceOf x (β i) a l) r = _
    simp only [upto_piece x _ hl hr.1.le hr.2, mul_sub, sum_sub_distrib]
    change signedAt x β (a + l * r) y - signedAt x β a y = _
    rw [h, sub_zero]
  simp only [this]

/-- **The whole line is the sum of its pieces.** -/
lemma signedSq_pieces (x : S → ℝ) (β : ι → S → ℝ) (e : ℕ → ℝ) (n : ℕ) (e0 : e 0 = 0) (e1 : e n = 1) (hl : ∀ i < n, 0 < e (i + 1) - e i) (y : ι → ℝ) (h : ∀ i < n, signedAt x β (e i) y = 0) :
    signedSq x β y = ∑ i : Fin n, (e (i + 1) - e i) * signedSq (pieceAt x (e i) (e (i + 1) - e i)) (fun g => pieceOf x (β g) (e i) (e (i + 1) - e i)) y := by
  have ii : ∀ a c : ℝ, IntervalIntegrable (fun t => signedAt x β t y * signedAt x β t y) volume a c := fun a c => by
    have nn := (nice_signed x β y).mul (nice_signed x β y)
    obtain ⟨C, hC⟩ := nn.2
    exact (intervalIntegrable_const (c := C)).mono_fun nn.1.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by simpa using (hC t).trans (le_abs_self C))
  have := intervalIntegral.sum_integral_adjacent_intervals (a := e) (n := n) fun i _ => ii (e i) (e (i + 1))
  rw [e0, e1] at this
  rw [signedSq, ← this, ← Fin.sum_univ_eq_sum_range (fun i => ∫ t in (e i)..(e (i + 1)), signedAt x β t y * signedAt x β t y)]
  refine sum_congr rfl fun i _ => ?_
  rw [← signedSq_piece x β (hl i i.2) y (h i i.2), add_sub_cancel]

/-- The pieces have no more mass than the whole. -/
lemma pieces_mass (x b : S → ℝ) (hb : ∀ s, 0 ≤ b s) (e : ℕ → ℝ) (n : ℕ) (he : Monotone e) : ∑ i : Fin n, ∑ s, pieceOf x b (e i) (e (i + 1) - e i) s ≤ ∑ s, b s := by
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  by_cases h : ∃ i : Fin n, e i < x s ∧ x s < e (i + 1)
  · obtain ⟨i, h1, h2⟩ := h
    rw [sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · unfold pieceOf; split_ifs; exacts [le_rfl, hb s]
    · unfold pieceOf
      refine ite_eq_right fun ⟨k1, k2⟩ => hj ?_
      rw [add_sub_cancel] at k2
      by_contra hne
      rcases lt_or_gt_of_ne (fun c => hne (Fin.ext c) : j.val ≠ i.val) with l | l
      · have := he (show j.val + 1 ≤ i.val by omega); linarith
      · have := he (show i.val + 1 ≤ j.val by omega); linarith
  · rw [sum_eq_zero fun i _ => ?_]
    · exact hb s
    · unfold pieceOf
      exact ite_eq_right fun ⟨k1, k2⟩ => h ⟨i, k1, by rwa [add_sub_cancel] at k2⟩

end law
end BlendAudit
