import BlendAudit.HilbertHalving

/-!
# Halving with a mean bound

A round of halving in which only the weighted mean `∑ x_g ‖r_g‖²` is bounded, and not every single vector. The weights are changed by a factor between 0 and 2, and the mean is one of the equations. So the
lengths of the moves form a geometric series.
-/

open Finset Module
open scoped InnerProductSpace

namespace BlendAudit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three quarters of the directions are cheap, measured by the trace. -/
lemma cheap_trace {L : Type*} [Fintype L] [DecidableEq L] (r : L → H) {τ : ℝ} (hτ : 0 < τ) (hL : 0 < Fintype.card L) (hr : ∑ i, ‖r i‖ ^ 2 ≤ τ) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ L), 4 * ((Fintype.card L : ℝ) - finrank ℝ U) ≤ Fintype.card L ∧
      ∀ y ∈ U, ‖∑ i, y.ofLp i • r i‖ ^ 2 ≤ 4 * τ / Fintype.card L * ∑ i, y.ofLp i ^ 2 := by
  have L0 : (0:ℝ) < Fintype.card L := by exact_mod_cast hL
  let T : EuclideanSpace ℝ L →ₗ[ℝ] H :=
    { toFun := fun y => ∑ i, y.ofLp i • r i
      map_add' := fun a b => by simp [add_smul, sum_add_distrib]
      map_smul' := fun c a => by simp [mul_smul, smul_sum] }
  let A : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
    { toFun := fun y => WithLp.toLp 2 fun i => ⟪r i, T y⟫_ℝ
      map_add' := fun a b => by ext i; simp [inner_add_right]
      map_smul' := fun c a => by ext i; simp [inner_smul_right] }
  have form : ∀ y z, ⟪A y, z⟫_ℝ = ⟪T z, T y⟫_ℝ := fun y z => by
    show _ = ⟪∑ i, z.ofLp i • r i, T y⟫_ℝ
    rw [sum_inner, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; simp [A]
  have sym : A.IsSymmetric := fun y z => by rw [form, real_inner_comm (A z) y, form, real_inner_comm]
  have pos : ∀ y, 0 ≤ ⟪A y, y⟫_ℝ := fun y => by rw [form]; exact real_inner_self_nonneg
  have tr : traceOn A ⊤ ≤ τ := by
    have e : traceOn A ⊤ = LinearMap.trace ℝ _ A := by
      rw [traceOn_eq]; congr 1; ext1 y
      show A ((⊤ : Submodule ℝ (EuclideanSpace ℝ L)).starProjection y) = A y
      rw [Submodule.starProjection_eq_self_iff.2 Submodule.mem_top]
    rw [e, LinearMap.trace_eq_sum_inner A (EuclideanSpace.basisFun L ℝ)]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hr
    rw [real_inner_comm, form, real_inner_self_eq_norm_sq]
    have : T (EuclideanSpace.basisFun L ℝ i) = r i := by simp [T]
    rw [this]
  obtain ⟨U, -, h1, h2⟩ := large_directions A sym pos ⊤ (θ := 4 * τ / Fintype.card L) (by positivity) tr
  refine ⟨U, ?_, fun y hy => ?_⟩
  · rw [finrank_top, finrank_euclideanSpace] at h1
    rw [mul_div_assoc', div_le_iff₀ L0] at h1
    exact le_of_mul_le_mul_right (by linarith) hτ
  · have := h2 y hy
    rw [form, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at this
    exact this

/-- **One round with a mean bound.** -/
theorem spread_round (r : ι → H) {m : ℕ} (c : Fin m → ι → ℝ) {T : ℝ} (T0 : 0 < T) (x : ι → ℝ) (hx : IsBlend x) (hT : ∑ g, x g * ‖r g‖ ^ 2 ≤ T) (hm : 8 * (m + 3) ≤ (supp x).card) :
    ∃ v, IsBlend v ∧ 8 * (supp v).card ≤ 7 * (supp x).card ∧ (∀ j, ∑ g, v g * c j g = ∑ g, x g * c j g) ∧ ∑ g, v g * ‖r g‖ ^ 2 = ∑ g, x g * ‖r g‖ ^ 2 ∧
      ‖blendVec r v - blendVec r x‖ ^ 2 ≤ 16 * T / (supp x).card := by
  classical
  set n := (supp x).card with hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let L := (supp x).filter fun i => x i ≤ 4 / n
  let P0 := (supp x).filter fun i => ¬ x i ≤ 4 / n
  have split : L.card + P0.card = n := card_filter_add_card_filter_not _
  have heavy : 4 * P0.card ≤ n := by
    have a : (P0.card : ℝ) * (4 / n) ≤ 1 := by
      calc (P0.card : ℝ) * (4 / n) = ∑ _i ∈ P0, (4 / n : ℝ) := by simp
        _ ≤ ∑ i ∈ P0, x i := sum_le_sum fun i hi => (not_le.1 (mem_filter.1 hi).2).le
        _ ≤ ∑ i, x i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx.1 i
        _ = 1 := hx.2
    rw [mul_div_assoc', div_le_one n0] at a
    exact_mod_cast (by linarith : (4:ℝ) * P0.card ≤ n)
  have L1 : 0 < L.card := by omega
  have Lr : (0:ℝ) < L.card := by exact_mod_cast L1
  obtain ⟨U, dimU, hU⟩ := cheap_trace (L := L) (fun i => x i • r i) (τ := 4 * T / n) (by positivity) (by rwa [Fintype.card_coe]) (by
    calc _ = ∑ i ∈ L, x i * (x i * ‖r i‖ ^ 2) := by
          rw [← sum_coe_sort L]; exact sum_congr rfl fun i _ => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      _ ≤ ∑ i ∈ L, 4 / n * (x i * ‖r i‖ ^ 2) := sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (mem_filter.1 hi).2 (mul_nonneg (hx.1 i) (sq_nonneg _))
      _ ≤ 4 / n * ∑ i, x i * ‖r i‖ ^ 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hx.1 i) (sq_nonneg _)) (by positivity)
      _ ≤ 4 / n * T := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring)
  rw [Fintype.card_coe] at dimU hU
  let toE : (L → ℝ) →ₗ[ℝ] EuclideanSpace ℝ L :=
    { toFun := fun z => WithLp.toLp 2 z, map_add' := fun a b => rfl, map_smul' := fun a b => rfl }
  let u := stdOrthonormalBasis ℝ Uᗮ
  let row : (ι → ℝ) → (L → ℝ) →ₗ[ℝ] ℝ := fun a => ∑ i : L, (x i * a i) • LinearMap.proj i
  have hrow : ∀ a z, row a z = ∑ i : L, z i * x i * a i := fun a z => by
    simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ => by ring
  let ℓ : (Unit ⊕ Unit) ⊕ (Fin m ⊕ Fin (finrank ℝ Uᗮ)) → (L → ℝ) →ₗ[ℝ] ℝ := Sum.elim (Sum.elim (fun _ => row fun _ => 1) fun _ => row fun g => ‖r g‖ ^ 2)
    (Sum.elim (fun j => row (c j)) fun i => (innerSL ℝ (u i : EuclideanSpace ℝ L)).toLinearMap ∘ₗ toE)
  obtain ⟨z₀, v1, v2, v3, -, v5, -⟩ := box_sparse ℓ (fun _ => 0) (convexOn_const _ convex_univ) (lo := fun _ => -1) (hi := fun _ => 1) (fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num)
  have zero : ∀ j, ℓ j z₀ = 0 := fun j => by rw [v3 j]; exact map_zero (ℓ j)
  -- change the sign if that puts more groups at zero
  obtain ⟨z, zr, z1, z2, zc⟩ : ∃ z : L → ℝ, (∀ j, ℓ j z = 0) ∧ (∀ i, -1 ≤ z i) ∧ (∀ i, z i ≤ 1) ∧ L.card ≤ 2 * (univ.filter fun i => z i = -1).card + (between (fun _ => -1) (fun _ => 1) z₀).card := by
    have all : L.card ≤ (univ.filter fun i => z₀ i = -1).card + (univ.filter fun i => z₀ i = 1).card + (between (fun _ => -1) (fun _ => 1) z₀).card := by
      have : (univ : Finset L) ⊆ ((univ.filter fun i => z₀ i = -1) ∪ (univ.filter fun i => z₀ i = 1)) ∪ between (fun _ => -1) (fun _ => 1) z₀ := fun i _ => by
        simp only [between, mem_union, mem_filter, mem_univ, true_and]; tauto
      have a := card_le_card this
      have b := card_union_le ((univ.filter fun i => z₀ i = -1) ∪ (univ.filter fun i => z₀ i = 1)) (between (fun _ => -1) (fun _ => 1) z₀)
      have d := card_union_le (univ.filter fun i => z₀ i = -1) (univ.filter fun i => z₀ i = 1)
      rw [card_univ, Fintype.card_coe] at a; omega
    by_cases h : (univ.filter fun i => z₀ i = 1).card ≤ (univ.filter fun i => z₀ i = -1).card
    · exact ⟨z₀, zero, v1, v2, by omega⟩
    · refine ⟨-z₀, fun j => by rw [map_neg, zero, neg_zero], fun i => neg_le_neg (v2 i), fun i => by have := v1 i; show -z₀ i ≤ 1; linarith, ?_⟩
      have : (univ.filter fun i => (-z₀) i = -1) = univ.filter fun i => z₀ i = 1 := by ext i; simp
      rw [this]; omega
  let y : ι → ℝ := fun g => if h : g ∈ L then z ⟨g, h⟩ * x g else 0
  have yL : ∀ i : L, y i = z i * x i := fun i => by simp [y, i.2]
  have ysum : ∀ a : ι → ℝ, ∑ g, y g * a g = row a z := fun a => by
    rw [hrow, ← sum_subset (subset_univ L) fun i _ h => by simp [y, h], ← sum_coe_sort L]
    exact sum_congr rfl fun i _ => by rw [yL]
  have rowz : ∀ a : ι → ℝ, row a z = 0 → ∑ g, (x g + y g) * a g = ∑ g, x g * a g := fun a h => by
    simp only [add_mul, sum_add_distrib]; rw [ysum, h, add_zero]
  have hv : IsBlend fun g => x g + y g := by
    refine ⟨fun g => ?_, ?_⟩
    · by_cases h : g ∈ L
      · have := z1 ⟨g, h⟩; simp only [y, h, dite_true]; nlinarith [hx.1 g]
      · simp only [y, h, dite_false, add_zero]; exact hx.1 g
    · have := rowz (fun _ => 1) (zr (.inl (.inl ()))); simpa [hx.2] using this
  refine ⟨fun g => x g + y g, hv, ?_, fun j => rowz _ (zr (.inr (.inl j))), rowz _ (zr (.inl (.inr ()))), ?_⟩
  · let Z := (univ.filter fun i : L => z i = -1).map (Function.Embedding.subtype _)
    have Zc : Z.card = (univ.filter fun i : L => z i = -1).card := card_map _
    have Zs : Z ⊆ supp x := fun g hg => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hg; exact (mem_filter.1 i.2).1
    have sub : supp (fun g => x g + y g) ⊆ supp x \ Z := fun g hg => by
      have gn : x g + y g ≠ 0 := (mem_filter.1 hg).2
      have xs : g ∈ supp x := by
        rw [supp, mem_filter]; refine ⟨mem_univ _, fun h => gn ?_⟩
        simp only [y]; split_ifs <;> simp [h]
      refine mem_sdiff.2 ⟨xs, fun h => gn ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_map.1 h
      show x i + y i = 0
      rw [yL, (mem_filter.1 hi).2]; ring
    have c1 := card_le_card sub
    rw [card_sdiff_of_subset Zs, Zc] at c1
    have dim := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace, Fintype.card_coe] at dim
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at v5
    have dimU' : 4 * finrank ℝ Uᗮ ≤ L.card := by
      have : (finrank ℝ U : ℝ) + finrank ℝ Uᗮ = L.card := by exact_mod_cast dim
      exact_mod_cast (by linarith : (4:ℝ) * finrank ℝ Uᗮ ≤ L.card)
    omega
  · have hy : toE z ∈ U := by
      rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
      intro a ha
      have w0 : ∀ i, ⟪(u i : EuclideanSpace ℝ L), toE z⟫_ℝ = 0 := fun i => zr (.inr (.inr i))
      have e : a = ∑ i, u.repr ⟨a, ha⟩ i • (u i : EuclideanSpace ℝ L) := by
        have := congrArg (Subtype.val) (u.sum_repr ⟨a, ha⟩); simpa using this.symm
      rw [e, sum_inner]; exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, w0, mul_zero]
    have cost := hU _ hy
    have gap : blendVec r (fun g => x g + y g) - blendVec r x = ∑ i : L, (toE z).ofLp i • x i • r i := by
      simp only [blendVec, add_smul, sum_add_distrib, add_sub_cancel_left]
      rw [← sum_subset (subset_univ L) fun i _ h => by simp [y, h], ← sum_coe_sort L]
      exact sum_congr rfl fun i _ => by rw [yL, mul_smul]; rfl
    have sq : ∑ i, (toE z).ofLp i ^ 2 ≤ L.card := by
      calc _ ≤ ∑ _i : L, (1:ℝ) := sum_le_sum fun i _ => by
            show z i ^ 2 ≤ 1
            nlinarith [z1 i, z2 i]
        _ = _ := by simp
    rw [gap]
    calc _ ≤ 4 * (4 * T / n) / L.card * L.card := cost.trans (mul_le_mul_of_nonneg_left sq (by positivity))
      _ = _ := by field_simp; norm_num

/-- **All rounds.** Some blend of at most `k` groups satisfies the same equations and moves the mean vector by at most `64 √(T / k)`. -/
theorem spread_rounds (r : ι → H) {m : ℕ} (c : Fin m → ι → ℝ) {T : ℝ} (T0 : 0 < T) {k : ℕ} (hk : 8 * (m + 3) ≤ k) (x : ι → ℝ) (hx : IsBlend x) (hT : ∑ g, x g * ‖r g‖ ^ 2 ≤ T) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (∀ j, ∑ g, v g * c j g = ∑ g, x g * c j g) ∧ ‖blendVec r v - blendVec r x‖ ^ 2 ≤ 4096 * T / k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have sT := Real.sqrt_pos.2 T0
  have sk := Real.sqrt_pos.2 k0
  suffices H : ∀ n, ∀ x : ι → ℝ, (supp x).card = n → k < n → IsBlend x → ∑ g, x g * ‖r g‖ ^ 2 ≤ T → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (∀ j, ∑ g, v g * c j g = ∑ g, x g * c j g) ∧
      ‖blendVec r v - blendVec r x‖ ≤ √T * (64 / √k - 60 / √n) by
    by_cases h : (supp x).card ≤ k
    · exact ⟨x, hx, h, fun _ => rfl, by rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity⟩
    · obtain ⟨v, a, b, c, d⟩ := H _ x rfl (not_le.1 h) hx hT
      refine ⟨v, a, b, c, ?_⟩
      have : ‖blendVec r v - blendVec r x‖ ≤ √T * (64 / √k) := d.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) sT.le)
      calc _ ≤ (√T * (64 / √k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = √T ^ 2 * 4096 / √k ^ 2 := by field_simp; norm_num
        _ = _ := by rw [Real.sq_sqrt T0.le, Real.sq_sqrt k0.le]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hkn hx hT
    obtain ⟨u, hu, u1, u2, u3, u4⟩ := spread_round r c T0 x hx hT (by omega)
    rw [hn] at u1 u4
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have sn := Real.sqrt_pos.2 n0
    have move : ‖blendVec r u - blendVec r x‖ ≤ √T * (4 / √n) := by
      refine le_of_sq_le_sq (u4.trans (le_of_eq ?_)) (by positivity)
      calc _ = 16 * √T ^ 2 / √n ^ 2 := by rw [Real.sq_sqrt T0.le, Real.sq_sqrt n0.le]
        _ = _ := by field_simp; norm_num
    by_cases h : (supp u).card ≤ k
    · refine ⟨u, hu, h, u2, move.trans (mul_le_mul_of_nonneg_left ?_ sT.le)⟩
      have : 64 / √(n:ℝ) ≤ 64 / √k := by gcongr
      have e : 64 / √(n:ℝ) = 4 / √n + 60 / √n := by ring
      linarith
    · set q := (supp u).card with hq
      obtain ⟨v, a, b, c', d⟩ := ih q (by omega) u hq.symm (not_le.1 h) hu (u3.trans_le hT)
      refine ⟨v, a, b, fun j => (c' j).trans (u2 j), ?_⟩
      have q0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have sq := Real.sqrt_pos.2 q0
      have cmp : 16 * √(q:ℝ) ≤ 15 * √n := by
        have : (8:ℝ) * q ≤ 7 * n := by exact_mod_cast u1
        have a := Real.sq_sqrt q0.le; have b := Real.sq_sqrt n0.le
        by_contra no; push Not at no
        nlinarith
      have gain : 4 / √(n:ℝ) + 60 / √n ≤ 60 / √q := by
        rw [← add_div, div_le_div_iff₀ sn sq]; linarith
      calc _ ≤ ‖blendVec r v - blendVec r u‖ + ‖blendVec r u - blendVec r x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ √T * (64 / √k - 60 / √q) + √T * (4 / √n) := add_le_add d move
        _ = √T * (64 / √k - 60 / √q + 4 / √n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) sT.le

/-- Vectors with given inner products. -/
lemma gram_vectors (K : ι → ι → ℝ) (sym : ∀ i j, K i j = K j i) (pos : ∀ y : ι → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * K i j) :
    ∃ (m : ℕ) (r : ι → EuclideanSpace ℝ (Fin m)), (∀ i, ‖r i‖ ^ 2 = K i i) ∧ ∀ y : ι → ℝ, ‖blendVec r y‖ ^ 2 = ∑ i, ∑ j, y i * y j * K i j := by
  classical
  have psd : (Matrix.of K).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [sym i j]) fun y => ?_
    refine (pos y).trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, mul_sum, Matrix.of_apply, star_trivial]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  obtain ⟨m, B, hB⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 psd
  have e : ∀ i j, K i j = ∑ l, B l i * B l j := fun i j => by
    have := congrFun (congrFun hB i) j
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  have key : ∀ y : ι → ℝ, ‖blendVec (fun i => (WithLp.toLp 2 fun l => B l i : EuclideanSpace ℝ (Fin m))) y‖ ^ 2 = ∑ i, ∑ j, y i * y j * K i j := fun y => by
    rw [← real_inner_self_eq_norm_sq, blendVec, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, e, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_assoc]
    congr 2; exact sum_congr rfl fun l _ => by ring
  refine ⟨m, _, fun i => ?_, key⟩
  have := key (Pi.single i 1)
  simpa [blendVec, Pi.single_apply, ite_smul] using this

end BlendAudit
