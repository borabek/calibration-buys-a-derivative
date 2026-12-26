import BlendAudit.HalfSpace
import BlendAudit.BoundedShifts
import BlendAudit.FewDirections

/-!
# Halving in a Hilbert space

The win is a convex function of the blend minus the squared norm of `∑ v_g b_g`. If all `b_g` are close to a space of small dimension, a round removes one eighth of the groups:
the coordinates in that space are matched, the few directions in which the remainders add up are avoided, and only the trace is counted.
The gain over plain matching is one more factor `1 / k`.
-/

open Finset Module
open scoped InnerProductSpace

namespace BlendAudit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Half of the sum of vectors as a form on the coefficients. -/
lemma cheap_space {L : Type*} [Fintype L] [DecidableEq L] (r : L → H) {δ : ℝ} (hδ : 0 < δ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ δ) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ L), 4 * ((Fintype.card L : ℝ) - finrank ℝ U) ≤ Fintype.card L ∧
      ∀ y ∈ U, ‖∑ i, y.ofLp i • r i‖ ^ 2 ≤ 4 * δ * ∑ i, y.ofLp i ^ 2 := by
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
  have tr : traceOn A ⊤ ≤ Fintype.card L * δ := by
    have e : traceOn A ⊤ = LinearMap.trace ℝ _ A := by
      rw [traceOn_eq]; congr 1; ext1 y
      show A ((⊤ : Submodule ℝ (EuclideanSpace ℝ L)).starProjection y) = A y
      rw [Submodule.starProjection_eq_self_iff.2 Submodule.mem_top]
    rw [e, LinearMap.trace_eq_sum_inner A (EuclideanSpace.basisFun L ℝ)]
    calc _ ≤ ∑ _i : L, δ := sum_le_sum fun i _ => by
          rw [real_inner_comm, form, real_inner_self_eq_norm_sq]
          have : T (EuclideanSpace.basisFun L ℝ i) = r i := by simp [T]
          rw [this]; exact hr i
      _ = _ := by simp
  obtain ⟨U, -, h1, h2⟩ := large_directions A sym pos ⊤ (θ := 4 * δ) (by positivity) tr
  refine ⟨U, ?_, fun y hy => ?_⟩
  · rw [finrank_top, finrank_euclideanSpace] at h1
    have : (4 * ((Fintype.card L : ℝ) - finrank ℝ U)) * δ ≤ Fintype.card L * δ := by linarith
    exact le_of_mul_le_mul_right this hδ
  · have := h2 y hy
    rw [form, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at this
    exact this

/-- **One round.** -/
theorem hilbert_round (C : (ι → ℝ) → ℝ) (hC : ConvexOn ℝ Set.univ C) (b : ι → H) {J : Type*} [Fintype J] (c : J → ι → ℝ) (e : J → H) {δ : ℝ} (hδ : 0 < δ)
    (near : ∀ g, ‖b g - ∑ j, c j g • e j‖ ^ 2 ≤ δ) (x : ι → ℝ) (hx : IsBlend x) (hJ : 4 * (Fintype.card J + 1) ≤ (supp x).card) :
    ∃ v, IsBlend v ∧ 8 * (supp v).card ≤ 7 * (supp x).card ∧
      C x - ‖blendVec b x‖ ^ 2 ≤ C v - ‖blendVec b v‖ ^ 2 + 256 * δ / (supp x).card := by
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
  let r : ι → H := fun g => b g - ∑ j, c j g • e j
  obtain ⟨U, dimU, hU⟩ := cheap_space (L := L) (fun i => r i) hδ fun i => near i
  rw [Fintype.card_coe] at dimU
  let restr : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ L :=
    { toFun := fun v => WithLp.toLp 2 fun i => v i.1, map_add' := fun a b => by ext i; simp, map_smul' := fun a b => by ext i; simp }
  let u := stdOrthonormalBasis ℝ Uᗮ
  let ℓ : Unit ⊕ J ⊕ Fin (finrank ℝ Uᗮ) → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun _ => ∑ g, LinearMap.proj g)
    (Sum.elim (fun j => ∑ g, c j g • LinearMap.proj g) fun i => (innerSL ℝ (u i : EuclideanSpace ℝ L)).toLinearMap ∘ₗ restr)
  let lo : ι → ℝ := fun g => if g ∈ L then 0 else x g
  let hi : ι → ℝ := fun g => if g ∈ L then 8 / n else x g
  have x1 : ∀ g, lo g ≤ x g := fun g => by simp only [lo]; split_ifs; exacts [hx.1 g, le_rfl]
  have x2 : ∀ g, x g ≤ hi g := fun g => by
    simp only [hi]; split_ifs with h
    · exact (mem_filter.1 h).2.trans (by gcongr; norm_num)
    · exact le_rfl
  let b₀ := blendVec b x
  let G : (ι → ℝ) → ℝ := fun v => C v + (‖b₀‖ ^ 2 - 2 * ⟪blendVec b v, b₀⟫_ℝ)
  have hG : ConvexOn ℝ Set.univ G := by
    refine hC.add ⟨convex_univ, fun v _ z _ p q _ _ hpq => le_of_eq ?_⟩
    simp only [blendVec_comb, inner_add_left, real_inner_smul_left, smul_eq_mul]
    obtain rfl : q = 1 - p := by linarith
    ring
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ G hG x x1 x2
  have total : ∑ i, v i = 1 := by have := v3 (Sum.inl ()); simpa [ℓ, hx.2] using this
  have rows : ∀ j, ∑ g, (v g - x g) * c j g = 0 := fun j => by
    have := v3 (Sum.inr (Sum.inl j))
    simp only [ℓ, Sum.elim_inr, Sum.elim_inl, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← this]; exact sum_congr rfl fun g _ => by ring
  have off : ∀ g, g ∉ L → v g = x g := fun g hg => le_antisymm (by simpa [hi, hg] using v2 g) (by simpa [lo, hg] using v1 g)
  have on1 : ∀ g ∈ L, 0 ≤ v g := fun g hg => by simpa [lo, hg] using v1 g
  have on2 : ∀ g ∈ L, v g ≤ 8 / n := fun g hg => by simpa [hi, hg] using v2 g
  have hy : restr (v - x) ∈ U := by
    rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
    intro z hz
    have w0 : ∀ i, ⟪(u i : EuclideanSpace ℝ L), restr (v - x)⟫_ℝ = 0 := fun i => by
      have := v3 (Sum.inr (Sum.inr i)); rw [← sub_eq_zero, ← map_sub] at this; simpa [ℓ] using this
    have e : z = ∑ i, u.repr ⟨z, hz⟩ i • (u i : EuclideanSpace ℝ L) := by
      have := congrArg (Subtype.val) (u.sum_repr ⟨z, hz⟩); simpa using this.symm
    rw [e, sum_inner]; exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, w0, mul_zero]
  have cost := hU _ hy
  have hv : IsBlend v := ⟨fun g => by by_cases h : g ∈ L; exacts [on1 g h, off g h ▸ hx.1 g], total⟩
  refine ⟨v, hv, ?_, ?_⟩
  · let P := L.filter fun i => v i = 8 / n
    have hP : 8 * P.card ≤ n := by
      have a : (P.card : ℝ) * (8 / n) ≤ 1 := by
        calc (P.card : ℝ) * (8 / n) = ∑ _i ∈ P, (8 / n : ℝ) := by simp
          _ = ∑ i ∈ P, v i := sum_congr rfl fun i hi => (mem_filter.1 hi).2.symm
          _ ≤ ∑ i, v i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hv.1 i
          _ = 1 := total
      rw [mul_div_assoc', div_le_one n0] at a
      exact_mod_cast (by linarith : (8:ℝ) * P.card ≤ n)
    have sub : supp v ⊆ P0 ∪ (between lo hi v ∪ P) := fun g hg => by
      have gn : v g ≠ 0 := (mem_filter.1 hg).2
      by_cases h : g ∈ L
      · by_cases e : v g = 8 / n
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h, e⟩))
        · exact mem_union_right _ (mem_union_left _ (by simp [between, lo, hi, h, gn, e]))
      · have xs : g ∈ supp x := by rw [supp, mem_filter]; exact ⟨mem_univ _, off g h ▸ gn⟩
        exact mem_union_left _ (mem_filter.2 ⟨xs, fun c => h (mem_filter.2 ⟨xs, c⟩)⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le P0 (between lo hi v ∪ P)
    have c3 := card_union_le (between lo hi v) P
    have dim := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace, Fintype.card_coe] at dim
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at v5
    have dimU' : 4 * finrank ℝ Uᗮ ≤ L.card := by
      have : (finrank ℝ U : ℝ) + finrank ℝ Uᗮ = L.card := by exact_mod_cast dim
      exact_mod_cast (by linarith : (4:ℝ) * finrank ℝ Uᗮ ≤ L.card)
    omega
  · have gap : blendVec b v - b₀ = ∑ i : L, (restr (v - x)).ofLp i • r i := by
      have a : blendVec b v - b₀ = ∑ g, (v g - x g) • r g := by
        have : ∑ g, (v g - x g) • ∑ j, c j g • e j = 0 := by
          simp only [smul_sum, smul_smul]; rw [sum_comm]
          exact sum_eq_zero fun j _ => by rw [← sum_smul, rows, zero_smul]
        have q : ∑ g, (v g - x g) • r g = ∑ g, (v g - x g) • b g - ∑ g, (v g - x g) • ∑ j, c j g • e j := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun g _ => smul_sub _ _ _
        rw [q, this, sub_zero]; simp only [b₀, blendVec, sub_smul, sum_sub_distrib]
      have b' : ∑ g, (v g - x g) • r g = ∑ g ∈ L, (v g - x g) • r g :=
        (sum_subset (subset_univ L) fun i _ h => by rw [off i h, sub_self, zero_smul]).symm
      rw [a, b', ← sum_coe_sort L]; rfl
    have sq : ∑ i, (restr (v - x)).ofLp i ^ 2 ≤ 64 / n := by
      calc _ ≤ ∑ _i : L, (8 / n : ℝ) ^ 2 := sum_le_sum fun i _ => by
            have a := on1 i i.2; have b := on2 i i.2; have c := hx.1 i; have d := x2 i.1; simp only [hi, i.2, ite_true] at d
            exact sq_le_sq' (by show -(8 / (n:ℝ)) ≤ v i - x i; linarith) (by show v i - x i ≤ 8 / (n:ℝ); linarith)
        _ = L.card * (8 / n) ^ 2 := by simp
        _ ≤ n * (8 / n) ^ 2 := by gcongr; omega
        _ = _ := by field_simp; norm_num
    have small : ‖blendVec b v - b₀‖ ^ 2 ≤ 256 * δ / n := by
      rw [gap]; refine cost.trans ?_
      calc _ ≤ 4 * δ * (64 / n) := by gcongr
        _ = _ := by ring
    have ex : ‖blendVec b v - b₀‖ ^ 2 = ‖blendVec b v‖ ^ 2 - 2 * ⟪blendVec b v, b₀⟫_ℝ + ‖b₀‖ ^ 2 := norm_sub_sq_real _ _
    have self : ⟪blendVec b x, b₀⟫_ℝ = ‖b₀‖ ^ 2 := real_inner_self_eq_norm_sq b₀
    simp only [G] at v6
    rw [self] at v6
    change C x - ‖b₀‖ ^ 2 ≤ _
    linarith

/-- **All rounds.** If for every `n ≥ k` the vectors are within `δ n` of a space of dimension `n / 4 - 1`, and `δ` decreases, the loss is at most `2048 δ(k) / k`. -/
theorem hilbert_rounds (C : (ι → ℝ) → ℝ) (hC : ConvexOn ℝ Set.univ C) (b : ι → H) (δ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hδ : ∀ n, k ≤ n → 0 < δ n) (mono : ∀ n, k ≤ n → δ n ≤ δ k)
    (near : ∀ n, k ≤ n → ∃ (m : ℕ) (c : Fin m → ι → ℝ) (e : Fin m → H), 4 * (m + 1) ≤ n ∧ ∀ g, ‖b g - ∑ j, c j g • e j‖ ^ 2 ≤ δ n) (x : ι → ℝ) (hx : IsBlend x) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ C x - ‖blendVec b x‖ ^ 2 ≤ C v - ‖blendVec b v‖ ^ 2 + 2048 * δ k / k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have d0 := hδ k le_rfl
  suffices H : ∀ n, ∀ x : ι → ℝ, (supp x).card = n → k < n → IsBlend x → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      C x - ‖blendVec b x‖ ^ 2 ≤ C v - ‖blendVec b v‖ ^ 2 + 256 * δ k * (8 / k - 7 / n) by
    by_cases h : (supp x).card ≤ k
    · exact ⟨x, hx, h, le_add_of_nonneg_right (by positivity)⟩
    · obtain ⟨v, a, b, c⟩ := H _ x rfl (not_le.1 h) hx
      refine ⟨v, a, b, c.trans (add_le_add le_rfl ?_)⟩
      calc _ ≤ 256 * δ k * (8 / k) := by gcongr; exact sub_le_self _ (by positivity)
        _ = _ := by ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hkn hx
    obtain ⟨m, c, e, hm, hc⟩ := near n hkn.le
    obtain ⟨u, hu, u1, u2⟩ := hilbert_round C hC b c e (hδ n hkn.le) hc x hx (by rw [Fintype.card_fin, hn]; exact hm)
    rw [hn] at u1 u2
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have kn : (k:ℝ) ≤ n := by exact_mod_cast hkn.le
    have small : 256 * δ n / n ≤ 256 * δ k * (1 / n) := by rw [mul_one_div]; gcongr; exact mono n hkn.le
    have dk : 0 ≤ 256 * δ k := by positivity
    by_cases hs : (supp u).card ≤ k
    · refine ⟨u, hu, hs, u2.trans (add_le_add le_rfl ?_)⟩
      have : 1 / (n:ℝ) ≤ 8 / k - 7 / n := by
        have : 8 / (n:ℝ) ≤ 8 / k := by gcongr
        have : 8 / (n:ℝ) = 1 / n + 7 / n := by ring
        linarith
      exact small.trans (mul_le_mul_of_nonneg_left this dk)
    · obtain ⟨v, hv, v1, v2⟩ := ih _ (by omega) u rfl (not_le.1 hs) hu
      refine ⟨v, hv, v1, ?_⟩
      have un : 8 * ((supp u).card : ℝ) ≤ 7 * n := by exact_mod_cast u1
      have u0 : (0:ℝ) < (supp u).card := by exact_mod_cast (by omega : 0 < (supp u).card)
      have : 1 / (n:ℝ) - 7 / (supp u).card ≤ - (7 / n) := by
        have : 8 / (n:ℝ) ≤ 7 / (supp u).card := by rw [div_le_div_iff₀ n0 u0]; linarith
        have : 8 / (n:ℝ) = 1 / n + 7 / n := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this dk]

end BlendAudit
