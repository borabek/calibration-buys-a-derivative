import BlendAudit.ScaleCut
import BlendAudit.VisitsSharp

/-!
# Rounds over many visits and many scales

At every visit the groups have laws of different mass. The unit interval is cut into pieces such that no group is heavy on a long piece.
One round removes an eighth of the groups and keeps the event rate at every visit. The number of equations is shared out between the visits in proportion to their weights.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

/-- Laws at `J` visits with event rates `r`, weights `s`, and `n` pieces of the line at every visit. `h` bounds the mass of a group, and its mean is at most three on every allowed blend. -/
structure Scales (ι T : Type*) [Fintype ι] [Fintype T] (J n : ℕ) where
  x : Fin J → T → ℝ
  γ : Fin J → ι → T → ℝ
  r : Fin J → ι → ℝ
  s : Fin J → ℝ
  e : Fin J → ℕ → ℝ
  h : ι → ℝ
  p : Fin J → ℝ
  x_le : ∀ j t, x j t ≤ 1
  γ_nonneg : ∀ j g t, 0 ≤ γ j g t
  s_nonneg : ∀ j, 0 ≤ s j
  s_pos : 0 < ∑ j, s j
  e_mono : ∀ j, Monotone (e j)
  e_zero : ∀ j, e j 0 = 0
  e_one : ∀ j, e j n = 1
  e_lt : ∀ j, ∀ i < n, 0 < e j (i + 1) - e j i
  h_ge : ∀ g, 1 ≤ h g
  piece : ∀ j g, ∀ i < n, (e j (i + 1) - e j i) * ∑ t, pieceOf (x j) (γ j g) (e j i) (e j (i + 1) - e j i) t ≤ h g
  heavy : ∀ g, ∑ j, s j * ∑ t, γ j g t ≤ (∑ j, s j) * h g
  mean : ∀ v : ι → ℝ, IsBlend v → (∀ j, ∑ g, v g * r j g = p j) → ∑ g, v g * h g ≤ 3

namespace Scales
variable {ι T : Type*} [Fintype ι] [Fintype T] {J n : ℕ} (Q : Scales ι T J n)

/-- The allowed blends. -/
def Ok (v : ι → ℝ) : Prop := IsBlend v ∧ ∀ j, ∑ g, v g * Q.r j g = Q.p j

/-- The squared distance between two blends, over all visits. -/
noncomputable def dist (v x : ι → ℝ) : ℝ := ∑ j, 4 * Q.s j ^ 2 * signedSq (Q.x j) (Q.γ j) fun g => v g - x g

lemma signed_scale {L S : Type*} [Fintype L] [Fintype S] (x : S → ℝ) (β : L → S → ℝ) (c u : L → ℝ) (t : ℝ) : signedAt x (fun g s => c g * β g s) t u = signedAt x β t fun g => c g * u g := by
  show ∑ g, u g * upto x (fun s => c g * β g s) t = ∑ g, c g * u g * upto x (β g) t
  refine sum_congr rfl fun g _ => ?_
  have : upto x (fun s => c g * β g s) t = c g * upto x (β g) t := by simp only [upto, mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [this]; ring

/-- **One round.** -/
lemma round (hJ : 1 ≤ J) (hn : 1 ≤ n) (F : (ι → ℝ) → ℝ)
    (hF : ∀ x, Q.Ok x → ∃ G : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ G ∧ G x = F x ∧ ∀ v, Q.Ok v → G v ≤ F v + Q.dist v x)
    (x : ι → ℝ) (hx : Q.Ok x) (hk : 40 * (J * n) ≤ (supp x).card) :
    ∃ v, Q.Ok v ∧ 8 * (supp v).card ≤ 7 * (supp x).card ∧ F x ≤ F v + 18874368 * (n * (∑ j, Q.s j) ^ 2) / ((supp x).card : ℝ) ^ 2 := by
  classical
  obtain ⟨G, hG, G0, G1⟩ := hF x hx
  obtain ⟨hb, hr⟩ := hx
  set N := (supp x).card with hN
  have Jn : 1 ≤ J * n := Nat.mul_pos hJ hn
  have N1 : 40 ≤ N := by omega
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set σs := ∑ j, Q.s j with hsum
  have S0 : 0 < σs := Q.s_pos
  have h0 : ∀ g, 0 < Q.h g := fun g => zero_lt_one.trans_le (Q.h_ge g)
  let L := (supp x).filter fun i => x i * Q.h i ≤ 48 / N
  let H := (supp x).filter fun i => ¬ x i * Q.h i ≤ 48 / N
  have split : L.card + H.card = N := card_filter_add_card_filter_not _
  have few : ∀ (v : ι → ℝ) (P : Finset ι) (c : ℝ), Q.Ok v → (∀ i ∈ P, c ≤ v i * Q.h i) → P.card * c ≤ 3 := fun v P c hv hc => by
    calc (P.card : ℝ) * c = ∑ _i ∈ P, c := by simp
      _ ≤ ∑ i ∈ P, v i * Q.h i := sum_le_sum hc
      _ ≤ ∑ i, v i * Q.h i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hv.1.1 i) (h0 i).le
      _ ≤ 3 := Q.mean v hv.1 hv.2
  have heavy : 16 * H.card ≤ N := by
    have a := few x H (48 / N) ⟨hb, hr⟩ fun i hi => (not_le.1 (mem_filter.1 hi).2).le
    rw [mul_div_assoc', div_le_iff₀ N0] at a
    exact_mod_cast (by linarith : (16:ℝ) * H.card ≤ N)
  let cap : ι → ℝ := fun g => 96 / (N * Q.h g)
  have cap0 : ∀ g, 0 < cap g := fun g => div_pos (by norm_num) (mul_pos N0 (h0 g))
  have caph : ∀ g, cap g * Q.h g = 96 / N := fun g => by have := (h0 g).ne'; simp only [cap]; field_simp
  have light : ∀ g ∈ L, 2 * x g ≤ cap g := fun g hg => by
    have := (mem_filter.1 hg).2
    rw [show cap g = 2 * (48 / N) / Q.h g by simp only [cap]; field_simp; norm_num, le_div_iff₀ (h0 g)]; linarith
  let len : Fin J × Fin n → ℝ := fun e => Q.e e.1 (e.2 + 1) - Q.e e.1 e.2
  have len0 : ∀ e, 0 < len e := fun e => Q.e_lt e.1 e.2 e.2.2
  let β : Fin J × Fin n → L → T → ℝ := fun e g t => cap g * pieceOf (Q.x e.1) (Q.γ e.1 g) (Q.e e.1 e.2) (len e) t
  have β0 : ∀ e g t, 0 ≤ β e g t := fun e g t => mul_nonneg (cap0 g).le (pieceOf_nonneg (Q.γ_nonneg _ _) _ _ _)
  let b : Fin J → ℕ := fun j => ⌊N * Q.s j / (16 * σs * n)⌋₊ + 1
  have b1 : ∀ j, N * Q.s j / (16 * σs * n) ≤ b j := fun j => by simp only [b]; push_cast; exact (Nat.lt_floor_add_one _).le
  have b2 : ∀ j, (b j : ℝ) ≤ N * Q.s j / (16 * σs * n) + 1 := fun j => by
    simp only [b]; push_cast
    have := Nat.floor_le (div_nonneg (mul_nonneg N0.le (Q.s_nonneg j)) (by positivity : 0 ≤ 16 * σs * n)); linarith
  have bpos : ∀ j, (0:ℝ) < b j := fun j => by exact_mod_cast Nat.succ_pos _
  let τ : ℝ := 4718592 * (n * σs ^ 2) / (N:ℝ) ^ 2
  have τ0 : 0 < τ := by positivity
  let scale : (L → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u g => if hg : g ∈ L then cap g * u ⟨g, hg⟩ else 0
      map_add' := fun a b => by funext g; by_cases hg : g ∈ L <;> simp [hg, mul_add]
      map_smul' := fun a b => by funext g; by_cases hg : g ∈ L <;> simp [hg, mul_left_comm] }
  have overL : ∀ (u : L → ℝ) (f : ι → ℝ), ∑ g, scale u g * f g = ∑ g : L, cap g * u g * f g := fun u f => by
    have a : ∑ g, scale u g * f g = ∑ g ∈ L, scale u g * f g := (sum_subset (subset_univ L) fun g _ hg => by simp [scale, hg]).symm
    rw [a, ← sum_coe_sort L]; exact sum_congr rfl fun g _ => by simp [scale]
  let ℓ : (Option (Fin J)) ⊕ (Fin J × Fin n) → (L → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun o => (o.elim total fun j => lin (Q.r j)) ∘ₗ scale) fun e => signedAt (Q.x e.1) (Q.γ e.1) (Q.e e.1 e.2) ∘ₗ scale
  have tr : ∑ e : Fin J × Fin n, (4 * Q.s e.1 ^ 2 * len e) * (8 * ((∑ g, ∑ t, β e g t) * (96 / (N * len e))) / b e.1) ≤ τ := by
    have one : ∀ j, ∑ i, (4 * Q.s j ^ 2 * len (j, i)) * (8 * ((∑ g, ∑ t, β (j, i) g t) * (96 / (N * len (j, i)))) / b j) ≤ 49152 * (σs * n) / (N:ℝ) ^ 2 * (Q.s j * ∑ g : L, cap g * ∑ t, Q.γ j g t) := fun j => by
      have a : ∀ i, (4 * Q.s j ^ 2 * len (j, i)) * (8 * ((∑ g, ∑ t, β (j, i) g t) * (96 / (N * len (j, i)))) / b j) = 3072 / N * (Q.s j ^ 2 / b j) * ∑ g, ∑ t, β (j, i) g t := fun i => by
        have := (len0 (j, i)).ne'; have := (bpos j).ne'; field_simp; ring
      rw [sum_congr rfl fun i _ => a i, ← mul_sum]
      have c : ∑ i, ∑ g, ∑ t, β (j, i) g t ≤ ∑ g : L, cap g * ∑ t, Q.γ j g t := by
        rw [sum_comm]
        refine sum_le_sum fun g _ => ?_
        simp only [β, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (pieces_mass (Q.x j) (Q.γ j g) (Q.γ_nonneg j g) (Q.e j) n (Q.e_mono j)) (cap0 g).le
      have c0 : 0 ≤ ∑ i, ∑ g, ∑ t, β (j, i) g t := sum_nonneg fun i _ => sum_nonneg fun g _ => sum_nonneg fun t _ => β0 _ _ _
      have d : Q.s j ^ 2 / b j ≤ 16 * (σs * n) / N * Q.s j := by
        rw [div_le_iff₀ (bpos j)]
        have := mul_le_mul_of_nonneg_left (b1 j) (by positivity : 0 ≤ 16 * (σs * n) / N)
        have e : 16 * (σs * n) / N * (N * Q.s j / (16 * σs * n)) = Q.s j := by field_simp
        rw [e] at this
        nlinarith [mul_le_mul_of_nonneg_left this (Q.s_nonneg j)]
      calc _ ≤ 3072 / N * (16 * (σs * n) / N * Q.s j) * ∑ g : L, cap g * ∑ t, Q.γ j g t :=
            mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity)) c c0 (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Q.s_nonneg j)))
        _ = _ := by ring
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun j _ => one j).trans ?_
    rw [← mul_sum]
    have c : ∑ j, Q.s j * ∑ g : L, cap g * ∑ t, Q.γ j g t ≤ 96 * σs := by
      have a : ∑ j, Q.s j * ∑ g : L, cap g * ∑ t, Q.γ j g t = ∑ g : L, cap g * ∑ j, Q.s j * ∑ t, Q.γ j g t := by
        simp only [mul_sum (s := (univ : Finset L)), mul_sum (s := (univ : Finset (Fin J)))]
        rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun j _ => by ring
      rw [a]
      calc _ ≤ ∑ g : L, 96 / N * σs := sum_le_sum fun g _ => by
            have := mul_le_mul_of_nonneg_left (Q.heavy g) (cap0 g).le
            calc _ ≤ cap g * (σs * Q.h g) := this
              _ = cap g * Q.h g * σs := by ring
              _ = _ := by rw [caph]
        _ = L.card * (96 / N * σs) := by simp
        _ ≤ N * (96 / N * σs) := by gcongr; omega
        _ = _ := by field_simp
    calc _ ≤ 49152 * (σs * n) / (N:ℝ) ^ 2 * (96 * σs) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = τ := by simp only [τ]; field_simp; norm_num
  obtain ⟨U, dimU, hU⟩ := many_directions (fun e : Fin J × Fin n => pieceAt (Q.x e.1) (Q.e e.1 e.2) (len e)) (fun e t => pieceAt_le _ (len0 e) t) β β0
    (fun e => ∑ g, ∑ t, β e g t) (fun e => 96 / (N * len e)) (fun e => le_rfl) (fun e g => by
      simp only [β, ← mul_sum]
      have := mul_le_mul_of_nonneg_left (Q.piece e.1 g e.2 e.2.2) (cap0 g).le
      rw [caph] at this
      rw [← div_div, le_div_iff₀ (len0 e)]; change cap g * (len e * _) ≤ _ at this; linarith) (fun e => by have := len0 e; positivity)
    (fun e => 4 * Q.s e.1 ^ 2 * len e) (fun e => mul_nonneg (by positivity) (len0 e).le) (fun e => b e.1) (fun e => Nat.succ_pos _) ℓ (θ := 4 * τ / N) (by positivity) tr
  have codim : (L.card : ℝ) ≤ finrank ℝ U + N / 2 := by
    have a : ((∑ e : Fin J × Fin n, 2 * b e.1 : ℕ) : ℝ) ≤ N / 8 + 2 * (J * n) := by
      rw [Fintype.sum_prod_type]; push_cast
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum]
      calc _ ≤ n * (2 * ∑ j, (N * Q.s j / (16 * σs * n) + 1)) := by gcongr with j; exact b2 j
        _ = _ := by
          rw [sum_add_distrib, ← sum_div, ← mul_sum, ← hsum]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp; ring
    have c : τ / (4 * τ / N) = N / 4 := by field_simp
    rw [c, Fintype.card_coe] at dimU
    have d : ((Fintype.card (Option (Fin J) ⊕ (Fin J × Fin n)) : ℕ) : ℝ) = J + 1 + J * n := by simp
    rw [d] at dimU
    have j1 : (J:ℝ) ≤ J * n := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hn)
    have j2 : (1:ℝ) ≤ J * n := by exact_mod_cast Jn
    have j3 : 40 * ((J:ℝ) * n) ≤ N := by exact_mod_cast hk
    linarith
  let restr : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ L :=
    { toFun := fun v => WithLp.toLp 2 fun i => v i.1 / cap i.1, map_add' := fun a b => by ext i; simp [add_div], map_smul' := fun a b => by ext i; simp [mul_div_assoc] }
  let bs := stdOrthonormalBasis ℝ Uᗮ
  let κ : Fin (finrank ℝ Uᗮ) → (ι → ℝ) →ₗ[ℝ] ℝ := fun i => (innerSL ℝ (bs i : EuclideanSpace ℝ L)).toLinearMap ∘ₗ restr
  let lo : ι → ℝ := fun g => if g ∈ L then 0 else x g
  let hi : ι → ℝ := fun g => if g ∈ L then cap g else x g
  have x1 : ∀ g, lo g ≤ x g := fun g => by simp only [lo]; split_ifs; exacts [hb.1 g, le_rfl]
  have x2 : ∀ g, x g ≤ hi g := fun g => by
    simp only [hi]; split_ifs with h
    · linarith [light g h, hb.1 g]
    · exact le_rfl
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse κ G hG x x1 x2
  rw [Fintype.card_fin] at v5
  have off : ∀ g, g ∉ L → v g = x g := fun g hg => le_antisymm (by simpa [hi, hg] using v2 g) (by simpa [lo, hg] using v1 g)
  have on1 : ∀ g ∈ L, 0 ≤ v g := fun g hg => by simpa [lo, hg] using v1 g
  have on2 : ∀ g ∈ L, v g ≤ cap g := fun g hg => by simpa [hi, hg] using v2 g
  have hy : restr (v - x) ∈ U := by
    rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
    intro u hu
    have z : ∀ i, ⟪(bs i : EuclideanSpace ℝ L), restr (v - x)⟫_ℝ = 0 := fun i => by
      have := v3 i; rw [← sub_eq_zero, ← map_sub] at this; simpa [κ] using this
    have e : u = ∑ i, bs.repr ⟨u, hu⟩ i • (bs i : EuclideanSpace ℝ L) := by
      have := congrArg (Subtype.val) (bs.sum_repr ⟨u, hu⟩); simpa using this.symm
    rw [e, sum_inner]; exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, z, mul_zero]
  obtain ⟨rows, ycost⟩ := hU _ hy
  set u := (restr (v - x)).ofLp with hu
  have back : scale u = fun g => v g - x g := by
    funext g
    by_cases hg : g ∈ L
    · have := (cap0 g).ne'
      simp only [scale, LinearMap.coe_mk, AddHom.coe_mk, hg, dite_true]; show cap g * ((v g - x g) / cap g) = _; field_simp
    · simp [scale, hg, off g hg]
  have tot : ∑ g, v g = 1 := by
    have a := rows (.inl none)
    change total (scale u) = 0 at a
    rw [back] at a
    have : ∑ g, (v g - x g) = 0 := by simpa [total] using a
    rw [sum_sub_distrib, hb.2] at this; linarith
  have hv : Q.Ok v := ⟨⟨fun g => by by_cases h : g ∈ L; exacts [on1 g h, off g h ▸ hb.1 g], tot⟩, fun j => by
    have a := rows (.inl (some j))
    change lin (Q.r j) (scale u) = 0 at a
    rw [back, lin_apply] at a
    simp only [sub_mul, sum_sub_distrib, hr j] at a; linarith⟩
  refine ⟨v, hv, ?_, ?_⟩
  · let P := L.filter fun i => v i = cap i
    have hP : 32 * P.card ≤ N := by
      have a := few v P (96 / N) hv fun i hi => by rw [(mem_filter.1 hi).2, caph]
      rw [mul_div_assoc', div_le_iff₀ N0] at a
      exact_mod_cast (by linarith : (32:ℝ) * P.card ≤ N)
    have sub : supp v ⊆ H ∪ (between lo hi v ∪ P) := fun g hg => by
      have gn : v g ≠ 0 := (mem_filter.1 hg).2
      by_cases h : g ∈ L
      · by_cases e : v g = cap g
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h, e⟩))
        · exact mem_union_right _ (mem_union_left _ (by simp [between, lo, hi, h, gn, e]))
      · have xs : g ∈ supp x := by rw [supp, mem_filter]; exact ⟨mem_univ _, off g h ▸ gn⟩
        exact mem_union_left _ (mem_filter.2 ⟨xs, fun c => h (mem_filter.2 ⟨xs, c⟩)⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le H (between lo hi v ∪ P)
    have c3 := card_union_le (between lo hi v) P
    have dim := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace, Fintype.card_coe] at dim
    have cd : 2 * L.card ≤ 2 * finrank ℝ U + N := by exact_mod_cast (by linarith : (2:ℝ) * L.card ≤ 2 * finrank ℝ U + N)
    omega
  · rw [← G0]
    refine v6.trans ((G1 v hv).trans (add_le_add le_rfl ?_))
    have e : Q.dist v x = ∑ e : Fin J × Fin n, (4 * Q.s e.1 ^ 2 * len e) * signedSq (pieceAt (Q.x e.1) (Q.e e.1 e.2) (len e)) (β e) u := by
      rw [dist, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [signedSq_pieces (Q.x j) (Q.γ j) (Q.e j) n (Q.e_zero j) (Q.e_one j) (Q.e_lt j) _ fun i hi => by
        have a := rows (.inr (j, ⟨i, hi⟩))
        change signedAt (Q.x j) (Q.γ j) (Q.e j i) (scale u) = 0 at a
        rwa [back] at a, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      have : signedAt (pieceAt (Q.x j) (Q.e j i) (len (j, i))) (β (j, i)) t u = signedAt (pieceAt (Q.x j) (Q.e j i) (len (j, i))) (fun g => pieceOf (Q.x j) (Q.γ j g) (Q.e j i) (len (j, i))) t fun g => v g - x g := by
        rw [← back]
        show ∑ g : L, u g * upto _ (fun s => cap g * pieceOf (Q.x j) (Q.γ j g) (Q.e j i) (len (j, i)) s) t = ∑ g, scale u g * _
        rw [overL]
        exact signed_scale _ (fun g : L => pieceOf (Q.x j) (Q.γ j g) (Q.e j i) (len (j, i))) (fun g => cap g) u t
      change signedAt _ _ t _ * signedAt _ _ t _ = signedAt _ (β (j, i)) t u * signedAt _ (β (j, i)) t u
      rw [this]
    rw [e]
    refine ycost.trans ?_
    have sq : ∑ i, u i ^ 2 ≤ N := by
      calc _ ≤ ∑ _i : L, (1:ℝ) := sum_le_sum fun i _ => by
            have a := on1 i i.2; have b := on2 i i.2; have c := hb.1 i; have d := light i i.2; have c0 := cap0 i
            have : |u i| ≤ 1 := by
              show |(v i - x i) / cap i| ≤ 1
              rw [abs_div, abs_of_pos c0, div_le_one c0, abs_le]; constructor <;> linarith
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
        _ = L.card := by simp
        _ ≤ N := by exact_mod_cast (by omega : L.card ≤ N)
    calc _ ≤ 4 * τ / N * N := mul_le_mul_of_nonneg_left sq (by positivity)
      _ = 4 * τ := by field_simp
      _ = _ := by simp only [τ]; ring

/-- **All rounds.** -/
lemma rounds (hJ : 1 ≤ J) (hn : 1 ≤ n) (F : (ι → ℝ) → ℝ)
    (hF : ∀ x, Q.Ok x → ∃ G : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ G ∧ G x = F x ∧ ∀ v, Q.Ok v → G v ≤ F v + Q.dist v x) {k : ℕ} (hk : 40 * (J * n) ≤ k) :
    ∀ x : ι → ℝ, Q.Ok x → ∃ v, Q.Ok v ∧ (supp v).card ≤ k ∧ F x ≤ F v + 150994944 * (n * (∑ j, Q.s j) ^ 2) / (k:ℝ) ^ 2 := by
  have Jn : 1 ≤ J * n := Nat.mul_pos hJ hn
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set c : ℝ := 18874368 * (n * (∑ j, Q.s j) ^ 2) with hc
  have c0 : 0 ≤ c := by positivity
  have fin : 150994944 * (n * (∑ j, Q.s j) ^ 2) / (k:ℝ) ^ 2 = c / k * (8 / k) := by rw [hc]; field_simp; ring
  rw [fin]
  have μ0 : 0 ≤ c / k := by positivity
  suffices H : ∀ N, ∀ x : ι → ℝ, (supp x).card = N → k < N → Q.Ok x → ∃ v, Q.Ok v ∧ (supp v).card ≤ k ∧ F x ≤ F v + c / k * (8 / k - 7 / N) by
    intro x hx
    by_cases h : (supp x).card ≤ k
    · exact ⟨x, hx, h, le_add_of_nonneg_right (by positivity)⟩
    · obtain ⟨v, a, b, d⟩ := H _ x rfl (not_le.1 h) hx
      refine ⟨v, a, b, d.trans ?_⟩
      gcongr; exact sub_le_self _ (by positivity)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hN hkN hx
    obtain ⟨u, hu, u1, u2⟩ := Q.round hJ hn F hF x hx (by omega)
    rw [hN, ← hc] at u2
    rw [hN] at u1
    have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have kN : (k:ℝ) ≤ N := by exact_mod_cast hkN.le
    have small : c / (N:ℝ) ^ 2 ≤ c / k * (1 / N) := by
      rw [div_mul_div_comm, mul_one, sq]; gcongr
    by_cases hs : (supp u).card ≤ k
    · refine ⟨u, hu, hs, u2.trans (add_le_add le_rfl ?_)⟩
      have : 1 / (N:ℝ) ≤ 8 / k - 7 / N := by
        have : 8 / (N:ℝ) ≤ 8 / k := by gcongr
        have : 8 / (N:ℝ) = 1 / N + 7 / N := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this μ0]
    · obtain ⟨v, hv, v1, v2⟩ := ih _ (by omega) u rfl (not_le.1 hs) hu
      refine ⟨v, hv, v1, ?_⟩
      have un : 8 * ((supp u).card : ℝ) ≤ 7 * N := by exact_mod_cast u1
      have u0 : (0:ℝ) < (supp u).card := by exact_mod_cast (by omega : 0 < (supp u).card)
      have : 1 / (N:ℝ) - 7 / (supp u).card ≤ - (7 / N) := by
        have : 8 / (N:ℝ) ≤ 7 / (supp u).card := by rw [div_le_div_iff₀ N0 u0]; linarith
        have : 8 / (N:ℝ) = 1 / N + 7 / N := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this μ0]

end Scales
end BlendAudit
