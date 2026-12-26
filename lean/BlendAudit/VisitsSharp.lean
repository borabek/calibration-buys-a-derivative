import BlendAudit.HalfSpace
import BlendAudit.VisitsDraw
import BlendAudit.BoundedShifts

/-!
# The sharp law for recurrent events

With `J` visits and events that can recur, the pooled hidden win is at most a constant times `min(J, k) / k²`.
Groups of small weight are merged in rounds. A round uses the half of the directions on which all visits together are cheap (`half_directions`), and it removes at least one eighth
of the groups. The losses of the rounds add up to a geometric series.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Mean of the distribution function of a score. -/
noncomputable def meanUpto (A : Score ι S) (v : ι → ℝ) : ℝ := ∫ t in (0:ℝ)..1, upto A.x (mix A.β v) t

lemma lifted_strong (A : Score ι S) (B : Score ι T) (x v z : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lifted A B x (a • v + b • z) + a * b * (meanUpto A v - meanUpto A z) ^ 2 ≤ a * lifted A B x v + b * lifted A B x z := by
  set c := meanUpto A v - meanUpto A z with hc
  have nv := nice_upto A.x (mix A.β v)
  have nz := nice_upto A.x (mix A.β z)
  have nl : Nice fun t => a * b * (2 * c * (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) - c ^ 2) :=
    (Nice.const _).mul (((Nice.const _).mul (nv.sub nz)).sub (Nice.const _))
  have e : a * b * c ^ 2 = ∫ t in (0:ℝ)..1, a * b * (2 * c * (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t) - c ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((Nice.const _).mul (nv.sub nz)).integrable (Nice.const _).integrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub nv.integrable nz.integrable]
    change _ = a * b * (2 * c * (meanUpto A v - meanUpto A z) - _)
    rw [← hc, intervalIntegral.integral_const]; simp only [sub_zero, one_smul]; ring
  rw [e]
  simp only [lifted]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((Nice.const a).mul (nice_lifted A B x v)).integrable ((Nice.const b).mul (nice_lifted A B x z)).integrable,
    ← intervalIntegral.integral_add (nice_lifted A B x _).integrable nl.integrable]
  refine intervalIntegral.integral_mono_on zero_le_one ((nice_lifted A B x _).add nl).integrable
    (((Nice.const a).mul (nice_lifted A B x v)).add ((Nice.const b).mul (nice_lifted A B x z))).integrable fun t _ => ?_
  rw [upto_comb, upto_comb]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t - c))]

/-- What B wins at all visits together, with the allowance `D`. -/
noncomputable def surplus {J : ℕ} (q : Fin J → ℝ) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (D : ℝ) (v : ι → ℝ) : ℝ :=
  ∑ j, q j * (energy (B j).toScore.x (mix (B j).toScore.β v) - energy (A j).toScore.x (mix (A j).toScore.β v) - 2 * D * (A j).pairs v)

/-- Half of the directions on every set of groups are cheap: a move on `n` groups costs at most `c n / n` for each unit of its squared length. -/
def CheapHalf (cost : (ι → ℝ) → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ L : Finset ι, 1 ≤ L.card → ∃ U : Submodule ℝ (EuclideanSpace ℝ L), L.card ≤ 2 * finrank ℝ U + 2 ∧ ∀ y : ι → ℝ, (∀ g, g ∉ L → y g = 0) → WithLp.toLp 2 (fun i : L => y i) ∈ U →
    ∑ i : L, y i = 0 ∧ cost y ≤ c L.card / L.card * ∑ i : L, y i ^ 2

/-- At every blend a convex function touches `F` and exceeds it by at most the cost of the move. -/
def Touches (F cost : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, IsBlend x → ∃ G : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ G ∧ G x = F x ∧ ∀ v, IsBlend v → G v ≤ F v + cost fun g => v g - x g

/-- **One round of merging.** -/
lemma merge_round {F cost : (ι → ℝ) → ℝ} (touch : Touches F cost) {c : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) (cm : Monotone c) (cheap : CheapHalf cost c)
    (x : ι → ℝ) (hx : IsBlend x) (h8 : 8 ≤ (supp x).card) :
    ∃ v, IsBlend v ∧ 8 * (supp v).card ≤ 7 * (supp x).card ∧ F x ≤ F v + 64 * (c (supp x).card / ((supp x).card : ℝ) ^ 2) := by
  classical
  set n := (supp x).card with hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let L := (supp x).filter fun i => x i ≤ 4 / n
  let H := (supp x).filter fun i => ¬ x i ≤ 4 / n
  have split : L.card + H.card = n := card_filter_add_card_filter_not _
  have heavy : 4 * H.card ≤ n := by
    have a : (H.card : ℝ) * (4 / n) ≤ 1 := by
      calc (H.card : ℝ) * (4 / n) = ∑ _i ∈ H, (4 / n : ℝ) := by simp
        _ ≤ ∑ i ∈ H, x i := sum_le_sum fun i hi => (not_le.1 (mem_filter.1 hi).2).le
        _ ≤ ∑ i, x i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx.1 i
        _ = 1 := hx.2
    rw [mul_div_assoc', div_le_one n0] at a
    exact_mod_cast (by linarith : (4:ℝ) * H.card ≤ n)
  have hL : 1 ≤ L.card := by omega
  obtain ⟨U, dimU, hU⟩ := cheap L hL
  let restr : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ L :=
    { toFun := fun v => WithLp.toLp 2 fun i => v i.1, map_add' := fun a b => by ext i; simp, map_smul' := fun a b => by ext i; simp }
  let b := stdOrthonormalBasis ℝ Uᗮ
  let ℓ : Fin (finrank ℝ Uᗮ) → (ι → ℝ) →ₗ[ℝ] ℝ := fun i => (innerSL ℝ (b i : EuclideanSpace ℝ L)).toLinearMap ∘ₗ restr
  let lo : ι → ℝ := fun g => if g ∈ L then 0 else x g
  let hi : ι → ℝ := fun g => if g ∈ L then 8 / n else x g
  have x1 : ∀ g, lo g ≤ x g := fun g => by simp only [lo]; split_ifs; exacts [hx.1 g, le_rfl]
  have x2 : ∀ g, x g ≤ hi g := fun g => by
    simp only [hi]; split_ifs with h
    · exact (mem_filter.1 h).2.trans (by gcongr; norm_num)
    · exact le_rfl
  obtain ⟨G, hG, start, above⟩ := touch x hx
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ G hG x x1 x2
  rw [Fintype.card_fin] at v5
  have off : ∀ g, g ∉ L → v g = x g := fun g hg => le_antisymm (by simpa [hi, hg] using v2 g) (by simpa [lo, hg] using v1 g)
  have on1 : ∀ g ∈ L, 0 ≤ v g := fun g hg => by simpa [lo, hg] using v1 g
  have on2 : ∀ g ∈ L, v g ≤ 8 / n := fun g hg => by simpa [hi, hg] using v2 g
  have hy : restr (v - x) ∈ U := by
    rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
    intro u hu
    have z : ∀ i, ⟪(b i : EuclideanSpace ℝ L), restr (v - x)⟫_ℝ = 0 := fun i => by
      have := v3 i; rw [← sub_eq_zero, ← map_sub] at this; simpa [ℓ] using this
    have e : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i : EuclideanSpace ℝ L) := by
      have := congrArg (Subtype.val) (b.sum_repr ⟨u, hu⟩); simpa using this.symm
    rw [e, sum_inner]; exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, z, mul_zero]
  obtain ⟨ysum, ycost⟩ := hU (fun g => v g - x g) (fun g hg => by rw [off g hg, sub_self]) hy
  have total : ∑ i, v i = 1 := by
    have a : ∑ i, (v i - x i) = ∑ i ∈ L, (v i - x i) := (sum_subset (subset_univ L) fun i _ h => by rw [off i h, sub_self]).symm
    rw [← sum_coe_sort L, ysum, sum_sub_distrib, hx.2] at a; linarith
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
    have sub : supp v ⊆ H ∪ (between lo hi v ∪ P) := fun g hg => by
      have gn : v g ≠ 0 := (mem_filter.1 hg).2
      by_cases h : g ∈ L
      · by_cases e : v g = 8 / n
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h, e⟩))
        · exact mem_union_right _ (mem_union_left _ (by simp [between, lo, hi, h, gn, e]))
      · have xs : g ∈ supp x := by rw [supp, mem_filter]; exact ⟨mem_univ _, off g h ▸ gn⟩
        exact mem_union_left _ (mem_filter.2 ⟨xs, fun c => h (mem_filter.2 ⟨xs, c⟩)⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le H (between lo hi v ∪ P)
    have c3 := card_union_le (between lo hi v) P
    have dim := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace, Fintype.card_coe] at dim
    omega
  · rw [start] at v6
    refine (v6.trans (above v hv)).trans (add_le_add le_rfl (ycost.trans ?_))
    have M0 : (0:ℝ) < L.card := by exact_mod_cast hL
    have sq : ∑ i : L, (v i - x i) ^ 2 ≤ L.card * (8 / n) ^ 2 := by
      calc _ ≤ ∑ _i : L, (8 / n : ℝ) ^ 2 := sum_le_sum fun i _ => by
            have a := on1 i i.2; have b := on2 i i.2; have c := hx.1 i; have d := x2 i.1; simp only [hi, i.2, ite_true] at d
            exact sq_le_sq' (by linarith) (by linarith)
        _ = _ := by simp
    have mn : c L.card ≤ c n := cm (by omega)
    calc _ ≤ c L.card / L.card * (L.card * (8 / n) ^ 2) := mul_le_mul_of_nonneg_left sq (div_nonneg (c0 _) M0.le)
      _ = 64 * (c L.card / (n:ℝ) ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- All rounds. -/
lemma merge_rounds {F cost : (ι → ℝ) → ℝ} (touch : Touches F cost) {c : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) (cm : Monotone c) (cheap : CheapHalf cost c)
    {k : ℕ} (hk : 7 ≤ k) (cs : ∀ n, k ≤ n → c n * k ≤ c k * n) : ∀ x : ι → ℝ, IsBlend x → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      F x ≤ F v + 512 * (c k / (k:ℝ) ^ 2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set μ : ℝ := c k / (k:ℝ) with hμ
  have μ0 : 0 ≤ μ := div_nonneg (c0 k) k0.le
  suffices H : ∀ n, ∀ x : ι → ℝ, (supp x).card = n → k < n → IsBlend x → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      F x ≤ F v + 64 * μ * (8 / k - 7 / n) by
    intro x hx
    have e : 512 * (c k / (k:ℝ) ^ 2) = 64 * μ * (8 / k) := by rw [hμ]; field_simp; ring
    by_cases h : (supp x).card ≤ k
    · exact ⟨x, hx, h, le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg (c0 k) (by positivity)))⟩
    · obtain ⟨v, a, b, c⟩ := H _ x rfl (not_le.1 h) hx
      refine ⟨v, a, b, c.trans ?_⟩
      rw [e]; gcongr; exact sub_le_self _ (by positivity)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hkn hx
    obtain ⟨u, hu, u1, u2⟩ := merge_round touch c0 cm cheap x hx (by omega)
    rw [hn] at u1 u2
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have kn : (k:ℝ) ≤ n := by exact_mod_cast hkn.le
    have small : c n / (n:ℝ) ^ 2 ≤ μ * (1 / n) := by
      have a := cs n hkn.le
      rw [hμ, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right a n0.le]
    by_cases hs : (supp u).card ≤ k
    · refine ⟨u, hu, hs, u2.trans (add_le_add le_rfl ?_)⟩
      have : 1 / (n:ℝ) ≤ 8 / k - 7 / n := by
        have : 8 / (n:ℝ) ≤ 8 / k := by gcongr
        have : 8 / (n:ℝ) = 1 / n + 7 / n := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this μ0]
    · obtain ⟨v, hv, v1, v2⟩ := ih _ (by omega) u rfl (not_le.1 hs) hu
      refine ⟨v, hv, v1, ?_⟩
      have un : 8 * ((supp u).card : ℝ) ≤ 7 * n := by exact_mod_cast u1
      have u0 : (0:ℝ) < (supp u).card := by exact_mod_cast (by omega : 0 < (supp u).card)
      have : 1 / (n:ℝ) - 7 / (supp u).card ≤ - (7 / n) := by
        have : 8 / (n:ℝ) ≤ 7 / (supp u).card := by rw [div_le_div_iff₀ n0 u0]; linarith
        have : 8 / (n:ℝ) = 1 / n + 7 / n := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this μ0]

/-- The cost of a move for the pooled scores. -/
noncomputable def visitCost {J : ℕ} (q : Fin J → ℝ) (B : Fin J → Model ι T) (y : ι → ℝ) : ℝ := ∑ j, q j * signedSq (B j).toScore.x (B j).toScore.β y

/-- The surplus is touched from above by convex functions. -/
lemma surplus_touches {J : ℕ} (q : Fin J → ℝ) (q0 : ∀ j, 0 ≤ q j) (A : Fin J → Model ι S) (B : Fin J → Model ι T) {D : ℝ} (hD : -(1 / 2) ≤ D) : Touches (surplus q A B D) (visitCost q B) := fun x hx => by
  let G : (ι → ℝ) → ℝ := fun v => ∑ j, q j * (lifted (A j).toScore (B j).toScore x v - 2 * D * (meanUpto (A j).toScore v - meanUpto (A j).toScore v * meanUpto (A j).toScore v))
  have hG : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun v _ z _ a c ha hc hac => ?_⟩
    simp only [G, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have s := lifted_strong (A j).toScore (B j).toScore x v z ha hc hac
    have lin : meanUpto (A j).toScore (a • v + c • z) = a * meanUpto (A j).toScore v + c * meanUpto (A j).toScore z := by
      simp only [meanUpto]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((Nice.const a).mul (nice_upto _ _)).integrable ((Nice.const c).mul (nice_upto _ _)).integrable]
      exact intervalIntegral.integral_congr fun t _ => upto_comb ..
    rw [lin]
    set mv := meanUpto (A j).toScore v
    set mz := meanUpto (A j).toScore z
    have key : lifted (A j).toScore (B j).toScore x (a • v + c • z) - 2 * D * ((a * mv + c * mz) - (a * mv + c * mz) * (a * mv + c * mz)) ≤
        a * (lifted (A j).toScore (B j).toScore x v - 2 * D * (mv - mv * mv)) + c * (lifted (A j).toScore (B j).toScore x z - 2 * D * (mz - mz * mz)) := by
      obtain rfl : c = 1 - a := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hc) (mul_nonneg (by linarith : 0 ≤ 1 + 2 * D) (sq_nonneg (mv - mz)))]
    calc _ ≤ q j * _ := mul_le_mul_of_nonneg_left key (q0 j)
      _ = _ := by ring
  have form : ∀ u, IsBlend u → G u = surplus q A B D u + ∑ j, q j * ∫ t in (0:ℝ)..1, (upto (B j).toScore.x (mix (B j).toScore.β u) t - upto (B j).toScore.x (mix (B j).toScore.β x) t) *
      (upto (B j).toScore.x (mix (B j).toScore.β u) t - upto (B j).toScore.x (mix (B j).toScore.β x) t) := fun u hu => by
    simp only [G, surplus, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : meanUpto (A j).toScore u = 1 - (A j).prev u := mean_upto (A j) hu
    rw [this, lifted_eq, Model.pairs]; ring
  refine ⟨G, hG, by rw [form x hx]; simp, fun v hv => le_of_eq ?_⟩
  rw [form v hv]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : upto (B j).toScore.x (mix (B j).toScore.β v) t - upto (B j).toScore.x (mix (B j).toScore.β x) t = signedAt (B j).toScore.x (B j).toScore.β t fun g => v g - x g := by
    rw [upto_mix, upto_mix, ← sum_sub_distrib]
    simp only [← sub_mul]; rfl
  simp only [this]

/-- A move on the set `L` costs the same on `L` alone. -/
lemma signedSq_on (x : T → ℝ) (β : ι → T → ℝ) (L : Finset ι) {y : ι → ℝ} (h : ∀ g, g ∉ L → y g = 0) : signedSq x β y = signedSq x (fun i : L => β i) fun i : L => y i := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : signedAt x β t y = signedAt x (fun i : L => β i) t fun i : L => y i := by
    show ∑ i, y i * upto x (β i) t = ∑ i : L, y i * upto x (β i) t
    rw [sum_coe_sort L fun i => y i * upto x (β i) t]
    exact (sum_subset (subset_univ L) fun i _ hi => by rw [h i hi, zero_mul]).symm
  simp only [this]

/-- All rounds, if everybody is seen at all visits. -/
lemma visit_rounds {J : ℕ} (hJ : 1 ≤ J) (q : Fin J → ℝ) (q0 : ∀ j, 0 ≤ q j) (q1 : ∑ j, q j = 1) (A : Fin J → Model ι S) (B : Fin J → Model ι T) {D : ℝ} (hD : -(1 / 2) ≤ D)
    {k : ℕ} (hk : 7 ≤ k) (x : ι → ℝ) (hx : IsBlend x) : ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧
      surplus q A B D x ≤ surplus q A B D v + 262144 * ((min J k : ℕ) / (k:ℝ) ^ 2) := by
  classical
  obtain ⟨v, a, b, h⟩ := merge_rounds (surplus_touches q q0 A B hD) (c := fun n => 512 * ((min J n : ℕ) : ℝ)) (fun n => by positivity)
    (fun a b h => mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_min_left J h) (by norm_num))
    (fun L hL => by
      obtain ⟨U, dimU, hU⟩ := half_directions (ι := L) hJ (by rwa [Fintype.card_coe]) (fun j => (B j).toScore.x) (fun j => (B j).toScore.x_le_one) (fun j i => (B j).toScore.β i)
        (fun j i s => (B j).toScore.β_nonneg i s) (fun j i => (B j).toScore.mass i) q q0 q1
      rw [Fintype.card_coe] at dimU hU
      exact ⟨U, dimU, fun y y0 yU => ⟨(hU _ yU).1, by simpa only [visitCost, signedSq_on _ _ L y0] using (hU _ yU).2⟩⟩) hk (fun n hkn => by
      have : min J n * k ≤ min J k * n := by
        rcases le_total J k with h | h
        · rw [min_eq_left h, min_eq_left (h.trans hkn)]; exact Nat.mul_le_mul_left _ hkn
        · rw [min_eq_right h, mul_comm k n]; exact Nat.mul_le_mul_right _ (min_le_right _ _)
      have : ((min J n : ℕ) : ℝ) * k ≤ (min J k : ℕ) * n := by exact_mod_cast this
      linarith) x hx
  exact ⟨v, a, b, h.trans (le_of_eq (by ring))⟩

lemma pooled_mem {J : ℕ} (m : Fin J → ℝ) (M : Fin J → Model ι S) {v : ι → ℝ} (hv : IsBlend v) : 0 ≤ pooled m M v ∧ pooled m M v ≤ 1 := by
  have cr : ∀ a b : ℝ, 0 ≤ credit a b ∧ credit a b ≤ 1 := fun a b => by unfold credit; split_ifs <;> norm_num
  have p0 : ∀ j s, 0 ≤ ∑ g, v g * (M j).pos g s := fun j s => sum_nonneg fun g _ => mul_nonneg (hv.1 g) ((M j).pos_nonneg g s)
  have n0 : ∀ j s, 0 ≤ ∑ g, v g * (M j).neg g s := fun j s => sum_nonneg fun g _ => mul_nonneg (hv.1 g) ((M j).neg_nonneg g s)
  have w0 : ∀ j, 0 ≤ (M j).won v := fun j => sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (p0 j s) (n0 j t)) (cr _ _).1
  have w1 : ∀ j, (M j).won v ≤ (M j).pairs v := fun j => by
    have a : ∑ s, ∑ g, v g * (M j).pos g s = (M j).prev v := by rw [sum_comm]; exact sum_congr rfl fun g _ => (mul_sum ..).symm
    have b : ∑ s, ∑ g, v g * (M j).neg g s = 1 - (M j).prev v := by
      have : ∑ s, ∑ g, v g * (M j).pos g s + ∑ s, ∑ g, v g * (M j).neg g s = 1 := by
        rw [sum_comm, sum_comm (f := fun s g => v g * (M j).neg g s), ← sum_add_distrib, ← hv.2]
        exact sum_congr rfl fun g _ => by rw [← mul_sum, ← mul_sum, ← mul_add, ← sum_add_distrib, (M j).mass g, mul_one]
      linarith
    calc (M j).won v ≤ ∑ s, ∑ t, (∑ g, v g * (M j).pos g s) * (∑ g, v g * (M j).neg g t) :=
          sum_le_sum fun s _ => sum_le_sum fun t _ => mul_le_of_le_one_right (mul_nonneg (p0 j s) (n0 j t)) (cr _ _).2
      _ = _ := by rw [← sum_mul_sum, a, b]; rfl
  have top := sum_le_sum fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left (w1 j) (sq_nonneg (m j))
  have pos : 0 ≤ ∑ j, m j ^ 2 * (M j).won v := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (w0 j)
  exact ⟨div_nonneg pos (pos.trans top), div_le_one_of_le₀ top (pos.trans top)⟩

/-- **The sharp law for recurrent events.** For every number `J` of visits and every size `k` of the audited blends the hidden win is at most
`131072 min(J, k) / (ρ (1 - ρ) k²)`. -/
theorem visits_sharp {J : ℕ} (m : Fin J → ℝ) (hm : ∃ j, m j ≠ 0) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D ρ : ℝ} (hD : -(1 / 2) ≤ D) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, ρ ≤ (B j).prev w ∧ (B j).prev w ≤ 1 - ρ) :
    pooled m B w - pooled m A w ≤ D + 131072 * (min J k : ℕ) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) := by
  obtain ⟨j₀, hj₀⟩ := hm
  have hJ : 1 ≤ J := by have := j₀.2; omega
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s0 : 0 < ρ * (1 - ρ) := mul_pos ρ0 (sub_pos.2 ρ1)
  by_cases h7 : 7 ≤ k
  · have hpairs : ∀ j v, (A j).pairs v = (B j).pairs v := fun j v => by
      have : (A j).prev v = (B j).prev v := sum_congr rfl fun g _ => by rw [hAB j g]
      rw [Model.pairs, Model.pairs, this]
    set Q := ∑ j, m j ^ 2 with hQ
    have Q0 : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j₀, mem_univ _, by positivity⟩
    let q : Fin J → ℝ := fun j => m j ^ 2 / Q
    obtain ⟨v, hv, hc, le⟩ := visit_rounds hJ q (fun j => by positivity) (by rw [← sum_div, ← hQ, div_self Q0.ne']) A B hD h7 w hw
    have form : ∀ u, IsBlend u → Q * surplus q A B D u = 2 * (∑ j, m j ^ 2 * (B j).won u - ∑ j, m j ^ 2 * (A j).won u) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs u := fun u hu => by
      simp only [surplus, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← won_energy (A j) (B j) (hAB j) hu, hpairs]; simp only [q]; field_simp
    have zero := form v hv ▸ pooled_nonpos m A B hAB hv (H v hv hc)
    have N : ρ * (1 - ρ) * Q ≤ ∑ j, m j ^ 2 * (B j).pairs w := by
      rw [hQ, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((B j).pairs_ge (rate j).1 (rate j).2) (sq_nonneg _)
    have N0 := (mul_pos s0 Q0).trans_le N
    have le' := mul_le_mul_of_nonneg_left le Q0.le
    rw [form w hw, mul_add] at le'
    rw [pooled_diff m A B hAB, div_le_iff₀ N0]
    have c : Q * (262144 * (((min J k : ℕ) : ℝ) / (k:ℝ) ^ 2)) ≤ 2 * (131072 * (min J k : ℕ) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) * ∑ j, m j ^ 2 * (B j).pairs w) := by
      calc _ = 2 * (131072 * (min J k : ℕ) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) * (ρ * (1 - ρ) * Q)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    linarith
  · have a := (pooled_mem m B hw).2
    have b := (pooled_mem m A hw).1
    have one : (1:ℝ) ≤ (min J k : ℕ) := by exact_mod_cast le_min hJ hk
    have k7 : (k:ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
    have big : (3 / 2 : ℝ) ≤ 131072 * (min J k : ℕ) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have r : ρ * (1 - ρ) ≤ 1 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
      have k2 : (k:ℝ) ^ 2 ≤ 36 := by nlinarith
      nlinarith [mul_le_mul r k2 (by positivity) zero_le_one]
    linarith

end BlendAudit
