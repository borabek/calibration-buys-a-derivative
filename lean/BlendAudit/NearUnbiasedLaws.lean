import BlendAudit.NearUnbiased
import BlendAudit.Quantisation

/-!
# Near is the same as unbiased, for score laws

A number bounds the squared distance to the nearest blend of `k` groups in every family exactly if it bounds the mean squared distance to a random blend of `k` groups with the right mean in every
family. This holds for the squared distance of the distribution functions, and for the squared distance up to a constant.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- The least squared distance of two distribution functions up to a constant. -/
noncomputable def lawVar {S : Type*} [Fintype S] (x b c : S → ℝ) : ℝ := (∫ t in (0:ℝ)..1, (upto x b t - upto x c t) ^ 2) - (∫ t in (0:ℝ)..1, (upto x b t - upto x c t)) ^ 2

section general
variable {Ω : Type*}

/-- Families of members of `P` with any quadratic form that is given by pairs of members. -/
lemma worst_case (P : Ω → Prop) (q : Ω → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    (∀ (ι : Type) [Fintype ι] (β : ι → Ω), (∀ g, P (β g)) → ∀ w, IsBlend w → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ gram (fun i j => q (β i) (β j)) (fun i => v i - w i) ≤ C) ↔
      ∀ (ι : Type) [Fintype ι] (β : ι → Ω), (∀ g, P (β g)) → ∀ w, IsBlend w →
        ∃ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V ∧ ∑ t, ρ t * gram (fun i j => q (β i) (β j)) (fun i => V t i - w i) ≤ C := by
  classical
  constructor
  · intro H ι _ β hβ w hw
    obtain ⟨r, ⟨n, ρ, V, hV, e⟩, -, x, hx, far⟩ := near_unbiased (fun i j => q (β i) (β j)) hk hw
    refine ⟨n, ρ, V, hV, e.trans_le ?_⟩
    -- the groups of `x` form a family of their own
    let I := {i // x i ≠ 0}
    have ex : ∀ f : ι → ℝ, (∀ i, x i = 0 → f i = 0) → ∑ i : I, f i = ∑ i, f i := fun f hf => by
      rw [← sum_subset (subset_univ (univ.filter fun i => x i ≠ 0)) fun i _ hi => hf i (by simpa using hi)]
      exact (sum_subtype _ (fun i => by simp) f).symm
    obtain ⟨u, hu, uk, uC⟩ := H I (fun i => β i) (fun i => hβ i) (fun i => x i) ⟨fun i => hx.1 _, (ex x fun _ h => h).trans hx.2⟩
    let v : ι → ℝ := fun i => if h : x i ≠ 0 then u ⟨i, h⟩ else 0
    have vi : ∀ i : I, v i = u i := fun i => dif_pos i.2
    have v0 : ∀ i, x i = 0 → v i = 0 := fun i h => dif_neg (not_not.2 h)
    have vb : IsBlend v := ⟨fun i => by simp only [v]; split_ifs; exacts [hu.1 _, le_rfl], by rw [← ex v v0]; simp only [vi]; exact hu.2⟩
    have vk : (supp v).card ≤ k := by
      refine le_trans ?_ uk
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun i hi => ?_
      simp only [supp, mem_filter, mem_univ, true_and] at hi
      have h : x i ≠ 0 := fun h => hi (v0 i h)
      exact mem_map.2 ⟨⟨i, h⟩, by simp only [supp, mem_filter, mem_univ, true_and]; rwa [← vi ⟨i, h⟩], rfl⟩
    refine (far v vb vk v0).trans (le_of_eq_of_le ?_ uC)
    unfold gram
    rw [← ex _ fun i h => by simp [v0 i h, h]]
    refine sum_congr rfl fun i _ => ?_
    rw [← ex _ fun j h => by simp [v0 j h, h]]
    simp only [vi]
  · intro H ι _ β hβ w hw
    obtain ⟨n, ρ, V, hV, le⟩ := H ι β hβ w hw
    by_contra no; push Not at no
    have : C < ∑ t, ρ t * gram (fun i j => q (β i) (β j)) (fun i => V t i - w i) := by
      have pos : ∃ t, 0 < ρ t := by
        by_contra h; push Not at h
        have := sum_nonpos fun t (_ : t ∈ univ) => h t
        rw [hV.law.2] at this; linarith
      obtain ⟨t, ht⟩ := pos
      calc C = ∑ t, ρ t * C := by rw [← sum_mul, hV.law.2, one_mul]
        _ < _ := sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (no _ (hV.sparse t).1 (hV.sparse t).2).le (hV.law.1 t)) ⟨t, mem_univ t, mul_lt_mul_of_pos_left (no _ (hV.sparse t).1 (hV.sparse t).2) ht⟩
    linarith

end general

section laws
variable {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (v w : ι → ℝ)

lemma upto_mix_sub (t : ℝ) : upto x (mix β v) t - upto x (mix β w) t = ∑ i, (v i - w i) * upto x (β i) t := by
  rw [upto_mix, upto_mix, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma integral_pairs : ∫ t in (0:ℝ)..1, (upto x (mix β v) t - upto x (mix β w) t) ^ 2 = gram (fun i j => ∫ t in (0:ℝ)..1, upto x (β i) t * upto x (β j) t) fun i => v i - w i := by
  have e : ∀ t, (upto x (mix β v) t - upto x (mix β w) t) ^ 2 = ∑ i, ∑ j, (v i - w i) * (v j - w j) * (upto x (β i) t * upto x (β j) t) := fun t => by
    rw [upto_mix_sub, sq, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have n : ∀ i j, Nice fun t => (v i - w i) * (v j - w j) * (upto x (β i) t * upto x (β j) t) := fun i j => (Nice.const _).mul ((nice_upto x _).mul (nice_upto x _))
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => (Nice.sum _ fun j _ => n i j).integrable]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (n i j).integrable]
  exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

lemma lawDist_gram : lawDist x (mix β v) (mix β w) = gram (fun i j => ∫ t in (0:ℝ)..1, upto x (β i) t * upto x (β j) t) fun i => v i - w i := by
  rw [← integral_pairs]; unfold lawDist; simp only [sq]

lemma lawVar_gram : lawVar x (mix β v) (mix β w) =
    gram (fun i j => (∫ t in (0:ℝ)..1, upto x (β i) t * upto x (β j) t) - (∫ t in (0:ℝ)..1, upto x (β i) t) * ∫ t in (0:ℝ)..1, upto x (β j) t) fun i => v i - w i := by
  have m : ∫ t in (0:ℝ)..1, (upto x (mix β v) t - upto x (mix β w) t) = ∑ i, (v i - w i) * ∫ t in (0:ℝ)..1, upto x (β i) t := by
    simp only [upto_mix_sub]
    rw [intervalIntegral.integral_finsetSum fun i _ => ((Nice.const _).mul (nice_upto x _)).integrable]
    exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  unfold lawVar
  rw [integral_pairs, m, sq, sum_mul_sum]; unfold gram
  rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

/-- The least value over all constants, so `lawVar` is the squared distance up to a constant. -/
lemma lawVar_le (b c : S → ℝ) (z : ℝ) : lawVar x b c ≤ ∫ t in (0:ℝ)..1, (upto x b t - upto x c t - z) ^ 2 := by
  have n := (nice_upto x b).sub (nice_upto x c)
  have e : ∀ t, (upto x b t - upto x c t - z) ^ 2 = (upto x b t - upto x c t) * (upto x b t - upto x c t) + ((-2 * z) * (upto x b t - upto x c t) + z ^ 2) := fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (n.mul n).integrable (((Nice.const _).mul n).add (Nice.const _)).integrable, intervalIntegral.integral_add ((Nice.const _).mul n).integrable (Nice.const _).integrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  unfold lawVar; simp only [sq, sub_zero, one_smul]
  nlinarith [sq_nonneg ((∫ t in (0:ℝ)..1, (upto x b t - upto x c t)) - z)]

lemma lawVar_eq (b c : S → ℝ) : ∃ z, lawVar x b c = ∫ t in (0:ℝ)..1, (upto x b t - upto x c t - z) ^ 2 := by
  have n := (nice_upto x b).sub (nice_upto x c)
  set z := ∫ t in (0:ℝ)..1, (upto x b t - upto x c t) with hz
  refine ⟨z, ?_⟩
  have e : ∀ t, (upto x b t - upto x c t - z) ^ 2 = (upto x b t - upto x c t) * (upto x b t - upto x c t) + ((-2 * z) * (upto x b t - upto x c t) + z ^ 2) := fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (n.mul n).integrable (((Nice.const _).mul n).add (Nice.const _)).integrable, intervalIntegral.integral_add ((Nice.const _).mul n).integrable (Nice.const _).integrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hz]
  unfold lawVar; rw [← hz]; simp only [sq, sub_zero, one_smul]; ring

end laws

section main
variable {S : Type*} [Fintype S] (x : S → ℝ) {k : ℕ} (hk : 1 ≤ k) (C : ℝ)
include hk

/-- **The worst case of the nearest blend is that of a random blend with the right mean**, for the squared distance of the distribution functions. -/
theorem nearest_iff_unbiased :
    (∀ (ι : Type) [Fintype ι] (β : ι → S → ℝ), (∀ g, IsBlend (β g)) → ∀ w, IsBlend w → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawDist x (mix β v) (mix β w) ≤ C) ↔
      ∀ (ι : Type) [Fintype ι] (β : ι → S → ℝ), (∀ g, IsBlend (β g)) → ∀ w, IsBlend w →
        ∃ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V ∧ ∑ t, ρ t * lawDist x (mix β (V t)) (mix β w) ≤ C := by
  simp only [lawDist_gram]
  exact worst_case IsBlend (fun a b => ∫ t in (0:ℝ)..1, upto x a t * upto x b t) hk C

/-- The same up to a constant, the form that the conjecture on the circle uses. -/
theorem nearest_iff_unbiased_circle :
    (∀ (ι : Type) [Fintype ι] (β : ι → S → ℝ), (∀ g, IsBlend (β g)) → ∀ w, IsBlend w → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawVar x (mix β v) (mix β w) ≤ C) ↔
      ∀ (ι : Type) [Fintype ι] (β : ι → S → ℝ), (∀ g, IsBlend (β g)) → ∀ w, IsBlend w →
        ∃ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V ∧ ∑ t, ρ t * lawVar x (mix β (V t)) (mix β w) ≤ C := by
  simp only [lawVar_gram]
  exact worst_case IsBlend (fun a b => (∫ t in (0:ℝ)..1, upto x a t * upto x b t) - (∫ t in (0:ℝ)..1, upto x a t) * ∫ t in (0:ℝ)..1, upto x b t) hk C

end main

end BlendAudit
