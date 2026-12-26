import BlendAudit.LevelPlaces

/-!
# Levels without a condition say nothing

If the levels may depend on the blend and nothing else is asked of them, matching is no condition. Give all groups the same small mass on new places after the last one. Then all distribution
functions agree up to a factor there, every blend matches the levels at the new places, and every squared distance changes by one common factor.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- The distribution function of `v` differs by one constant from that of `w` at the `k` places where the latter has the levels `l`. -/
def MatchesAt {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (w v : ι → ℝ) {k : ℕ} (l : Fin k → ℝ) : Prop :=
  ∃ (s : Fin k → S) (a : Fin k → ℝ) (c : ℝ), ∀ j, 0 ≤ a j ∧ a j ≤ 1 ∧ heightIn x (mix β w) (s j) (a j) = l j ∧ heightIn x (mix β v) (s j) (a j) = l j + c

section
variable {ι S : Type} [Fintype ι] [Fintype S]

/-- The same mass on new places for every group. -/
noncomputable def padded (k : ℕ) (e : ℝ) (β : ι → S → ℝ) (g : ι) : S ⊕ Fin k → ℝ := Sum.elim (fun s => (1 - e) * β g s) fun _ => e / k

lemma padded_mix {k : ℕ} {e : ℝ} (β : ι → S → ℝ) {v : ι → ℝ} (hv : IsBlend v) : mix (padded k e β) v = Sum.elim (fun s => (1 - e) * mix β v s) fun _ => e / k := by
  funext s
  rcases s with s | j
  · simp only [mix, padded, Sum.elim_inl, mul_sum]; exact sum_congr rfl fun g _ => by ring
  · simp only [mix, padded, Sum.elim_inr]; rw [← sum_mul, hv.2, one_mul]

/-- Every family has a neighbour in which every blend matches the same `k` levels, and in which every squared distance is `(1 - e)²` times the old one. -/
theorem free_levels {x : S → ℝ} (hx : ∀ s, 0 ≤ x s ∧ x s < 1) {β : ι → S → ℝ} (hβ : ∀ g, IsBlend (β g)) {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (e0 : 0 < e) (e1 : e < 1) :
    ∃ (y : S ⊕ Fin k → ℝ) (γ : ι → S ⊕ Fin k → ℝ), (∀ s, 0 ≤ y s ∧ y s < 1) ∧ (∀ g, IsBlend (γ g)) ∧
      (∃ l : Fin k → ℝ, StrictMono l ∧ (∀ j, 0 < l j ∧ l j ≤ 1) ∧ ∀ w v, IsBlend w → IsBlend v → MatchesAt y γ w v l) ∧
      ∀ w v, IsBlend w → IsBlend v → lawVar y (mix γ v) (mix γ w) = (1 - e) ^ 2 * lawVar x (mix β v) (mix β w) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨M, M0, M1, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ s, x s ≤ M := by
    rcases isEmpty_or_nonempty S with h | h
    · exact ⟨0, le_rfl, one_pos, fun s => (h.false s).elim⟩
    · obtain ⟨s, hs⟩ := Finite.exists_max x
      exact ⟨x s, (hx s).1, (hx s).2, hs⟩
  set z : Fin k → ℝ := fun j => M + (1 - M) * ((j + 1) / (k + 1)) with hz
  have zM : ∀ j, M < z j := fun j => lt_add_of_pos_right _ (mul_pos (by linarith) (by positivity))
  have z1 : ∀ j, z j < 1 := fun j => by
    have : ((j:ℕ):ℝ) + 1 ≤ k := by exact_mod_cast j.2
    have : ((j:ℝ) + 1) / (k + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have := mul_lt_mul_of_pos_left this (by linarith : 0 < 1 - M)
    simp only [hz]; linarith
  have zm : StrictMono z := fun i j h => by
    have h : ((i:ℕ):ℝ) < j := by exact_mod_cast h
    simp only [hz]
    have : 0 < 1 - M := by linarith
    gcongr
  set y : S ⊕ Fin k → ℝ := Sum.elim x z with hy
  -- the height at a new place
  have up : ∀ v, IsBlend v → ∀ j, upto y (mix (padded k e β) v) (z j) = (1 - e) + e * ((j + 1) / k) := fun v hv j => by
    rw [upto, Fintype.sum_sum_type, padded_mix β hv]
    simp only [hy, Sum.elim_inl, Sum.elim_inr]
    have a : ∀ s, step (x s) (z j) = 1 := fun s => if_pos ((hM s).trans (zM j).le)
    have b : ∑ i : Fin k, e / k * step (z i) (z j) = e * ((j + 1) / k) := by
      rw [← mul_sum]
      have : ∑ i : Fin k, step (z i) (z j) = j + 1 := by
        simp only [step, zm.le_iff_le]
        rw [sum_boole, show (univ.filter fun i : Fin k => i ≤ j) = Iic j by ext; simp, Fin.card_Iic]; push_cast; rfl
      rw [this]; ring
    simp only [a, mul_one, b]
    rw [← mul_sum]
    have : ∑ s, mix β v s = 1 := by
      simp only [mix]; rw [sum_comm]; simp only [← mul_sum, (hβ _).2, mul_one, hv.2]
    rw [this, mul_one]
  refine ⟨y, padded k e β, ?_, fun g => ⟨?_, ?_⟩, ⟨fun j => (1 - e) + e * ((j + 1) / k), fun i j h => ?_, fun j => ⟨?_, ?_⟩, fun w v hw hv => ?_⟩, fun w v hw hv => ?_⟩
  · rintro (s | j)
    · exact hx s
    · exact ⟨M0.trans (zM j).le, z1 j⟩
  · rintro (s | j)
    · exact mul_nonneg (by linarith) ((hβ g).1 s)
    · exact div_nonneg e0.le k0.le
  · rw [Fintype.sum_sum_type]
    simp only [padded, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_sum, (hβ g).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ k0.ne']; ring
  · have h : ((i:ℕ):ℝ) < j := by exact_mod_cast h
    show 1 - e + e * (((i:ℕ) + 1) / k) < 1 - e + e * (((j:ℕ) + 1) / k)
    gcongr
  · have : 0 < e * (((j:ℕ) + 1 : ℝ) / k) := by positivity
    show 0 < 1 - e + e * (((j:ℕ) + 1) / k); linarith
  · have : ((j:ℕ):ℝ) + 1 ≤ k := by exact_mod_cast j.2
    have : ((j:ℝ) + 1) / k ≤ 1 := by rw [div_le_one k0]; exact this
    show 1 - e + e * (((j:ℕ) + 1) / k) ≤ 1
    nlinarith
  · refine ⟨fun j => .inr j, fun _ => 1, 0, fun j => ⟨zero_le_one, le_rfl, ?_, ?_⟩⟩
    · rw [heightIn, sub_self, zero_mul, zero_add, one_mul]; exact up w hw j
    · rw [heightIn, sub_self, zero_mul, zero_add, one_mul, add_zero]; exact up v hv j
  · have d : ∀ t, upto y (mix (padded k e β) v) t - upto y (mix (padded k e β) w) t = (1 - e) * (upto x (mix β v) t - upto x (mix β w) t) := fun t => by
      simp only [upto, Fintype.sum_sum_type, padded_mix β hv, padded_mix β hw, hy, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum]; ring
    unfold lawVar
    simp only [d, mul_pow, intervalIntegral.integral_const_mul]; ring

/-- **The bound for families in which every blend matches is the bound for all families.** In the second statement every blend already matches `k` levels, so a rule for the choice of the levels is
needed to gain anything from them. -/
theorem free_iff {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    (∀ (ι S : Type) [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (w : ι → ℝ), (∀ s, 0 ≤ x s ∧ x s < 1) → (∀ g, IsBlend (β g)) → IsBlend w →
        ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawVar x (mix β v) (mix β w) ≤ C) ↔
      ∀ (ι S : Type) [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (w : ι → ℝ), (∀ s, 0 ≤ x s ∧ x s < 1) → (∀ g, IsBlend (β g)) → IsBlend w →
        (∀ v, IsBlend v → ∃ l : Fin k → ℝ, StrictMono l ∧ (∀ j, 0 < l j ∧ l j ≤ 1) ∧ MatchesAt x β w v l) → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ lawVar x (mix β v) (mix β w) ≤ C := by
  refine ⟨fun H ι S _ _ x β w hx hβ hw _ => H ι S x β w hx hβ hw, fun H ι S _ _ x β w hx hβ hw => ?_⟩
  have near : ∀ e : ℝ, 0 < e → e < 1 → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ (1 - e) ^ 2 * lawVar x (mix β v) (mix β w) ≤ C := fun e e0 e1 => by
    obtain ⟨y, γ, a, b, ⟨l, l1, l2, c⟩, d⟩ := free_levels hx hβ hk e0 e1
    obtain ⟨v, hv, vk, h⟩ := H ι (S ⊕ Fin k) y γ w a b hw fun v hv => ⟨l, l1, l2, c w v hw hv⟩
    exact ⟨v, hv, vk, d w v hw hv ▸ h⟩
  obtain ⟨u, hu, uk, -⟩ := near (1 / 2) (by norm_num) (by norm_num)
  have cont : Continuous fun v : ι → ℝ => lawVar x (mix β v) (mix β w) := by
    simp only [lawVar_gram]; exact (gram_continuous _).comp (by fun_prop)
  obtain ⟨v, ⟨hv, vk⟩, least⟩ := (sparse_compact (ι := ι) k).exists_isMinOn ⟨u, hu, uk⟩ cont.continuousOn
  refine ⟨v, hv, vk, ?_⟩
  have lim : Filter.Tendsto (fun e : ℝ => (1 - e) ^ 2 * lawVar x (mix β v) (mix β w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (lawVar x (mix β v) (mix β w))) := by
    have : Continuous fun e : ℝ => (1 - e) ^ 2 * lawVar x (mix β v) (mix β w) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with e e0 e1
  obtain ⟨u, hu, uk, h⟩ := near e e0 e1
  exact (mul_le_mul_of_nonneg_left (least ⟨hu, uk⟩) (sq_nonneg _)).trans h

end
end BlendAudit
