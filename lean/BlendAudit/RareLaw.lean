import BlendAudit.Shells

/-!
# The law for ranking metrics with its dependence on the outcome rate

Upper bounds of the order `k ^ (-(2 + γ)) + ε max (ε, ρ) ^ (γ - 1) k ^ (-(1 + γ))`, and the same for rare outcomes. Matching bounds from below are in `ErrorLaw.lean` and at the end of this file.
-/

open Finset

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] {γ : ℝ}

/-- At most `N` conditions make the potential and the energy small. -/
def Provides (S : Type*) [Fintype S] (γ c N α β : ℝ) : Prop :=
  ∀ x b : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ b s) → ∑ s, b s ≤ 1 → ∀ P, 0 < P → ∑ s, b s * x s ≤ P →
    ∃ (I : Type) (_ : Fintype I) (f : I → S → ℝ), (Fintype.card I : ℝ) ≤ N ∧ ∀ b' : S → ℝ, (∀ s, 0 ≤ b' s) → ∑ s, b' s = ∑ s, b s → ∑ s, b' s * x s ≤ P → (∀ i, ∑ s, b' s * f i s = ∑ s, b s * f i s) →
      (∀ r, |∑ s, (b' s - b s) * signPower γ (r - x s)| ≤ c * P ^ γ * β) ∧ -(c * P ^ (1 + γ) * α) ≤ ∑ s, ∑ t, (b' s - b s) * (b' t - b t) * |x s - x t| ^ (1 + γ)

lemma provides_shells (h0 : 0 ≤ γ) (h1 : γ < 1) {m : ℕ} (hm : 1 ≤ m) : Provides S γ (shellConst γ) (shellConst γ * m) ((1 / m) ^ (2 + γ)) ((1 / m) ^ (1 + γ)) := fun x b hx b0 b1 P P0 mean => by
  obtain ⟨I, i1, f, card, h⟩ := dyadic_shells h0 h1 hx b0 b1 P0 mean hm
  exact ⟨I, i1, f, card, fun b' b0' _ _ same => h b' b0' same⟩

lemma provides_mean (h0 : 0 ≤ γ) (h1 : γ < 1) : Provides S γ 32 0 1 1 := fun x b hx b0 b1 P P0 mean =>
  ⟨Empty, inferInstance, fun i => i.elim, by simp, fun b' b0' tot mean' _ => by
    have ab : ∀ s, |b' s - b s| ≤ b' s + b s := fun s => by rw [abs_le]; constructor <;> linarith [b0 s, b0' s]
    have z : ∑ s, (b' s - b s) = 0 := by rw [sum_sub_distrib, tot, sub_self]
    have sm := mean_small h0 h1 (ν := fun s => b' s - b s) hx z P0 (by
      calc _ ≤ ∑ s, (b' s * x s + b s * x s) := sum_le_sum fun s _ => by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (ab s) (hx s)
        _ ≤ _ := by rw [sum_add_distrib]; linarith) (by
      calc _ ≤ ∑ s, (b' s + b s) := sum_le_sum fun s _ => ab s
        _ ≤ _ := by rw [sum_add_distrib, tot]; linarith)
    have p : 0 < P ^ γ := Real.rpow_pos_of_pos P0 _
    exact ⟨fun r => (sm.1 r).trans (by linarith), by rw [mul_one]; exact (abs_le.1 sm.2).1⟩⟩

/-- Numerator of the gain. -/
noncomputable def Score.num (γ : ℝ) (M : Score ι S) (v : ι → ℝ) : ℝ := ∑ s, ∑ t, mix M.pos v s * mix M.neg v t * signPower γ (M.x s - M.x t)

lemma slice_convex {J : Type*} (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ) (w : ι → ℝ) : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := mul_nonneg ha (hx.1 i); have := mul_nonneg hb (hy.1 i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]

/-- **Match the laws of the scores.** -/
lemma sparse_law (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) {ε : ℝ} (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {w : ι → ℝ} (hw : IsBlend w)
    {I J : Type} [Fintype I] [Fintype J] (f : I → S → ℝ) (g : J → T → ℝ) {KA KB E : ℝ} (KA0 : 0 ≤ KA) (KB0 : 0 ≤ KB)
    (fA : ∀ v, IsBlend v → B.prev v = B.prev w → (∀ i, ∑ s, mix A.β v s * f i s = ∑ s, mix A.β w s * f i s) → ∀ r, |∑ s, (mix A.β v s - mix A.β w s) * signPower γ (r - A.x s)| ≤ KA)
    (fB : ∀ v, IsBlend v → B.prev v = B.prev w → (∀ i, ∑ s, mix B.β v s * g i s = ∑ s, mix B.β w s * g i s) → (∀ r, |∑ s, (mix B.β v s - mix B.β w s) * signPower γ (r - B.x s)| ≤ KB) ∧
      -E ≤ ∑ s, ∑ t, (mix B.β v s - mix B.β w s) * (mix B.β v t - mix B.β w t) * |B.x s - B.x t| ^ (1 + γ)) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card I + Fintype.card J + 2 ∧ B.prev v = B.prev w ∧ B.num γ w - A.num γ w ≤ B.num γ v - A.num γ v + (E / 2 + 2 * ε * (KA + KB)) := by
  obtain ⟨l, Q, cQ, eQ⟩ := A.far_convex h0 h1
  let ℓ : Bool ⊕ (I ⊕ J) → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl true => total
    | .inl false => lin fun g => ∑ s, B.pos g s
    | .inr (.inl i) => lin fun g => ∑ s, A.β g s * f i s
    | .inr (.inr i) => lin fun j => ∑ s, B.β j s * g i s
  let L : ι → ℝ := fun g => crossForm (B.far γ) (mix B.β w) (B.β g) + (crossForm (B.lead γ) (mix B.err w) (B.β g) + crossForm (B.lead γ) (B.err g) (mix B.β w))
    - (crossForm (A.lead γ) (mix A.err w) (A.β g) + crossForm (A.lead γ) (A.err g) (mix A.β w)) - l g / 2
  let G : (ι → ℝ) → ℝ := fun v => ∑ g, v g * L g + (1 / 2 : ℝ) • Q v
  have cG : ConvexOn ℝ Set.univ G := by
    have : ConvexOn ℝ Set.univ fun v : ι → ℝ => ∑ g, v g * L g := by simpa using lin_convex L 1
    exact this.add (cQ.smul (by norm_num))
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl true) (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1 (cG.subset (Set.subset_univ _) (slice_convex ℓ w))
  have hv : IsBlend v := ⟨v1, by have := v2 (.inl true); simpa [ℓ, hw.2] using this⟩
  have hcard : Fintype.card (Bool ⊕ (I ⊕ J)) = Fintype.card I + Fintype.card J + 2 := by simp only [Fintype.card_sum, Fintype.card_bool]; ring
  have hp : B.prev v = B.prev w := by have := v2 (.inl false); simpa [ℓ, Score.prev] using this
  have mA := fA v hv hp fun i => by have := v2 (.inr (.inl i)); rw [sum_mix, sum_mix]; simpa [ℓ] using this
  have mB := fB v hv hp fun i => by have := v2 (.inr (.inr i)); rw [sum_mix, sum_mix]; simpa [ℓ] using this
  have errA : ∑ s, |mix A.err v s - mix A.err w s| ≤ 2 * ε := by
    calc _ ≤ ∑ s, (|mix A.err v s| + |mix A.err w s|) := sum_le_sum fun s _ => abs_sub _ _
      _ ≤ _ := by rw [sum_add_distrib]; linarith [A.sum_err hv hA, A.sum_err hw hA]
  have errB : ∑ s, |mix B.err v s - mix B.err w s| ≤ 2 * ε := by
    calc _ ≤ ∑ s, (|mix B.err v s| + |mix B.err w s|) := sum_le_sum fun s _ => abs_sub _ _
      _ ≤ _ := by rw [sum_add_distrib]; linarith [B.sum_err hv hB, B.sum_err hw hB]
  have rA := abs_le.1 (crossForm_sup (A.lead γ) _ (fun s => mix A.β v s - mix A.β w s) errA KA0 fun s => mA (A.x s))
  have rB := abs_le.1 (crossForm_sup (B.lead γ) _ (fun s => mix B.β v s - mix B.β w s) errB KB0 fun s => mB.1 (B.x s))
  rw [crossForm_gap] at rA rB
  have eB : -E ≤ crossForm (B.far γ) (fun s => mix B.β v s - mix B.β w s) (fun s => mix B.β v s - mix B.β w s) := mB.2
  rw [crossForm_gap] at eB
  have sy := crossForm_symm (B.far γ) (fun s t => by unfold Score.far; rw [abs_sub_comm]) (mix B.β v) (mix B.β w)
  have form : ∀ u, ∑ g, u g = 1 → G u = crossForm (B.far γ) (mix B.β w) (mix B.β u) + (crossForm (B.lead γ) (mix B.err w) (mix B.β u) + crossForm (B.lead γ) (mix B.err u) (mix B.β w))
      - (crossForm (A.lead γ) (mix A.err w) (mix A.β u) + crossForm (A.lead γ) (mix A.err u) (mix A.β w)) - crossForm (A.far γ) (mix A.β u) (mix A.β u) / 2 := fun u hu => by
    rw [eQ u hu]; simp only [crossForm_mix_right _ _ u, crossForm_mix_left _ _ u]
    simp only [G, L, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, smul_eq_mul]
    have : ∑ g, u g * (l g / 2) = (∑ g, u g * l g) / 2 := by rw [sum_div]; exact sum_congr rfl fun g _ => by ring
    rw [this]; ring
  rw [form w hw.2, form v hv.2] at v4
  refine ⟨v, hv, by omega, hp, ?_⟩
  unfold Score.num
  rw [B.gain_num h0 w hw.1, A.gain_num h0 w hw.1, B.gain_num h0 v hv.1, A.gain_num h0 v hv.1]
  linarith [rA.1, rA.2, rB.1, rB.2]

/-- **Match the laws of the negatives.** -/
lemma sparse_neg (A : Score ι S) (B : Score ι T) (hAB : ∀ v, A.prev v = B.prev v) {w : ι → ℝ} (hw : IsBlend w)
    {I J : Type} [Fintype I] [Fintype J] (f : I → S → ℝ) (g : J → T → ℝ) {KA KB : ℝ} (KA0 : 0 ≤ KA) (KB0 : 0 ≤ KB)
    (fA : ∀ v, IsBlend v → B.prev v = B.prev w → (∀ i, ∑ s, mix A.neg v s * f i s = ∑ s, mix A.neg w s * f i s) → ∀ r, |∑ s, (mix A.neg v s - mix A.neg w s) * signPower γ (r - A.x s)| ≤ KA)
    (fB : ∀ v, IsBlend v → B.prev v = B.prev w → (∀ i, ∑ s, mix B.neg v s * g i s = ∑ s, mix B.neg w s * g i s) → ∀ r, |∑ s, (mix B.neg v s - mix B.neg w s) * signPower γ (r - B.x s)| ≤ KB) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card I + Fintype.card J + 2 ∧ B.prev v = B.prev w ∧ B.num γ w - A.num γ w ≤ B.num γ v - A.num γ v + 2 * B.prev w * (KA + KB) := by
  let ℓ : Bool ⊕ (I ⊕ J) → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl true => total
    | .inl false => lin fun g => ∑ s, B.pos g s
    | .inr (.inl i) => lin fun g => ∑ s, A.neg g s * f i s
    | .inr (.inr i) => lin fun j => ∑ s, B.neg j s * g i s
  let L : ι → ℝ := fun g => (crossForm (B.lead γ) (mix B.pos w) (B.neg g) + crossForm (B.lead γ) (B.pos g) (mix B.neg w)) - (crossForm (A.lead γ) (mix A.pos w) (A.neg g) + crossForm (A.lead γ) (A.pos g) (mix A.neg w))
  have cG : ConvexOn ℝ Set.univ fun v : ι → ℝ => ∑ g, v g * L g := by simpa using lin_convex L 1
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl true) (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) _ w hw.1 (cG.subset (Set.subset_univ _) (slice_convex ℓ w))
  have hv : IsBlend v := ⟨v1, by have := v2 (.inl true); simpa [ℓ, hw.2] using this⟩
  have hcard : Fintype.card (Bool ⊕ (I ⊕ J)) = Fintype.card I + Fintype.card J + 2 := by simp only [Fintype.card_sum, Fintype.card_bool]; ring
  have hp : B.prev v = B.prev w := by have := v2 (.inl false); simpa [ℓ, Score.prev] using this
  have mA := fA v hv hp fun i => by have := v2 (.inr (.inl i)); rw [sum_mix, sum_mix]; simpa [ℓ] using this
  have mB := fB v hv hp fun i => by have := v2 (.inr (.inr i)); rw [sum_mix, sum_mix]; simpa [ℓ] using this
  have posA : ∑ s, |mix A.pos v s - mix A.pos w s| ≤ 2 * B.prev w := by
    calc _ ≤ ∑ s, (mix A.pos v s + mix A.pos w s) := sum_le_sum fun s _ => by rw [abs_le]; constructor <;> linarith [mix_nonneg A.pos_nonneg hv.1 s, mix_nonneg A.pos_nonneg hw.1 s]
      _ = _ := by rw [sum_add_distrib, A.sum_pos, A.sum_pos, hAB, hAB, hp]; ring
  have posB : ∑ s, |mix B.pos v s - mix B.pos w s| ≤ 2 * B.prev w := by
    calc _ ≤ ∑ s, (mix B.pos v s + mix B.pos w s) := sum_le_sum fun s _ => by rw [abs_le]; constructor <;> linarith [mix_nonneg B.pos_nonneg hv.1 s, mix_nonneg B.pos_nonneg hw.1 s]
      _ = _ := by rw [sum_add_distrib, B.sum_pos, B.sum_pos, hp]; ring
  have rA := abs_le.1 (crossForm_sup (A.lead γ) _ (fun s => mix A.neg v s - mix A.neg w s) posA KA0 fun s => mA (A.x s))
  have rB := abs_le.1 (crossForm_sup (B.lead γ) _ (fun s => mix B.neg v s - mix B.neg w s) posB KB0 fun s => mB (B.x s))
  rw [crossForm_gap] at rA rB
  have form : ∀ u : ι → ℝ, ∑ g, u g * L g = (crossForm (B.lead γ) (mix B.pos w) (mix B.neg u) + crossForm (B.lead γ) (mix B.pos u) (mix B.neg w)) - (crossForm (A.lead γ) (mix A.pos w) (mix A.neg u) + crossForm (A.lead γ) (mix A.pos u) (mix A.neg w)) := fun u => by
    simp only [crossForm_mix_right _ _ u, crossForm_mix_left _ _ u]
    simp only [L, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [form w, form v] at v4
  refine ⟨v, hv, by omega, hp, ?_⟩
  have nA : ∀ u, A.num γ u = crossForm (A.lead γ) (mix A.pos u) (mix A.neg u) := fun u => rfl
  have nB : ∀ u, B.num γ u = crossForm (B.lead γ) (mix B.pos u) (mix B.neg u) := fun u => rfl
  rw [nA, nA, nB, nB]
  linarith [rA.1, rA.2, rB.1, rB.2]

/-- The mean of the score. -/
lemma Score.mean_le (M : Score ι S) {ε : ℝ} (h : ∀ g, M.calErr g ≤ ε) {v : ι → ℝ} (hv : IsBlend v) : ∑ s, mix M.β v s * M.x s ≤ M.prev v + ε := by
  have a := M.sum_err hv h
  have b : ∑ s, mix M.err v s = M.prev v - ∑ s, mix M.β v s * M.x s := by
    rw [← M.sum_pos, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by rw [M.mix_err]; ring
  have c := (abs_le.1 (abs_sum_le_sum_abs (mix M.err v) univ)).1
  linarith

lemma Score.mean_neg (M : Score ι S) {ε : ℝ} (h : ∀ g, M.calErr g ≤ ε) {v : ι → ℝ} (hv : IsBlend v) : ∑ s, mix M.neg v s * M.x s ≤ M.prev v + ε := by
  refine le_trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (M.x_nonneg s)) (M.mean_le h hv)
  rw [M.mix_β]; linarith [mix_nonneg M.pos_nonneg hv.1 s]

/-- **One step of the upper bound**, with the outcome rate `p` of the blend. -/
lemma rate_step (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ε : ℝ} (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {w : ι → ℝ} (hw : IsBlend w)
    (p0 : 0 < B.prev w) (p1 : B.prev w ≤ 1 / 2) {c N α β : ℝ} (c0 : 0 ≤ c) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (HS : Provides S γ c N α β) (HT : Provides T γ c N α β) :
    ∃ v, IsBlend v ∧ ((supp v).card : ℝ) ≤ 2 * N + 2 ∧ B.gain γ w - A.gain γ w ≤ B.gain γ v - A.gain γ v + 16 * c * (B.prev w ^ γ * α + ε * max ε (B.prev w) ^ (γ - 1) * β) := by
  set p := B.prev w with hp
  have pAB : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB]
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c; have := hw.2; simp at this
  have ε0 : 0 ≤ ε := (sum_nonneg fun s _ => abs_nonneg _).trans (hA g₀)
  have gA : ∀ v, B.prev v = p → A.gain γ v = A.num γ v / (p * (1 - p)) := fun v hv => by unfold Score.gain Score.num; rw [pAB, hv]
  have gB : ∀ v, B.prev v = p → B.gain γ v = B.num γ v / (p * (1 - p)) := fun v hv => by unfold Score.gain Score.num; rw [hv]
  have q0 : 0 < p * (1 - p) := mul_pos p0 (by linarith)
  have q1 : p / 2 ≤ p * (1 - p) := by nlinarith
  have pγ : 0 < p ^ γ := Real.rpow_pos_of_pos p0 _
  have two : (2:ℝ) ^ γ ≤ 2 := by
    calc (2:ℝ) ^ γ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      _ = 2 := Real.rpow_one _
  -- from numerators to gains
  have finish : ∀ v, B.prev v = p → ∀ X : ℝ, 0 ≤ X → B.num γ w - A.num γ w ≤ B.num γ v - A.num γ v + p / 2 * X → B.gain γ w - A.gain γ w ≤ B.gain γ v - A.gain γ v + X := fun v hv X X0 h => by
    rw [gA v hv, gB v hv, gA w rfl, gB w rfl, ← sub_div, ← sub_div, div_le_iff₀ q0, add_mul, div_mul_cancel₀ _ q0.ne']
    nlinarith
  rcases le_or_gt ε p with le | gt
  · have P0 : 0 < 2 * p := by linarith
    obtain ⟨I, i1, f, cI, HI⟩ := HS A.x (mix A.β w) A.x_nonneg (mix_nonneg A.β_nonneg hw.1) (A.sum_β hw).le (2 * p) P0 ((A.mean_le hA hw).trans (by rw [pAB]; linarith))
    obtain ⟨J, j1, g, cJ, HJ⟩ := HT B.x (mix B.β w) B.x_nonneg (mix_nonneg B.β_nonneg hw.1) (B.sum_β hw).le (2 * p) P0 ((B.mean_le hB hw).trans (by linarith))
    have K0 : 0 ≤ c * (2 * p) ^ γ * β := by positivity
    obtain ⟨v, hv, cv, pv, num⟩ := sparse_law h0 h1 A B hA hB hw f g K0 K0
      (fun v hv pv same => (HI (mix A.β v) (mix_nonneg A.β_nonneg hv.1) (by rw [A.sum_β hv, A.sum_β hw]) ((A.mean_le hA hv).trans (by rw [pAB, pv]; linarith)) same).1)
      (fun v hv pv same => HJ (mix B.β v) (mix_nonneg B.β_nonneg hv.1) (by rw [B.sum_β hv, B.sum_β hw]) ((B.mean_le hB hv).trans (by rw [pv]; linarith)) same)
    have cv' : ((supp v).card : ℝ) ≤ Fintype.card I + Fintype.card J + 2 := by exact_mod_cast cv
    refine ⟨v, hv, by linarith, finish v pv _ (by positivity) (num.trans (add_le_add le_rfl ?_))⟩
    rw [max_eq_right le, Real.rpow_sub_one p0.ne', Real.rpow_add P0, Real.rpow_one, Real.mul_rpow (by norm_num) p0.le]
    have a1 := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ c * p ^ γ * p * α)
    have a2 := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ ε * (c * p ^ γ * β))
    have e : p / 2 * (16 * c * (p ^ γ * α + ε * (p ^ γ / p) * β)) = 8 * (c * p ^ γ * p * α) + 8 * (ε * (c * p ^ γ * β)) := by field_simp; ring
    rw [e]; have : 0 ≤ c * p ^ γ * p * α := by positivity
    nlinarith
  · have εp : 0 < ε := p0.trans gt
    have P0 : 0 < 2 * ε := by linarith
    have sA : ∀ {v}, IsBlend v → B.prev v = p → ∑ s, mix A.neg v s = 1 - p := fun hv e => by rw [A.sum_neg hv, pAB, e]
    have sB : ∀ {v}, IsBlend v → B.prev v = p → ∑ s, mix B.neg v s = 1 - p := fun hv e => by rw [B.sum_neg hv, e]
    obtain ⟨I, i1, f, cI, HI⟩ := HS A.x (mix A.neg w) A.x_nonneg (mix_nonneg A.neg_nonneg hw.1) (by rw [sA hw rfl]; linarith) (2 * ε) P0 ((A.mean_neg hA hw).trans (by rw [pAB]; linarith))
    obtain ⟨J, j1, g, cJ, HJ⟩ := HT B.x (mix B.neg w) B.x_nonneg (mix_nonneg B.neg_nonneg hw.1) (by rw [sB hw rfl]; linarith) (2 * ε) P0 ((B.mean_neg hB hw).trans (by linarith))
    have K0 : 0 ≤ c * (2 * ε) ^ γ * β := by positivity
    obtain ⟨v, hv, cv, pv, num⟩ := sparse_neg A B pAB hw f g K0 K0
      (fun v hv pv same => (HI (mix A.neg v) (mix_nonneg A.neg_nonneg hv.1) (by rw [sA hv pv, sA hw rfl]) ((A.mean_neg hA hv).trans (by rw [pAB, pv]; linarith)) same).1)
      (fun v hv pv same => (HJ (mix B.neg v) (mix_nonneg B.neg_nonneg hv.1) (by rw [sB hv pv, sB hw rfl]) ((B.mean_neg hB hv).trans (by rw [pv]; linarith)) same).1)
    have cv' : ((supp v).card : ℝ) ≤ Fintype.card I + Fintype.card J + 2 := by exact_mod_cast cv
    refine ⟨v, hv, by linarith, finish v pv _ (by positivity) (num.trans (add_le_add le_rfl ?_))⟩
    rw [max_eq_left gt.le, Real.rpow_sub_one εp.ne', Real.mul_rpow (by norm_num) εp.le]
    have a1 := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ p * (c * ε ^ γ * β))
    have e : p / 2 * (16 * c * (p ^ γ * α + ε * (ε ^ γ / ε) * β)) = 8 * (c * p ^ γ * p * α) + 8 * (p * (c * ε ^ γ * β)) := by field_simp; ring
    rw [e]; have : 0 ≤ c * p ^ γ * p * α := by positivity
    rw [← hp]; nlinarith

/-- Exchange the two outcomes. -/
def Score.flip (M : Score ι S) : Score ι S where
  x s := 1 - M.x s
  pos := M.neg
  neg := M.pos
  x_nonneg s := by linarith [M.x_le_one s]
  x_le_one s := by linarith [M.x_nonneg s]
  pos_nonneg := M.neg_nonneg
  neg_nonneg := M.pos_nonneg
  mass g := by rw [← M.mass g]; exact sum_congr rfl fun s _ => add_comm _ _

lemma Score.flip_prev (M : Score ι S) {v : ι → ℝ} (hv : IsBlend v) : M.flip.prev v = 1 - M.prev v := by
  rw [← M.sum_neg hv, ← M.flip.sum_pos]; rfl

lemma Score.flip_gain (M : Score ι S) {v : ι → ℝ} (hv : IsBlend v) : M.flip.gain γ v = M.gain γ v := by
  unfold Score.gain; rw [M.flip_prev hv]
  congr 1
  · rw [sum_comm]; refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    show mix M.neg v t * mix M.pos v s * signPower γ (1 - M.x t - (1 - M.x s)) = _
    rw [show 1 - M.x t - (1 - M.x s) = M.x s - M.x t by ring]; ring
  · ring

lemma Score.flip_calErr (M : Score ι S) (g : ι) : M.flip.calErr g = M.calErr g := by
  refine sum_congr rfl fun s _ => ?_
  show |M.neg g s - (1 - M.x s) * (M.neg g s + M.pos g s)| = _
  rw [show M.neg g s - (1 - M.x s) * (M.neg g s + M.pos g s) = -(M.pos g s - M.x s * (M.pos g s + M.neg g s)) by ring, abs_neg]

/-- The constant of the law. -/
noncomputable def lawConst (γ : ℝ) : ℝ := 16 * shellConst γ * (4 * shellConst γ + 4) ^ 3

lemma shellConst_ge (h1 : γ < 1) : 1000 ≤ shellConst γ := by
  have z0 : 0 < shellRatio γ := ratio_pos
  have z1 := ratio_lt h1
  have a : 1000 ≤ 1000 / (1 - shellRatio γ) ^ 2 := by
    have : 0 < 1 - shellRatio γ := by linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have b : 0 ≤ 1000 / (1 - γ) := div_nonneg (by norm_num) (by linarith)
  unfold shellConst; linarith

/-- **The law for ranking metrics, upper bound at the outcome rate of the blend.** With `q = min p (1 - p)`, where `p` is the outcome rate of the blend, a lead on all blends of at most `k ≥ 2` groups carries over up to
`C (q ^ γ k ^ (-(2 + γ)) + ε max (ε, q) ^ (γ - 1) k ^ (-(1 + γ)))`. -/
theorem ranking_law_upper_rate (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ε : ℝ} (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {k : ℕ} (hk : 2 ≤ k) {D : ℝ}
    (hD : ∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v - A.gain γ v ≤ D) {w : ι → ℝ} (hw : IsBlend w) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) :
    B.gain γ w - A.gain γ w ≤ D + lawConst γ * (min (B.prev w) (1 - B.prev w) ^ γ * (k:ℝ) ^ (-(2 + γ)) + ε * max ε (min (B.prev w) (1 - B.prev w)) ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by
  wlog half : B.prev w ≤ 1 / 2 generalizing A B
  · have := this A.flip B.flip (fun g => by
        have a := A.mass g; have b := B.mass g
        rw [sum_add_distrib] at a b
        show ∑ s, A.neg g s = ∑ s, B.neg g s
        linarith [hAB g]) (fun g => by rw [A.flip_calErr]; exact hA g) (fun g => by rw [B.flip_calErr]; exact hB g)
      (fun v hv hs => by rw [A.flip_gain hv, B.flip_gain hv]; exact hD v hv hs) (by rw [B.flip_prev hw]; linarith) (by rw [B.flip_prev hw]; linarith) (by rw [B.flip_prev hw]; linarith)
    rw [A.flip_gain hw, B.flip_gain hw, B.flip_prev hw, sub_sub_cancel, min_comm] at this; exact this
  rw [min_eq_left (by linarith : B.prev w ≤ 1 - B.prev w)]
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c; have := hw.2; simp at this
  have ε0 : 0 ≤ ε := (sum_nonneg fun s _ => abs_nonneg _).trans (hA g₀)
  set C := shellConst γ with hC
  have C1 : 1000 ≤ C := shellConst_ge h1
  set W := 4 * C + 4 with hW
  have W1 : 1 ≤ W := by linarith
  -- a scale that fits into `k` groups
  obtain ⟨v, α, β, u, hv, hs, u0, uk, hα, hβ, step⟩ : ∃ (v : ι → ℝ) (α β u : ℝ), IsBlend v ∧ (supp v).card ≤ k ∧ 0 < u ∧ u ≤ W / k ∧ α = u ^ (2 + γ) ∧ β = u ^ (1 + γ) ∧
      B.gain γ w - A.gain γ w ≤ B.gain γ v - A.gain γ v + 16 * C * (B.prev w ^ γ * α + ε * max ε (B.prev w) ^ (γ - 1) * β) := by
    by_cases small : (k:ℝ) < 2 * C + 2
    · obtain ⟨v, hv, cv, h⟩ := rate_step h0 h1 A B hAB hA hB hw p0 half (by norm_num) zero_le_one zero_le_one (provides_mean h0 h1) (provides_mean h0 h1)
      refine ⟨v, 1, 1, 1, hv, ?_, one_pos, by rw [le_div_iff₀ k0]; linarith, (Real.one_rpow _).symm, (Real.one_rpow _).symm, h.trans (add_le_add le_rfl ?_)⟩
      · have : ((supp v).card : ℝ) ≤ k := by linarith
        exact_mod_cast this
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · push Not at small
      have F0 : 0 < 2 * C + 2 := by linarith
      set m := ⌊(k:ℝ) / (2 * C + 2)⌋₊ with hm
      have m1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ F0]; linarith)
      have m1' : (1:ℝ) ≤ m := by exact_mod_cast m1
      have mk : (m:ℝ) * (2 * C + 2) ≤ k := by have := Nat.floor_le (div_nonneg k0.le F0.le); rwa [le_div_iff₀ F0] at this
      have km : (k:ℝ) ≤ 2 * m * (2 * C + 2) := by
        have := (Nat.lt_floor_add_one ((k:ℝ) / (2 * C + 2))).le; rw [div_le_iff₀ F0] at this
        rw [← hm] at this; nlinarith
      obtain ⟨v, hv, cv, h⟩ := rate_step h0 h1 A B hAB hA hB hw p0 half (by linarith) (by positivity) (by positivity) (provides_shells h0 h1 m1) (provides_shells h0 h1 m1)
      refine ⟨v, _, _, 1 / m, hv, ?_, by positivity, ?_, rfl, rfl, h⟩
      · have : ((supp v).card : ℝ) ≤ k := by nlinarith
        exact_mod_cast this
      · rw [div_le_div_iff₀ (by linarith) k0]; linarith
  have d := hD v hv hs
  have up : ∀ q : ℝ, 0 ≤ q → q ≤ 3 → u ^ q ≤ W ^ (3:ℕ) * (k:ℝ) ^ (-q) := fun q q0 q3 => by
    calc _ ≤ (W / k) ^ q := Real.rpow_le_rpow u0.le uk q0
      _ = W ^ q * (k:ℝ) ^ (-q) := by rw [Real.div_rpow (by linarith) k0.le, Real.rpow_neg k0.le]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le W1 (by push_cast; exact q3)
  have ua := up (2 + γ) (by linarith) (by linarith)
  have ub := up (1 + γ) (by linarith) (by linarith)
  rw [← hα] at ua; rw [← hβ] at ub
  have m0 : 0 < max ε (B.prev w) := lt_of_lt_of_le p0 (le_max_right _ _)
  have : 16 * C * (B.prev w ^ γ * α + ε * max ε (B.prev w) ^ (γ - 1) * β) ≤ lawConst γ * (B.prev w ^ γ * (k:ℝ) ^ (-(2 + γ)) + ε * max ε (B.prev w) ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by
    calc _ ≤ 16 * C * (B.prev w ^ γ * (W ^ (3:ℕ) * (k:ℝ) ^ (-(2 + γ))) + ε * max ε (B.prev w) ^ (γ - 1) * (W ^ (3:ℕ) * (k:ℝ) ^ (-(1 + γ)))) := by gcongr
      _ = _ := by unfold lawConst; rw [← hC, ← hW]; ring
  linarith

section range
variable (M : Score ι S) {a b : ℝ}
lemma Score.prev_range (h : ∀ g, a ≤ ∑ s, M.pos g s ∧ ∑ s, M.pos g s ≤ b) {v : ι → ℝ} (hv : IsBlend v) : a ≤ M.prev v ∧ M.prev v ≤ b := by
  constructor
  · calc a = ∑ g, v g * a := by rw [← sum_mul, hv.2, one_mul]
      _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g).1 (hv.1 g)
  · calc _ ≤ ∑ g, v g * b := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g).2 (hv.1 g)
      _ = _ := by rw [← sum_mul, hv.2, one_mul]
end range

/-- **The law for ranking metrics, upper bound with its dependence on the error and the outcome rate.** It has the order of `ranking_law_lower_error`. -/
theorem ranking_law_upper_error (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ ε : ℝ} (hρ : 0 < ρ) (rate : ∀ g, ρ ≤ ∑ s, B.pos g s ∧ ∑ s, B.pos g s ≤ 1 - ρ)
    (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {k : ℕ} (hk : 2 ≤ k) {D : ℝ} (hD : ∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v - A.gain γ v ≤ D) {w : ι → ℝ} (hw : IsBlend w) :
    B.gain γ w - A.gain γ w ≤ D + lawConst γ * ((k:ℝ) ^ (-(2 + γ)) + ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by
  have r := B.prev_range rate hw
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c; have := hw.2; simp at this
  have ε0 : 0 ≤ ε := (sum_nonneg fun s _ => abs_nonneg _).trans (hA g₀)
  refine (ranking_law_upper_rate h0 h1 A B hAB hA hB hk hD hw (by linarith) (by linarith)).trans (add_le_add le_rfl ?_)
  set q := min (B.prev w) (1 - B.prev w)
  have q0 : ρ ≤ q := le_min r.1 (by linarith)
  have q1 : q ≤ 1 := (min_le_left _ _).trans (by linarith)
  have C0 : 0 ≤ lawConst γ := by have := shellConst_ge h1; unfold lawConst; positivity
  have a : q ^ γ ≤ 1 := Real.rpow_le_one (by linarith) q1 h0
  have b : max ε q ^ (γ - 1) ≤ max ε ρ ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hρ (le_max_right _ _)) (max_le_max_left _ q0) (by linarith)
  have k0 : 0 ≤ (k:ℝ) ^ (-(2 + γ)) := by positivity
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) C0
  · calc _ ≤ 1 * (k:ℝ) ^ (-(2 + γ)) := mul_le_mul_of_nonneg_right a k0
      _ = _ := one_mul _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b ε0) (by positivity)

/-- **Rare outcomes, upper bound.** All outcome rates lie in `[ρ, min (2 ρ, 1 - ρ)]`. -/
theorem rare_law_upper (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ ε : ℝ} (hρ : 0 < ρ) (rate : ∀ g, ρ ≤ ∑ s, B.pos g s ∧ ∑ s, B.pos g s ≤ min (2 * ρ) (1 - ρ))
    (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {k : ℕ} (hk : 2 ≤ k) {D : ℝ} (hD : ∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v - A.gain γ v ≤ D) {w : ι → ℝ} (hw : IsBlend w) :
    B.gain γ w - A.gain γ w ≤ D + 2 * lawConst γ * (ρ ^ γ * (k:ℝ) ^ (-(2 + γ)) + ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by
  have r := B.prev_range rate hw
  have r1 := r.2.trans (min_le_left _ _)
  have r2 := r.2.trans (min_le_right _ _)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c; have := hw.2; simp at this
  have ε0 : 0 ≤ ε := (sum_nonneg fun s _ => abs_nonneg _).trans (hA g₀)
  refine (ranking_law_upper_rate h0 h1 A B hAB hA hB hk hD hw (by linarith) (by linarith)).trans (add_le_add le_rfl ?_)
  set q := min (B.prev w) (1 - B.prev w)
  have q0 : ρ ≤ q := le_min r.1 (by linarith)
  have q1 : q ≤ 2 * ρ := (min_le_left _ _).trans r1
  have C0 : 0 ≤ lawConst γ := by have := shellConst_ge h1; unfold lawConst; positivity
  have a : q ^ γ ≤ 2 * ρ ^ γ := by
    calc _ ≤ (2 * ρ) ^ γ := Real.rpow_le_rpow (by linarith) q1 h0
      _ = 2 ^ γ * ρ ^ γ := Real.mul_rpow (by norm_num) hρ.le
      _ ≤ 2 ^ (1:ℝ) * ρ ^ γ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  have b : max ε q ^ (γ - 1) ≤ max ε ρ ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hρ (le_max_right _ _)) (max_le_max_left _ q0) (by linarith)
  have k0 : 0 ≤ (k:ℝ) ^ (-(2 + γ)) := by positivity
  have x1 := mul_le_mul_of_nonneg_right a k0
  have x2 : ε * max ε q ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) ≤ ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b ε0) (by positivity)
  have x3 : 0 ≤ ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) := by have : 0 < max ε ρ := lt_of_lt_of_le hρ (le_max_right _ _); positivity
  calc _ ≤ lawConst γ * (2 * ρ ^ γ * (k:ℝ) ^ (-(2 + γ)) + 2 * (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)))) := mul_le_mul_of_nonneg_left (by linarith) C0
    _ = _ := by ring

/-! ### Rare outcomes, lower bound -/

/-- Keep the laws of the scores of positives and of negatives, change the outcome rate from one half to `ρ` and multiply the scores by `r`. -/
noncomputable def Score.rare (M : Score ι S) (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) (ρ r : ℝ) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) : Score ι S where
  x s := r * M.x s
  pos g s := 2 * ρ * M.pos g s
  neg g s := 2 * (1 - ρ) * M.neg g s
  x_nonneg s := mul_nonneg r0 (M.x_nonneg s)
  x_le_one s := (mul_le_of_le_one_right r0 (M.x_le_one s)).trans r1
  pos_nonneg g s := mul_nonneg (by linarith) (M.pos_nonneg g s)
  neg_nonneg g s := mul_nonneg (by linarith) (M.neg_nonneg g s)
  mass g := by
    have a := M.mass g; rw [sum_add_distrib, hM] at a
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hM]
    have : ∑ s, M.neg g s = 1 / 2 := by linarith
    rw [this]; ring

section rare
variable (M : Score ι S) (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) {ρ r : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (r0 : 0 < r) (r1 : r ≤ 1)

lemma Score.rare_rate (g : ι) : ∑ s, (M.rare hM ρ r ρ0.le ρ1.le r0.le r1).pos g s = ρ := by
  show ∑ s, 2 * ρ * M.pos g s = ρ; rw [← mul_sum, hM]; ring

lemma Score.rare_calErr (g : ι) : (M.rare hM ρ r ρ0.le ρ1.le r0.le r1).calErr g ≤ ρ + r := by
  set N := M.rare hM ρ r ρ0.le ρ1.le r0.le r1 with hN
  have x1 : ∀ s, N.x s ≤ r := fun s => mul_le_of_le_one_right r0.le (M.x_le_one s)
  calc N.calErr g ≤ ∑ s, (N.pos g s + r * (N.pos g s + N.neg g s)) := sum_le_sum fun s _ => by
        have a := N.pos_nonneg g s; have b := N.neg_nonneg g s
        have c := mul_le_mul_of_nonneg_right (x1 s) (add_nonneg a b)
        have d := mul_nonneg (N.x_nonneg s) (add_nonneg a b)
        rw [abs_le]; constructor <;> linarith
    _ = _ := by rw [sum_add_distrib, ← mul_sum, N.mass, M.rare_rate hM ρ0 ρ1 r0 r1]; ring

lemma Score.rare_gain {v : ι → ℝ} (hv : IsBlend v) : (M.rare hM ρ r ρ0.le ρ1.le r0.le r1).gain γ v = r ^ γ * M.gain γ v := by
  set N := M.rare hM ρ r ρ0.le ρ1.le r0.le r1 with hN
  have e1 : M.prev v = 1 / 2 := by unfold Score.prev; simp only [hM]; rw [← sum_mul, hv.2, one_mul]
  have e2 : N.prev v = ρ := by unfold Score.prev; simp only [hN, M.rare_rate hM ρ0 ρ1 r0 r1]; rw [← sum_mul, hv.2, one_mul]
  have num : ∑ s, ∑ t, mix N.pos v s * mix N.neg v t * signPower γ (N.x s - N.x t) = 4 * (ρ * (1 - ρ)) * r ^ γ * ∑ s, ∑ t, mix M.pos v s * mix M.neg v t * signPower γ (M.x s - M.x t) := by
    rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    have a : mix N.pos v s = 2 * ρ * mix M.pos v s := by unfold mix; rw [mul_sum]; exact sum_congr rfl fun g _ => by show v g * (2 * ρ * M.pos g s) = _; ring
    have b : mix N.neg v t = 2 * (1 - ρ) * mix M.neg v t := by unfold mix; rw [mul_sum]; exact sum_congr rfl fun g _ => by show v g * (2 * (1 - ρ) * M.neg g t) = _; ring
    have c : signPower γ (N.x s - N.x t) = r ^ γ * signPower γ (M.x s - M.x t) := by show signPower γ (r * M.x s - r * M.x t) = _; rw [← mul_sub, signPower_mul r0]
    rw [a, b, c]; ring
  have q : 1 - ρ ≠ 0 := by linarith
  have q' : ρ ≠ 0 := ρ0.ne'
  unfold Score.gain; rw [num, e1, e2]; field_simp; ring
end rare

/-- **Rare outcomes, lower bound.** All outcome rates are `ρ`. -/
theorem rare_law_lower (g0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ρ ε : ℝ, 0 < ρ → ρ ≤ 1 / 2 → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), (∀ g, ∑ s, A.pos g s = ρ ∧ ∑ s, B.pos g s = ρ) ∧ (∀ g, A.calErr g ≤ ε ∧ B.calErr g ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧ ∃ w, IsBlend w ∧ c * (ρ ^ γ * (k:ℝ) ^ (-(2 + γ)) + ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) ≤ B.gain γ w - A.gain γ w := by
  obtain ⟨c₁, c10, H1⟩ := ranking_law_lower g0 h1
  obtain ⟨c₂, c20, k₀, k01, H2⟩ := error_half g0 h1
  have K0 : (0:ℝ) < k₀ := by exact_mod_cast k01
  set κ := (k₀:ℝ) ^ (-(1 + γ)) with hκ
  have κ0 : 0 < κ := by positivity
  set c₃ := c₂ * κ / 8 with hc3
  have c30 : 0 < c₃ := by positivity
  have mc : 0 < min c₁ c₃ := lt_min c10 c30
  refine ⟨min c₁ c₃ / 4, by positivity, fun k hk ρ ε ρ0 ρ1 ε0 ε1 => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have m0 : 0 < max ε ρ := lt_of_lt_of_le ρ0 (le_max_right _ _)
  have ργ : 0 < ρ ^ γ := Real.rpow_pos_of_pos ρ0 _
  have T1 : 0 ≤ ρ ^ γ * (k:ℝ) ^ (-(2 + γ)) := by positivity
  have T2 : 0 ≤ ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) := by positivity
  have r0 : 0 < 2 * ρ := by linarith
  have q0 : 0 < 1 - ρ := by linarith
  have big_k : κ * (k:ℝ) ^ (-(1 + γ)) ≤ ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ)) := by
    rw [hκ, ← Real.mul_rpow K0.le k0.le]
    have m1 : (0:ℝ) < ((max k k₀ : ℕ):ℝ) := lt_of_lt_of_le k0 (by exact_mod_cast le_max_left _ _)
    refine Real.rpow_le_rpow_of_nonpos m1 ?_ (by linarith)
    have : max k k₀ ≤ k₀ * k := max_le (Nat.le_mul_of_pos_left _ k01) (Nat.le_mul_of_pos_right _ hk)
    exact_mod_cast this
  -- thinning a pair with outcome rate one half
  have fac : ρ ^ γ / 2 ≤ (2 * ρ) ^ (1 + γ) / (4 * (ρ * (1 - ρ))) := by
    have two : (1:ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) g0
    rw [Real.rpow_add r0, Real.rpow_one, Real.mul_rpow (by norm_num) ρ0.le, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ ρ * ρ ^ γ), mul_pos ργ ρ0, mul_pos (mul_pos ργ ρ0) ρ0]
  by_cases first : ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) ≤ ρ ^ γ * (k:ℝ) ^ (-(2 + γ))
  · obtain ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, win⟩ := H1 k hk
    refine ⟨ι, S, i1, i2, A.thin (2 * ρ) r0.le (by linarith), B.thin (2 * ρ) r0.le (by linarith), fun g => ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩, fun v hv hs => ?_, w, hw, ?_⟩
    · show ∑ s, 2 * ρ * A.pos g s = ρ; rw [← mul_sum, (rate g).1]; ring
    · show ∑ s, 2 * ρ * B.pos g s = ρ; rw [← mul_sum, (rate g).2]; ring
    · rw [A.thin_calErr, (cal g).1, mul_zero]; exact ε0
    · rw [B.thin_calErr, (cal g).2, mul_zero]; exact ε0
    · rw [A.thin_gain g0 ρ0 ρ1 (fun g => (rate g).1) hv, B.thin_gain g0 ρ0 ρ1 (fun g => (rate g).2) hv]; exact mul_le_mul_of_nonneg_left (no v hv hs) (by positivity)
    · rw [A.thin_gain g0 ρ0 ρ1 (fun g => (rate g).1) hw, B.thin_gain g0 ρ0 ρ1 (fun g => (rate g).2) hw, ← mul_sub]
      calc _ ≤ min c₁ c₃ / 4 * (ρ ^ γ * (k:ℝ) ^ (-(2 + γ)) + ρ ^ γ * (k:ℝ) ^ (-(2 + γ))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = min c₁ c₃ / 2 * (ρ ^ γ * (k:ℝ) ^ (-(2 + γ))) := by ring
        _ ≤ c₁ / 2 * (ρ ^ γ * (k:ℝ) ^ (-(2 + γ))) := mul_le_mul_of_nonneg_right (by linarith [min_le_left c₁ c₃]) T1
        _ = ρ ^ γ / 2 * (c₁ * (k:ℝ) ^ (-(2 + γ))) := by ring
        _ ≤ (2 * ρ) ^ (1 + γ) / (4 * (ρ * (1 - ρ))) * (c₁ * (k:ℝ) ^ (-(2 + γ))) := mul_le_mul_of_nonneg_right fac (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left win (by positivity)
  · push Not at first
    have εp : 0 < ε := by
      rcases ε0.eq_or_lt with e | e
      · exfalso; rw [← e, zero_mul, zero_mul] at first; linarith
      · exact e
    -- it is enough to win by the second term
    suffices H : ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), (∀ g, ∑ s, A.pos g s = ρ ∧ ∑ s, B.pos g s = ρ) ∧ (∀ g, A.calErr g ≤ ε ∧ B.calErr g ≤ ε) ∧
        (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧ ∃ w, IsBlend w ∧ c₃ / 2 * (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) ≤ B.gain γ w - A.gain γ w by
      obtain ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, win⟩ := H
      refine ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, le_trans ?_ win⟩
      calc _ ≤ min c₁ c₃ / 4 * (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ)) + ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = min c₁ c₃ / 2 * (ε * max ε ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [min_le_right c₁ c₃]) T2
    by_cases le : ε ≤ 2 * ρ
    · obtain ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, win⟩ := H2 (max k k₀) (le_max_right _ _) (ε / (2 * ρ)) (by positivity) (by rw [div_le_one r0]; exact le)
      have back : 2 * ρ * (ε / (2 * ρ)) = ε := by field_simp
      refine ⟨ι, S, i1, i2, A.thin (2 * ρ) r0.le (by linarith), B.thin (2 * ρ) r0.le (by linarith), fun g => ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩, fun v hv hs => ?_, w, hw, ?_⟩
      · show ∑ s, 2 * ρ * A.pos g s = ρ; rw [← mul_sum, (rate g).1]; ring
      · show ∑ s, 2 * ρ * B.pos g s = ρ; rw [← mul_sum, (rate g).2]; ring
      · rw [A.thin_calErr]; exact (mul_le_mul_of_nonneg_left (cal g).1 r0.le).trans back.le
      · rw [B.thin_calErr]; exact (mul_le_mul_of_nonneg_left (cal g).2 r0.le).trans back.le
      · rw [A.thin_gain g0 ρ0 ρ1 (fun g => (rate g).1) hv, B.thin_gain g0 ρ0 ρ1 (fun g => (rate g).2) hv]; exact mul_le_mul_of_nonneg_left (no v hv (hs.trans (le_max_left _ _))) (by positivity)
      · rw [A.thin_gain g0 ρ0 ρ1 (fun g => (rate g).1) hw, B.thin_gain g0 ρ0 ρ1 (fun g => (rate g).2) hw, ← mul_sub]
        have mx : max ε ρ ^ (γ - 1) ≤ ρ ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos ρ0 (le_max_right _ _) (by linarith)
        have e : ε * ρ ^ (γ - 1) = 2 * (ρ ^ γ * (ε / (2 * ρ))) := by rw [Real.rpow_sub_one ρ0.ne']; field_simp
        calc _ ≤ c₃ / 2 * (ε * ρ ^ (γ - 1) * (k:ℝ) ^ (-(1 + γ))) := by gcongr
          _ = 1 / 8 * (ρ ^ γ * (c₂ * (ε / (2 * ρ)) * (κ * (k:ℝ) ^ (-(1 + γ))))) := by rw [e, hc3]; ring
          _ ≤ 1 / 2 * (ρ ^ γ * (c₂ * (ε / (2 * ρ)) * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ)))) := by gcongr; norm_num
          _ = ρ ^ γ / 2 * (c₂ * (ε / (2 * ρ)) * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ))) := by ring
          _ ≤ (2 * ρ) ^ (1 + γ) / (4 * (ρ * (1 - ρ))) * (c₂ * (ε / (2 * ρ)) * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ))) := mul_le_mul_of_nonneg_right fac (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left win (by positivity)
    · push Not at le
      obtain ⟨ι, S, i1, i2, A, B, rate, cal, no, w, hw, win⟩ := H2 (max k k₀) (le_max_right _ _) 1 one_pos le_rfl
      have s0 : 0 < ε / 2 := by linarith
      have s1 : ε / 2 ≤ 1 := by linarith
      have ρ1' : ρ < 1 := by linarith
      refine ⟨ι, S, i1, i2, A.rare (fun g => (rate g).1) ρ (ε / 2) ρ0.le ρ1'.le s0.le s1, B.rare (fun g => (rate g).2) ρ (ε / 2) ρ0.le ρ1'.le s0.le s1, fun g => ⟨A.rare_rate _ ρ0 ρ1' s0 s1 g, B.rare_rate _ ρ0 ρ1' s0 s1 g⟩,
        fun g => ⟨(A.rare_calErr _ ρ0 ρ1' s0 s1 g).trans (by linarith), (B.rare_calErr _ ρ0 ρ1' s0 s1 g).trans (by linarith)⟩, fun v hv hs => ?_, w, hw, ?_⟩
      · rw [A.rare_gain _ ρ0 ρ1' s0 s1 hv, B.rare_gain _ ρ0 ρ1' s0 s1 hv]; exact mul_le_mul_of_nonneg_left (no v hv (hs.trans (le_max_left _ _))) (by positivity)
      · rw [A.rare_gain _ ρ0 ρ1' s0 s1 hw, B.rare_gain _ ρ0 ρ1' s0 s1 hw, ← mul_sub, max_eq_left (by linarith : ρ ≤ ε)]
        have e : ε * ε ^ (γ - 1) = ε ^ γ := by rw [Real.rpow_sub_one εp.ne']; field_simp
        have h2 : ε ^ γ ≤ 2 * (ε / 2) ^ γ := by
          rw [Real.div_rpow εp.le (by norm_num)]
          have two : (2:ℝ) ^ γ ≤ 2 := by
            calc (2:ℝ) ^ γ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
              _ = 2 := Real.rpow_one _
          have p2 : (0:ℝ) < 2 ^ γ := by positivity
          have pe : 0 < ε ^ γ := by positivity
          rw [mul_div_assoc', le_div_iff₀ p2]; nlinarith
        rw [e]
        calc _ ≤ c₃ / 2 * (2 * (ε / 2) ^ γ * (k:ℝ) ^ (-(1 + γ))) := by gcongr
          _ = 1 / 8 * ((ε / 2) ^ γ * (c₂ * 1 * (κ * (k:ℝ) ^ (-(1 + γ))))) := by rw [hc3]; ring
          _ ≤ 1 * ((ε / 2) ^ γ * (c₂ * 1 * ((max k k₀ : ℕ):ℝ) ^ (-(1 + γ)))) := by gcongr; norm_num
          _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left win (by positivity)

end BlendAudit
