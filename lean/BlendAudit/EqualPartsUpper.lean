import BlendAudit.Halving
import BlendAudit.OrderedGroups

/-!
# Equal parts cost at most one logarithm

Both scores are calibrated in every group and the outcome rates lie in `[ρ, 1 - ρ]`. For every `k ≥ 2` and every blend `w` some blend of `k` equal parts (with repetitions) loses at most
`625 log₂ k / (ρ k²)` against `w`. With `equal_parts_log` this gives the exact order `log k / k²`.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The blend of a list: every entry has the same weight. -/
noncomputable def ofList [DecidableEq ι] {k : ℕ} (σ : Fin k → ι) (g : ι) : ℝ := (univ.filter fun i => σ i = g).card / k

lemma ofList_sum [DecidableEq ι] {k : ℕ} (σ : Fin k → ι) (f : ι → ℝ) : ∑ g, ofList σ g * f g = (∑ i, f (σ i)) / k := by
  have : ∀ g, ofList σ g * f g = (∑ i ∈ univ.filter fun i => σ i = g, f (σ i)) / k := fun g => by
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, ofList]; ring
  rw [sum_congr rfl fun g _ => this g, ← sum_div, sum_fiberwise]

lemma ofList_blend [DecidableEq ι] {k : ℕ} (hk : 0 < k) (σ : Fin k → ι) : IsBlend (ofList σ) := by
  refine ⟨fun g => by unfold ofList; positivity, ?_⟩
  have := ofList_sum σ fun _ => 1
  have k0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [k0] using this

/-- A blend is close to a long list of its own groups. -/
lemma exists_list [DecidableEq ι] {w : ι → ℝ} (hw : IsBlend w) {N : ℕ} (hN : 0 < N) :
    ∃ σ : Fin N → ι, (∀ i, w (σ i) ≠ 0) ∧ ∑ g, |ofList σ g - w g| ≤ 2 * Fintype.card ι / N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨g₀, h₀⟩ : ∃ g, w g ≠ 0 := by
    by_contra h; push Not at h; have := hw.2; simp [h] at this
  let f : ι → ℕ := fun g => ⌊N * w g⌋₊
  have fl : ∀ g, (f g : ℝ) ≤ N * w g := fun g => Nat.floor_le (mul_nonneg N0.le (hw.1 g))
  have fu : ∀ g, N * w g < f g + 1 := fun g => Nat.lt_floor_add_one _
  have fs : ∑ g, f g ≤ N := by
    have : (∑ g, (f g : ℝ)) ≤ N := by
      calc _ ≤ ∑ g, N * w g := sum_le_sum fun g _ => fl g
        _ = N := by rw [← mul_sum, hw.2, mul_one]
    exact_mod_cast this
  let c : ι → ℕ := fun g => f g + if g = g₀ then N - ∑ g, f g else 0
  have cs : ∑ g, c g = N := by simp only [c, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; omega
  have card : Fintype.card (Σ g, Fin (c g)) = N := by simp [cs]
  let e : Fin N ≃ Σ g, Fin (c g) := (Fintype.equivFinOfCardEq card).symm
  have cnt : ∀ g, (univ.filter fun i => (e i).1 = g).card = c g := fun g => by
    have h1 : (univ.filter fun i => (e i).1 = g).card = (univ.filter fun p : Σ g, Fin (c g) => p.1 = g).card :=
      card_equiv e fun i => by simp
    have h2 : (univ.filter fun p : Σ g, Fin (c g) => p.1 = g) = univ.map ⟨Sigma.mk g, sigma_mk_injective⟩ := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl; exact ⟨b, rfl⟩
      · rintro ⟨b', h⟩; exact (congrArg Sigma.fst h).symm
    rw [h1, h2, card_map]; simp
  refine ⟨fun i => (e i).1, fun i h => ?_, ?_⟩
  · have ne : (e i).1 ≠ g₀ := fun h' => h₀ (h' ▸ h)
    have : c (e i).1 = 0 := by simp [c, ne, f, h]
    exact Fin.elim0 (this ▸ (e i).2)
  · have rest : ((N - ∑ g, f g : ℕ) : ℝ) ≤ Fintype.card ι := by
      rw [Nat.cast_sub fs]; push_cast
      have : (N:ℝ) ≤ ∑ g, ((f g : ℝ) + 1) := by
        calc (N:ℝ) = ∑ g, N * w g := by rw [← mul_sum, hw.2, mul_one]
          _ ≤ _ := sum_le_sum fun g _ => (fu g).le
      rw [sum_add_distrib] at this; simp at this ⊢; linarith
    have one : ∀ g, |ofList (fun i => (e i).1) g - w g| ≤ (1 + if g = g₀ then ((N - ∑ g, f g : ℕ) : ℝ) else 0) / N := fun g => by
      have a : ofList (fun i => (e i).1) g - w g = (c g - N * w g) / N := by rw [ofList, cnt]; field_simp
      rw [a, abs_div, abs_of_pos N0]
      refine div_le_div_of_nonneg_right ?_ N0.le
      have := fl g; have := fu g
      have r0 : (0:ℝ) ≤ ((N - ∑ g, f g : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [c]; split_ifs <;> push_cast <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    refine (sum_le_sum fun g _ => one g).trans ?_
    rw [← sum_div, sum_add_distrib, sum_ite_eq' univ g₀]
    refine div_le_div_of_nonneg_right ?_ N0.le
    simp; linarith

/-- The law on the blend of a list is the average over the list. -/
lemma upto_ofList [DecidableEq ι] (B : Model ι T) {k : ℕ} (σ : Fin k → ι) (t : ℝ) : upto B.x (mix B.toScore.β (ofList σ)) t = listAt B.x B.toScore.β σ t := by
  rw [upto_mix, ofList_sum, listAt]

lemma cont_prev (M : Model ι S) : Continuous M.prev := by
  have : M.prev = fun w => ∑ g, w g * ∑ s, M.pos g s := rfl
  rw [this]; exact continuous_finsetSum _ fun g _ => (continuous_apply g).mul continuous_const

lemma cont_auroc (M : Model ι S) (h : ∀ v, IsBlend v → M.prev v * (1 - M.prev v) ≠ 0) : ContinuousOn M.auroc (stdSimplex ℝ ι) := by
  have e : M.auroc = fun w => (∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t)) / (M.prev w * (1 - M.prev w)) := rfl
  have l : ∀ f : ι → ℝ, Continuous fun w : ι → ℝ => ∑ g, w g * f g := fun f => continuous_finsetSum _ fun g _ => (continuous_apply g).mul continuous_const
  rw [e]
  refine ContinuousOn.div (Continuous.continuousOn ?_) ((cont_prev M).mul (continuous_const.sub (cont_prev M))).continuousOn fun v hv => h v hv
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ((l _).mul (l _)).mul continuous_const

/-- A best blend exists if the outcome rates stay away from zero and one. -/
lemma exists_best (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ g, ρ ≤ ∑ s, B.pos g s) (h1 : ∀ g, ∑ s, B.pos g s ≤ 1 - ρ)
    {w₀ : ι → ℝ} (hw₀ : IsBlend w₀) : ∃ w, IsBlend w ∧ ∀ v, IsBlend v → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have mem : ∀ v : ι → ℝ, v ∈ stdSimplex ℝ ι ↔ IsBlend v := fun v => Iff.rfl
  have rate : ∀ v, IsBlend v → ρ ≤ B.prev v ∧ B.prev v ≤ 1 - ρ := fun v hv => by
    constructor
    · calc ρ = ∑ g, v g * ρ := by rw [← sum_mul, hv.2, one_mul]
        _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h0 g) (hv.1 g)
    · calc _ ≤ ∑ g, v g * (1 - ρ) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h1 g) (hv.1 g)
        _ = 1 - ρ := by rw [← sum_mul, hv.2, one_mul]
  have ne : ∀ v, IsBlend v → B.prev v * (1 - B.prev v) ≠ 0 := fun v hv => by
    obtain ⟨a, b⟩ := rate v hv
    exact (mul_pos (by linarith) (by linarith)).ne'
  obtain ⟨w, hw, hmax⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn ⟨w₀, (mem w₀).2 hw₀⟩ ((cont_auroc B ne).sub (cont_auroc A fun v hv => by rw [hprev]; exact ne v hv))
  exact ⟨w, (mem w).1 hw, fun v hv => hmax ((mem v).2 hv)⟩

/-- **Equal parts cost at most one logarithm.** -/
theorem equal_parts_upper [DecidableEq ι] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ g, ρ ≤ ∑ s, B.pos g s) (h1 : ∀ g, ∑ s, B.pos g s ≤ 1 - ρ) {k : ℕ} (hk : 2 ≤ k) {w : ι → ℝ} (hw : IsBlend w) :
    ∃ τ : Fin k → ι, B.auroc w - A.auroc w ≤ (B.auroc (ofList τ) - A.auroc (ofList τ)) + 625 * Nat.log 2 k / (ρ * k ^ 2) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have L1 : (1:ℝ) ≤ Nat.log 2 k := by exact_mod_cast Nat.log_pos one_lt_two hk
  have rate : ∀ v, IsBlend v → ρ ≤ B.prev v ∧ B.prev v ≤ 1 - ρ := fun v hv => by
    constructor
    · calc ρ = ∑ g, v g * ρ := by rw [← sum_mul, hv.2, one_mul]
        _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h0 g) (hv.1 g)
    · calc _ ≤ ∑ g, v g * (1 - ρ) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h1 g) (hv.1 g)
        _ = 1 - ρ := by rw [← sum_mul, hv.2, one_mul]
  obtain ⟨u, hu, hmax⟩ := exists_best A B hAB hρ h0 h1 hw
  -- a long list close to the best blend
  obtain ⟨T', hT⟩ := pow_unbounded_of_one_lt (2 * (Fintype.card ι : ℝ)) one_lt_two
  have N0 : 0 < 2 ^ T' * k := by positivity
  obtain ⟨σ, σs, σd⟩ := exists_list hu N0
  have near : 2 * (Fintype.card ι : ℝ) / ((2 ^ T' * k : ℕ) : ℝ) ≤ √(Nat.log 2 k) / k := by
    have : 1 ≤ √(Nat.log 2 k : ℝ) := Real.one_le_sqrt.2 L1
    rw [div_le_div_iff₀ (by exact_mod_cast N0) k0]; push_cast
    have p : (0:ℝ) < 2 ^ T' * k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hT.le k0.le, mul_le_mul_of_nonneg_right this p.le]
  have g2 : ∫ t in (0:ℝ)..1, (listAt B.x B.toScore.β σ t - upto B.x (mix B.toScore.β u) t) * (listAt B.x B.toScore.β σ t - upto B.x (mix B.toScore.β u) t) ≤ (√(Nat.log 2 k) / k) ^ 2 := by
    have pt : ∀ t, |listAt B.x B.toScore.β σ t - upto B.x (mix B.toScore.β u) t| ≤ √(Nat.log 2 k) / k := fun t => by
      rw [← upto_ofList, upto_mix, upto_mix, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun g _ => ?_) (σd.trans near))
      rw [← sub_mul, abs_mul]
      have a := upto_nonneg (x := B.x) (B.toScore.β_nonneg g) t
      have b := (upto_le (x := B.x) (B.toScore.β_nonneg g) t).trans (B.mass g).le
      rw [abs_of_nonneg a]; exact mul_le_of_le_one_right (abs_nonneg _) b
    have n := (nice_list B.x B.toScore.β σ).sub (nice_upto B.x (mix B.toScore.β u))
    calc _ ≤ ∫ _t in (0:ℝ)..1, (√(Nat.log 2 k) / k) ^ 2 := intervalIntegral.integral_mono_on zero_le_one (n.mul n).integrable (by simp) fun t _ => by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (pt t) 2
      _ = _ := by simp
  obtain ⟨τ, τσ, g1⟩ := halving_all B.x B.x_le_one B.toScore.β B.toScore.β_nonneg B.mass hk T' σ
  have ser : 4 * √(Nat.log 2 k) * (∑ j ∈ range T', ((j:ℝ) + 2) / 2 ^ j) / k ≤ 24 * √(Nat.log 2 k) / k := by
    have a := series_le T'
    have b : (0:ℝ) ≤ (2 * T' + 6) / 2 ^ T' := by positivity
    refine div_le_div_of_nonneg_right ?_ k0.le
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : ∑ j ∈ range T', ((j:ℝ) + 2) / 2 ^ j ≤ 6) (Real.sqrt_nonneg (Nat.log 2 k : ℝ))]
  have g1' := g1.trans (pow_le_pow_left₀ (by positivity) ser 2)
  have tot := triangle (nice_list B.x B.toScore.β τ) (nice_list B.x B.toScore.β σ) (nice_upto B.x (mix B.toScore.β u)) (by positivity) (by positivity) g1' g2
  have dist : lawDist B.x (mix B.toScore.β (ofList τ)) (mix B.toScore.β u) ≤ 625 * Nat.log 2 k / k ^ 2 := by
    rw [lawDist]; simp only [upto_ofList]
    refine tot.trans (le_of_eq ?_)
    have : 24 * √(Nat.log 2 k : ℝ) / k + √(Nat.log 2 k) / k = 25 * √(Nat.log 2 k) / k := by ring
    rw [this, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  -- the loss
  have hτ := ofList_blend (by omega : 0 < k) τ
  have hs : ∀ g, u g = 0 → ofList τ g = 0 := fun g hg => by
    have : (univ.filter fun i => τ i = g) = ∅ := filter_eq_empty_iff.2 fun i _ h => by
      obtain ⟨j, hj⟩ := τσ i; exact σs j (by rw [← hj, h, hg])
    simp [ofList, this]
  obtain ⟨u0, u1⟩ := rate u hu
  obtain ⟨v0, v1⟩ := rate _ hτ
  have id := quantisation_identity A B hAB hu (by linarith) (by linarith) (fun v hv _ _ => hmax v hv) hτ hs (by linarith) (by linarith)
  have dA := rate_le_dist A hτ hu; rw [hprev, hprev] at dA
  have low : -(1 / 2) ≤ B.auroc u - A.auroc u := by
    have P : 0 < B.prev u * (1 - B.prev u) := mul_pos (by linarith) (by linarith)
    rw [win_energy A B hu (hprev u) rfl (by linarith) (by linarith), le_div_iff₀ (by linarith)]
    have eA := energy_le_prod A hu; rw [hprev] at eA
    linarith [(energy_le_rate B hu).1]
  have le2 : 2 * (B.prev (ofList τ) * (1 - B.prev (ofList τ))) * ((B.auroc u - A.auroc u) - (B.auroc (ofList τ) - A.auroc (ofList τ))) ≤ 625 * Nat.log 2 k / k ^ 2 := by
    rw [id]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * (B.auroc u - A.auroc u)) (sq_nonneg (B.prev (ofList τ) - B.prev u))]
  refine ⟨τ, ?_⟩
  have gap0 : 0 ≤ (B.auroc u - A.auroc u) - (B.auroc (ofList τ) - A.auroc (ofList τ)) := sub_nonneg.2 (hmax _ hτ)
  have P : ρ ≤ 2 * (B.prev (ofList τ) * (1 - B.prev (ofList τ))) := by
    have : ρ ≤ 1 / 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 v0) (sub_nonneg.2 v1)]
  have fin : (B.auroc u - A.auroc u) - (B.auroc (ofList τ) - A.auroc (ofList τ)) ≤ 625 * Nat.log 2 k / (ρ * k ^ 2) := by
    have e : 625 * (Nat.log 2 k : ℝ) / (ρ * k ^ 2) = (625 * Nat.log 2 k / k ^ 2) / ρ := by field_simp
    rw [e, le_div_iff₀ hρ, mul_comm]
    exact (mul_le_mul_of_nonneg_right P gap0).trans le2
  have := hmax w hw
  linarith

end BlendAudit
