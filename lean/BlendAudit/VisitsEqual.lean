import BlendAudit.VisitsSharp
import BlendAudit.SpreadLaw
import BlendAudit.EqualPartsUpper

/-!
# Equal parts at the visits

If events can recur and a blend consists of `k` equal parts, the hidden win at `J` visits is at most `(C / ρ) (min J k (1 + log (k / min J k)) / k²)`.
The signs of `BalancedSigns` are found again in rounds, but with the cheap half of the directions for all visits at once.
-/

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace BlendAudit

/-- `n` up to `J`, and then a logarithm: `J (1 + log (n / J))`. -/
noncomputable def slow (J : ℕ) (n : ℝ) : ℝ := if n ≤ J then n else J * (1 + Real.log (n / J))

section slow
variable {J : ℕ}

lemma slow_low {n : ℝ} (h : n ≤ J) : slow J n = n := ite_eq_left h

lemma slow_high (hJ : 1 ≤ J) {n : ℝ} (h : J ≤ n) : slow J n = J * (1 + Real.log (n / J)) := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  unfold slow; split_ifs with c
  · have : n = J := le_antisymm c h
    rw [this, div_self J0.ne', Real.log_one]; ring
  · rfl

lemma slow_nonneg (hJ : 1 ≤ J) {n : ℝ} (h : 0 ≤ n) : 0 ≤ slow J n := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  rcases le_total n J with c | c
  · rw [slow_low c]; exact h
  · rw [slow_high hJ c]
    have := Real.log_nonneg ((one_le_div J0).2 c)
    positivity

/-- `slow` rises at least as fast as `min 1 (J / n)`. -/
lemma slow_gap (hJ : 1 ≤ J) {a n : ℝ} (a0 : 0 < a) (an : a ≤ n) : (n - a) * (min (J:ℝ) n / n) ≤ slow J n - slow J a := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have n0 : 0 < n := a0.trans_le an
  rcases le_total n J with c | c
  · rw [slow_low c, slow_low (an.trans c), min_eq_right c, div_self n0.ne', mul_one]
  · rw [min_eq_left c, slow_high hJ c]
    rcases le_total a J with d | d
    · rw [slow_low d]
      have l := Real.one_sub_inv_le_log_of_pos (div_pos n0 J0)
      have e : (J:ℝ) * (1 - (n / J)⁻¹) = J - J * J / n := by field_simp
      have := mul_le_mul_of_nonneg_left l J0.le
      rw [e] at this
      have f : (n - a) * (J / n) = J - a * J / n := by field_simp
      have g : a * J / n = a - a * (n - J) / n := by field_simp; ring
      have h : J * J / n = J - J * (n - J) / n := by field_simp; ring
      have i : a * (n - J) / n ≤ J * (n - J) / n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right d (by linarith)) n0.le
      rw [f]; nlinarith
    · rw [slow_high hJ d]
      have l := Real.one_sub_inv_le_log_of_pos (div_pos n0 a0)
      have e : Real.log (n / J) - Real.log (a / J) = Real.log (n / a) := by
        rw [Real.log_div n0.ne' J0.ne', Real.log_div a0.ne' J0.ne', Real.log_div n0.ne' a0.ne']; ring
      have f : (n - a) * (J / n) = J * (1 - (n / a)⁻¹) := by field_simp
      rw [f]; nlinarith [mul_le_mul_of_nonneg_left l J0.le]

lemma slow_mono (hJ : 1 ≤ J) {a n : ℝ} (a0 : 0 < a) (an : a ≤ n) : slow J a ≤ slow J n := by
  have := slow_gap hJ a0 an
  have : 0 ≤ (n - a) * (min (J:ℝ) n / n) := mul_nonneg (by linarith) (div_nonneg (le_min (Nat.cast_nonneg J) (a0.le.trans an)) (a0.le.trans an))
  linarith

lemma slow_ge (hJ : 1 ≤ J) {n : ℝ} (h : 1 ≤ n) : 1 ≤ slow J n := by
  have := slow_mono hJ one_pos h
  rwa [slow_low (by exact_mod_cast hJ)] at this

/-- Twice as many groups cost at most twice as much. -/
lemma slow_double (hJ : 1 ≤ J) {n : ℝ} (h : 0 < n) : slow J (2 * n) ≤ 2 * slow J n := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rcases le_total n J with c | c
  · rw [slow_low c]
    rcases le_total (2 * n) J with d | d
    · rw [slow_low d]
    · rw [slow_high hJ d]
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 * n) J0)
      have := mul_le_mul_of_nonneg_left this J0.le
      have e : (J:ℝ) * (2 * n / J - 1) = 2 * n - J := by field_simp
      linarith
  · rw [slow_high hJ c, slow_high hJ (by linarith)]
    have e : Real.log (2 * n / J) = Real.log 2 + Real.log (n / J) := by rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos h J0).ne']
    have := Real.log_nonneg ((one_le_div J0).2 c)
    rw [e]; nlinarith

lemma slow_pow (hJ : 1 ≤ J) {n : ℝ} (h : 0 < n) (i : ℕ) : slow J (2 ^ i * n) ≤ 2 ^ i * slow J n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := slow_double hJ (by positivity : 0 < 2 ^ i * n)
    have e : (2:ℝ) ^ (i + 1) * n = 2 * (2 ^ i * n) := by ring
    rw [e, pow_succ]; linarith
end slow

section signs
variable {ι : Type*} [Fintype ι]

/-- **All rounds with a budget.** The budget `S` of a round pays for its cost and for the budget of what is left. -/
lemma signs_budget (Q : (ι → ℝ) → ℝ) (b : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ) (hQ : ∀ x z, Q (x + z) = Q x + 2 * b x z + Q z) (hN : Even (Fintype.card ι)) (S : ℕ → ℝ) (S0 : ∀ m, 0 ≤ S m)
    (cells : ∀ M : Finset ι, 2 ≤ M.card → ∃ (c : ℕ) (ℓ : Fin c → (ι → ℝ) →ₗ[ℝ] ℝ), c < M.card ∧
      ∀ y : ι → ℝ, (∀ i, i ∉ M → y i = 0) → (∀ i, |y i| ≤ 2) → (∀ j, ℓ j y = 0) → ∑ i, y i = 0 ∧ ∀ m ≤ c, Q y + S m ≤ S M.card) :
    ∀ (m : ℕ) (x : ι → ℝ), (free x).card = m → (∀ i, |x i| ≤ 1) → ∑ i, x i = 0 → ∃ χ : ι → ℝ, (∀ i, χ i = 1 ∨ χ i = -1) ∧ ∑ i, χ i = 0 ∧ Q χ ≤ Q x + S m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm hx h0
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · exact ⟨x, free_end x hx hN h0 (by omega), h0, by linarith [S0 m]⟩
    obtain ⟨c, ℓ, hc, hl⟩ := cells (free x) (hm ▸ h2)
    obtain ⟨x', c1, x1, s1, l1, b1⟩ := free_round ℓ (b x) x _ x rfl hx (fun _ _ => rfl) subset_rfl (fun j => by simp) (by simp)
    obtain ⟨y0, yB⟩ := hl (x' - x) (fun i hi => by simp [s1 i hi]) (fun i => by
      have a := abs_le.1 (hx i); have b := abs_le.1 (x1 i)
      exact abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩) l1
    have sx : ∑ i, x' i = 0 := by simpa [sum_sub_distrib, h0] using y0
    rw [Fintype.card_fin] at c1
    obtain ⟨χ, k1, k2, k3⟩ := ih _ (by omega) x' rfl x1 sx
    refine ⟨χ, k1, k2, ?_⟩
    have e := hQ x (x' - x); rw [add_sub_cancel] at e
    have := yB _ c1; rw [hm] at this
    linarith

variable {T : Type*} [Fintype T] {J : ℕ}

/-- The polar form of the cost over all visits. -/
noncomputable def visitPolar (q : Fin J → ℝ) (x : Fin J → T → ℝ) (β : Fin J → ι → T → ℝ) (y : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, q j • signedPolar (x j) (β j) y

/-- **Signs for all visits.** -/
theorem visits_signs (hJ : 1 ≤ J) (q : Fin J → ℝ) (q0 : ∀ j, 0 ≤ q j) (q1 : ∑ j, q j = 1) (x : Fin J → T → ℝ) (hx1 : ∀ j s, x j s ≤ 1) (β : Fin J → ι → T → ℝ) (hβ : ∀ j i s, 0 ≤ β j i s) (mass : ∀ j i, ∑ s, β j i s = 1)
    (hN : Even (Fintype.card ι)) (N1 : 1 ≤ Fintype.card ι) :
    ∃ χ : ι → ℝ, (∀ i, χ i = 1 ∨ χ i = -1) ∧ ∑ i, χ i = 0 ∧ ∑ j, q j * signedSq (x j) (β j) χ ≤ 6000 * slow J (Fintype.card ι) := by
  classical
  let Q : (ι → ℝ) → ℝ := fun y => ∑ j, q j * signedSq (x j) (β j) y
  let S : ℕ → ℝ := fun m => if m = 0 then 0 else 5800 * slow J m + 200 * (if m < 2 then 0 else 1)
  have hQ : ∀ y z, Q (y + z) = Q y + 2 * visitPolar q x β y z + Q z := fun y z => by
    have : visitPolar q x β y z = ∑ j, q j * signedPolar (x j) (β j) y z := by simp [visitPolar, LinearMap.sum_apply]
    rw [this]; simp only [Q, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [signedSq_add]; ring
  have sl : ∀ m : ℕ, m ≠ 0 → 1 ≤ slow J (m:ℝ) := fun m hm => slow_ge hJ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm)
  have S0 : ∀ m, 0 ≤ S m := fun m => by
    by_cases h : m = 0
    · simp [S, h]
    · simp only [S, h, if_false]; have := sl m h; split_ifs <;> linarith
  have total : ∀ (L : Finset ι) (y : ι → ℝ), (∀ i, i ∉ L → y i = 0) → (∀ i, |y i| ≤ 2) → ∑ i : L, y i ^ 2 ≤ 4 * L.card := fun L y _ hy => by
    calc _ ≤ ∑ _i : L, (4:ℝ) := sum_le_sum fun i _ => by have := abs_le.1 (hy i); nlinarith
      _ = _ := by simp; ring
  have cells : ∀ M : Finset ι, 2 ≤ M.card → ∃ (c : ℕ) (ℓ : Fin c → (ι → ℝ) →ₗ[ℝ] ℝ), c < M.card ∧
      ∀ y : ι → ℝ, (∀ i, i ∉ M → y i = 0) → (∀ i, |y i| ≤ 2) → (∀ j, ℓ j y = 0) → ∑ i, y i = 0 ∧ ∀ m ≤ c, Q y + S m ≤ S M.card := fun M hM => by
    have M0 : (0:ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
    have Mn : M.card ≠ 0 := by omega
    have SM : S M.card = 5800 * slow J M.card + 200 := by simp only [S, Mn, if_false, not_lt.2 hM]; ring
    rcases Nat.lt_or_ge M.card 8 with h8 | h8
    · refine ⟨1, fun _ => BlendAudit.total, by omega, fun y y0 y2 ly => ⟨by simpa using ly 0, fun m hm => ?_⟩⟩
      have cost : Q y ≤ 200 := by
        calc _ ≤ ∑ j, q j * 196 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
              rw [signedSq_on _ _ M y0]
              refine (signedSq_le (x j) (fun i : M => β j i) (fun i s => hβ j i s) (fun i => mass j i) _).trans ?_
              rw [Fintype.card_coe]
              have a := total M y y0 y2
              have b : (M.card:ℝ) ≤ 7 := by exact_mod_cast (by omega : M.card ≤ 7)
              calc _ ≤ (M.card:ℝ) * (4 * M.card) := mul_le_mul_of_nonneg_left a M0.le
                _ ≤ 196 := by nlinarith) (q0 j)
          _ ≤ 200 := by rw [← sum_mul, q1]; norm_num
      have s1 : S m ≤ 5800 := by
        by_cases z : m = 0
        · simp [S, z]
        · have : m = 1 := by omega
          subst this
          have : slow J ((1:ℕ):ℝ) = 1 := by rw [Nat.cast_one]; exact slow_low (by exact_mod_cast hJ)
          simp [S, slow_low (show (1:ℝ) ≤ J by exact_mod_cast hJ)]
      rw [SM]; linarith [sl M.card Mn]
    · have neM : 1 ≤ Fintype.card M := by rw [Fintype.card_coe]; omega
      obtain ⟨U, dimU, hU⟩ := half_directions (ι := M) hJ neM x hx1 (fun j i => β j i) (fun j i s => hβ j i s) (fun j i => mass j i) q q0 q1
      rw [Fintype.card_coe] at dimU hU
      -- the equations of `U`
      let restr : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ M := (WithLp.linearEquiv 2 ℝ (M → ℝ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Subtype.val : M → ι)
      let B := stdOrthonormalBasis ℝ Uᗮ
      have dim : finrank ℝ U + finrank ℝ Uᗮ = M.card := by rw [U.finrank_add_finrank_orthogonal, finrank_euclideanSpace, Fintype.card_coe]
      refine ⟨finrank ℝ Uᗮ, fun j => (innerₛₗ ℝ (B j : EuclideanSpace ℝ M)) ∘ₗ restr, by omega, fun y y0 y2 ly => ?_⟩
      have yU : restr y ∈ U := by
        rw [← U.orthogonal_orthogonal, Submodule.mem_orthogonal]
        intro u hu
        have : (⟨u, hu⟩ : Uᗮ) = ∑ j, B.repr ⟨u, hu⟩ j • B j := (B.sum_repr _).symm
        have : u = ∑ j, B.repr ⟨u, hu⟩ j • (B j : EuclideanSpace ℝ M) := by simpa using congrArg Subtype.val this
        rw [this, sum_inner]
        exact sum_eq_zero fun j _ => by rw [real_inner_smul_left]; have := ly j; simp at this; rw [this, mul_zero]
      have val : ∀ i : M, (restr y).ofLp i = y i := fun i => rfl
      obtain ⟨z0, zc⟩ := hU _ yU
      simp only [val] at z0 zc
      refine ⟨by rw [← z0, sum_coe_sort M fun i => y i]; exact (sum_subset (subset_univ M) fun i _ hi => y0 i hi).symm, fun m hm => ?_⟩
      have cost : Q y ≤ 2048 * min (J:ℝ) M.card := by
        have e : Q y = ∑ j, q j * signedSq (x j) (fun i : M => β j i) fun i : M => y i := sum_congr rfl fun j _ => by rw [signedSq_on _ _ M y0]
        have cl : (restr y).ofLp = fun i : M => y i := rfl
        rw [cl] at zc
        rw [e]
        refine zc.trans ?_
        have a := total M y y0 y2
        push_cast
        have m0 : 0 ≤ min (J:ℝ) M.card := le_min (Nat.cast_nonneg J) M0.le
        calc _ ≤ 512 * min (J:ℝ) M.card / M.card * (4 * M.card) := mul_le_mul_of_nonneg_left a (by positivity)
          _ = _ := by field_simp; norm_num
      have m0 : 0 ≤ min (J:ℝ) M.card := le_min (Nat.cast_nonneg J) M0.le
      have Sm : S m ≤ 5800 * slow J (5 / 8 * M.card) + 200 := by
        have p : 0 ≤ slow J (5 / 8 * M.card) := slow_nonneg hJ (by positivity)
        by_cases z : m = 0
        · simp only [S, z, if_true]; linarith
        · have mm : (m:ℝ) ≤ 5 / 8 * M.card := by
            have : 8 * m ≤ 5 * M.card := by omega
            have : (8:ℝ) * m ≤ 5 * M.card := by exact_mod_cast this
            linarith
          have := slow_mono hJ (by exact_mod_cast Nat.pos_of_ne_zero z : (0:ℝ) < m) mm
          simp only [S, z, if_false]; split_ifs <;> linarith
      have g := slow_gap hJ (by positivity : 0 < 5 / 8 * (M.card:ℝ)) (by linarith : 5 / 8 * (M.card:ℝ) ≤ M.card)
      have e : ((M.card:ℝ) - 5 / 8 * M.card) * (min (J:ℝ) M.card / M.card) = 3 / 8 * min (J:ℝ) M.card := by field_simp; ring
      rw [e] at g
      rw [SM]; linarith
  obtain ⟨χ, a, b, c⟩ := signs_budget Q (visitPolar q x β) hQ hN S S0 cells _ 0 rfl (by simp) (by simp)
  refine ⟨χ, a, b, c.trans ?_⟩
  have fr : (free (0 : ι → ℝ)).card = Fintype.card ι := by simp [free]
  have z : Q 0 = 0 := by simp [Q, signedSq]
  have n0 : Fintype.card ι ≠ 0 := by omega
  rw [fr, z, zero_add]; simp only [S, n0, if_false]
  have := sl _ n0
  split_ifs <;> linarith
end signs

/-! ### Halving lists -/

section lists
variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The average over a list. -/
noncomputable def listVec (r : G → E) {n : ℕ} (σ : Fin n → G) : E := (1 / (n:ℝ)) • ∑ i, r (σ i)

lemma halve_vec (r : G → E) {n : ℕ} (hn : 0 < n) (σ : Fin (2 * n) → G) {χ : Fin (2 * n) → ℝ} (h1 : ∀ i, χ i = 1 ∨ χ i = -1) (h2 : ∑ i, χ i = 0) :
    ∃ τ : Fin n → G, (∀ i, ∃ j, τ i = σ j) ∧ listVec r τ - listVec r σ = (1 / (2 * n : ℝ)) • ∑ i, χ i • r (σ i) := by
  classical
  let P : Finset (Fin (2 * n)) := univ.filter fun i => χ i = 1
  have val : ∀ i, χ i = 2 * (if i ∈ P then 1 else 0) - 1 := fun i => by
    rcases h1 i with h | h
    · simp [P, h]; norm_num
    · have : ¬ χ i = 1 := by rw [h]; norm_num
      rw [ite_eq_right (by simp [P, this]), h]; norm_num
  have cardP : P.card = n := by
    have : (0:ℝ) = 2 * P.card - (2 * n : ℕ) := by
      rw [← h2, sum_congr rfl fun i _ => val i, sum_sub_distrib, ← mul_sum]; simp
    have : (P.card : ℝ) = n := by push_cast at this; linarith
    exact_mod_cast this
  let e : Fin n ≃ P := (Fintype.equivFinOfCardEq (by simpa using cardP)).symm
  refine ⟨fun i => σ (e i), fun i => ⟨e i, rfl⟩, ?_⟩
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have a : ∑ i, r (σ (e i)) = ∑ i ∈ P, r (σ i) := by rw [Equiv.sum_comp e fun j : P => r (σ j), ← sum_coe_sort P fun j => r (σ j)]
  have b : ∑ i, χ i • r (σ i) = (2:ℝ) • ∑ i ∈ P, r (σ i) - ∑ i, r (σ i) := by
    have c : ∀ i, χ i • r (σ i) = (2:ℝ) • (if i ∈ P then r (σ i) else 0) - r (σ i) := fun i => by rw [val i]; split_ifs <;> simp [sub_smul]
    rw [sum_congr rfl fun i _ => c i, sum_sub_distrib, ← smul_sum, sum_ite_mem, univ_inter]
  rw [listVec, listVec, a, b, smul_sub, smul_smul]; push_cast
  congr 2; field_simp

/-- **Halving again and again.** -/
lemma halve_vecs (r : G → E) (S : ℕ → ℝ) (signs : ∀ n, 0 < n → ∀ σ : Fin (2 * n) → G, ∃ χ : Fin (2 * n) → ℝ, (∀ i, χ i = 1 ∨ χ i = -1) ∧ ∑ i, χ i = 0 ∧ ‖∑ i, χ i • r (σ i)‖ ≤ S (2 * n)) {k : ℕ} (hk : 0 < k) (T : ℕ) :
    ∀ σ : Fin (2 ^ T * k) → G, ∃ τ : Fin k → G, (∀ i, ∃ j, τ i = σ j) ∧ ‖listVec r τ - listVec r σ‖ ≤ ∑ j ∈ range T, S (2 * (2 ^ j * k)) / (2 * (2 ^ j * k)) := by
  have cast : ∀ {n m : ℕ} (c : n = m) (σ : Fin m → G), listVec r (fun i => σ (Fin.cast c i)) = listVec r σ := fun c σ => by subst c; rfl
  induction T with
  | zero =>
    intro σ
    exact ⟨fun i => σ (Fin.cast (by simp) i), fun i => ⟨_, rfl⟩, by rw [cast (by simp) σ]; simp⟩
  | succ T ih =>
    intro σ
    have c : 2 * (2 ^ T * k) = 2 ^ (T + 1) * k := by ring
    let σ' : Fin (2 * (2 ^ T * k)) → G := fun i => σ (Fin.cast c i)
    obtain ⟨χ, h1, h2, h3⟩ := signs (2 ^ T * k) (by positivity) σ'
    obtain ⟨σ₁, r1, g1⟩ := halve_vec r (by positivity) σ' h1 h2
    obtain ⟨τ, r2, g2⟩ := ih σ₁
    refine ⟨τ, fun i => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := r2 i; obtain ⟨l, hl⟩ := r1 j; exact ⟨_, hj.trans hl⟩
    have same : listVec r σ' = listVec r σ := cast c σ
    rw [same] at g1
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    have : listVec r τ - listVec r σ = (listVec r τ - listVec r σ₁) + (listVec r σ₁ - listVec r σ) := by abel
    rw [this, sum_range_succ]
    refine (norm_add_le _ _).trans (add_le_add g2 ?_)
    rw [g1, norm_smul, Real.norm_of_nonneg (by positivity)]
    push_cast
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h3 (by positivity)
end lists

/-! ### The law -/

section law
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] {J : ℕ}

/-- The factors `1 / √2` add up to less than `5 / 2`. -/
lemma root_series (N : ℕ) : ∑ j ∈ range N, (√2)⁻¹ ^ (j + 1) ≤ 5 / 2 * (1 - (√2)⁻¹ ^ N) := by
  have a : (√2)⁻¹ ≤ 5 / 7 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have a0 : 0 < (√2)⁻¹ := by positivity
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have : 0 < (√2)⁻¹ ^ N := by positivity
    rw [pow_succ]; nlinarith

lemma surplus_cont (q : Fin J → ℝ) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s) (D : ℝ) : ContinuousOn (surplus q A B D) (stdSimplex ℝ ι) := by
  have c : Continuous fun v : ι → ℝ => ∑ j, q j * (2 * ((B j).won v - (A j).won v) - 2 * D * (A j).pairs v) := by
    unfold Model.won Model.pairs Model.prev; fun_prop
  refine c.continuousOn.congr fun v hv => ?_
  have hv : IsBlend v := ⟨hv.1, hv.2⟩
  unfold surplus
  exact sum_congr rfl fun j _ => by rw [← won_energy (A j) (B j) (hAB j) hv]

/-- **At a maximum the linear part vanishes.** -/
lemma max_touch {F cost : (ι → ℝ) → ℝ} (touch : Touches F cost) (hc : ∀ (t : ℝ) y, cost (fun g => t * y g) = t ^ 2 * cost y) {u v : ι → ℝ} (hu : IsBlend u) (hv : IsBlend v) (hs : ∀ g, u g = 0 → v g = 0)
    (hmax : ∀ z, IsBlend z → F z ≤ F u) : F u ≤ F v + cost fun g => v g - u g := by
  obtain ⟨G, cG, Gu, Gle⟩ := touch u hu
  refine le_trans ?_ (Gle v hv)
  set c := cost fun g => v g - u g with hcdef
  obtain ⟨t₀, t0, ht⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ g, u g ≠ 0 → t₀ ≤ u g := by
    by_cases h : (univ.filter fun g => u g ≠ 0).Nonempty
    · obtain ⟨a, ha, hm⟩ := exists_min_image _ u h
      have a0 := (mem_filter.1 ha).2
      exact ⟨u a, lt_of_le_of_ne (hu.1 a) (Ne.symm a0), fun g hg => hm g (mem_filter.2 ⟨mem_univ _, hg⟩)⟩
    · exact ⟨1, one_pos, fun g hg => absurd ⟨g, mem_filter.2 ⟨mem_univ _, hg⟩⟩ h⟩
  have v1 : ∀ g, v g ≤ 1 := fun g => by rw [← hv.2]; exact single_le_sum (fun h _ => hv.1 h) (mem_univ g)
  have step : ∀ t : ℝ, 0 < t → t ≤ t₀ → F u ≤ G v + t * c := fun t tp tt => by
    let z : ι → ℝ := fun g => u g + -t * (v g - u g)
    have hz : IsBlend z := by
      refine ⟨fun g => ?_, ?_⟩
      · by_cases h : u g = 0
        · simp [z, h, hs g h]
        · have := ht g h; have := v1 g; have := hu.1 g
          show 0 ≤ u g + -t * (v g - u g); nlinarith
      · simp only [z, sum_add_distrib, ← mul_sum, sum_sub_distrib, hu.2, hv.2]; ring
    have gz := Gle z hz
    have e : (fun g => z g - u g) = fun g => -t * (v g - u g) := by funext g; simp only [z]; ring
    rw [e, hc, neg_sq] at gz
    have p : 0 < 1 + t := by linarith
    have cx := cG.2 (Set.mem_univ v) (Set.mem_univ z) (div_nonneg tp.le p.le : 0 ≤ t / (1 + t)) (div_nonneg zero_le_one p.le : 0 ≤ 1 / (1 + t)) (by field_simp; ring)
    have m : (t / (1 + t)) • v + (1 / (1 + t)) • z = u := by funext g; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    rw [m, Gu, smul_eq_mul, smul_eq_mul] at cx
    have cx' := mul_le_mul_of_nonneg_left cx p.le
    have e2 : (1 + t) * (t / (1 + t) * G v + 1 / (1 + t) * G z) = t * G v + G z := by field_simp
    rw [e2] at cx'
    have := hmax z hz
    have : t * F u ≤ t * (G v + t * c) := by nlinarith
    exact le_of_mul_le_mul_left this tp
  refine le_of_forall_pos_le_add fun e e0 => ?_
  set t := min t₀ (e / (1 + |c|)) with htdef
  have tp : 0 < t := lt_min t0 (by positivity)
  have b := step t tp (min_le_left _ _)
  have : t * c ≤ e := by
    calc _ ≤ t * (1 + |c|) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) tp.le
      _ ≤ e / (1 + |c|) * (1 + |c|) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = e := by field_simp
  linarith

/-- **Equal parts at all visits.** -/
theorem visits_equal [DecidableEq ι] (m : Fin J → ℝ) (hm : ∃ j, m j ≠ 0) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D ρ : ℝ} (hD : -(1 / 2) ≤ D) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (H : ∀ τ : Fin k → ι, 0 < ∑ j, m j ^ 2 * (B j).pairs (ofList τ) → pooled m B (ofList τ) - pooled m A (ofList τ) ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, ρ ≤ (B j).prev w ∧ (B j).prev w ≤ 1 - ρ) :
    pooled m B w - pooled m A w ≤ D + 20000 * slow J k / (ρ * (1 - ρ) * (k:ℝ) ^ 2) := by
  obtain ⟨j₀, hj₀⟩ := hm
  have hJ : 1 ≤ J := by have := j₀.2; omega
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s0 : 0 < ρ * (1 - ρ) := mul_pos ρ0 (sub_pos.2 ρ1)
  have hpairs : ∀ j v, (A j).pairs v = (B j).pairs v := fun j v => by
    have : (A j).prev v = (B j).prev v := sum_congr rfl fun g _ => by rw [hAB j g]
    rw [Model.pairs, Model.pairs, this]
  set Q := ∑ j, m j ^ 2 with hQ
  have Q0 : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j₀, mem_univ _, by positivity⟩
  let q : Fin J → ℝ := fun j => m j ^ 2 / Q
  have q0 : ∀ j, 0 ≤ q j := fun j => by positivity
  have q1 : ∑ j, q j = 1 := by rw [← sum_div, ← hQ, div_self Q0.ne']
  -- a best blend
  obtain ⟨u, hu', hmax'⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn ⟨w, hw.1, hw.2⟩ (surplus_cont q A B hAB D)
  have hu : IsBlend u := ⟨hu'.1, hu'.2⟩
  have hmax : ∀ z, IsBlend z → surplus q A B D z ≤ surplus q A B D u := fun z hz => hmax' ⟨hz.1, hz.2⟩
  -- the laws as vectors
  let f : Fin J → Fin 0 ⊕ ι → ℝ → ℝ := fun j => Sum.elim (fun _ _ => 0) fun g t => upto (B j).toScore.x ((B j).toScore.β g) t
  have nf : ∀ j g, Nice (f j (.inr g)) := fun j g => nice_upto _ _
  let K : ι → ι → ℝ := fun g h => ∑ j, q j * ∫ t in (0:ℝ)..1, f j (.inr g) t * f j (.inr h) t
  have Kc : ∀ y : ι → ℝ, ∑ g, ∑ h, y g * y h * K g h = visitCost q B y := fun y => by
    have e : ∀ g h, y g * y h * K g h = ∑ j, q j * (y g * y h * ∫ t in (0:ℝ)..1, f j (.inr g) t * f j (.inr h) t) := fun g h => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [e]
    calc _ = ∑ g, ∑ j, ∑ h, q j * (y g * y h * ∫ t in (0:ℝ)..1, f j (.inr g) t * f j (.inr h) t) := sum_congr rfl fun g _ => sum_comm
      _ = ∑ j, ∑ g, ∑ h, q j * (y g * y h * ∫ t in (0:ℝ)..1, f j (.inr g) t * f j (.inr h) t) := sum_comm
      _ = _ := sum_congr rfl fun j _ => by simp only [← mul_sum]; congr 1; exact square_sum (f j) y (nf j) 0 1
  have cost0 : ∀ y, 0 ≤ visitCost q B y := fun y => sum_nonneg fun j _ => mul_nonneg (q0 j) (signedSq_nonneg _ _ _)
  obtain ⟨d, r, -, r2⟩ := gram_vectors K (fun g h => by simp only [K, mul_comm]) fun y => by rw [Kc]; exact cost0 y
  have r3 : ∀ y, ‖blendVec r y‖ ^ 2 = visitCost q B y := fun y => by rw [r2, Kc]
  have push : ∀ {n : ℕ} (σ : Fin n → ι) (χ : Fin n → ℝ), ‖∑ i, χ i • r (σ i)‖ ^ 2 = ∑ j, q j * signedSq (B j).toScore.x (fun i => (B j).toScore.β (σ i)) χ := fun {n} σ χ => by
    let y : ι → ℝ := fun g => ∑ i, if σ i = g then χ i else 0
    have a : ∑ i, χ i • r (σ i) = blendVec r y := by
      simp only [blendVec, y, sum_smul]; rw [sum_comm]; exact sum_congr rfl fun i _ => by simp [ite_smul]
    rw [a, r3]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : signedAt (B j).toScore.x (B j).toScore.β t y = signedAt (B j).toScore.x (fun i => (B j).toScore.β (σ i)) t χ := by
      show ∑ g, y g * upto (B j).toScore.x ((B j).toScore.β g) t = ∑ i, χ i * upto (B j).toScore.x ((B j).toScore.β (σ i)) t
      simp only [y, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun i _ => by simp [ite_mul]
    simp only [this]
  have lens : ∀ g, ‖r g‖ ≤ 1 := fun g => by
    have := push (fun _ : Fin 1 => g) fun _ => 1
    simp only [univ_unique, sum_singleton, one_smul] at this
    have b : ‖r g‖ ^ 2 ≤ 1 := by
      rw [this]
      refine le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right (q0 j) ?_) q1.le
      refine (signedSq_le (B j).toScore.x (fun _ : Fin 1 => (B j).toScore.β g) (fun _ => (B j).toScore.β_nonneg g) (fun _ => (B j).toScore.mass g) _).trans ?_
      simp
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 b
  -- a long list
  set s := slow J (k:ℝ) with hs
  have s1 : 1 ≤ s := slow_ge hJ (by exact_mod_cast hk)
  have rs : 1 ≤ √s := Real.one_le_sqrt.2 s1
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * (Fintype.card ι : ℝ)) one_lt_two
  have N0 : 0 < 2 ^ N * k := by positivity
  obtain ⟨σ, σs, σd⟩ := exists_list hu N0
  have lv : ∀ {n : ℕ} (σ : Fin n → ι), listVec r σ = blendVec r (ofList σ) := fun {n} σ => by
    simp only [listVec, blendVec, ofList, smul_sum]
    have : ∀ g, (((univ.filter fun i => σ i = g).card : ℝ) / n) • r g = ∑ i, if σ i = g then (1 / (n:ℝ)) • r (σ i) else 0 := fun g => by
      rw [← sum_filter, sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; ring
    simp only [this]; rw [sum_comm]; simp
  have near : ‖listVec r σ - blendVec r u‖ ≤ √s / k := by
    have e : listVec r σ - blendVec r u = ∑ g, (ofList σ g - u g) • r g := by rw [lv]; simp only [blendVec, ← sum_sub_distrib, sub_smul]
    rw [e]
    calc _ ≤ ∑ g, |ofList σ g - u g| := (norm_sum_le _ _).trans (sum_le_sum fun g _ => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (lens g))
      _ ≤ _ := σd
      _ ≤ √s / k := by
        rw [div_le_div_iff₀ (by exact_mod_cast N0) k0]; push_cast
        have p : (0:ℝ) < 2 ^ N * k := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hN.le k0.le, mul_le_mul_of_nonneg_right rs p.le]
  obtain ⟨τ, τσ, hτ⟩ := halve_vecs r (fun n => √(6000 * slow J (n:ℝ))) (fun n hn σ => by
    obtain ⟨χ, a, b, c⟩ := visits_signs hJ q q0 q1 (fun j => (B j).toScore.x) (fun j => (B j).toScore.x_le_one) (fun j i => (B j).toScore.β (σ i)) (fun j i => (B j).toScore.β_nonneg (σ i)) (fun j i => (B j).toScore.mass (σ i))
      (by simp) (by simp; omega)
    refine ⟨χ, a, b, Real.le_sqrt_of_sq_le ?_⟩
    rw [push]; simpa using c) (by omega : 0 < k) N σ
  have ser : ∑ j ∈ range N, √(6000 * slow J ((2 * (2 ^ j * k) : ℕ) : ℝ)) / (2 * (2 ^ j * k)) ≤ 195 * √s / k := by
    have each : ∀ j, √(6000 * slow J ((2 * (2 ^ j * k) : ℕ) : ℝ)) / (2 * (2 ^ j * k)) ≤ √6000 * √s / k * (√2)⁻¹ ^ (j + 1) := fun j => by
      have e : ((2 * (2 ^ j * k) : ℕ) : ℝ) = 2 ^ (j + 1) * k := by push_cast; ring
      have a := slow_pow hJ k0 (j + 1)
      have b : √(6000 * slow J ((2 * (2 ^ j * k) : ℕ) : ℝ)) ≤ √6000 * √s * √2 ^ (j + 1) := by
        rw [e]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith), ← pow_mul, mul_comm (j + 1) 2, pow_mul, Real.sq_sqrt zero_le_two]
        nlinarith
      have c : (2:ℝ) ^ (j + 1) = √2 ^ (j + 1) * √2 ^ (j + 1) := by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
      calc _ ≤ √6000 * √s * √2 ^ (j + 1) / (2 * (2 ^ j * k)) := div_le_div_of_nonneg_right b (by positivity)
        _ = √6000 * √s * √2 ^ (j + 1) / (2 ^ (j + 1) * k) := by congr 1; ring
        _ = _ := by rw [c, inv_pow]; field_simp
    have r6 : √6000 ≤ 78 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have rt : ∑ j ∈ range N, (√2)⁻¹ ^ (j + 1) ≤ 5 / 2 := by
      have a := root_series N
      have : 0 ≤ (√2)⁻¹ ^ N := by positivity
      linarith
    calc _ ≤ ∑ j ∈ range N, √6000 * √s / k * (√2)⁻¹ ^ (j + 1) := sum_le_sum fun j _ => each j
      _ = √6000 * √s / k * ∑ j ∈ range N, (√2)⁻¹ ^ (j + 1) := by rw [mul_sum]
      _ ≤ √6000 * √s / k * (5 / 2) := mul_le_mul_of_nonneg_left rt (by positivity)
      _ ≤ 78 * √s / k * (5 / 2) := by gcongr
      _ = _ := by ring
  have total : ‖blendVec r (ofList τ) - blendVec r u‖ ≤ 196 * √s / k := by
    rw [← lv]
    have : listVec r τ - blendVec r u = (listVec r τ - listVec r σ) + (listVec r σ - blendVec r u) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ((add_le_add (hτ.trans ser) near).trans (le_of_eq (by ring)))
  have cost : visitCost q B (fun g => ofList τ g - u g) ≤ 40000 * s / (k:ℝ) ^ 2 := by
    have e : blendVec r (fun g => ofList τ g - u g) = blendVec r (ofList τ) - blendVec r u := by simp only [blendVec, sub_smul, sum_sub_distrib]
    rw [← r3, e]
    calc _ ≤ (196 * √s / k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) total 2
      _ = 38416 * s / (k:ℝ) ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      _ ≤ _ := by gcongr; norm_num
  have hv := ofList_blend (by omega : 0 < k) τ
  have sup : ∀ g, u g = 0 → ofList τ g = 0 := fun g hg => by
    have : (univ.filter fun i => τ i = g) = ∅ := filter_eq_empty_iff.2 fun i _ h => by
      obtain ⟨j, hj⟩ := τσ i; exact σs j (by rw [← hj, h, hg])
    simp [ofList, this]
  have quad : ∀ (t : ℝ) y, visitCost q B (fun g => t * y g) = t ^ 2 * visitCost q B y := fun t y => by
    rw [← r3, ← r3]
    have : blendVec r (fun g => t * y g) = t • blendVec r y := by simp only [blendVec, mul_smul, smul_sum]
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have le := (hmax w hw).trans ((max_touch (surplus_touches q q0 A B hD) quad hu hv sup hmax).trans (add_le_add le_rfl cost))
  -- back to the pooled win
  have form : ∀ u, IsBlend u → Q * surplus q A B D u = 2 * (∑ j, m j ^ 2 * (B j).won u - ∑ j, m j ^ 2 * (A j).won u) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs u := fun u hu => by
    simp only [surplus, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← won_energy (A j) (B j) (hAB j) hu, hpairs]; simp only [q]; field_simp
  have zero := form _ hv ▸ pooled_nonpos m A B hAB hv (H τ)
  have M : ρ * (1 - ρ) * Q ≤ ∑ j, m j ^ 2 * (B j).pairs w := by
    rw [hQ, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((B j).pairs_ge (rate j).1 (rate j).2) (sq_nonneg _)
  have M0 := (mul_pos s0 Q0).trans_le M
  have le' := mul_le_mul_of_nonneg_left le Q0.le
  rw [form w hw, mul_add] at le'
  rw [pooled_diff m A B hAB, div_le_iff₀ M0]
  have c : Q * (40000 * s / (k:ℝ) ^ 2) ≤ 2 * (20000 * s / (ρ * (1 - ρ) * (k:ℝ) ^ 2) * ∑ j, m j ^ 2 * (B j).pairs w) := by
    calc _ = 2 * (20000 * s / (ρ * (1 - ρ) * (k:ℝ) ^ 2) * (ρ * (1 - ρ) * Q)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  linarith
/-- **The concordance as an integral.** For calibrated scores the pooled concordance is `1/2` plus the integrals of `F (1 - F)` over all visits, divided by twice the number of pairs. -/
theorem visits_concordance {J : ℕ} (m : Fin J → ℝ) (M : Fin J → Model ι S) {v : ι → ℝ} (hv : IsBlend v) (P : ∑ j, m j ^ 2 * (M j).pairs v ≠ 0) :
    pooled m M v = 1 / 2 + (∑ j, m j ^ 2 * energy (M j).toScore.x (mix (M j).toScore.β v)) / (2 * ∑ j, m j ^ 2 * (M j).pairs v) := by
  have one : ∀ M : Model ι S, 2 * M.won v = M.pairs v + energy M.toScore.x (mix M.toScore.β v) := fun M => by
    obtain ⟨r0, r1⟩ := M.prev_mem hv
    obtain ⟨b0, b1, b2⟩ := energy_le_rate M hv
    by_cases h : 0 < M.prev v ∧ M.prev v < 1
    · obtain ⟨p0, p1⟩ := h
      have hP : M.prev v * (1 - M.prev v) ≠ 0 := (mul_pos p0 (sub_pos.2 p1)).ne'
      have d : M.toScore.drift v = 0 := abs_nonpos_iff.mp (M.toScore.drift_abs hv fun g => (M.toScore_calErr g).le)
      have e := M.toScore.auroc_energy (p := M.prev v) hv rfl p0 p1
      rw [d, add_zero, M.toScore_auroc] at e
      have w : M.auroc v = M.won v / (M.prev v * (1 - M.prev v)) := rfl
      rw [w] at e
      field_simp at e
      rw [Model.pairs]; linarith
    · have z : M.pairs v = 0 := by
        rw [Model.pairs]
        rcases r0.eq_or_lt with q | q
        · rw [← q, zero_mul]
        · have : M.prev v = 1 := le_antisymm r1 (not_lt.1 fun c => h ⟨q, c⟩)
          rw [this, sub_self, mul_zero]
      rw [M.won_zero hv z, z]
      rcases mul_eq_zero.1 z with q | q
      · rw [q] at b1; linarith
      · rw [q] at b2; linarith
  have t : 2 * ∑ j, m j ^ 2 * (M j).won v = ∑ j, m j ^ 2 * (M j).pairs v + ∑ j, m j ^ 2 * energy (M j).toScore.x (mix (M j).toScore.β v) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← mul_add, ← one]; ring
  rw [pooled, div_add_div _ _ two_ne_zero (mul_ne_zero two_ne_zero P), div_eq_div_iff P (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero P))]
  linear_combination (2 * ∑ j, m j ^ 2 * (M j).pairs v) * t
end law

end BlendAudit
