import BlendAudit.BalancedSigns

/-!
# Halving a list of groups

From `2 n` listed groups one can keep `n` such that the average law moves by at most `16 log₂ (2 n) / n²` in squared `L²` norm. Repeating this gives blends of `k` equal parts.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {G S : Type*} [Fintype S]

/-- Average distribution function over a list of groups. -/
noncomputable def listAt (x : S → ℝ) (β : G → S → ℝ) {n : ℕ} (σ : Fin n → G) (t : ℝ) : ℝ := (∑ i, upto x (β (σ i)) t) / n

/-- Distance between a list and any other function. -/
noncomputable def gapTo (x : S → ℝ) (β : G → S → ℝ) {n : ℕ} (σ : Fin n → G) (f : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (listAt x β σ t - f t) * (listAt x β σ t - f t)

lemma nice_list (x : S → ℝ) (β : G → S → ℝ) {n : ℕ} (σ : Fin n → G) : Nice (listAt x β σ) := by
  have : listAt x β σ = fun t => (1 / (n:ℝ)) * ∑ i, upto x (β (σ i)) t := by funext t; rw [listAt]; ring
  rw [this]; exact (Nice.const _).mul (Nice.sum _ fun i _ => nice_upto x _)

/-- **Halving.** -/
theorem halving (x : S → ℝ) (hx1 : ∀ s, x s ≤ 1) (β : G → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) (mass : ∀ i, ∑ s, β i s = 1) {n : ℕ} (hn : 0 < n) (σ : Fin (2 * n) → G) :
    ∃ τ : Fin n → G, (∀ i, ∃ j, τ i = σ j) ∧ gapTo x β τ (listAt x β σ) ≤ 16 * Nat.log 2 (2 * n) / n ^ 2 := by
  classical
  obtain ⟨χ, h1, h2, h3⟩ := signs_for_laws x hx1 (fun i => β (σ i)) (fun i s => hβ _ s) (fun i => mass _) (by simp)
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
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have key : ∀ t, listAt x β (fun i => σ (e i)) t - listAt x β σ t = signedAt x (fun i => β (σ i)) t χ / (2 * n) := fun t => by
    have a : ∑ i, upto x (β (σ (e i))) t = ∑ i ∈ P, upto x (β (σ i)) t := by
      rw [Equiv.sum_comp e fun j : P => upto x (β (σ j)) t, ← sum_coe_sort P fun j => upto x (β (σ j)) t]
    have b : signedAt x (fun i => β (σ i)) t χ = 2 * ∑ i ∈ P, upto x (β (σ i)) t - ∑ i, upto x (β (σ i)) t := by
      show ∑ i, χ i * upto x (β (σ i)) t = _
      have c : ∀ i, χ i * upto x (β (σ i)) t = 2 * (if i ∈ P then upto x (β (σ i)) t else 0) - upto x (β (σ i)) t := fun i => by rw [val i]; split_ifs <;> ring
      rw [sum_congr rfl fun i _ => c i, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
    rw [listAt, listAt, a, b]; push_cast; field_simp
  have : gapTo x β (fun i => σ (e i)) (listAt x β σ) = signedSq x (fun i => β (σ i)) χ / (2 * n) ^ 2 := by
    rw [gapTo, signedSq, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [key]; field_simp
  rw [Fintype.card_fin] at h3
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (n:ℝ))]

/-! ### Triangle inequality -/

lemma cross_le {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∫ t in (0:ℝ)..1, f t * f t ≤ a ^ 2) (h2 : ∫ t in (0:ℝ)..1, g t * g t ≤ b ^ 2) : ∫ t in (0:ℝ)..1, f t * g t ≤ a * b := by
  have all : ∀ s : ℝ, 0 ≤ s ^ 2 * a ^ 2 - 2 * s * (∫ t in (0:ℝ)..1, f t * g t) + b ^ 2 := fun s => by
    have pos : 0 ≤ ∫ t in (0:ℝ)..1, (s * f t - g t) * (s * f t - g t) := intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _
    have e : ∀ t, (s * f t - g t) * (s * f t - g t) = (s ^ 2 * (f t * f t) - 2 * s * (f t * g t)) + g t * g t := fun t => by ring
    simp only [e] at pos
    have i1 := ((Nice.const (s ^ 2)).mul (hf.mul hf)).integrable; have i2 := ((Nice.const (2 * s)).mul (hf.mul hg)).integrable
    rw [intervalIntegral.integral_add (i1.sub i2) (hg.mul hg).integrable, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at pos
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
  set c := ∫ t in (0:ℝ)..1, f t * g t
  by_contra h; push Not at h
  have c0 : 0 < c := lt_of_le_of_lt (mul_nonneg ha hb) h
  rcases ha.eq_or_lt with z | a0
  · have := all ((b ^ 2 + 1) / (2 * c)); rw [← z] at this
    have e : 2 * ((b ^ 2 + 1) / (2 * c)) * c = b ^ 2 + 1 := by field_simp
    rw [e] at this; norm_num at this
  · have := all (c / a ^ 2)
    have e : (c / a ^ 2) ^ 2 * a ^ 2 - 2 * (c / a ^ 2) * c + b ^ 2 = b ^ 2 - c ^ 2 / a ^ 2 := by field_simp; try ring
    rw [e, sub_nonneg, div_le_iff₀ (by positivity)] at this
    have := pow_lt_pow_left₀ h (mul_nonneg ha hb) two_ne_zero
    nlinarith

lemma triangle {f g h : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (hh : Nice h) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∫ t in (0:ℝ)..1, (f t - g t) * (f t - g t) ≤ a ^ 2) (h2 : ∫ t in (0:ℝ)..1, (g t - h t) * (g t - h t) ≤ b ^ 2) :
    ∫ t in (0:ℝ)..1, (f t - h t) * (f t - h t) ≤ (a + b) ^ 2 := by
  have n1 := hf.sub hg; have n2 := hg.sub hh
  have c := cross_le n1 n2 ha hb h1 h2
  have e : ∀ t, (f t - h t) * (f t - h t) = ((f t - g t) * (f t - g t) + 2 * ((f t - g t) * (g t - h t))) + (g t - h t) * (g t - h t) := fun t => by ring
  simp only [e]
  have i2 := ((Nice.const 2).mul (n1.mul n2)).integrable
  rw [intervalIntegral.integral_add ((n1.mul n1).integrable.add i2) (n2.mul n2).integrable, intervalIntegral.integral_add (n1.mul n1).integrable i2, intervalIntegral.integral_const_mul]
  nlinarith

/-- One step in the form that is added up. -/
lemma step_size {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : (16 * (Nat.log 2 (2 * (2 ^ j * k)) : ℝ)) / ((2 ^ j * k : ℕ) : ℝ) ^ 2 ≤ (4 * √(Nat.log 2 k) * ((j + 2) / 2 ^ j) / k) ^ 2 := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have L1 : (1:ℝ) ≤ Nat.log 2 k := by exact_mod_cast Nat.log_pos one_lt_two hk
  have e : Nat.log 2 (2 * (2 ^ j * k)) = Nat.log 2 k + (j + 1) := by
    have : 2 * (2 ^ j * k) = k * 2 ^ (j + 1) := by ring
    rw [this]
    induction j + 1 with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, Nat.log_mul_base one_lt_two (by positivity), ih]; ring
  rw [e]
  have s : √(Nat.log 2 k : ℝ) ^ 2 = Nat.log 2 k := Real.sq_sqrt (by linarith)
  have r : (4 * √(Nat.log 2 k) * ((j + 2) / 2 ^ j) / k) ^ 2 = 16 * (Nat.log 2 k * (j + 2) ^ 2) / ((2 ^ j * k : ℕ) : ℝ) ^ 2 := by
    push_cast; rw [div_pow, mul_pow, mul_pow, s]; field_simp; ring
  rw [r]; push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg j0 (by linarith : (0:ℝ) ≤ Nat.log 2 k - 1), mul_nonneg (mul_nonneg j0 j0) (by linarith : (0:ℝ) ≤ Nat.log 2 k)]

lemma series_le (T : ℕ) : ∑ j ∈ range T, ((j:ℝ) + 2) / 2 ^ j ≤ 6 - (2 * T + 6) / 2 ^ T := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [sum_range_succ]; push_cast
    have : (6:ℝ) - (2 * T + 6) / 2 ^ T + (T + 2) / 2 ^ T = 6 - (2 * (T + 1) + 6) / 2 ^ (T + 1) := by rw [pow_succ]; field_simp; ring
    linarith

lemma sum_cast {n m : ℕ} (c : n = m) (f : Fin m → ℝ) : ∑ i : Fin n, f (Fin.cast c i) = ∑ i, f i := by subst c; rfl

/-- **Halving again and again.** From a list of `2 ^ T k` groups to `k` of them, at a cost that does not depend on `T`. -/
theorem halving_all (x : S → ℝ) (hx1 : ∀ s, x s ≤ 1) (β : G → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) (mass : ∀ i, ∑ s, β i s = 1) {k : ℕ} (hk : 2 ≤ k) (T : ℕ) :
    ∀ σ : Fin (2 ^ T * k) → G, ∃ τ : Fin k → G, (∀ i, ∃ j, τ i = σ j) ∧ gapTo x β τ (listAt x β σ) ≤ (4 * √(Nat.log 2 k) * (∑ j ∈ range T, ((j:ℝ) + 2) / 2 ^ j) / k) ^ 2 := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  induction T with
  | zero =>
    intro σ
    have c : k = 2 ^ 0 * k := by simp
    refine ⟨fun i => σ (Fin.cast c i), fun i => ⟨_, rfl⟩, ?_⟩
    have : listAt x β (fun i => σ (Fin.cast c i)) = listAt x β σ := by
      funext t; rw [listAt, listAt, sum_cast c fun i => upto x (β (σ i)) t]; simp
    rw [gapTo, this]; simp
  | succ T ih =>
    intro σ
    have c : 2 * (2 ^ T * k) = 2 ^ (T + 1) * k := by ring
    let σ' : Fin (2 * (2 ^ T * k)) → G := fun i => σ (Fin.cast c i)
    have same : listAt x β σ' = listAt x β σ := by
      funext t; rw [listAt, listAt, sum_cast c fun i => upto x (β (σ i)) t, c]
    obtain ⟨σ₁, r1, g1⟩ := halving x hx1 β hβ mass (by positivity) σ'
    obtain ⟨τ, r2, g2⟩ := ih σ₁
    refine ⟨τ, fun i => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := r2 i; obtain ⟨l, hl⟩ := r1 j; exact ⟨_, hj.trans hl⟩
    rw [same] at g1
    have := triangle (nice_list x β τ) (nice_list x β σ₁) (nice_list x β σ) (by positivity) (by positivity) g2 (g1.trans (step_size hk T))
    refine this.trans (le_of_eq ?_)
    rw [sum_range_succ]; congr 1; ring

end BlendAudit
