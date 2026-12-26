import BlendAudit.Hidden

/-!
# Uncalibrated scores: the matching lower bounds

`cen c i` is the mass of `c` below `i`, minus the mass above, over two. It is antisymmetric, so
pairing positives `P` with negatives `N = ± cen P` turns the AUROC into minus a sum of squares.
-/

open Finset Module

namespace BlendAudit

section centred
variable {n : ℕ}

/-- Total of a mass vector. -/
noncomputable def tot : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
@[simp] lemma tot_apply (c : Fin n → ℝ) : tot c = ∑ i, c i := by simp [tot]

/-- Centred count of the mass below a value. -/
noncomputable def cen : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun c i := ∑ j, c j * (half' i j - 1 / 2)
  map_add' a b := by ext i; simp [add_mul, sum_add_distrib]
  map_smul' r a := by ext i; simp [mul_sum, mul_assoc]

lemma cen_apply (c : Fin n → ℝ) (i : Fin n) : cen c i = ∑ j, c j * (half' i j - 1 / 2) := rfl

lemma cen_eq (c : Fin n → ℝ) (i : Fin n) : cen c i = under c i - tot c / 2 := by
  rw [cen_apply, under, tot_apply, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma cen_anti (a c : Fin n → ℝ) : ∑ i, a i * cen c i = -∑ i, c i * cen a i := by
  simp only [cen_apply, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [half'_swap i j]; ring

lemma sum_cen_self (a : Fin n → ℝ) : ∑ i, a i * cen a i = 0 := by
  have := cen_anti a a; linarith

lemma pair_eq (P N : Fin n → ℝ) :
    ∑ i, P i * under N i = ∑ i, P i * cen N i + tot P * tot N / 2 := by
  simp only [cen_eq, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [tot_apply P]; ring

/-- The alternating vector. -/
noncomputable def alt (n : ℕ) : Fin n → ℝ := fun i => (-1) ^ (i : ℕ)

lemma tot_alt (n : ℕ) (h : ¬ Even (n + 1)) : tot (alt (n + 1)) = 1 := by
  simp [alt, Fin.sum_neg_one_pow, h]

lemma cen_alt (n : ℕ) (h : ¬ Even (n + 1)) : cen (alt (n + 1)) = 0 := by
  ext i
  have h1 := under_shift (alt (n + 1)) 0 (fun i => by simp [alt, pow_succ]) i
  have h2 : under (0 : Fin (n + 1) → ℝ) = 0 := by ext; simp [under]
  rw [h2] at h1
  rw [cen_eq, h1, under_zero, tot_alt n h]
  simp [alt]

/-- Only multiples of the alternating vector have no centred count. -/
lemma zero_of_cen (c : Fin (n + 1) → ℝ) (h : cen c = 0) (ht : Even (n + 1) ∨ tot c = 0) :
    c = 0 := by
  have hs : ∀ i : Fin n, c i.castSucc + c i.succ = (0 : Fin (n + 1) → ℝ) i.castSucc
      + (0 : Fin (n + 1) → ℝ) i.succ := fun i => by
    have h1 := congrFun h i.succ
    have h2 := congrFun h i.castSucc
    rw [cen_eq, under_succ] at h1
    rw [cen_eq] at h2
    simp only [Pi.zero_apply] at h1 h2 ⊢
    linarith
  have h0 := congrFun h 0
  rw [cen_eq, under_zero] at h0
  have ht0 : tot c = 0 := by
    rcases ht with he | h
    · have := sum_diff c 0 hs
      rw [ite_eq_left he] at this
      simpa using this
    · exact h
  have hc : c 0 = 0 := by rw [ht0] at h0; simp only [Pi.zero_apply] at h0; linarith
  ext i
  have := alternating c 0 hs i
  simpa [hc] using this

lemma sq_pos (c : Fin n → ℝ) (h : c ≠ 0) : 0 < ∑ i, c i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i,
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩

end centred

/-! ### The form for two scores -/

/-- Positives and negatives of the first score, then of the second. -/
abbrev Two (a b : ℕ) := ((Fin a → ℝ) × (Fin a → ℝ)) × ((Fin b → ℝ) × (Fin b → ℝ))

variable {a b : ℕ}

/-- The bilinear form `Σ Pᵢ cen(N)ᵢ`. -/
noncomputable def pairing (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun P N => ∑ i, P i * cen N i)
    (fun x y z => by simp [add_mul, sum_add_distrib])
    (fun c x z => by simp [mul_sum, mul_assoc])
    (fun x y z => by simp [mul_add, sum_add_distrib])
    (fun c x z => by simp [mul_sum, mul_left_comm])

lemma pairing_apply (P N : Fin a → ℝ) : pairing a P N = ∑ i, P i * cen N i := rfl

/-- `σ (wins₁ - wins₂) - t (positives × negatives)`, before symmetrising. -/
noncomputable def cmp (σ t : ℝ) : Two a b →ₗ[ℝ] Two a b →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => σ * (pairing a x.1.1 y.1.2 - pairing b x.2.1 y.2.2)
      - t * (tot x.1.1 * tot y.1.2))
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x z => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x z => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

lemma cmp_apply (σ t : ℝ) (x y : Two a b) : cmp σ t x y =
    σ * (pairing a x.1.1 y.1.2 - pairing b x.2.1 y.2.2) - t * (tot x.1.1 * tot y.1.2) := rfl

/-- All masses, which must stay positive. -/
noncomputable def coord : (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b) → Two a b →ₗ[ℝ] ℝ
  | .inl (.inl i) => LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _
  | .inl (.inr i) => LinearMap.proj i ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _
  | .inr (.inl i) => LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  | .inr (.inr i) => LinearMap.proj i ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

/-- Both scores see the same positives and the same negatives. -/
noncomputable def Same (a b : ℕ) : Submodule ℝ (Two a b) where
  carrier := {x | tot x.1.1 = tot x.2.1 ∧ tot x.1.2 = tot x.2.2}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add, h1, h2, h3, h4, and_self]
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul, h1, h2, and_self]

lemma mem_same (x : Two a b) :
    x ∈ Same a b ↔ tot x.1.1 = tot x.2.1 ∧ tot x.1.2 = tot x.2.2 := Iff.rfl

/-- From a negative definite space to groups. The second score has at least two values. -/
theorem groups_of_negative {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (σ : ℝ) (hσ : σ * σ = 1) (a b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ * (b + 1) < 1)
    (T : V →ₗ[ℝ] Two (a + 1) (b + 1)) (hTC : ∀ v, T v ∈ Same (a + 1) (b + 1))
    (hT : ∀ v, v ≠ 0 → cmp σ (δ * b / (b + 1)) (T v) (T v) < 0) (m : ℕ)
    (hV : m + 1 ≤ finrank ℝ V) :
    ∃ (M₁ : Coarse (Fin (m + 1)) (a + 1)) (M₂ : Coarse (Fin (m + 1)) (b + 1)), Paired M₁ M₂ ∧
      (∀ w, IsBlend w → (supp w).card ≤ m →
        σ * (M₁.auroc w - M₂.auroc w) < δ * b / (b + 1)) ∧
      ∃ w, IsBlend w ∧ δ * b / (b + 1) < σ * (M₁.auroc w - M₂.auroc w) := by
  have hb1 : (0:ℝ) < b + 1 := by positivity
  have ha1 : (0:ℝ) < a + 1 := by positivity
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  set t := δ * b / (b + 1) with ht
  have hσ' : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  let u₁ : Fin (a + 1) → ℝ := fun _ => 1 / (a + 1)
  let u₂ : Fin (b + 1) → ℝ := fun _ => 1 / (b + 1)
  let y₂ : Fin (b + 1) → ℝ := fun i =>
    -σ * ((if i = Fin.last b then 1 else 0) - if i = 0 then 1 else 0)
  have tu₁ : tot u₁ = 1 := by simp [u₁]; field_simp
  have tu₂ : tot u₂ = 1 := by simp [u₂]; field_simp
  have ty₂ : tot y₂ = 0 := by simp [y₂, ← mul_sum]
  have pu₁ : pairing (a + 1) u₁ u₁ = 0 := sum_cen_self u₁
  have pu₂ : pairing (b + 1) u₂ u₂ = 0 := sum_cen_self u₂
  have py : pairing (b + 1) y₂ u₂ = -σ * (b / (b + 1)) := by
    have h1 : pairing (b + 1) y₂ u₂ = -σ * (cen u₂ (Fin.last b) - cen u₂ 0) := by
      simp only [pairing_apply, y₂, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have h2 : under u₂ (Fin.last b) = 1 - 1 / (b + 1) / 2 := by
      have : under u₂ (Fin.last b) = b * (1 / (b + 1)) + 1 / (b + 1) / 2 := by
        rw [under, Fin.sum_univ_castSucc]
        have : ∀ j : Fin b, u₂ j.castSucc * half' (Fin.last b) j.castSucc = 1 / (b + 1) := fun j => by
          simp [half', u₂, Fin.castSucc_lt_last]
        simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp [half', u₂]; ring
      rw [this]; field_simp; ring
    rw [h1, cen_eq, cen_eq, under_zero, h2, tu₂]
    simp only [u₂]; field_simp; ring
  let x₀ : Two (a + 1) (b + 1) := ((u₁, u₁), (u₂ + δ • y₂, u₂))
  let y : Two (a + 1) (b + 1) := ((0, 0), (y₂, 0))
  obtain ⟨z, hC, hpos, -, hneg, w₀, hw₀, hwin⟩ := hidden_normalised (cmp σ t) coord x₀ y
    (by
      rw [cmp_apply]
      simp only [x₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        pu₁, pu₂, py, tu₁]
      rw [ht]
      linear_combination (δ * (b / (b + 1))) * hσ)
    (by
      rw [cmp_apply, cmp_apply]
      simp only [x₀, y, map_zero, LinearMap.zero_apply, py, mul_zero, zero_mul, sub_zero, zero_sub]
      have : σ * -(-σ * (b / (b + 1))) = b / (b + 1) := by linear_combination (b / (b + 1)) * hσ
      rw [this, zero_add]; positivity)
    (fun e => by
      match e with
      | .inl (.inl i) => show 0 < 1 / ((a:ℝ) + 1); positivity
      | .inl (.inr i) => show 0 < 1 / ((a:ℝ) + 1); positivity
      | .inr (.inr i) => show 0 < 1 / ((b:ℝ) + 1); positivity
      | .inr (.inl i) =>
        show 0 < 1 / ((b:ℝ) + 1) + δ * y₂ i
        have h1 : |y₂ i| ≤ 1 := by
          simp only [y₂, abs_mul, abs_neg, hσ', one_mul]
          split_ifs <;> norm_num
        have h2 : δ < 1 / (b + 1) := by rw [lt_div_iff₀ hb1]; exact hδ1
        have h3 := neg_abs_le (y₂ i)
        nlinarith)
    T hT m hV (tot ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _)
    (fun x hx => by
      show 0 < tot x.1.1
      rw [tot_apply]
      exact sum_pos (fun i _ => hx (.inl (.inl i))) univ_nonempty)
    (Same (a + 1) (b + 1))
    (by rw [mem_same]; simp only [x₀, map_add, map_smul, tu₁, tu₂, ty₂, smul_zero, add_zero, and_self])
    (by rw [mem_same]; simp only [y, map_zero, ty₂, and_self]) hTC
  let M₁ : Coarse (Fin (m + 1)) (a + 1) := ⟨fun g => (z g).1.1, fun g => (z g).1.2⟩
  let M₂ : Coarse (Fin (m + 1)) (b + 1) := ⟨fun g => (z g).2.1, fun g => (z g).2.2⟩
  have hpair : Paired M₁ M₂ :=
    { posA := fun g i => (hpos g (.inl (.inl i))).le
      negA := fun g i => (hpos g (.inl (.inr i))).le
      posB := fun g i => (hpos g (.inr (.inl i))).le
      negB := fun g i => (hpos g (.inr (.inr i))).le
      pos_eq := fun g => by simpa using ((mem_same _).mp (hC g)).1
      neg_eq := fun g => by simpa using ((mem_same _).mp (hC g)).2
      pos_pos := fun g => sum_pos (fun i _ => hpos g (.inr (.inl i))) univ_nonempty
      neg_pos := fun g => sum_pos (fun i _ => hpos g (.inr (.inr i))) univ_nonempty }
  have hdiff : ∀ w, IsBlend w → ∃ c > 0, σ * (M₁.auroc w - M₂.auroc w) - t =
      cmp σ t (∑ g, w g • z g) (∑ g, w g • z g) / c := fun w hw => by
    have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
    obtain ⟨hp, hn⟩ := hpair.hp w hw.1 hw0
    set Y := ∑ g, w g • z g with hY
    have e1 : (fun i => M₁.P i w) = Y.1.1 := by
      ext i; simp [Coarse.P, M₁, hY, Prod.fst_sum]
    have e2 : (fun i => M₁.N i w) = Y.1.2 := by
      ext i; simp [Coarse.N, M₁, hY, Prod.fst_sum, Prod.snd_sum]
    have e3 : (fun i => M₂.P i w) = Y.2.1 := by
      ext i; simp [Coarse.P, M₂, hY, Prod.fst_sum, Prod.snd_sum]
    have e4 : (fun i => M₂.N i w) = Y.2.2 := by
      ext i; simp [Coarse.N, M₂, hY, Prod.snd_sum]
    have t1 : M₁.Ptot w = tot Y.1.1 := by simp only [← e1, tot_apply, Coarse.Ptot, LinearMap.sum_apply]
    have t2 : M₁.Ntot w = tot Y.1.2 := by simp only [← e2, tot_apply, Coarse.Ntot, LinearMap.sum_apply]
    have t3 : M₂.Ptot w = tot Y.2.1 := by simp only [← e3, tot_apply, Coarse.Ptot, LinearMap.sum_apply]
    have t4 : M₂.Ntot w = tot Y.2.2 := by simp only [← e4, tot_apply, Coarse.Ntot, LinearMap.sum_apply]
    have w1 : M₁.wins w = pairing (a + 1) Y.1.1 Y.1.2 + tot Y.1.1 * tot Y.1.2 / 2 := by
      rw [M₁.wins_eq, pairing_apply, ← pair_eq, e2]
      exact sum_congr rfl fun i _ => by rw [← e1]
    have w2 : M₂.wins w = pairing (b + 1) Y.2.1 Y.2.2 + tot Y.2.1 * tot Y.2.2 / 2 := by
      rw [M₂.wins_eq, pairing_apply, ← pair_eq, e4]
      exact sum_congr rfl fun i _ => by rw [← e3]
    have s1 : tot Y.1.1 = tot Y.2.1 := by rw [← t1, ← t3, hpair.hP]
    have s2 : tot Y.1.2 = tot Y.2.2 := by rw [← t2, ← t4, hpair.hN]
    refine ⟨M₂.Ptot w * M₂.Ntot w, mul_pos hp hn, ?_⟩
    rw [Coarse.auroc, Coarse.auroc, hpair.hP, hpair.hN, w1, w2, cmp_apply, s1, s2, ← t3, ← t4]
    have := hp.ne'
    have := hn.ne'
    field_simp
    ring
  refine ⟨M₁, M₂, hpair, fun w hw hk => ?_, w₀, hw₀, ?_⟩
  · obtain ⟨c, hc, h⟩ := hdiff w hw
    have := div_neg_of_neg_of_pos (hneg w hw hk) hc
    linarith
  · obtain ⟨c, hc, h⟩ := hdiff w₀ hw₀
    have := div_pos hwin hc
    linarith

/-! ### Explicit negative definite spaces -/

lemma pair_key (P z : Fin a → ℝ) (hz : cen z = 0) (σ c e : ℝ) :
    pairing a (P + c • z) (σ • cen P + e • z) = -σ * ∑ i, cen P i ^ 2 := by
  have h1 : cen (σ • cen P + e • z) = σ • cen (cen P) := by simp [hz]
  have h2 : cen (P + c • z) = cen P := by simp [hz]
  rw [pairing_apply, h1]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ σ, ← mul_sum]
  rw [cen_anti, h2]
  simp only [← pow_two]
  ring

lemma pair_key' (P : Fin a → ℝ) (σ : ℝ) :
    pairing a P (σ • cen P) = -σ * ∑ i, cen P i ^ 2 := by
  simpa using pair_key P 0 (by simp) σ 0 0

lemma sq_sum_nonneg (c : Fin a → ℝ) : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _

lemma ker_dim {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] (f : U →ₗ[ℝ] Z) :
    finrank ℝ U ≤ finrank ℝ (LinearMap.ker f) + finrank ℝ Z := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_le (LinearMap.range f)
  omega

/-- Positivity of the sum of squares away from zero. -/
lemma squares_pos {P : Fin (a + 1) → ℝ} {Q : Fin (b + 1) → ℝ} (h : ¬ (P = 0 ∧ Q = 0))
    (hP : Even (a + 1) ∨ tot P = 0) (hQ : Even (b + 1) ∨ tot Q = 0) :
    0 < ∑ i, cen P i ^ 2 + ∑ i, cen Q i ^ 2 := by
  by_cases h1 : cen P = 0
  · have h2 : cen Q ≠ 0 := fun h2 => h ⟨zero_of_cen P h1 hP, zero_of_cen Q h2 hQ⟩
    exact add_pos_of_nonneg_of_pos (sq_sum_nonneg _) (sq_pos _ h2)
  · exact add_pos_of_pos_of_nonneg (sq_pos _ h1) (sq_sum_nonneg _)

/-- Outcome of a construction: `M₁` against `M₂`, with sign `σ` and threshold `t`. -/
def Hides (σ t : ℝ) (a b m : ℕ) : Prop :=
  ∃ (M₁ : Coarse (Fin (m + 1)) (a + 1)) (M₂ : Coarse (Fin (m + 1)) (b + 1)), Paired M₁ M₂ ∧
    (∀ w, IsBlend w → (supp w).card ≤ m → σ * (M₁.auroc w - M₂.auroc w) < t) ∧
    ∃ w, IsBlend w ∧ t < σ * (M₁.auroc w - M₂.auroc w)

variable (σ : ℝ) (hσ : σ * σ = 1)
include hσ

/-- Both numbers of values even. -/
theorem hides_even (a b m : ℕ) (ha : Even (a + 1)) (hb : Even (b + 1)) (hm : m + 1 = a + b) :
    Hides σ 0 a b m := by
  let U := (Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)
  let p₁ : U →ₗ[ℝ] (Fin (a + 1) → ℝ) := LinearMap.fst ℝ _ _
  let p₂ : U →ₗ[ℝ] (Fin (b + 1) → ℝ) := LinearMap.snd ℝ _ _
  let f : U →ₗ[ℝ] ℝ × ℝ := (tot ∘ₗ p₁ - tot ∘ₗ p₂).prod (tot ∘ₗ cen ∘ₗ p₁ + tot ∘ₗ cen ∘ₗ p₂)
  let T : U →ₗ[ℝ] Two (a + 1) (b + 1) :=
    (p₁.prod (σ • cen ∘ₗ p₁)).prod (p₂.prod ((-σ) • cen ∘ₗ p₂))
  have hT : ∀ v : U, T v = ((v.1, σ • cen v.1), (v.2, (-σ) • cen v.2)) := fun v => rfl
  have h := groups_of_negative σ hσ a b (by obtain ⟨r, hr⟩ := hb; omega) 0 le_rfl (by simp)
    (T ∘ₗ (LinearMap.ker f).subtype)
    (fun v => by
      have h1 : f v = 0 := v.2
      have h2 : tot v.1.1 - tot v.1.2 = 0 := congrArg Prod.fst h1
      have h3 : tot (cen v.1.1) + tot (cen v.1.2) = 0 := congrArg Prod.snd h1
      rw [LinearMap.comp_apply, mem_same, Submodule.subtype_apply, hT]
      refine ⟨by linarith, ?_⟩
      simp only [map_smul, smul_eq_mul]
      linear_combination σ * h3)
    (fun v hv => by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hT, cmp_apply]
      simp only [pair_key']
      have h1 := squares_pos (P := v.1.1) (Q := v.1.2)
        (fun h => hv (Subtype.ext (Prod.ext h.1 h.2))) (.inl ha) (.inl hb)
      have : σ * (-σ * ∑ i, cen v.1.1 i ^ 2 - -(-σ) * ∑ i, cen v.1.2 i ^ 2) =
          -(∑ i, cen v.1.1 i ^ 2 + ∑ i, cen v.1.2 i ^ 2) := by
        linear_combination (-(∑ i, cen v.1.1 i ^ 2 + ∑ i, cen v.1.2 i ^ 2)) * hσ
      rw [this]
      simp only [zero_mul, zero_div, sub_zero]
      linarith)
    m (by
      have h1 := ker_dim f
      have h2 : finrank ℝ U = (a + 1) + (b + 1) := by simp [U]
      have h3 : finrank ℝ (ℝ × ℝ) = 2 := by simp
      rw [h2, h3] at h1
      omega)
  simpa [Hides] using h

/-- First odd, second even. -/
theorem hides_odd_even (a b : ℕ) (ha : ¬ Even (a + 1)) (hb : Even (b + 1)) :
    Hides σ 0 a b (a + b) := by
  let U := (Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)
  let z := alt (a + 1)
  have tz : tot z = 1 := tot_alt a ha
  have cz : cen z = 0 := cen_alt a ha
  let p₁ : U →ₗ[ℝ] (Fin (a + 1) → ℝ) := LinearMap.fst ℝ _ _
  let p₂ : U →ₗ[ℝ] (Fin (b + 1) → ℝ) := LinearMap.snd ℝ _ _
  let f : U →ₗ[ℝ] ℝ := tot ∘ₗ p₁
  let T : U →ₗ[ℝ] Two (a + 1) (b + 1) :=
    ((p₁ + (tot ∘ₗ p₂).smulRight z).prod (σ • cen ∘ₗ p₁ +
      ((-σ) • (tot ∘ₗ cen ∘ₗ p₁ + tot ∘ₗ cen ∘ₗ p₂)).smulRight z)).prod
      (p₂.prod ((-σ) • cen ∘ₗ p₂))
  have hT : ∀ v : U, T v = ((v.1 + tot v.2 • z,
      σ • cen v.1 + (-σ * (tot (cen v.1) + tot (cen v.2))) • z), (v.2, (-σ) • cen v.2)) :=
    fun v => rfl
  have h := groups_of_negative σ hσ a b (by obtain ⟨r, hr⟩ := hb; omega) 0 le_rfl (by simp)
    (T ∘ₗ (LinearMap.ker f).subtype)
    (fun v => by
      have h1 : tot v.1.1 = 0 := v.2
      rw [LinearMap.comp_apply, mem_same, Submodule.subtype_apply, hT]
      simp only [map_add, map_smul, smul_eq_mul, tz, h1]
      constructor <;> ring)
    (fun v hv => by
      have h1 : tot v.1.1 = 0 := v.2
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hT, cmp_apply]
      simp only [pair_key', pair_key _ _ cz]
      have h1 := squares_pos (P := v.1.1) (Q := v.1.2)
        (fun h => hv (Subtype.ext (Prod.ext h.1 h.2))) (.inr h1) (.inl hb)
      have : σ * (-σ * ∑ i, cen v.1.1 i ^ 2 - -(-σ) * ∑ i, cen v.1.2 i ^ 2) =
          -(∑ i, cen v.1.1 i ^ 2 + ∑ i, cen v.1.2 i ^ 2) := by
        linear_combination (-(∑ i, cen v.1.1 i ^ 2 + ∑ i, cen v.1.2 i ^ 2)) * hσ
      rw [this]
      simp only [zero_mul, zero_div, sub_zero]
      linarith)
    (a + b) (by
      have h1 := ker_dim f
      have h2 : finrank ℝ U = (a + 1) + (b + 1) := by simp [U]
      have h3 : finrank ℝ (ℝ) = 1 := by simp
      rw [h2, h3] at h1
      omega)
  simpa [Hides] using h

/-- Both odd, the verdict alone. -/
theorem hides_odd (a b m : ℕ) (ha : ¬ Even (a + 1)) (hb : ¬ Even (b + 1)) (hb1 : 1 ≤ b)
    (hm : m + 1 = a + b) : Hides σ 0 a b m := by
  let U := (Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)
  let z := alt (a + 1)
  let z' := alt (b + 1)
  have tz : tot z = 1 := tot_alt a ha
  have cz : cen z = 0 := cen_alt a ha
  have tz' : tot z' = 1 := tot_alt b hb
  have cz' : cen z' = 0 := cen_alt b hb
  let p₁ : U →ₗ[ℝ] (Fin (a + 1) → ℝ) := LinearMap.fst ℝ _ _
  let p₂ : U →ₗ[ℝ] (Fin (b + 1) → ℝ) := LinearMap.snd ℝ _ _
  let f : U →ₗ[ℝ] ℝ × ℝ := (tot ∘ₗ p₁).prod (tot ∘ₗ p₂)
  let T : U →ₗ[ℝ] Two (a + 1) (b + 1) :=
    (p₁.prod (σ • cen ∘ₗ p₁ + ((-σ) • (tot ∘ₗ cen ∘ₗ p₁)).smulRight z)).prod
      (p₂.prod ((-σ) • cen ∘ₗ p₂ + (σ • (tot ∘ₗ cen ∘ₗ p₂)).smulRight z'))
  have hT : ∀ v : U, T v = ((v.1, σ • cen v.1 + (-σ * tot (cen v.1)) • z),
      (v.2, (-σ) • cen v.2 + (σ * tot (cen v.2)) • z')) := fun v => rfl
  have h := groups_of_negative σ hσ a b hb1 0 le_rfl (by simp)
    (T ∘ₗ (LinearMap.ker f).subtype)
    (fun v => by
      have h1 : f v = 0 := v.2
      have h2 : tot v.1.1 = 0 := congrArg Prod.fst h1
      have h3 : tot v.1.2 = 0 := congrArg Prod.snd h1
      rw [LinearMap.comp_apply, mem_same, Submodule.subtype_apply, hT]
      simp only [map_add, map_smul, smul_eq_mul, tz, tz', h2, h3]
      refine ⟨?_, ?_⟩ <;> first | trivial | ring)
    (fun v hv => by
      have h1 : f v = 0 := v.2
      have h2 : tot v.1.1 = 0 := congrArg Prod.fst h1
      have h3 : tot v.1.2 = 0 := congrArg Prod.snd h1
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hT, cmp_apply]
      have k1 := pair_key v.1.1 z cz σ 0 (-σ * tot (cen v.1.1))
      have k2 := pair_key v.1.2 z' cz' (-σ) 0 (σ * tot (cen v.1.2))
      simp only [zero_smul, add_zero] at k1 k2
      simp only [k1, k2]
      have h1 := squares_pos (P := v.1.1) (Q := v.1.2)
        (fun h => hv (Subtype.ext (Prod.ext h.1 h.2))) (.inr h2) (.inr h3)
      have : σ * (-σ * ∑ i, cen v.1.1 i ^ 2 - -(-σ) * ∑ i, cen v.1.2 i ^ 2) =
          -(∑ i, cen v.1.1 i ^ 2 + ∑ i, cen v.1.2 i ^ 2) := by
        linear_combination (-(∑ i, cen v.1.1 i ^ 2 + ∑ i, cen v.1.2 i ^ 2)) * hσ
      rw [this]
      simp only [zero_mul, zero_div, sub_zero]
      linarith)
    m (by
      have h1 := ker_dim f
      have h2 : finrank ℝ U = (a + 1) + (b + 1) := by simp [U]
      have h3 : finrank ℝ (ℝ × ℝ) = 2 := by simp
      rw [h2, h3] at h1
      omega)
  simpa [Hides] using h

/-- Both odd, the size of the win: one group more. -/
theorem hides_odd_size (a b : ℕ) (ha : ¬ Even (a + 1)) (hb : ¬ Even (b + 1)) (hb1 : 1 ≤ b) :
    ∃ t > 0, Hides σ t a b (a + b) := by
  let U := (Fin (a + 1) → ℝ) × (Fin (b + 1) → ℝ)
  let z := alt (a + 1)
  let z' := alt (b + 1)
  have tz : tot z = 1 := tot_alt a ha
  have cz : cen z = 0 := cen_alt a ha
  have tz' : tot z' = 1 := tot_alt b hb
  have cz' : cen z' = 0 := cen_alt b hb
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb1
  let f : U →ₗ[ℝ] ℝ × ℝ :=
    (tot ∘ₗ LinearMap.fst ℝ _ _).prod (tot ∘ₗ LinearMap.snd ℝ _ _)
  let K := LinearMap.ker f
  let p₁ : K × ℝ →ₗ[ℝ] (Fin (a + 1) → ℝ) :=
    LinearMap.fst ℝ _ _ ∘ₗ K.subtype ∘ₗ LinearMap.fst ℝ _ _
  let p₂ : K × ℝ →ₗ[ℝ] (Fin (b + 1) → ℝ) :=
    LinearMap.snd ℝ _ _ ∘ₗ K.subtype ∘ₗ LinearMap.fst ℝ _ _
  let τ : K × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
  let T : K × ℝ →ₗ[ℝ] Two (a + 1) (b + 1) :=
    ((p₁ + τ.smulRight z).prod
      (σ • cen ∘ₗ p₁ + (τ + (-σ) • (tot ∘ₗ cen ∘ₗ p₁)).smulRight z)).prod
      ((p₂ + τ.smulRight z').prod
      ((-σ) • cen ∘ₗ p₂ + (τ + σ • (tot ∘ₗ cen ∘ₗ p₂)).smulRight z'))
  have hT : ∀ v : K × ℝ, T v = ((v.1.1.1 + v.2 • z,
      σ • cen v.1.1.1 + (v.2 + -σ * tot (cen v.1.1.1)) • z),
      (v.1.1.2 + v.2 • z', (-σ) • cen v.1.1.2 + (v.2 + σ * tot (cen v.1.1.2)) • z')) :=
    fun v => rfl
  let δ : ℝ := 1 / (2 * (b + 1))
  have hδ : 0 < δ := by positivity
  have ht : 0 < δ * b / (b + 1) := by positivity
  refine ⟨δ * b / (b + 1), ht, groups_of_negative σ hσ a b hb1 δ hδ.le
    (by simp only [δ]; field_simp; norm_num) T (fun v => ?_) (fun v hv => ?_) (a + b) ?_⟩
  · have h1 : f v.1 = 0 := v.1.2
    have h2 : tot v.1.1.1 = 0 := congrArg Prod.fst h1
    have h3 : tot v.1.1.2 = 0 := congrArg Prod.snd h1
    rw [mem_same, hT]
    simp only [map_add, map_smul, smul_eq_mul, tz, tz', h2, h3]
    refine ⟨?_, ?_⟩ <;> first | trivial | ring
  · have h1 : f v.1 = 0 := v.1.2
    have h2 : tot v.1.1.1 = 0 := congrArg Prod.fst h1
    have h3 : tot v.1.1.2 = 0 := congrArg Prod.snd h1
    rw [hT, cmp_apply]
    simp only
    rw [pair_key _ _ cz, pair_key _ _ cz']
    simp only [map_add, map_smul, smul_eq_mul, tz, h2]
    have e : σ * (-σ * ∑ i, cen v.1.1.1 i ^ 2 - -(-σ) * ∑ i, cen v.1.1.2 i ^ 2) =
        -(∑ i, cen v.1.1.1 i ^ 2 + ∑ i, cen v.1.1.2 i ^ 2) := by
      linear_combination (-(∑ i, cen v.1.1.1 i ^ 2 + ∑ i, cen v.1.1.2 i ^ 2)) * hσ
    have e2 : (0 + v.2 * 1) * (σ * tot (cen v.1.1.1) + (v.2 + -σ * tot (cen v.1.1.1)) * 1)
        = v.2 ^ 2 := by ring
    rw [e, e2]
    by_cases h0 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext h0 h)
      have := mul_pos ht (lt_of_le_of_ne (sq_nonneg v.2) (Ne.symm (pow_ne_zero 2 hv2)))
      linarith [sq_sum_nonneg (cen v.1.1.1), sq_sum_nonneg (cen v.1.1.2)]
    · have := squares_pos (P := v.1.1.1) (Q := v.1.1.2)
        (fun h => h0 (Subtype.ext (Prod.ext h.1 h.2))) (.inr h2) (.inr h3)
      linarith [mul_nonneg ht.le (sq_nonneg v.2)]
  · have h1 := ker_dim f
    have h2 : finrank ℝ U = (a + 1) + (b + 1) := by simp [U]
    have h3 : finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [h2, h3] at h1
    rw [finrank_prod, finrank_self]
    show a + b + 1 ≤ finrank ℝ (LinearMap.ker f) + 1
    omega

omit hσ

/-! ### The lower bounds -/

lemma Paired.symm {ι : Type*} [Fintype ι] {m n : ℕ} {A : Coarse ι m} {B : Coarse ι n}
    (h : Paired A B) : Paired B A :=
  { posA := h.posB, negA := h.negB, posB := h.posA, negB := h.negA
    pos_eq := fun g => (h.pos_eq g).symm
    neg_eq := fun g => (h.neg_eq g).symm
    pos_pos := fun g => h.pos_eq g ▸ h.pos_pos g
    neg_pos := fun g => h.neg_eq g ▸ h.neg_pos g }

/-- `k + 1` groups hide a win of `B` of more than `t` from every blend of `k` groups. -/
def Hidden (t : ℝ) (m n k : ℕ) : Prop :=
  ∃ (A : Coarse (Fin (k + 1)) (m + 1)) (B : Coarse (Fin (k + 1)) (n + 1)), Paired A B ∧
    (∀ w, IsBlend w → (supp w).card ≤ k → B.auroc w - A.auroc w < t) ∧
    ∃ w, IsBlend w ∧ t < B.auroc w - A.auroc w

lemma Hides.first {t : ℝ} {m n k : ℕ} (h : Hides (-1) t m n k) : Hidden t m n k := by
  obtain ⟨A, B, hp, h1, w, hw, h2⟩ := h
  exact ⟨A, B, hp, fun v hv hk => by linarith [h1 v hv hk], w, hw, by linarith⟩

lemma Hides.second {t : ℝ} {m n k : ℕ} (h : Hides 1 t n m k) : Hidden t m n k := by
  obtain ⟨B, A, hp, h1, w, hw, h2⟩ := h
  exact ⟨A, B, hp.symm, fun v hv hk => by linarith [h1 v hv hk], w, hw, by linarith⟩

/-- **Equal parity**: `L_A + L_B - 2` groups are necessary, even for the verdict alone. -/
theorem coarse_lower_same (m n k : ℕ) (hk : k + 1 = m + n) (h : Even (m + 1) ↔ Even (n + 1)) :
    Hidden 0 m n k := by
  by_cases hm : Even (m + 1)
  · exact (hides_even (-1) (by norm_num) m n k hm (h.mp hm) hk).first
  · have hn : ¬ Even (n + 1) := fun hn => hm (h.mpr hn)
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact (hides_odd 1 (by norm_num) n m k hn hm (by omega) (by omega)).second
    · exact (hides_odd (-1) (by norm_num) m n k hm hn h0 hk).first

/-- **Different parity**: `L_A + L_B - 1` groups are necessary, even for the verdict alone. -/
theorem coarse_lower_mixed (m n : ℕ) (h : ¬ (Even (m + 1) ↔ Even (n + 1))) :
    Hidden 0 m n (m + n) := by
  by_cases hm : Even (m + 1)
  · have hn : ¬ Even (n + 1) := fun hn => h ⟨fun _ => hn, fun _ => hm⟩
    have := (hides_odd_even 1 (by norm_num) n m hn hm).second
    rwa [Nat.add_comm n m] at this
  · have hn : Even (n + 1) := by
      by_contra hn
      exact h ⟨fun h' => absurd h' hm, fun h' => absurd h' hn⟩
    exact (hides_odd_even (-1) (by norm_num) m n hm hn).first

/-- **Both odd, the size of the win**: `L_A + L_B - 1` groups are necessary. -/
theorem coarse_lower_odd_size (m n : ℕ) (hm : ¬ Even (m + 1)) (hn : ¬ Even (n + 1))
    (h : 0 < m + n) : ∃ t > 0, Hidden t m n (m + n) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · obtain ⟨t, ht, H⟩ := hides_odd_size 1 (by norm_num) n m hn hm (by omega)
    have := H.second
    rw [Nat.add_comm n m] at this
    exact ⟨t, ht, this⟩
  · obtain ⟨t, ht, H⟩ := hides_odd_size (-1) (by norm_num) m n hm hn h0
    exact ⟨t, ht, H.first⟩

end BlendAudit
