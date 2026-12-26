import BlendAudit.VarianceBound

/-!
# Pair averages over units of unequal size

As in `VarianceBound`, but the draws are whole units, for example households, and the pair function
is bounded by the product of the sizes of the two units. The constants depend on the size of each
unit, so a few large units do not spoil the bound for the small ones. In place of the range, the
bound uses the largest average over the second sample, which is observed, and a bound `m` on the true
averages, which is tested separately with `single_tail`.
-/

open Finset

namespace BlendAudit

section one
variable {V : Type*} [Fintype V]

lemma mean_exp_sized {q : V → ℝ} (hq : IsBlend q) {a : V → ℝ} (h0 : ∀ v, 0 ≤ a v) (h1 : ∀ v, a v < 1)
    {ξ : V → ℝ} (hξ : ∀ v, |ξ v| ≤ a v) :
    ∑ v, q v * Real.exp (ξ v - curb (a v) * ξ v ^ 2) ≤ Real.exp (∑ v, q v * ξ v) := by
  calc _ ≤ ∑ v, q v * (1 + ξ v) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (exp_curb (h0 v) (h1 v) (abs_le.mp (hξ v)).1) (hq.1 v)
    _ = ∑ v, q v * ξ v + 1 := by simp only [mul_add, mul_one, sum_add_distrib, hq.2]; ring
    _ ≤ _ := Real.add_one_le_exp _

lemma prod_exp_sized {A : Type*} [Fintype A] [DecidableEq A] {q : V → ℝ} (hq : IsBlend q) {a : V → ℝ}
    (h0 : ∀ v, 0 ≤ a v) (h1 : ∀ v, a v < 1) {ξ : V → ℝ} (hξ : ∀ v, |ξ v| ≤ a v) :
    mean (fun _ : A => q) (fun x => Real.exp (∑ i, (ξ (x i) - curb (a (x i)) * ξ (x i) ^ 2))) ≤
      Real.exp (Fintype.card A * ∑ v, q v * ξ v) := by
  simp only [Real.exp_sum]
  rw [mean_prod (fun _ : A => q) fun _ v => Real.exp (ξ v - curb (a v) * ξ v ^ 2), prod_const, card_univ,
    Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun v _ => mul_nonneg (hq.1 v) (Real.exp_pos _).le)
    (mean_exp_sized hq h0 h1 hξ) _

end one

/-- Conditions on the constants. `N` and `M` are the numbers of units, `top` is the largest size,
`m` bounds the true averages per unit of size, and `Λ` the observed ones. -/
structure Fitted {F : Type*} [Field F] [LinearOrder F] (m top N M θ ζ a₁ a₂ κ s Λ : F) : Prop where
  θ_pos : 0 < θ
  ζ_pos : 0 < ζ
  a₁_nonneg : 0 ≤ a₁
  a₁_lt : a₁ * top < 1
  a₂_nonneg : 0 ≤ a₂
  a₂_lt : a₂ * top < 1
  κ_lt : κ < 1
  first : Λ ≤ a₁ * N
  second : θ * m ≤ a₂ * M
  cross : 4 * curb (a₁ * top) * (1 + 1 / ζ) * s ≤ κ * N

/-- Weight of the square for a second unit of size `x`. -/
def pull {F : Type*} [Field F] (M θ a₂ κ x : F) : F := curb (a₂ * x) * θ ^ 2 / ((1 - κ) * M)

/-- Weight of the square for a first unit of size `x`. -/
def push {F : Type*} [Field F] (N θ ζ a₁ x : F) : F := curb (a₁ * x) * (1 + ζ) * θ ^ 2 / N

lemma curb_mono {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b < 1) : curb a ≤ curb b := by
  have p1 : 0 < 1 - b := by linarith
  have q : a ^ 2 / (4 * (1 - a)) ≤ b ^ 2 / (4 * (1 - b)) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ h0 hab 2) (by linarith) (by linarith)
  rw [curb, curb]; linarith

section two
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Weighted mean square of the averages with the first unit fixed. -/
noncomputable def leftSized (γ : V → ℝ) (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ i, γ (x i) * ((∑ j, k (x i) (y j)) / Fintype.card B) ^ 2) / Fintype.card A

/-- Weighted mean square of the averages with the second unit fixed. -/
noncomputable def rightSized (η : V → ℝ) (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ j, η (y j) * ((∑ i, k (x i) (y j)) / Fintype.card A) ^ 2) / Fintype.card B

/-- Weighted mean square over all pairs. -/
noncomputable def pairSized (η : V → ℝ) (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ i, (∑ j, η (y j) * k (x i) (y j) ^ 2) / Fintype.card B) / Fintype.card A

/-- What the second sample must satisfy. -/
def Calm (k : V → V → ℝ) (η σ : V → ℝ) (b m θ Λ : ℝ) (y : B → V) : Prop :=
  ∃ f, (∀ u, |(∑ j, k u (y j)) / Fintype.card B| ≤ f * σ u) ∧
    θ * f + 2 * b * m * ((∑ j, η (y j) * σ (y j) ^ 2) / Fintype.card B) ≤ Λ

/-- The exponent. -/
noncomputable def sizedGauge (θ : ℝ) (γ η : V → ℝ) (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  θ * pairMean k x y - leftSized γ k x y - rightSized η k x y

variable {μ ν σ : V → ℝ} {k : V → V → ℝ} {b m top θ ζ a₁ a₂ κ s Λ : ℝ}

omit [Fintype V] [DecidableEq A] [DecidableEq B] in
/-- The pointwise step: with `a j` the true mean for the second unit `j`. -/
lemma sized_le [Nonempty A] [Nonempty B] (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top)
    (hT : Fitted m top (Fintype.card A) (Fintype.card B) θ ζ a₁ a₂ κ s Λ) (x : A → V) (y : B → V)
    (a : B → ℝ) {η : V → ℝ} (η0 : ∀ v, 0 ≤ η v) (hs : pairSized η k x y ≤ s) :
    sizedGauge θ (fun u => push (Fintype.card A) θ ζ a₁ (σ u)) η k x y ≤
      (1 + κ) * ((∑ j, η (y j) * a j ^ 2) / Fintype.card B) +
      ∑ i, ((∑ j, (θ - 2 * (η (y j) * a j)) * k (x i) (y j)) / Fintype.card B / Fintype.card A -
        curb (a₁ * σ (x i)) *
          ((∑ j, (θ - 2 * (η (y j) * a j)) * k (x i) (y j)) / Fintype.card B / Fintype.card A) ^ 2) := by
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hM : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card A : ℝ) with hNd
  set M : ℝ := (Fintype.card B : ℝ) with hMd
  set Q := (∑ j, η (y j) * a j ^ 2) / M with hQ
  have Q0 : 0 ≤ Q := div_nonneg (sum_nonneg fun _ _ => mul_nonneg (η0 _) (sq_nonneg _)) hM.le
  let h : A → ℝ := fun i => (∑ j, k (x i) (y j)) / M
  let z : A → ℝ := fun i => (∑ j, η (y j) * a j * k (x i) (y j)) / M
  let r : A → ℝ := fun i => (∑ j, η (y j) * k (x i) (y j) ^ 2) / M
  let c : A → ℝ := fun i => curb (a₁ * σ (x i))
  have t0 : 0 ≤ top := (σ0 (x (Classical.arbitrary A))).trans (σt _)
  have ca : ∀ i, a₁ * σ (x i) ≤ a₁ * top := fun i => mul_le_mul_of_nonneg_left (σt _) hT.a₁_nonneg
  have c0 : ∀ i, 0 ≤ c i := fun i => le_trans (by norm_num)
    (curb_ge (mul_nonneg hT.a₁_nonneg (σ0 _)) ((ca i).trans_lt hT.a₁_lt))
  have ct : ∀ i, c i ≤ curb (a₁ * top) := fun i =>
    curb_mono (mul_nonneg hT.a₁_nonneg (σ0 _)) (ca i) hT.a₁_lt
  have ct0 : 0 ≤ curb (a₁ * top) := (c0 (Classical.arbitrary A)).trans (ct _)
  have ζ0 := hT.ζ_pos
  have e1 : ∀ i, (∑ j, (θ - 2 * (η (y j) * a j)) * k (x i) (y j)) / M = θ * h i - 2 * z i := fun i => by
    simp only [h, z]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun j _ => by ring
  -- the second square
  have e2 : -rightSized η k x y ≤ Q - 2 * ((∑ i, z i) / N) := by
    have p : ∀ j, 2 * (η (y j) * a j * ((∑ i, k (x i) (y j)) / N)) - η (y j) * a j ^ 2 ≤
        η (y j) * ((∑ i, k (x i) (y j)) / N) ^ 2 := fun j => by
      have := mul_nonneg (η0 (y j)) (sq_nonneg (a j - (∑ i, k (x i) (y j)) / N))
      linarith
    have q := sum_le_sum fun j (_ : j ∈ univ) => p j
    rw [sum_sub_distrib, ← mul_sum] at q
    have sw : (∑ i, z i) / N = (∑ j, η (y j) * a j * ((∑ i, k (x i) (y j)) / N)) / M := by
      simp only [z]
      rw [← sum_div, sum_comm, div_div, mul_comm M N, ← div_div]
      congr 1
      rw [sum_div]
      exact sum_congr rfl fun j _ => by rw [← mul_div_assoc, mul_sum]
    rw [sw, rightSized, hQ, ← hNd, ← hMd]
    have := div_le_div_of_nonneg_right q hM.le
    rw [sub_div, mul_div_assoc] at this
    linarith
  -- Cauchy-Schwarz
  have e3 : ∀ i, z i ^ 2 ≤ Q * r i := fun i => by
    have := sum_mul_sq_le_sq_mul_sq univ (fun j => √(η (y j)) * a j) fun j => √(η (y j)) * k (x i) (y j)
    have s1 : ∀ j, √(η (y j)) * a j * (√(η (y j)) * k (x i) (y j)) = η (y j) * a j * k (x i) (y j) :=
      fun j => by
        have := Real.mul_self_sqrt (η0 (y j))
        calc _ = (√(η (y j)) * √(η (y j))) * a j * k (x i) (y j) := by ring
          _ = _ := by rw [this]
    simp only [s1, mul_pow, Real.sq_sqrt (η0 _)] at this
    simp only [z, hQ, r]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right this (by positivity)
  have e4 : (∑ i, z i ^ 2) / N ≤ Q * s := by
    have : (∑ i, r i) / N ≤ s := hs
    calc _ ≤ (∑ i, Q * r i) / N := div_le_div_of_nonneg_right (sum_le_sum fun i _ => e3 i) hN.le
      _ = Q * ((∑ i, r i) / N) := by rw [← mul_sum, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left this Q0
  -- Young
  have e5 : ∀ i, c i * (θ * h i - 2 * z i) ^ 2 ≤
      c i * ((1 + ζ) * θ ^ 2) * h i ^ 2 + 4 * curb (a₁ * top) * (1 + 1 / ζ) * z i ^ 2 := fun i => by
    have : 0 ≤ (ζ * (θ * h i) + 2 * z i) ^ 2 / ζ := by positivity
    have e : (1 + ζ) * θ ^ 2 * h i ^ 2 + 4 * (1 + 1 / ζ) * z i ^ 2 -
        (θ * h i - 2 * z i) ^ 2 = (ζ * (θ * h i) + 2 * z i) ^ 2 / ζ := by
      field_simp; ring
    have f1 := mul_le_mul_of_nonneg_left (show (θ * h i - 2 * z i) ^ 2 ≤
      (1 + ζ) * θ ^ 2 * h i ^ 2 + 4 * (1 + 1 / ζ) * z i ^ 2 by linarith) (c0 i)
    have f2 := mul_le_mul_of_nonneg_right (ct i) (by positivity : 0 ≤ 4 * (1 + 1 / ζ) * z i ^ 2)
    linarith
  have G : sizedGauge θ (fun u => push N θ ζ a₁ (σ u)) η k x y ≤ θ * ((∑ i, h i) / N) -
      (∑ i, c i * ((1 + ζ) * θ ^ 2) * h i ^ 2) / N / N + (Q - 2 * ((∑ i, z i) / N)) := by
    have p1 : pairMean k x y = (∑ i, h i) / N := rfl
    have p2 : leftSized (fun u => push N θ ζ a₁ (σ u)) k x y =
        (∑ i, c i * ((1 + ζ) * θ ^ 2) * h i ^ 2) / N / N := by
      rw [leftSized]; congr 1; rw [sum_div]
      exact sum_congr rfl fun i _ => by simp only [push, c, h]; ring
    rw [sizedGauge, p1, p2]; linarith
  have R : ∑ i, ((θ * h i - 2 * z i) / N - c i * ((θ * h i - 2 * z i) / N) ^ 2) =
      θ * ((∑ i, h i) / N) - 2 * ((∑ i, z i) / N) -
        (∑ i, c i * (θ * h i - 2 * z i) ^ 2) / N / N := by
    rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have : ∑ i, c i * ((θ * h i - 2 * z i) / N) ^ 2 = (∑ i, c i * (θ * h i - 2 * z i) ^ 2) / N / N := by
      rw [sum_div, sum_div]; exact sum_congr rfl fun i _ => by rw [div_pow]; field_simp
    rw [this]; ring
  have Y : (∑ i, c i * (θ * h i - 2 * z i) ^ 2) / N ≤
      (∑ i, c i * ((1 + ζ) * θ ^ 2) * h i ^ 2) / N + 4 * curb (a₁ * top) * (1 + 1 / ζ) * (Q * s) := by
    have := div_le_div_of_nonneg_right (sum_le_sum fun i (_ : i ∈ univ) => e5 i) hN.le
    rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] at this
    have g := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 4 * curb (a₁ * top) * (1 + 1 / ζ))
    linarith
  have L2 : 4 * curb (a₁ * top) * (1 + 1 / ζ) * (Q * s) / N ≤ κ * Q := by
    have e : 4 * curb (a₁ * top) * (1 + 1 / ζ) * (Q * s) / N =
        Q * ((4 * curb (a₁ * top) * (1 + 1 / ζ) * s) / N) := by ring
    rw [e]
    have : (4 * curb (a₁ * top) * (1 + 1 / ζ) * s) / N ≤ κ := by rw [div_le_iff₀ hN]; exact hT.cross
    have := mul_le_mul_of_nonneg_left this Q0
    linarith
  have Y' := div_le_div_of_nonneg_right Y hN.le
  rw [add_div] at Y'
  simp only [e1]
  change _ ≤ (1 + κ) * Q + ∑ i, ((θ * h i - 2 * z i) / N - c i * ((θ * h i - 2 * z i) / N) ^ 2)
  rw [R]
  linarith

/-- The exponential moment, on the event that the second sample is calm and the mean square is at
most `s`. -/
lemma mean_sized [Nonempty A] [Nonempty B] (hμ : IsBlend μ) (hν : IsBlend ν)
    (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top) (hk : ∀ u v, |k u v| ≤ b * (σ u * σ v))
    (hm : ∀ v, |∑ u, μ u * k u v| ≤ m * σ v) (m0 : 0 ≤ m)
    (hT : Fitted m top (Fintype.card A) (Fintype.card B) θ ζ a₁ a₂ κ s Λ) {η : V → ℝ}
    (hη : ∀ v, η v = pull (Fintype.card B : ℝ) θ a₂ κ (σ v)) [DecidablePred (Calm (B := B) k η σ b m θ Λ)] :
    mean (fun _ : B => ν) (fun y => mean (fun _ : A => μ) fun x =>
      if Calm k η σ b m θ Λ y ∧ pairSized η k x y ≤ s then
        Real.exp (sizedGauge θ (fun u => push (Fintype.card A) θ ζ a₁ (σ u)) η k x y) else 0) ≤
        Real.exp (θ * ∑ u, μ u * ∑ v, ν v * k u v) := by
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hM : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hμ' : ∀ _ : A, IsBlend μ := fun _ => hμ
  have hν' : ∀ _ : B, IsBlend ν := fun _ => hν
  have κ1 : 0 < 1 - κ := by linarith [hT.κ_lt]
  have s1 : ∀ v, 0 ≤ a₁ * σ v := fun v => mul_nonneg hT.a₁_nonneg (σ0 v)
  have s2 : ∀ v, 0 ≤ a₂ * σ v := fun v => mul_nonneg hT.a₂_nonneg (σ0 v)
  have t1 : ∀ v, a₁ * σ v < 1 := fun v =>
    (mul_le_mul_of_nonneg_left (σt v) hT.a₁_nonneg).trans_lt hT.a₁_lt
  have t2 : ∀ v, a₂ * σ v < 1 := fun v =>
    (mul_le_mul_of_nonneg_left (σt v) hT.a₂_nonneg).trans_lt hT.a₂_lt
  have η0 : ∀ v, 0 ≤ η v := fun v => by
    rw [hη, pull]
    have : (0:ℝ) ≤ curb (a₂ * σ v) := le_trans (by norm_num) (curb_ge (s2 v) (t2 v))
    positivity
  let a : V → ℝ := fun v => ∑ u, μ u * k u v
  -- first sample
  have step : ∀ y : B → V, mean (fun _ : A => μ) (fun x =>
      if Calm k η σ b m θ Λ y ∧ pairSized η k x y ≤ s then
        Real.exp (sizedGauge θ (fun u => push (Fintype.card A) θ ζ a₁ (σ u)) η k x y) else 0) ≤
        Real.exp (∑ j, (θ * a (y j) / Fintype.card B -
          curb (a₂ * σ (y j)) * (θ * a (y j) / Fintype.card B) ^ 2)) := fun y => by
    by_cases hC : Calm k η σ b m θ Λ y
    swap
    · simp only [hC, false_and, ite_false]
      rw [mean_const hμ']; exact (Real.exp_pos _).le
    simp only [hC, true_and]
    obtain ⟨f, hf, hf'⟩ := hC
    set Q := (∑ j, η (y j) * a (y j) ^ 2) / (Fintype.card B : ℝ) with hQ
    let ξ : V → ℝ := fun u =>
      (∑ j, (θ - 2 * (η (y j) * a (y j))) * k u (y j)) / Fintype.card B / Fintype.card A
    have low : ∀ u, |ξ u| ≤ a₁ * σ u := fun u => by
      have e : (∑ j, (θ - 2 * (η (y j) * a (y j))) * k u (y j)) / Fintype.card B =
          θ * ((∑ j, k u (y j)) / Fintype.card B) -
            2 * ((∑ j, η (y j) * a (y j) * k u (y j)) / Fintype.card B) := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun j _ => by ring
      have g1 : |θ * ((∑ j, k u (y j)) / Fintype.card B)| ≤ θ * (f * σ u) := by
        rw [abs_mul, abs_of_pos hT.θ_pos]; exact mul_le_mul_of_nonneg_left (hf u) hT.θ_pos.le
      have g2 : |(∑ j, η (y j) * a (y j) * k u (y j)) / Fintype.card B| ≤
          b * m * ((∑ j, η (y j) * σ (y j) ^ 2) / Fintype.card B) * σ u := by
        rw [abs_div, abs_of_pos hM]
        have : b * m * ((∑ j, η (y j) * σ (y j) ^ 2) / Fintype.card B) * σ u =
            (∑ j, η (y j) * (m * σ (y j)) * (b * (σ u * σ (y j)))) / Fintype.card B := by
          rw [mul_div_assoc', div_mul_eq_mul_div, mul_sum, sum_mul]
          congr 1; exact sum_congr rfl fun j _ => by ring
        rw [this]
        refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) hM.le
        rw [abs_mul, abs_mul, abs_of_nonneg (η0 _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hm _) (η0 _)) (hk _ _) (abs_nonneg _)
          (mul_nonneg (η0 _) (mul_nonneg m0 (σ0 _)))
      show |_ / _ / _| ≤ _
      rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, e]
      have h2 : |2 * ((∑ j, η (y j) * a (y j) * k u (y j)) / Fintype.card B)| ≤
          2 * (b * m * ((∑ j, η (y j) * σ (y j) ^ 2) / Fintype.card B) * σ u) := by
        rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left g2 two_pos.le
      refine (abs_sub _ _).trans ((add_le_add g1 h2).trans ?_)
      have := mul_le_mul_of_nonneg_right (hf'.trans hT.first) (σ0 u)
      linarith
    have avg : ∑ u, μ u * ξ u =
        (θ * ((∑ j, a (y j)) / Fintype.card B) - 2 * Q) / Fintype.card A := by
      have : ∑ u, μ u * ξ u =
          (∑ j, (θ - 2 * (η (y j) * a (y j))) * a (y j)) / Fintype.card B / Fintype.card A := by
        simp only [ξ, a]
        rw [sum_div, sum_div]
        simp only [sum_div, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring
      rw [this, hQ]
      congr 1
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun j _ => by ring
    calc _ ≤ mean (fun _ : A => μ) (fun x => Real.exp ((1 + κ) * Q) *
            Real.exp (∑ i, (ξ (x i) - curb (a₁ * σ (x i)) * ξ (x i) ^ 2))) := by
          refine mean_mono hμ' fun x => ?_
          rw [← Real.exp_add]
          split_ifs with hs
          · exact Real.exp_le_exp.mpr (sized_le σ0 σt hT x y (fun j => a (y j)) η0 hs)
          · exact (Real.exp_pos _).le
      _ ≤ Real.exp ((1 + κ) * Q) * Real.exp (Fintype.card A * ∑ u, μ u * ξ u) := by
          rw [mean_mul]
          exact mul_le_mul_of_nonneg_left (prod_exp_sized hμ s1 t1 low) (Real.exp_pos _).le
      _ = Real.exp (θ * ((∑ j, a (y j)) / Fintype.card B) - (1 - κ) * Q) := by
          rw [← Real.exp_add, avg, mul_div_cancel₀ _ hN.ne']; congr 1; ring
      _ = _ := by
          congr 1
          rw [sum_sub_distrib, hQ, ← sum_div, ← mul_sum, mul_div_assoc]
          congr 1
          rw [sum_div, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [hη, pull]
          have := κ1.ne'
          field_simp
  -- second sample
  refine (mean_mono hν' step).trans ?_
  have low : ∀ v, |θ * a v / Fintype.card B| ≤ a₂ * σ v := fun v => by
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM, abs_mul, abs_of_pos hT.θ_pos]
    have h1 := mul_le_mul_of_nonneg_left (hm v) hT.θ_pos.le
    have h2 := mul_le_mul_of_nonneg_right hT.second (σ0 v)
    change θ * |a v| ≤ θ * (m * σ v) at h1
    linarith
  refine (prod_exp_sized (A := B) hν s2 t2 low).trans (le_of_eq ?_)
  congr 1
  have : ∑ v, ν v * (θ * a v / Fintype.card B) = θ * (∑ v, ν v * a v) / Fintype.card B := by
    rw [mul_sum, sum_div]; exact sum_congr rfl fun v _ => by ring
  rw [this, mul_div_cancel₀ _ hM.ne']
  congr 1
  simp only [a, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

end two

section tail
variable {I A B V : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A]
  [DecidableEq B] [Fintype V] [DecidableEq V] {p : I → V → ℝ}

/-- **The error of a pair average over units of unequal size.** -/
theorem sized_tail [Nonempty A] [Nonempty B] (hp : ∀ i, IsBlend (p i)) {e : A ⊕ B → I}
    (he : Function.Injective e) {μ ν : V → ℝ} (hμ : ∀ i, p (e (Sum.inl i)) = μ)
    (hν : ∀ j, p (e (Sum.inr j)) = ν) {k : V → V → ℝ} {σ : V → ℝ} {b m top θ ζ a₁ a₂ κ s Λ : ℝ}
    (m0 : 0 ≤ m) (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top)
    (hk : ∀ u v, |k u v| ≤ b * (σ u * σ v)) (hm : ∀ v, |∑ u, μ u * k u v| ≤ m * σ v)
    (hT : Fitted m top (Fintype.card A) (Fintype.card B) θ ζ a₁ a₂ κ s Λ) {η : V → ℝ}
    (hη : ∀ v, η v = pull (Fintype.card B : ℝ) θ a₂ κ (σ v)) (l : ℝ) :
    prob p (fun X => (Calm k η σ b m θ Λ (fun j => X (e (Sum.inr j))) ∧
        pairSized η k (fun i => X (e (Sum.inl i))) (fun j => X (e (Sum.inr j))) ≤ s) ∧
      θ * (∑ u, μ u * ∑ v, ν v * k u v) + l ≤
        sizedGauge θ (fun u => push (Fintype.card A) θ ζ a₁ (σ u)) η k (fun i => X (e (Sum.inl i)))
          fun j => X (e (Sum.inr j))) ≤ Real.exp (-l) := by
  classical
  set W := ∑ u, μ u * ∑ v, ν v * k u v with hW
  have bμ : IsBlend μ := by obtain ⟨i⟩ := ‹Nonempty A›; rw [← hμ i]; exact hp _
  have bν : IsBlend ν := by obtain ⟨j⟩ := ‹Nonempty B›; rw [← hν j]; exact hp _
  let F : (A → V) → (B → V) → ℝ := fun x y =>
    if Calm k η σ b m θ Λ y ∧ pairSized η k x y ≤ s then
      Real.exp (sizedGauge θ (fun u => push (Fintype.card A) θ ζ a₁ (σ u)) η k x y) else 0
  have key : mean p (fun X => F (fun i => X (e (Sum.inl i))) fun j => X (e (Sum.inr j))) ≤
      Real.exp (θ * W) := by
    have h1 := mean_marginal hp he fun X : A ⊕ B → V => F (fun i => X (Sum.inl i)) fun j => X (Sum.inr j)
    rw [h1, mean_sum_type]
    simp only [hμ, hν]
    exact mean_sized bμ bν σ0 σt hk hm m0 hT hη
  calc _ ≤ mean p (fun X => Real.exp (-(θ * W + l)) *
        F (fun i => X (e (Sum.inl i))) fun j => X (e (Sum.inr j))) := by
        refine mean_mono hp fun X => ?_
        split_ifs with h
        · have : F (fun i => X (e (Sum.inl i))) (fun j => X (e (Sum.inr j))) = _ := ite_eq_left h.1
          rw [this, ← Real.exp_add]
          exact Real.one_le_exp (by linarith [h.2])
        · refine mul_nonneg (Real.exp_pos _).le ?_
          simp only [F]; split_ifs
          · exact (Real.exp_pos _).le
          · exact le_rfl
    _ ≤ Real.exp (-(θ * W + l)) * Real.exp (θ * W) := by
        rw [mean_mul]; exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **One sample.** The error of an average of a function bounded by the size of the unit. -/
theorem single_tail [Nonempty A] (hp : ∀ i, IsBlend (p i)) {e : A → I} (he : Function.Injective e)
    {μ : V → ℝ} (hμ : ∀ i, p (e i) = μ) {k σ : V → ℝ} {b top θ a : ℝ} (θ0 : 0 < θ) (a0 : 0 ≤ a)
    (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top) (a1 : a * top < 1) (hk : ∀ u, |k u| ≤ b * σ u)
    (hab : θ * b ≤ a * Fintype.card A) (l : ℝ) :
    prob p (fun X => θ * (∑ u, μ u * k u) + l ≤ θ * ((∑ i, k (X (e i))) / Fintype.card A) -
      curb (a * top) * θ ^ 2 / Fintype.card A * ((∑ i, k (X (e i)) ^ 2) / Fintype.card A)) ≤
        Real.exp (-l) := by
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have bμ : IsBlend μ := by obtain ⟨i⟩ := ‹Nonempty A›; rw [← hμ i]; exact hp _
  set W := ∑ u, μ u * k u with hW
  let ξ : V → ℝ := fun u => θ * k u / Fintype.card A
  have low : ∀ u, |ξ u| ≤ a * σ u := fun u => by
    simp only [ξ]
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, abs_mul, abs_of_pos θ0]
    have h1 := mul_le_mul_of_nonneg_left (hk u) θ0.le
    have h2 := mul_le_mul_of_nonneg_right hab (σ0 u)
    linarith
  have t1 : ∀ v, a * σ v ≤ a * top := fun v => mul_le_mul_of_nonneg_left (σt v) a0
  let F : (A → V) → ℝ := fun x => Real.exp (∑ i, (ξ (x i) - curb (a * σ (x i)) * ξ (x i) ^ 2))
  have key : mean p (fun X => F fun i => X (e i)) ≤ Real.exp (θ * W) := by
    rw [mean_marginal hp he F]
    simp only [hμ]
    refine (prod_exp_sized bμ (fun v => mul_nonneg a0 (σ0 v)) (fun v => (t1 v).trans_lt a1) low).trans
      (le_of_eq ?_)
    congr 1
    have : ∑ v, μ v * ξ v = θ * W / Fintype.card A := by
      rw [hW, mul_sum, sum_div]; exact sum_congr rfl fun v _ => by simp only [ξ]; ring
    rw [this, mul_div_cancel₀ _ hN.ne']
  have le : ∀ x : A → V, θ * ((∑ i, k (x i)) / Fintype.card A) -
      curb (a * top) * θ ^ 2 / Fintype.card A * ((∑ i, k (x i) ^ 2) / Fintype.card A) ≤
        ∑ i, (ξ (x i) - curb (a * σ (x i)) * ξ (x i) ^ 2) := fun x => by
    have e : θ * ((∑ i, k (x i)) / Fintype.card A) -
      curb (a * top) * θ ^ 2 / Fintype.card A * ((∑ i, k (x i) ^ 2) / Fintype.card A) =
        ∑ i, (ξ (x i) - curb (a * top) * ξ (x i) ^ 2) := by
      rw [sum_sub_distrib]
      congr 1
      · rw [sum_div, mul_sum]; exact sum_congr rfl fun i _ => by simp only [ξ]; ring
      · rw [sum_div, mul_sum]; exact sum_congr rfl fun i _ => by simp only [ξ]; field_simp
    rw [e]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (curb_mono (mul_nonneg a0 (σ0 (x i))) (t1 (x i)) a1)
      (sq_nonneg (ξ (x i)))
    linarith
  calc _ ≤ mean p (fun X => Real.exp (-(θ * W + l)) * F fun i => X (e i)) := by
        refine mean_mono hp fun X => ?_
        split_ifs with h
        · simp only [F]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith [le fun i => X (e i)])
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ Real.exp (-(θ * W + l)) * Real.exp (θ * W) := by
        rw [mean_mul]; exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end tail
end BlendAudit
