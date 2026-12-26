import BlendAudit.HouseholdBound

/-!
# Sums over units drawn from different laws

As in `HouseholdBound`, with two changes. The draws are independent, but each may have its own law, as in a survey
with strata, unequal rates or several years. And everything is a sum and not a mean, so the numbers of draws do not occur. Units that
contribute nothing can be added or left out.
-/

open Finset

namespace BlendAudit

section one
variable {V : Type*} [Fintype V]

lemma prod_exp_draws {A : Type*} [Fintype A] [DecidableEq A] {q : A → V → ℝ} (hq : ∀ i, IsBlend (q i)) {a : V → ℝ}
    (h0 : ∀ v, 0 ≤ a v) (h1 : ∀ v, a v < 1) {ξ : V → ℝ} (hξ : ∀ v, |ξ v| ≤ a v) :
    mean q (fun x => Real.exp (∑ i, (ξ (x i) - curb (a (x i)) * ξ (x i) ^ 2))) ≤
      Real.exp (∑ i, ∑ v, q i v * ξ v) := by
  simp only [Real.exp_sum]
  rw [mean_prod q fun _ v => Real.exp (ξ v - curb (a v) * ξ v ^ 2)]
  have nn : ∀ i, 0 ≤ ∑ v, q i v * Real.exp (ξ v - curb (a v) * ξ v ^ 2) := fun i =>
    sum_nonneg fun v _ => mul_nonneg ((hq i).1 v) (Real.exp_pos _).le
  gcongr with i
  · exact fun i _ => nn i
  · rw [← Real.exp_sum]; exact mean_exp_sized (hq i) h0 h1 hξ

end one

section two
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- What the second sample must satisfy. -/
def Still (k : V → V → ℝ) (η σ : V → ℝ) (b m θ Λ : ℝ) (y : B → V) : Prop :=
  ∃ f, (∀ u, |∑ j, k u (y j)| ≤ f * σ u) ∧ θ * f + 2 * b * m * ∑ j, η (y j) * σ (y j) ^ 2 ≤ Λ

/-- The exponent. -/
noncomputable def drawGauge (θ : ℝ) (γ η : V → ℝ) (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  θ * ∑ i, ∑ j, k (x i) (y j) - ∑ i, γ (x i) * (∑ j, k (x i) (y j)) ^ 2 - ∑ j, η (y j) * (∑ i, k (x i) (y j)) ^ 2

variable {σ : V → ℝ} {k : V → V → ℝ} {b m top θ ζ a₁ a₂ κ s Λ : ℝ}

omit [Fintype V] [DecidableEq A] [DecidableEq B] in
/-- The pointwise step: with `a j` the true sum for the second unit `j`. -/
lemma draw_le (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top) (hT : Fitted m top 1 1 θ ζ a₁ a₂ κ s Λ) (x : A → V)
    (y : B → V) (a : B → ℝ) {η : V → ℝ} (η0 : ∀ v, 0 ≤ η v) (hs : ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s) :
    drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y ≤ (1 + κ) * ∑ j, η (y j) * a j ^ 2 +
      ∑ i, (∑ j, (θ - 2 * (η (y j) * a j)) * k (x i) (y j) -
        curb (a₁ * σ (x i)) * (∑ j, (θ - 2 * (η (y j) * a j)) * k (x i) (y j)) ^ 2) := by
  set Q := ∑ j, η (y j) * a j ^ 2 with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => mul_nonneg (η0 _) (sq_nonneg _)
  let h : A → ℝ := fun i => ∑ j, k (x i) (y j)
  let z : A → ℝ := fun i => ∑ j, η (y j) * a j * k (x i) (y j)
  let r : A → ℝ := fun i => ∑ j, η (y j) * k (x i) (y j) ^ 2
  let c : A → ℝ := fun i => curb (a₁ * σ (x i))
  have ca : ∀ i, a₁ * σ (x i) ≤ a₁ * top := fun i => mul_le_mul_of_nonneg_left (σt _) hT.a₁_nonneg
  have c0 : ∀ i, 0 ≤ c i := fun i => le_trans (by norm_num)
    (curb_ge (mul_nonneg hT.a₁_nonneg (σ0 _)) ((ca i).trans_lt hT.a₁_lt))
  have ct : ∀ i, c i ≤ curb (a₁ * top) := fun i => curb_mono (mul_nonneg hT.a₁_nonneg (σ0 _)) (ca i) hT.a₁_lt
  have ζ0 := hT.ζ_pos
  have e1 : ∀ i, ∑ j, (θ - 2 * (η (y j) * a j)) * k (x i) (y j) = θ * h i - 2 * z i := fun i => by
    simp only [h, z, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have e2 : -∑ j, η (y j) * (∑ i, k (x i) (y j)) ^ 2 ≤ Q - 2 * ∑ i, z i := by
    have p : ∀ j, 2 * (η (y j) * a j * ∑ i, k (x i) (y j)) - η (y j) * a j ^ 2 ≤
        η (y j) * (∑ i, k (x i) (y j)) ^ 2 := fun j => by
      have := mul_nonneg (η0 (y j)) (sq_nonneg (a j - ∑ i, k (x i) (y j)))
      linarith
    have q := sum_le_sum fun j (_ : j ∈ univ) => p j
    rw [sum_sub_distrib, ← mul_sum] at q
    have sw : ∑ i, z i = ∑ j, η (y j) * a j * ∑ i, k (x i) (y j) := by
      simp only [z, mul_sum]; rw [sum_comm]
    rw [sw]; linarith
  have e3 : ∀ i, z i ^ 2 ≤ Q * r i := fun i => by
    have := sum_mul_sq_le_sq_mul_sq univ (fun j => √(η (y j)) * a j) fun j => √(η (y j)) * k (x i) (y j)
    have s1 : ∀ j, √(η (y j)) * a j * (√(η (y j)) * k (x i) (y j)) = η (y j) * a j * k (x i) (y j) :=
      fun j => by
        have := Real.mul_self_sqrt (η0 (y j))
        calc _ = (√(η (y j)) * √(η (y j))) * a j * k (x i) (y j) := by ring
          _ = _ := by rw [this]
    simp only [s1, mul_pow, Real.sq_sqrt (η0 _)] at this
    exact this
  have e4 : ∑ i, z i ^ 2 ≤ Q * s :=
    calc _ ≤ ∑ i, Q * r i := sum_le_sum fun i _ => e3 i
      _ = Q * ∑ i, r i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs Q0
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
  have sumZ : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have L2 : 4 * curb (a₁ * top) * (1 + 1 / ζ) * ∑ i, z i ^ 2 ≤ κ * Q := by
    rcases isEmpty_or_nonempty A with hA | ⟨⟨i⟩⟩
    · have : ∑ i, z i ^ 2 = 0 := by simp
      have k0 : 0 ≤ κ ∨ Q = 0 := by
        by_contra hh; push Not at hh
        have c1 := hT.cross
        have ss : 0 ≤ s := le_trans (by simp) hs
        rcases lt_or_ge (curb (a₁ * top)) 0 with hc | hc
        · have t0 : 0 ≤ a₁ * top ∨ a₁ * top < 0 := le_or_gt _ _
          rcases t0 with t0 | t0
          · exact absurd (curb_ge t0 hT.a₁_lt) (by linarith)
          · rcases isEmpty_or_nonempty B with hB | ⟨⟨j⟩⟩
            · exact hh.2 (by simp [hQ])
            · have := mul_nonneg hT.a₁_nonneg ((σ0 (y j)).trans (σt (y j))); linarith
        · have : 0 ≤ 4 * curb (a₁ * top) * (1 + 1 / ζ) * s := by positivity
          linarith [hh.1]
      rw [this, mul_zero]
      rcases k0 with h | h
      · exact mul_nonneg h Q0
      · rw [h, mul_zero]
    · have g0 : 0 ≤ curb (a₁ * top) := (c0 i).trans (ct i)
      have g := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 4 * curb (a₁ * top) * (1 + 1 / ζ))
      have := mul_le_mul_of_nonneg_left hT.cross Q0
      linarith
  have Y := sum_le_sum fun i (_ : i ∈ univ) => e5 i
  rw [sum_add_distrib, ← mul_sum] at Y
  have p2 : ∑ i, push 1 θ ζ a₁ (σ (x i)) * (∑ j, k (x i) (y j)) ^ 2 = ∑ i, c i * ((1 + ζ) * θ ^ 2) * h i ^ 2 :=
    sum_congr rfl fun i _ => by simp only [push, c, h]; ring
  have R : ∑ i, ((θ * h i - 2 * z i) - c i * (θ * h i - 2 * z i) ^ 2) =
      θ * ∑ i, h i - 2 * ∑ i, z i - ∑ i, c i * (θ * h i - 2 * z i) ^ 2 := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp only [e1]
  change _ ≤ (1 + κ) * Q + ∑ i, ((θ * h i - 2 * z i) - c i * (θ * h i - 2 * z i) ^ 2)
  rw [R, drawGauge, p2]
  change θ * ∑ i, h i - _ - _ ≤ _
  linarith

variable {μ : A → V → ℝ} {ν : B → V → ℝ}

/-- The exponential moment, on the event that the second sample is still and the sum of squares is at most `s`. -/
lemma mean_draws (hμ : ∀ i, IsBlend (μ i)) (hν : ∀ j, IsBlend (ν j)) (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top)
    (hk : ∀ u v, |k u v| ≤ b * (σ u * σ v)) (hm : ∀ v, |∑ i, ∑ u, μ i u * k u v| ≤ m * σ v) (m0 : 0 ≤ m)
    (hT : Fitted m top 1 1 θ ζ a₁ a₂ κ s Λ) {η : V → ℝ} (hη : ∀ v, η v = pull 1 θ a₂ κ (σ v))
    [DecidablePred (Still (B := B) k η σ b m θ Λ)] :
    mean ν (fun y => mean μ fun x =>
      if Still k η σ b m θ Λ y ∧ ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s then
        Real.exp (drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y) else 0) ≤
        Real.exp (θ * ∑ j, ∑ v, ν j v * ∑ i, ∑ u, μ i u * k u v) := by
  have κ1 : 0 < 1 - κ := by linarith [hT.κ_lt]
  have s1 : ∀ v, 0 ≤ a₁ * σ v := fun v => mul_nonneg hT.a₁_nonneg (σ0 v)
  have s2 : ∀ v, 0 ≤ a₂ * σ v := fun v => mul_nonneg hT.a₂_nonneg (σ0 v)
  have t1 : ∀ v, a₁ * σ v < 1 := fun v => (mul_le_mul_of_nonneg_left (σt v) hT.a₁_nonneg).trans_lt hT.a₁_lt
  have t2 : ∀ v, a₂ * σ v < 1 := fun v => (mul_le_mul_of_nonneg_left (σt v) hT.a₂_nonneg).trans_lt hT.a₂_lt
  have η0 : ∀ v, 0 ≤ η v := fun v => by
    rw [hη, pull]
    have : (0:ℝ) ≤ curb (a₂ * σ v) := le_trans (by norm_num) (curb_ge (s2 v) (t2 v))
    positivity
  let a : V → ℝ := fun v => ∑ i, ∑ u, μ i u * k u v
  have step : ∀ y : B → V, mean μ (fun x =>
      if Still k η σ b m θ Λ y ∧ ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s then
        Real.exp (drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y) else 0) ≤
        Real.exp (∑ j, (θ * a (y j) - curb (a₂ * σ (y j)) * (θ * a (y j)) ^ 2)) := fun y => by
    by_cases hC : Still k η σ b m θ Λ y
    swap
    · simp only [hC, false_and, ite_false]
      rw [mean_const hμ]; exact (Real.exp_pos _).le
    simp only [hC, true_and]
    obtain ⟨f, hf, hf'⟩ := hC
    set Q := ∑ j, η (y j) * a (y j) ^ 2 with hQ
    let ξ : V → ℝ := fun u => ∑ j, (θ - 2 * (η (y j) * a (y j))) * k u (y j)
    have low : ∀ u, |ξ u| ≤ a₁ * σ u := fun u => by
      have e : ξ u = θ * ∑ j, k u (y j) - 2 * ∑ j, η (y j) * a (y j) * k u (y j) := by
        simp only [ξ, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      have g1 : |θ * ∑ j, k u (y j)| ≤ θ * (f * σ u) := by
        rw [abs_mul, abs_of_pos hT.θ_pos]; exact mul_le_mul_of_nonneg_left (hf u) hT.θ_pos.le
      have g2 : |∑ j, η (y j) * a (y j) * k u (y j)| ≤ b * m * (∑ j, η (y j) * σ (y j) ^ 2) * σ u := by
        have : b * m * (∑ j, η (y j) * σ (y j) ^ 2) * σ u =
            ∑ j, η (y j) * (m * σ (y j)) * (b * (σ u * σ (y j))) := by
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun j _ => by ring
        rw [this]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (η0 _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hm _) (η0 _)) (hk _ _) (abs_nonneg _)
          (mul_nonneg (η0 _) (mul_nonneg m0 (σ0 _)))
      rw [e]
      have h2 : |2 * ∑ j, η (y j) * a (y j) * k u (y j)| ≤
          2 * (b * m * (∑ j, η (y j) * σ (y j) ^ 2) * σ u) := by
        rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left g2 two_pos.le
      refine (abs_sub _ _).trans ((add_le_add g1 h2).trans ?_)
      have := mul_le_mul_of_nonneg_right (hf'.trans hT.first) (σ0 u)
      linarith
    have avg : ∑ i, ∑ u, μ i u * ξ u = θ * ∑ j, a (y j) - 2 * Q := by
      have : ∑ i, ∑ u, μ i u * ξ u = ∑ j, (θ - 2 * (η (y j) * a (y j))) * a (y j) := by
        simp only [ξ, a, mul_sum]
        rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
        calc _ = ∑ u, ∑ j, ∑ i, μ i u * ((θ - 2 * (η (y j) * ∑ i, ∑ u, μ i u * k u (y j))) * k u (y j)) := by
              refine sum_congr rfl fun u _ => ?_
              rw [sum_comm]; simp only [mul_sum]
          _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun j _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
              simp only [← mul_sum]; ring
      rw [this, hQ, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    calc _ ≤ mean μ (fun x => Real.exp ((1 + κ) * Q) *
            Real.exp (∑ i, (ξ (x i) - curb (a₁ * σ (x i)) * ξ (x i) ^ 2))) := by
          refine mean_mono hμ fun x => ?_
          rw [← Real.exp_add]
          split_ifs with hs
          · exact Real.exp_le_exp.mpr (draw_le σ0 σt hT x y (fun j => a (y j)) η0 hs)
          · exact (Real.exp_pos _).le
      _ ≤ Real.exp ((1 + κ) * Q) * Real.exp (∑ i, ∑ u, μ i u * ξ u) := by
          rw [mean_mul]
          exact mul_le_mul_of_nonneg_left (prod_exp_draws hμ s1 t1 low) (Real.exp_pos _).le
      _ = Real.exp (θ * ∑ j, a (y j) - (1 - κ) * Q) := by
          rw [← Real.exp_add, avg]; congr 1; ring
      _ = _ := by
          congr 1
          rw [sum_sub_distrib, hQ, mul_sum, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [hη, pull]
          have := κ1.ne'
          field_simp
  refine (mean_mono hν step).trans ?_
  have low : ∀ v, |θ * a v| ≤ a₂ * σ v := fun v => by
    rw [abs_mul, abs_of_pos hT.θ_pos]
    have h1 := mul_le_mul_of_nonneg_left (hm v) hT.θ_pos.le
    have h2 := mul_le_mul_of_nonneg_right hT.second (σ0 v)
    change θ * |a v| ≤ θ * (m * σ v) at h1
    linarith
  refine (prod_exp_draws hν s2 t2 low).trans (le_of_eq ?_)
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by simp only [a]; ring

end two

section tail
variable {I A B V : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A]
  [DecidableEq B] [Fintype V] [DecidableEq V] {p : I → V → ℝ}

/-- **The error of a double sum over units from different laws.** -/
theorem draws_tail (hp : ∀ i, IsBlend (p i)) {e : A ⊕ B → I} (he : Function.Injective e) {k : V → V → ℝ} {σ : V → ℝ}
    {b m top θ ζ a₁ a₂ κ s Λ : ℝ} (m0 : 0 ≤ m) (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top)
    (hk : ∀ u v, |k u v| ≤ b * (σ u * σ v)) (hm : ∀ v, |∑ i, ∑ u, p (e (Sum.inl i)) u * k u v| ≤ m * σ v)
    (hT : Fitted m top 1 1 θ ζ a₁ a₂ κ s Λ) {η : V → ℝ} (hη : ∀ v, η v = pull 1 θ a₂ κ (σ v)) (l : ℝ) :
    prob p (fun X => (Still k η σ b m θ Λ (fun j => X (e (Sum.inr j))) ∧
        ∑ i, ∑ j, η (X (e (Sum.inr j))) * k (X (e (Sum.inl i))) (X (e (Sum.inr j))) ^ 2 ≤ s) ∧
      θ * (∑ j, ∑ v, p (e (Sum.inr j)) v * ∑ i, ∑ u, p (e (Sum.inl i)) u * k u v) + l ≤
        drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k (fun i => X (e (Sum.inl i)))
          fun j => X (e (Sum.inr j))) ≤ Real.exp (-l) := by
  classical
  set W := ∑ j, ∑ v, p (e (Sum.inr j)) v * ∑ i, ∑ u, p (e (Sum.inl i)) u * k u v with hW
  let F : (A → V) → (B → V) → ℝ := fun x y =>
    if Still k η σ b m θ Λ y ∧ ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s then
      Real.exp (drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y) else 0
  have key : mean p (fun X => F (fun i => X (e (Sum.inl i))) fun j => X (e (Sum.inr j))) ≤ Real.exp (θ * W) := by
    have h1 := mean_marginal hp he fun X : A ⊕ B → V => F (fun i => X (Sum.inl i)) fun j => X (Sum.inr j)
    rw [h1, mean_sum_type]
    exact mean_draws (fun i => hp _) (fun j => hp _) σ0 σt hk hm m0 hT hη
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

/-- **One sample.** The error of a sum of a function bounded by the size of the unit. -/
theorem draws_single (hp : ∀ i, IsBlend (p i)) {e : A → I} (he : Function.Injective e) {k σ : V → ℝ}
    {b top θ a : ℝ} (θ0 : 0 < θ) (a0 : 0 ≤ a) (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top) (a1 : a * top < 1)
    (hk : ∀ u, |k u| ≤ b * σ u) (hab : θ * b ≤ a) (l : ℝ) :
    prob p (fun X => θ * (∑ i, ∑ u, p (e i) u * k u) + l ≤ θ * ∑ i, k (X (e i)) -
      curb (a * top) * θ ^ 2 * ∑ i, k (X (e i)) ^ 2) ≤ Real.exp (-l) := by
  set W := ∑ i, ∑ u, p (e i) u * k u with hW
  let ξ : V → ℝ := fun u => θ * k u
  have low : ∀ u, |ξ u| ≤ a * σ u := fun u => by
    simp only [ξ]
    rw [abs_mul, abs_of_pos θ0]
    have h1 := mul_le_mul_of_nonneg_left (hk u) θ0.le
    have h2 := mul_le_mul_of_nonneg_right hab (σ0 u)
    linarith
  have t1 : ∀ v, a * σ v ≤ a * top := fun v => mul_le_mul_of_nonneg_left (σt v) a0
  let F : (A → V) → ℝ := fun x => Real.exp (∑ i, (ξ (x i) - curb (a * σ (x i)) * ξ (x i) ^ 2))
  have key : mean p (fun X => F fun i => X (e i)) ≤ Real.exp (θ * W) := by
    rw [mean_marginal hp he F]
    refine (prod_exp_draws (fun i => hp _) (fun v => mul_nonneg a0 (σ0 v)) (fun v => (t1 v).trans_lt a1) low).trans
      (le_of_eq ?_)
    congr 1
    simp only [hW, mul_sum, ξ]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
  have le : ∀ x : A → V, θ * ∑ i, k (x i) - curb (a * top) * θ ^ 2 * ∑ i, k (x i) ^ 2 ≤
        ∑ i, (ξ (x i) - curb (a * σ (x i)) * ξ (x i) ^ 2) := fun x => by
    have e : θ * ∑ i, k (x i) - curb (a * top) * θ ^ 2 * ∑ i, k (x i) ^ 2 =
        ∑ i, (ξ (x i) - curb (a * top) * ξ (x i) ^ 2) := by
      rw [sum_sub_distrib, mul_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by simp only [ξ]; ring
    rw [e]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (curb_mono (mul_nonneg a0 (σ0 (x i))) (t1 (x i)) a1) (sq_nonneg (ξ (x i)))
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
