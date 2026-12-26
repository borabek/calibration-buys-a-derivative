import BlendAudit.LooseDesign
import BlendAudit.DesignBound

/-!
# Sums over units that are drawn in bunches

The bounds of `DesignBound` for loose laws. Every exponent is divided by the size `D` of a bunch, so an error `exp (-l)` becomes `exp (-l / D)`.
-/

open Finset

namespace BlendAudit

section two
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {σ : V → ℝ} {k : V → V → ℝ} {b m top θ ζ a₁ a₂ κ s Λ : ℝ} {μ ν : V → ℝ} {D : ℕ}

/-- The exponential moment for two loose samples, on the event that the second sample is still and the sum of squares is at most `s`. -/
lemma loose_draws (hD : 0 < D) {P : (A → V) → ℝ} {P' : (B → V) → ℝ} (hP : LooseLaw D P μ) (hP' : LooseLaw D P' ν) (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top)
    (hk : ∀ u v, |k u v| ≤ b * (σ u * σ v)) (hm : ∀ v, |∑ u, μ u * k u v| ≤ m * σ v) (m0 : 0 ≤ m)
    (hT : Fitted m top 1 1 θ ζ a₁ a₂ κ s Λ) {η : V → ℝ} (hη : ∀ v, η v = pull 1 θ a₂ κ (σ v))
    [DecidablePred (Still (B := B) k η σ b m θ Λ)] :
    ∑ y, P' y * ∑ x, P x *
      (if Still k η σ b m θ Λ y ∧ ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s then
        Real.exp (drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y / D) else 0) ≤
        Real.exp (θ * (∑ v, ν v * ∑ u, μ u * k u v) / D) := by
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  have κ1 : 0 < 1 - κ := by linarith [hT.κ_lt]
  have s1 : ∀ v, 0 ≤ a₁ * σ v := fun v => mul_nonneg hT.a₁_nonneg (σ0 v)
  have s2 : ∀ v, 0 ≤ a₂ * σ v := fun v => mul_nonneg hT.a₂_nonneg (σ0 v)
  have t1 : ∀ v, a₁ * σ v < 1 := fun v => (mul_le_mul_of_nonneg_left (σt v) hT.a₁_nonneg).trans_lt hT.a₁_lt
  have t2 : ∀ v, a₂ * σ v < 1 := fun v => (mul_le_mul_of_nonneg_left (σt v) hT.a₂_nonneg).trans_lt hT.a₂_lt
  have η0 : ∀ v, 0 ≤ η v := fun v => by
    rw [hη, pull]
    have : (0:ℝ) ≤ curb (a₂ * σ v) := le_trans (by norm_num) (curb_ge (s2 v) (t2 v))
    positivity
  let a : V → ℝ := fun v => ∑ u, μ u * k u v
  have step : ∀ y : B → V, ∑ x, P x *
      (if Still k η σ b m θ Λ y ∧ ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s then
        Real.exp (drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y / D) else 0) ≤
        Real.exp ((∑ j, (θ * a (y j) - curb (a₂ * σ (y j)) * (θ * a (y j)) ^ 2)) / D) := fun y => by
    by_cases hC : Still k η σ b m θ Λ y
    swap
    · simp only [hC, false_and, ite_false, mul_zero, sum_const_zero]
      exact (Real.exp_pos _).le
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
    have avg : ∑ u, μ u * ξ u = θ * ∑ j, a (y j) - 2 * Q := by
      have : ∑ u, μ u * ξ u = ∑ j, (θ - 2 * (η (y j) * a (y j))) * a (y j) := by
        simp only [ξ, a, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring
      rw [this, hQ, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    calc _ ≤ ∑ x, P x * (Real.exp ((1 + κ) * Q / D) *
            Real.exp ((∑ i, (ξ (x i) - curb (a₁ * σ (x i)) * ξ (x i) ^ 2)) / D)) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP.law.1 x)
          rw [← Real.exp_add, ← add_div]
          split_ifs with hs
          · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (draw_le σ0 σt hT x y (fun j => a (y j)) η0 hs) D0.le)
          · exact (Real.exp_pos _).le
      _ ≤ Real.exp ((1 + κ) * Q / D) * Real.exp ((∑ u, μ u * ξ u) / D) := by
          have e : ∀ x, P x * (Real.exp ((1 + κ) * Q / D) * Real.exp ((∑ i, (ξ (x i) - curb (a₁ * σ (x i)) * ξ (x i) ^ 2)) / D)) =
              Real.exp ((1 + κ) * Q / D) * (P x * Real.exp ((∑ i, (ξ (x i) - curb (a₁ * σ (x i)) * ξ (x i) ^ 2)) / D)) := fun x => by ring
          simp only [e]
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hP.exp_le hD s1 t1 low) (Real.exp_pos _).le
      _ = Real.exp ((θ * ∑ j, a (y j) - (1 - κ) * Q) / D) := by
          rw [← Real.exp_add, avg]; congr 1; ring
      _ = _ := by
          congr 2
          rw [sum_sub_distrib, hQ, mul_sum, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [hη, pull]
          have := κ1.ne'
          field_simp
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (step y) (hP'.law.1 y)).trans ?_
  have low : ∀ v, |θ * a v| ≤ a₂ * σ v := fun v => by
    rw [abs_mul, abs_of_pos hT.θ_pos]
    have h1 := mul_le_mul_of_nonneg_left (hm v) hT.θ_pos.le
    have h2 := mul_le_mul_of_nonneg_right hT.second (σ0 v)
    change θ * |a v| ≤ θ * (m * σ v) at h1
    linarith
  refine (hP'.exp_le hD s2 t2 low).trans (le_of_eq ?_)
  congr 2
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by simp only [a]; ring

end two

section tail
variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq T] {A : T → Type*} [∀ t, Fintype (A t)]
  [∀ t, DecidableEq (A t)] {Q : ∀ t, (A t → V) → ℝ} {M : T → V → ℝ} {D : ℕ}

/-- **The error of a double sum over the units of two loose samples.** -/
theorem loose_tail (hD : 0 < D) (hQ : ∀ t, LooseLaw D (Q t) (M t)) {t t' : T} (ht : t' ≠ t) {k : V → V → ℝ} {σ : V → ℝ}
    {b m top θ ζ a₁ a₂ κ s Λ : ℝ} (m0 : 0 ≤ m) (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top)
    (hk : ∀ u v, |k u v| ≤ b * (σ u * σ v)) (hm : ∀ v, |∑ u, M t u * k u v| ≤ m * σ v)
    (hT : Fitted m top 1 1 θ ζ a₁ a₂ κ s Λ) {η : V → ℝ} (hη : ∀ v, η v = pull 1 θ a₂ κ (σ v)) (l : ℝ) :
    chance (joined Q) (fun X => (Still k η σ b m θ Λ (fun j => X ⟨t', j⟩) ∧
        ∑ i, ∑ j, η (X ⟨t', j⟩) * k (X ⟨t, i⟩) (X ⟨t', j⟩) ^ 2 ≤ s) ∧
      θ * (∑ v, M t' v * ∑ u, M t u * k u v) + l ≤
        drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k (fun i => X ⟨t, i⟩) fun j => X ⟨t', j⟩) ≤ Real.exp (-l / D) := by
  classical
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  set W := ∑ v, M t' v * ∑ u, M t u * k u v with hW
  let F : (A t → V) → (A t' → V) → ℝ := fun x y =>
    if Still k η σ b m θ Λ y ∧ ∑ i, ∑ j, η (y j) * k (x i) (y j) ^ 2 ≤ s then
      Real.exp (drawGauge θ (fun u => push 1 θ ζ a₁ (σ u)) η k x y / D) else 0
  have F0 : ∀ x y, 0 ≤ F x y := fun x y => by
    simp only [F]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have key : ∑ X, joined Q X * F (fun i => X ⟨t, i⟩) (fun j => X ⟨t', j⟩) ≤ Real.exp (θ * W / D) := by
    have h1 := joined_sum Q fun Y => F (Y t) (Y t')
    rw [h1, law_two (fun s => (hQ s).law.2) ht F]
    have h2 := loose_draws hD (hQ t) (hQ t') σ0 σt hk hm m0 hT hη
    refine le_trans (le_of_eq ?_) h2
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [F]; ring
  have hJ : IsBlend (joined Q) := joined_blend fun s => (hQ s).law
  calc _ ≤ ∑ X, joined Q X * (Real.exp (-(θ * W + l) / D) * F (fun i => X ⟨t, i⟩) (fun j => X ⟨t', j⟩)) := by
        refine chance_markov hJ.1 (fun X => mul_nonneg (Real.exp_pos _).le (F0 _ _)) fun X h => ?_
        have : F (fun i => X ⟨t, i⟩) (fun j => X ⟨t', j⟩) = _ := ite_eq_left h.1
        rw [this, ← Real.exp_add, ← add_div]
        exact Real.one_le_exp (div_nonneg (by linarith [h.2]) D0.le)
    _ = Real.exp (-(θ * W + l) / D) * ∑ X, joined Q X * F (fun i => X ⟨t, i⟩) (fun j => X ⟨t', j⟩) := by
        exact (sum_congr rfl fun X _ => mul_left_comm _ _ _).trans (mul_sum _ _ _).symm
    _ ≤ Real.exp (-(θ * W + l) / D) * Real.exp (θ * W / D) := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **One loose sample.** The error of a sum of a function bounded by the size of the unit. -/
theorem loose_single (hD : 0 < D) (hQ : ∀ t, LooseLaw D (Q t) (M t)) (t : T) {k σ : V → ℝ} {b top θ a : ℝ} (θ0 : 0 < θ) (a0 : 0 ≤ a)
    (σ0 : ∀ v, 0 ≤ σ v) (σt : ∀ v, σ v ≤ top) (a1 : a * top < 1) (hk : ∀ u, |k u| ≤ b * σ u) (hab : θ * b ≤ a) (l : ℝ) :
    chance (joined Q) (fun X => θ * (∑ u, M t u * k u) + l ≤ θ * ∑ i, k (X ⟨t, i⟩) -
      curb (a * top) * θ ^ 2 * ∑ i, k (X ⟨t, i⟩) ^ 2) ≤ Real.exp (-l / D) := by
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  set W := ∑ u, M t u * k u with hW
  let ξ : V → ℝ := fun u => θ * k u
  have low : ∀ u, |ξ u| ≤ a * σ u := fun u => by
    simp only [ξ]
    rw [abs_mul, abs_of_pos θ0]
    have h1 := mul_le_mul_of_nonneg_left (hk u) θ0.le
    have h2 := mul_le_mul_of_nonneg_right hab (σ0 u)
    linarith
  have t1 : ∀ v, a * σ v ≤ a * top := fun v => mul_le_mul_of_nonneg_left (σt v) a0
  let F : (A t → V) → ℝ := fun x => Real.exp ((∑ i, (ξ (x i) - curb (a * σ (x i)) * ξ (x i) ^ 2)) / D)
  have key : ∑ X, joined Q X * F (fun i => X ⟨t, i⟩) ≤ Real.exp (θ * W / D) := by
    have h1 := joined_sum Q fun Y => F (Y t)
    rw [h1, law_one (fun s => (hQ s).law.2) t F]
    refine ((hQ t).exp_le hD (fun v => mul_nonneg a0 (σ0 v)) (fun v => (t1 v).trans_lt a1) low).trans (le_of_eq ?_)
    congr 2
    simp only [hW, mul_sum, ξ]
    exact sum_congr rfl fun v _ => by ring
  have le : ∀ x : A t → V, θ * ∑ i, k (x i) - curb (a * top) * θ ^ 2 * ∑ i, k (x i) ^ 2 ≤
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
  have hJ : IsBlend (joined Q) := joined_blend fun s => (hQ s).law
  calc _ ≤ ∑ X, joined Q X * (Real.exp (-(θ * W + l) / D) * F fun i => X ⟨t, i⟩) := by
        refine chance_markov hJ.1 (fun X => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun X h => ?_
        simp only [F]
        rw [← Real.exp_add, ← add_div]
        exact Real.one_le_exp (div_nonneg (by linarith [le fun i => X ⟨t, i⟩]) D0.le)
    _ = Real.exp (-(θ * W + l) / D) * ∑ X, joined Q X * F fun i => X ⟨t, i⟩ := by
        exact (sum_congr rfl fun X _ => mul_left_comm _ _ _).trans (mul_sum _ _ _).symm
    _ ≤ Real.exp (-(θ * W + l) / D) * Real.exp (θ * W / D) := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end tail
end BlendAudit
