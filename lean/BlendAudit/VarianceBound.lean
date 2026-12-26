import BlendAudit.Concentration

/-!
# Pair averages: an error bound from the variance

Two independent samples and a bounded pair function. The error of the average over all pairs is
controlled by two observable quantities, the mean squares of the averages with one person fixed.
The range enters only through constants close to one half.
-/

open Finset

namespace BlendAudit

/-! ### One variable -/

/-- The constant `1/2 + a/3 + a^2 / (4 (1 - a))`. -/
def curb {F : Type*} [Field F] (a : F) : F := 1 / 2 + a / 3 + a ^ 2 / (4 * (1 - a))

lemma log_low {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    0 ≤ u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / (4 * (1 - u)) + Real.log (1 - u) := by
  let h : ℝ → ℝ := fun u => u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / (4 * (1 - u)) + Real.log (1 - u)
  have d : ∀ x ∈ Set.Ico (0:ℝ) 1, HasDerivAt h (x ^ 4 / (4 * (1 - x) ^ 2)) x := fun x hx => by
    have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
    have hi : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h4 : (4 * (1 - x)) ≠ 0 := mul_ne_zero (by norm_num) hx1
    have := ((((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 4 x).div (hi.const_mul 4) h4)).add
        (hi.log hx1)
    refine this.congr_deriv ?_
    field_simp
    push_cast
    ring
  have m : MonotoneOn h (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(d x (interior_subset hx)).deriv]; positivity
  have := m ⟨le_rfl, one_pos⟩ ⟨h0, h1⟩ h0
  simpa [h] using this

lemma curb_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : 1 / 2 ≤ curb a := by
  have : 0 < 1 - a := by linarith
  have : 0 ≤ a ^ 2 / (4 * (1 - a)) := by positivity
  rw [curb]; linarith

/-- The inequality behind the bound. -/
lemma exp_curb {a x : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (hx : -a ≤ x) :
    Real.exp (x - curb a * x ^ 2) ≤ 1 + x := by
  have hpos : 0 < 1 + x := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  rcases le_total 0 x with h | h
  · have l := Real.le_log_one_add_of_nonneg h
    have c := mul_le_mul_of_nonneg_right (curb_ge h0 h1) (sq_nonneg x)
    have e : x - 1 / 2 * x ^ 2 ≤ 2 * x / (x + 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg h 3]
    linarith
  · obtain ⟨u, rfl⟩ : ∃ u, x = -u := ⟨-x, by ring⟩
    have u0 : 0 ≤ u := by linarith
    have ua : u ≤ a := by linarith
    have l := log_low u0 (by linarith)
    have p1 : 0 < 1 - a := by linarith
    have p2 : 0 < 1 - u := by linarith
    have c1 : u ^ 3 / 3 ≤ a / 3 * u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ua) (sq_nonneg u)]
    have c2 : u ^ 4 / (4 * (1 - u)) ≤ a ^ 2 / (4 * (1 - a)) * u ^ 2 := by
      have q : u ^ 2 / (4 * (1 - u)) ≤ a ^ 2 / (4 * (1 - a)) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ u0 ua 2) (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right q (sq_nonneg u)
      refine le_trans (le_of_eq ?_) this
      ring
    rw [curb]
    have e : 1 + -u = 1 - u := by ring
    rw [e]
    nlinarith

section one
variable {V : Type*} [Fintype V]

lemma mean_exp_curb {q : V → ℝ} (hq : IsBlend q) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) {ξ : V → ℝ}
    (hξ : ∀ v, -a ≤ ξ v) :
    ∑ v, q v * Real.exp (ξ v - curb a * ξ v ^ 2) ≤ Real.exp (∑ v, q v * ξ v) := by
  calc _ ≤ ∑ v, q v * (1 + ξ v) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (exp_curb h0 h1 (hξ v)) (hq.1 v)
    _ = ∑ v, q v * ξ v + 1 := by simp only [mul_add, mul_one, sum_add_distrib, hq.2]; ring
    _ ≤ _ := Real.add_one_le_exp _

/-- Many independent copies. -/
lemma prod_exp_curb {A : Type*} [Fintype A] [DecidableEq A] {q : V → ℝ} (hq : IsBlend q) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a < 1) {ξ : V → ℝ} (hξ : ∀ v, -a ≤ ξ v) :
    mean (fun _ : A => q) (fun x => Real.exp (∑ i, (ξ (x i) - curb a * ξ (x i) ^ 2))) ≤
      Real.exp (Fintype.card A * ∑ v, q v * ξ v) := by
  simp only [Real.exp_sum]
  rw [mean_prod (fun _ : A => q) fun _ v => Real.exp (ξ v - curb a * ξ v ^ 2), prod_const, card_univ,
    Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun v _ => mul_nonneg (hq.1 v) (Real.exp_pos _).le)
    (mean_exp_curb hq h0 h1 hξ) _

end one

/-! ### Two samples -/

/-- Conditions on the constants. `N` and `M` are the sample sizes, `b` bounds the pair function. -/
structure Tuned {F : Type*} [Field F] [LinearOrder F] (b N M θ ζ a₁ a₂ α β κ s : F) : Prop where
  θ_pos : 0 < θ
  ζ_pos : 0 < ζ
  a₁_nonneg : 0 ≤ a₁
  a₁_lt : a₁ < 1
  a₂_nonneg : 0 ≤ a₂
  a₂_lt : a₂ < 1
  β_nonneg : 0 ≤ β
  first : θ * b + 2 * β * b ^ 2 ≤ a₁ * N
  second : θ * b ≤ a₂ * M
  left : curb a₁ * (1 + ζ) * θ ^ 2 ≤ α * N
  cross : 4 * curb a₁ * β * (1 + 1 / ζ) * s ≤ κ * N
  right : curb a₂ * θ ^ 2 ≤ β * (1 - κ) * M

section two
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Average over all pairs. -/
noncomputable def pairMean (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ i, (∑ j, k (x i) (y j)) / Fintype.card B) / Fintype.card A

/-- Mean square of the averages with the first person fixed. -/
noncomputable def leftSquare (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ i, ((∑ j, k (x i) (y j)) / Fintype.card B) ^ 2) / Fintype.card A

/-- Mean square of the averages with the second person fixed. -/
noncomputable def rightSquare (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ j, ((∑ i, k (x i) (y j)) / Fintype.card A) ^ 2) / Fintype.card B

/-- Mean square over all pairs. -/
noncomputable def pairSquare (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  (∑ i, (∑ j, k (x i) (y j) ^ 2) / Fintype.card B) / Fintype.card A

/-- The exponent. -/
noncomputable def gauge (θ α β : ℝ) (k : V → V → ℝ) (x : A → V) (y : B → V) : ℝ :=
  θ * pairMean k x y - α * leftSquare k x y - β * rightSquare k x y

variable {μ ν : V → ℝ} {k : V → V → ℝ} {b θ ζ a₁ a₂ α β κ s : ℝ}

omit [Fintype V] [DecidableEq A] [DecidableEq B] in
/-- The pointwise step: with `a j` the true mean for the second person `j`. -/
lemma gauge_le [Nonempty A] [Nonempty B]
    (hT : Tuned b (Fintype.card A) (Fintype.card B) θ ζ a₁ a₂ α β κ s) (x : A → V) (y : B → V)
    (a : B → ℝ) (hs : pairSquare k x y ≤ s) :
    gauge θ α β k x y ≤ β * (1 + κ) * ((∑ j, a j ^ 2) / Fintype.card B) +
      ∑ i, ((∑ j, (θ - 2 * β * a j) * k (x i) (y j)) / Fintype.card B / Fintype.card A -
        curb a₁ * ((∑ j, (θ - 2 * β * a j) * k (x i) (y j)) / Fintype.card B / Fintype.card A) ^ 2) := by
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hM : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card A : ℝ) with hNd
  set M : ℝ := (Fintype.card B : ℝ) with hMd
  set Q := (∑ j, a j ^ 2) / M with hQ
  have Q0 : 0 ≤ Q := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hM.le
  let h : A → ℝ := fun i => (∑ j, k (x i) (y j)) / M
  let z : A → ℝ := fun i => (∑ j, a j * k (x i) (y j)) / M
  let r : A → ℝ := fun i => (∑ j, k (x i) (y j) ^ 2) / M
  have c0 : 0 ≤ curb a₁ := le_trans (by norm_num) (curb_ge hT.a₁_nonneg hT.a₁_lt)
  have ζ0 := hT.ζ_pos
  have β0 := hT.β_nonneg
  have e1 : ∀ i, (∑ j, (θ - 2 * β * a j) * k (x i) (y j)) / M = θ * h i - 2 * β * z i := fun i => by
    simp only [h, z]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun j _ => by ring
  -- the second square
  have e2 : -rightSquare k x y ≤ Q - 2 * ((∑ i, z i) / N) := by
    have p : ∀ j, 2 * (a j * ((∑ i, k (x i) (y j)) / N)) - a j ^ 2 ≤ ((∑ i, k (x i) (y j)) / N) ^ 2 :=
      fun j => by nlinarith [sq_nonneg (a j - (∑ i, k (x i) (y j)) / N)]
    have q := sum_le_sum fun j (_ : j ∈ univ) => p j
    rw [sum_sub_distrib, ← mul_sum] at q
    have sw : (∑ i, z i) / N = (∑ j, a j * ((∑ i, k (x i) (y j)) / N)) / M := by
      simp only [z]
      rw [← sum_div, sum_comm, div_div, mul_comm M N, ← div_div]
      congr 1
      rw [sum_div]
      exact sum_congr rfl fun j _ => by rw [← mul_div_assoc, mul_sum]
    rw [sw, rightSquare, hQ, ← hNd, ← hMd]
    have := div_le_div_of_nonneg_right q hM.le
    rw [sub_div, mul_div_assoc] at this
    linarith
  -- Cauchy-Schwarz
  have e3 : ∀ i, z i ^ 2 ≤ Q * r i := fun i => by
    have := sum_mul_sq_le_sq_mul_sq univ a fun j => k (x i) (y j)
    simp only [z, hQ, r]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right this (by positivity)
  have e4 : (∑ i, z i ^ 2) / N ≤ Q * s := by
    have : (∑ i, r i) / N ≤ s := hs
    calc _ ≤ (∑ i, Q * r i) / N := div_le_div_of_nonneg_right (sum_le_sum fun i _ => e3 i) hN.le
      _ = Q * ((∑ i, r i) / N) := by rw [← mul_sum, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left this Q0
  -- Young
  have e5 : ∀ i, (θ * h i - 2 * β * z i) ^ 2 ≤
      (1 + ζ) * θ ^ 2 * h i ^ 2 + 4 * β ^ 2 * (1 + 1 / ζ) * z i ^ 2 := fun i => by
    have : 0 ≤ (ζ * (θ * h i) + 2 * β * z i) ^ 2 / ζ := by positivity
    have e : (1 + ζ) * θ ^ 2 * h i ^ 2 + 4 * β ^ 2 * (1 + 1 / ζ) * z i ^ 2 -
        (θ * h i - 2 * β * z i) ^ 2 = (ζ * (θ * h i) + 2 * β * z i) ^ 2 / ζ := by
      field_simp; ring
    linarith
  have G : gauge θ α β k x y ≤ θ * ((∑ i, h i) / N) - α * ((∑ i, h i ^ 2) / N) +
      β * (Q - 2 * ((∑ i, z i) / N)) := by
    have := mul_le_mul_of_nonneg_left e2 β0
    have p1 : pairMean k x y = (∑ i, h i) / N := rfl
    have p2 : leftSquare k x y = (∑ i, h i ^ 2) / N := rfl
    rw [gauge, p1, p2]; linarith
  have R : ∑ i, ((θ * h i - 2 * β * z i) / N - curb a₁ * ((θ * h i - 2 * β * z i) / N) ^ 2) =
      θ * ((∑ i, h i) / N) - 2 * β * ((∑ i, z i) / N) -
        curb a₁ / N * ((∑ i, (θ * h i - 2 * β * z i) ^ 2) / N) := by
    rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have : ∑ i, curb a₁ * ((θ * h i - 2 * β * z i) / N) ^ 2 =
        curb a₁ / N * ((∑ i, (θ * h i - 2 * β * z i) ^ 2) / N) := by
      rw [sum_div, mul_sum]; exact sum_congr rfl fun i _ => by rw [div_pow]; field_simp
    rw [this]; ring
  have Y : (∑ i, (θ * h i - 2 * β * z i) ^ 2) / N ≤
      (1 + ζ) * θ ^ 2 * ((∑ i, h i ^ 2) / N) + 4 * β ^ 2 * (1 + 1 / ζ) * (Q * s) := by
    have := div_le_div_of_nonneg_right (sum_le_sum fun i (_ : i ∈ univ) => e5 i) hN.le
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc, mul_div_assoc] at this
    have g := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 4 * β ^ 2 * (1 + 1 / ζ))
    linarith
  have h2 : 0 ≤ (∑ i, h i ^ 2) / N := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hN.le
  have L1 : curb a₁ / N * ((1 + ζ) * θ ^ 2 * ((∑ i, h i ^ 2) / N)) ≤ α * ((∑ i, h i ^ 2) / N) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]; linarith [hT.left]
  have L2 : curb a₁ / N * (4 * β ^ 2 * (1 + 1 / ζ) * (Q * s)) ≤ β * κ * Q := by
    have : curb a₁ / N * (4 * β ^ 2 * (1 + 1 / ζ) * (Q * s)) =
        β * Q * ((4 * curb a₁ * β * (1 + 1 / ζ) * s) / N) := by ring
    rw [this]
    have : (4 * curb a₁ * β * (1 + 1 / ζ) * s) / N ≤ κ := by rw [div_le_iff₀ hN]; exact hT.cross
    have := mul_le_mul_of_nonneg_left this (mul_nonneg β0 Q0)
    linarith
  have Y' := mul_le_mul_of_nonneg_left Y (div_nonneg c0 hN.le)
  simp only [e1]
  rw [R]
  rw [mul_add] at Y'
  nlinarith

/-- **Two samples.** The exponential moment, on the event that the mean square is at most `s`. -/
lemma mean_gauge [Nonempty A] [Nonempty B] (hμ : IsBlend μ) (hν : IsBlend ν)
    (hk : ∀ u v, |k u v| ≤ b)
    (hT : Tuned b (Fintype.card A) (Fintype.card B) θ ζ a₁ a₂ α β κ s) :
    mean (fun _ : B => ν) (fun y => mean (fun _ : A => μ) fun x =>
      if pairSquare k x y ≤ s then Real.exp (gauge θ α β k x y) else 0) ≤
        Real.exp (θ * ∑ u, μ u * ∑ v, ν v * k u v) := by
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hM : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hμ' : ∀ _ : A, IsBlend μ := fun _ => hμ
  have hν' : ∀ _ : B, IsBlend ν := fun _ => hν
  have b0 : 0 ≤ b := by
    obtain ⟨u⟩ : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hμ.2
      simp at this
    exact (abs_nonneg _).trans (hk u u)
  -- the mean for a fixed second person
  let a : V → ℝ := fun v => ∑ u, μ u * k u v
  have ab : ∀ v, |a v| ≤ b := fun v => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ u, μ u * b := sum_le_sum fun u _ => by
          rw [abs_mul, abs_of_nonneg (hμ.1 u)]; exact mul_le_mul_of_nonneg_left (hk u v) (hμ.1 u)
      _ = b := by rw [← sum_mul, hμ.2, one_mul]
  -- first sample
  have step : ∀ y : B → V, mean (fun _ : A => μ) (fun x =>
      if pairSquare k x y ≤ s then Real.exp (gauge θ α β k x y) else 0) ≤
        Real.exp (∑ j, (θ * a (y j) / Fintype.card B -
          curb a₂ * (θ * a (y j) / Fintype.card B) ^ 2)) := fun y => by
    set Q := (∑ j, a (y j) ^ 2) / (Fintype.card B : ℝ) with hQ
    have Q0 : 0 ≤ Q := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hM.le
    let ξ : V → ℝ := fun u => (∑ j, (θ - 2 * β * a (y j)) * k u (y j)) / Fintype.card B / Fintype.card A
    have low : ∀ u, -a₁ ≤ ξ u := fun u => by
      have t : ∀ j, -(θ * b + 2 * β * b ^ 2) ≤ (θ - 2 * β * a (y j)) * k u (y j) := fun j => by
        have h1 : |(θ - 2 * β * a (y j)) * k u (y j)| ≤ (θ + 2 * β * b) * b := by
          rw [abs_mul]
          refine mul_le_mul ?_ (hk _ _) (abs_nonneg _) (by nlinarith [hT.θ_pos, hT.β_nonneg])
          have h2 : |2 * β * a (y j)| ≤ 2 * β * b := by
            rw [abs_mul, abs_of_nonneg (by linarith [hT.β_nonneg] : 0 ≤ 2 * β)]
            exact mul_le_mul_of_nonneg_left (ab _) (by linarith [hT.β_nonneg])
          refine (abs_sub _ _).trans ?_
          rw [abs_of_pos hT.θ_pos]; linarith
        have := (abs_le.mp h1).1
        linarith
      have := sum_le_sum fun j (_ : j ∈ (univ : Finset B)) => t j
      rw [sum_const, card_univ, nsmul_eq_mul] at this
      show _ ≤ _ / _ / _
      rw [le_div_iff₀ hN, le_div_iff₀ hM]
      have f := mul_le_mul_of_nonneg_right hT.first hM.le
      linarith
    have avg : ∑ u, μ u * ξ u =
        (θ * ((∑ j, a (y j)) / Fintype.card B) - 2 * β * Q) / Fintype.card A := by
      have : ∑ u, μ u * ξ u = (∑ j, (θ - 2 * β * a (y j)) * a (y j)) / Fintype.card B / Fintype.card A := by
        simp only [ξ, a]
        rw [sum_div, sum_div]
        simp only [sum_div, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring
      rw [this, hQ]
      congr 1
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun j _ => by ring
    calc _ ≤ mean (fun _ : A => μ) (fun x => Real.exp (β * (1 + κ) * Q) *
            Real.exp (∑ i, (ξ (x i) - curb a₁ * ξ (x i) ^ 2))) := by
          refine mean_mono hμ' fun x => ?_
          rw [← Real.exp_add]
          split_ifs with hs
          · exact Real.exp_le_exp.mpr (gauge_le hT x y (fun j => a (y j)) hs)
          · exact (Real.exp_pos _).le
      _ ≤ Real.exp (β * (1 + κ) * Q) * Real.exp (Fintype.card A * ∑ u, μ u * ξ u) := by
          rw [mean_mul]
          exact mul_le_mul_of_nonneg_left (prod_exp_curb hμ hT.a₁_nonneg hT.a₁_lt low) (Real.exp_pos _).le
      _ = Real.exp (θ * ((∑ j, a (y j)) / Fintype.card B) - β * (1 - κ) * Q) := by
          rw [← Real.exp_add, avg, mul_div_cancel₀ _ hN.ne']; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have e : ∑ j, (θ * a (y j) / Fintype.card B - curb a₂ * (θ * a (y j) / Fintype.card B) ^ 2) =
              θ * ((∑ j, a (y j)) / Fintype.card B) - curb a₂ * θ ^ 2 / Fintype.card B * Q := by
            rw [sum_sub_distrib, hQ, ← sum_div, ← mul_sum, mul_div_assoc]
            congr 1
            rw [sum_div, mul_sum]
            exact sum_congr rfl fun j _ => by rw [div_pow]; field_simp
          rw [e]
          have : curb a₂ * θ ^ 2 / Fintype.card B ≤ β * (1 - κ) := by
            rw [div_le_iff₀ hM]; exact hT.right
          have := mul_le_mul_of_nonneg_right this Q0
          linarith
  -- second sample
  refine (mean_mono hν' step).trans ?_
  have low : ∀ v, -a₂ ≤ θ * a v / Fintype.card B := fun v => by
    rw [le_div_iff₀ hM]
    have := mul_le_mul_of_nonneg_left (abs_le.mp (ab v)).1 hT.θ_pos.le
    linarith [hT.second]
  refine (prod_exp_curb (A := B) hν hT.a₂_nonneg hT.a₂_lt low).trans (le_of_eq ?_)
  congr 1
  have : ∑ v, ν v * (θ * a v / Fintype.card B) = θ * (∑ v, ν v * a v) / Fintype.card B := by
    rw [mul_sum, sum_div]; exact sum_congr rfl fun v _ => by ring
  rw [this, mul_div_cancel₀ _ hM.ne']
  congr 1
  simp only [a, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

end two

/-! ### Two samples inside a larger family -/

section marginal
variable {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype V]
  [DecidableEq V] {p : I → V → ℝ}

/-- Only the draws that a function uses matter. -/
lemma mean_marginal (hp : ∀ i, IsBlend (p i)) {e : J → I} (he : Function.Injective e)
    (F : (J → V) → ℝ) : mean p (fun X => F fun j => X (e j)) = mean (fun j => p (e j)) F := by
  have h1 : ∀ X : I → V, F (fun j => X (e j)) =
      ∑ y : J → V, F y * ∏ i, ∏ j, if e j = i then (if X i = y j then (1:ℝ) else 0) else 1 := fun X => by
    rw [Fintype.sum_eq_single fun j => X (e j)]
    · rw [prod_eq_one, mul_one]
      intro i _
      refine prod_eq_one fun j _ => ?_
      by_cases h : e j = i
      · subst h; simp
      · simp [h]
    · intro y hy
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      rw [prod_eq_zero (mem_univ (e j)) (prod_eq_zero (mem_univ j) (by simp [Ne.symm hj])), mul_zero]
  simp only [h1]
  rw [mean_sum]
  simp only [mean_mul]
  rw [mean]
  refine sum_congr rfl fun y _ => ?_
  rw [mean_prod p fun i v => ∏ j, if e j = i then (if v = y j then (1:ℝ) else 0) else 1, mul_comm]
  congr 1
  have h2 : ∀ i, ∑ v, p i v * ∏ j, (if e j = i then (if v = y j then (1:ℝ) else 0) else 1) =
      ∏ j, if e j = i then p i (y j) else 1 := fun i => by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      have o : ∀ j', j' ≠ j → e j' ≠ e j := fun j' h h' => h (he h')
      rw [Fintype.prod_eq_single j fun j' h => ite_eq_right (o j' h), ite_eq_left rfl]
      have : ∀ v, ∏ j', (if e j' = e j then (if v = y j' then (1:ℝ) else 0) else 1) =
          if v = y j then 1 else 0 := fun v => by
        rw [Fintype.prod_eq_single j fun j' h => ite_eq_right (o j' h), ite_eq_left rfl]
      simp [this]
    · push Not at h
      simp [h, (hp i).2]
  simp only [h2]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => by simp

end marginal

section tail
variable {I A B V : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A]
  [DecidableEq B] [Fintype V] [DecidableEq V] {p : I → V → ℝ}

omit [DecidableEq V] in
lemma mean_sum_type (q : A ⊕ B → V → ℝ) (F : (A → V) → (B → V) → ℝ) :
    mean q (fun X => F (fun i => X (Sum.inl i)) fun j => X (Sum.inr j)) =
      mean (fun j => q (Sum.inr j)) fun y => mean (fun i => q (Sum.inl i)) fun x => F x y := by
  simp only [mean, mul_sum]
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B V) _ _ fun X => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_def]
  ring

/-- **The error of a pair average.** Two disjoint sets of people with laws `μ` and `ν` inside a
family of independent draws. -/
theorem variance_tail [Nonempty A] [Nonempty B] (hp : ∀ i, IsBlend (p i)) {e : A ⊕ B → I}
    (he : Function.Injective e) {μ ν : V → ℝ} (hμ : ∀ i, p (e (Sum.inl i)) = μ)
    (hν : ∀ j, p (e (Sum.inr j)) = ν) {k : V → V → ℝ} {b θ ζ a₁ a₂ α β κ s : ℝ}
    (hk : ∀ u v, |k u v| ≤ b)
    (hT : Tuned b (Fintype.card A) (Fintype.card B) θ ζ a₁ a₂ α β κ s) (l : ℝ) :
    prob p (fun X => pairSquare k (fun i => X (e (Sum.inl i))) (fun j => X (e (Sum.inr j))) ≤ s ∧
      θ * (∑ u, μ u * ∑ v, ν v * k u v) + l ≤
        gauge θ α β k (fun i => X (e (Sum.inl i))) fun j => X (e (Sum.inr j))) ≤ Real.exp (-l) := by
  classical
  set W := ∑ u, μ u * ∑ v, ν v * k u v with hW
  have bμ : IsBlend μ := by obtain ⟨i⟩ := ‹Nonempty A›; rw [← hμ i]; exact hp _
  have bν : IsBlend ν := by obtain ⟨j⟩ := ‹Nonempty B›; rw [← hν j]; exact hp _
  let F : (A → V) → (B → V) → ℝ := fun x y =>
    if pairSquare k x y ≤ s then Real.exp (gauge θ α β k x y) else 0
  have key : mean p (fun X => F (fun i => X (e (Sum.inl i))) fun j => X (e (Sum.inr j))) ≤
      Real.exp (θ * W) := by
    have h1 := mean_marginal hp he fun X : A ⊕ B → V => F (fun i => X (Sum.inl i)) fun j => X (Sum.inr j)
    rw [h1, mean_sum_type]
    simp only [hμ, hν]
    exact mean_gauge bμ bν hk hT
  calc _ ≤ mean p (fun X => Real.exp (-(θ * W + l)) *
        F (fun i => X (e (Sum.inl i))) fun j => X (e (Sum.inr j))) := by
        refine mean_mono hp fun X => ?_
        split_ifs with h
        · simp only [F, h.1, ite_true]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith [h.2])
        · refine mul_nonneg (Real.exp_pos _).le ?_
          simp only [F]; split_ifs
          · exact (Real.exp_pos _).le
          · exact le_rfl
    _ ≤ Real.exp (-(θ * W + l)) * Real.exp (θ * W) := by
        rw [mean_mul]; exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end tail
end BlendAudit
