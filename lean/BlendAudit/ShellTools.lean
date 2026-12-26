import BlendAudit.PowerLaw

/-!
# Tools for matching on dyadic shells

Potential and energy of a signed measure for the power kernels: a bound by moments, the limit `γ → 0`, and a triangle inequality for the energy.
-/

open Finset MeasureTheory Filter Topology

namespace BlendAudit

variable {S : Type*} [Fintype S] {γ : ℝ}

/-- The potential of `ν` is at most `K` and its energy at most `E`. -/
def Small (γ : ℝ) (x ν : S → ℝ) (K E : ℝ) : Prop :=
  (∀ r, |∑ s, ν s * signPower γ (r - x s)| ≤ K) ∧ |∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + γ)| ≤ E

/-- **The case `γ = 0` is a limit.** -/
lemma small_limit {x ν : S → ℝ} {K E : ℝ → ℝ} (h : ∀ γ, 0 < γ → γ < 1 → Small γ x ν (K γ) (E γ)) (cK : ContinuousAt K 0) (cE : ContinuousAt E 0) (h0 : 0 ≤ γ) (h1 : γ < 1) : Small γ x ν (K γ) (E γ) := by
  rcases h0.eq_or_lt with e | e
  · subst e
    have ev : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g ∧ g < 1 := Ioo_mem_nhdsGT zero_lt_one
    have sg : ∀ t : ℝ, Tendsto (fun g => signPower g t) (𝓝[>] 0) (𝓝 (signPower 0 t)) := fun t => by
      rcases lt_trichotomy t 0 with c | c | c
      · simp only [signPower_of_neg c]
        exact ((Real.continuousAt_const_rpow (neg_pos.2 c).ne').neg).tendsto.mono_left nhdsWithin_le_nhds
      · simp only [c, signPower_zero]; exact tendsto_const_nhds
      · simp only [signPower_pos c]
        exact (Real.continuousAt_const_rpow c.ne').tendsto.mono_left nhdsWithin_le_nhds
    have pw : ∀ t : ℝ, Tendsto (fun g : ℝ => |t| ^ (1 + g)) (𝓝[>] 0) (𝓝 (|t| ^ (1 + (0:ℝ)))) := fun t => by
      have a : ContinuousAt (fun g : ℝ => 1 + g) 0 := by fun_prop
      have b : ContinuousAt (fun g : ℝ => |t| ^ (1 + g)) 0 := ContinuousAt.comp (g := fun y : ℝ => |t| ^ y) (Real.continuousAt_const_rpow' (by norm_num)) a
      exact b.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨fun r => ?_, ?_⟩
    · have a : Tendsto (fun g => |∑ s, ν s * signPower g (r - x s)|) (𝓝[>] 0) (𝓝 |∑ s, ν s * signPower 0 (r - x s)|) := (tendsto_finsetSum _ fun s _ => (sg _).const_mul _).abs
      exact le_of_tendsto_of_tendsto a (cK.tendsto.mono_left nhdsWithin_le_nhds) (ev.mono fun g hg => (h g hg.1 hg.2).1 r)
    · have a : Tendsto (fun g : ℝ => |∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + g)|) (𝓝[>] 0) (𝓝 |∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + (0:ℝ))|) :=
        (tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (pw _).const_mul _).abs
      exact le_of_tendsto_of_tendsto a (cE.tendsto.mono_left nhdsWithin_le_nhds) (ev.mono fun g hg => (h g hg.1 hg.2).2)
  · exact h γ e h1

/-- Hölder bound for `signPower`. -/
lemma signPower_holder (h0 : 0 < γ) (h1 : γ < 1) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : |signPower γ (r - x) - signPower γ r| ≤ 2 * x ^ γ := by
  have m := signPower_mono h0.le (by linarith : r - x ≤ r)
  have sub : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a + b) ^ γ ≤ a ^ γ + b ^ γ := fun a b => Real.rpow_add_le_add_rpow a b h0.le h1.le
  have x0 : 0 ≤ x ^ γ := Real.rpow_nonneg hx _
  rw [abs_of_nonpos (by linarith)]
  rcases le_total 0 (r - x) with a | a
  · rw [signPower_of_nonneg h0 a, signPower_of_nonneg h0 (by linarith : 0 ≤ r)]
    have := sub a hx; rw [sub_add_cancel] at this; linarith
  · have e : signPower γ (r - x) = -(x - r) ^ γ := by rw [show r - x = -(x - r) by ring, signPower_neg, signPower_of_nonneg h0 (by linarith)]
    rw [e]
    rcases le_total 0 r with b | b
    · rw [signPower_of_nonneg h0 b]
      have a1 := Real.rpow_le_rpow b (by linarith : r ≤ x) h0.le
      have a2 := Real.rpow_le_rpow (by linarith : 0 ≤ x - r) (by linarith : x - r ≤ x) h0.le
      linarith
    · have e' : signPower γ r = -(-r) ^ γ := by rw [show r = -(-r) by ring, signPower_neg, signPower_of_nonneg h0 (by linarith), neg_neg]
      rw [e']
      have := sub hx (by linarith : 0 ≤ -r)
      rw [show x + -r = x - r by ring] at this; linarith

/-- **Bounds by moments.** -/
lemma moment_small (h0 : 0 < γ) (h1 : γ < 1) {x ν : S → ℝ} (hx : ∀ s, 0 ≤ x s) (zero : ∑ s, ν s = 0) {P H : ℝ} (mean : ∑ s, |ν s| * x s ≤ 2 * P) (pow : ∑ s, |ν s| * x s ^ γ ≤ H) :
    Small γ x ν (2 * H) (8 * P * H) := by
  have H0 : 0 ≤ H := (sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hx s) _)).trans pow
  have pot : ∀ r, |∑ s, ν s * signPower γ (r - x s)| ≤ 2 * H := fun r => by
    have e : ∑ s, ν s * signPower γ (r - x s) = ∑ s, ν s * (signPower γ (r - x s) - signPower γ r) := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, zero]; ring
    rw [e]
    calc _ ≤ ∑ s, 2 * (|ν s| * x s ^ γ) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
          rw [abs_mul]; have := mul_le_mul_of_nonneg_left (signPower_holder h0 h1 r (hx s)) (abs_nonneg (ν s)); linarith)
      _ ≤ _ := by rw [← mul_sum]; linarith
  refine ⟨pot, ?_⟩
  let u : ℝ → ℝ := fun r => ∑ t, ν t * |r - x t| ^ (1 + γ)
  have d : ∀ r, HasDerivAt u (∑ t, ν t * ((1 + γ) * signPower γ (r - x t))) r := fun r => by
    refine HasDerivAt.fun_sum fun t _ => HasDerivAt.const_mul _ ?_
    simpa using (deriv_power h0 (r - x t)).comp_sub_const r (x t)
  have lip : ∀ r, 0 ≤ r → |u r - u 0| ≤ 4 * H * r := fun r r0 => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 4 * H) (fun z _ => (d z).hasDerivWithinAt) (fun z _ => ?_) convex_univ (Set.mem_univ (0:ℝ)) (Set.mem_univ r)
    · rwa [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg r0] at this
    · have e : ∑ t, ν t * ((1 + γ) * signPower γ (z - x t)) = (1 + γ) * ∑ t, ν t * signPower γ (z - x t) := by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 + γ)]
      nlinarith [pot z, abs_nonneg (∑ t, ν t * signPower γ (z - x t))]
  have e : ∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + γ) = ∑ s, ν s * (u (x s) - u 0) := by
    have a : ∑ s, ν s * (u (x s) - u 0) = ∑ s, ν s * u (x s) := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, zero]; ring
    rw [a]; exact sum_congr rfl fun s _ => by simp only [u, mul_sum]; exact sum_congr rfl fun t _ => by ring
  rw [e]
  calc _ ≤ ∑ s, 4 * H * (|ν s| * x s) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
        rw [abs_mul]; have := mul_le_mul_of_nonneg_left (lip _ (hx s)) (abs_nonneg (ν s)); linarith)
    _ ≤ _ := by rw [← mul_sum]; nlinarith

/-- **The tail.** -/
lemma tail_small (h0 : 0 ≤ γ) (h1 : γ < 1) {x ν : S → ℝ} (hx : ∀ s, 0 ≤ x s) (zero : ∑ s, ν s = 0) {P T : ℝ} (T0 : 0 < T) (mean : ∑ s, |ν s| * x s ≤ 2 * P) (far : ∀ s, ν s ≠ 0 → T ≤ x s) :
    Small γ x ν (4 * P * T ^ (γ - 1)) (16 * P ^ 2 * T ^ (γ - 1)) := by
  have c : ContinuousAt (fun g : ℝ => T ^ (g - 1)) 0 := ContinuousAt.comp (g := fun y : ℝ => T ^ y) (Real.continuousAt_const_rpow T0.ne') (by fun_prop)
  refine small_limit (K := fun g => 4 * P * T ^ (g - 1)) (E := fun g => 16 * P ^ 2 * T ^ (g - 1)) (fun g g0 g1 => ?_) (c.const_mul _) (c.const_mul _) h0 h1
  have m := moment_small g0 g1 hx zero (H := 2 * P * T ^ (g - 1)) mean ?_
  · exact ⟨fun r => (m.1 r).trans (le_of_eq (by ring)), m.2.trans (le_of_eq (by ring))⟩
  · calc _ ≤ ∑ s, |ν s| * x s * T ^ (g - 1) := sum_le_sum fun s _ => by
          by_cases z : ν s = 0
          · simp [z]
          have t := far s z
          have p : 0 < x s := T0.trans_le t
          have : x s ^ g = x s * x s ^ (g - 1) := by rw [Real.rpow_sub_one p.ne']; field_simp
          rw [this, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos T0 t (by linarith)) p.le) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right mean (Real.rpow_nonneg T0.le _)

/-- **Only the mean is known.** -/
lemma mean_small (h0 : 0 ≤ γ) (h1 : γ < 1) {x ν : S → ℝ} (hx : ∀ s, 0 ≤ x s) (zero : ∑ s, ν s = 0) {P : ℝ} (P0 : 0 < P) (mean : ∑ s, |ν s| * x s ≤ 2 * P) (mass : ∑ s, |ν s| ≤ 2) :
    Small γ x ν (8 * P ^ γ) (32 * P ^ (1 + γ)) := by
  have c : ContinuousAt (fun g : ℝ => P ^ g) 0 := Real.continuousAt_const_rpow P0.ne'
  have c' : ContinuousAt (fun g : ℝ => P ^ (1 + g)) 0 := ContinuousAt.comp (g := fun y : ℝ => P ^ y) (Real.continuousAt_const_rpow P0.ne') (by fun_prop)
  refine small_limit (K := fun g => 8 * P ^ g) (E := fun g => 32 * P ^ (1 + g)) (fun g g0 g1 => ?_) (c.const_mul _) (c'.const_mul _) h0 h1
  have m := moment_small g0 g1 hx zero (H := 4 * P ^ g) mean ?_
  · exact ⟨fun r => (m.1 r).trans (le_of_eq (by ring)), m.2.trans (le_of_eq (by rw [Real.rpow_add P0, Real.rpow_one]; ring))⟩
  · have pg : 0 ≤ P ^ g := (Real.rpow_pos_of_pos P0 g).le
    calc _ ≤ ∑ s, (|ν s| * P ^ g + |ν s| * x s * (P ^ g / P)) := sum_le_sum fun s _ => by
          have : x s ^ g ≤ P ^ g + x s * (P ^ g / P) := by
            have q : 0 ≤ x s * (P ^ g / P) := mul_nonneg (hx s) (by positivity)
            rcases le_total (x s) P with a | a
            · linarith [Real.rpow_le_rpow (hx s) a g0.le]
            · have p : 0 < x s := P0.trans_le a
              have e1 : x s ^ g = x s * x s ^ (g - 1) := by rw [Real.rpow_sub_one p.ne']; field_simp
              have e2 : P ^ g / P = P ^ (g - 1) := (Real.rpow_sub_one P0.ne' g).symm
              rw [e1, e2]
              have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos P0 a (by linarith : g - 1 ≤ 0)) p.le
              linarith
          have := mul_le_mul_of_nonneg_left this (abs_nonneg (ν s)); linarith
      _ ≤ 2 * P ^ g + 2 * P * (P ^ g / P) := by
          rw [sum_add_distrib, ← sum_mul, ← sum_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right mass pg) (mul_le_mul_of_nonneg_right mean (by positivity))
      _ = _ := by field_simp; ring

/-- **The cells.** -/
lemma Matched.small {x ν : S → ℝ} {y : ℕ → ℝ} {n : ℕ} {M ℓ : ℝ} (h : Matched x y n M ℓ ν) (mono : StrictMono fun i => y i) (hx : ∀ s, y 0 ≤ x s ∧ x s ≤ y n) (M0 : 0 ≤ M) (hℓ : 0 < ℓ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    Small γ x ν (6 * M * ℓ ^ γ) (12 * M ^ 2 * ℓ ^ γ * (y n - y 0)) := by
  have c : ContinuousAt (fun g : ℝ => ℓ ^ g) 0 := Real.continuousAt_const_rpow hℓ.ne'
  refine small_limit (K := fun g => 6 * M * ℓ ^ g) (E := fun g => 12 * M ^ 2 * ℓ ^ g * (y n - y 0)) (fun g g0 g1 => ⟨h.potential mono hx M0 hℓ g0 g1, ?_⟩) (c.const_mul _) ((c.const_mul _).mul_const _) h0 h1
  have e := h.energy mono hx M0 hℓ g0 g1
  simp only [mul_sum, ← mul_assoc] at e; exact e

/-- The energy is a negative squared norm. -/
lemma energy_norm (h0 : 0 ≤ γ) (h1 : γ < 1) (x : S → ℝ) : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (φ : S → H), ∀ ν : S → ℝ, ∑ s, ν s = 0 → ‖∑ s, ν s • φ s‖ ^ 2 = -∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + γ) := by
  obtain ⟨c₂, -, h⟩ := power_spectrum h0 h1
  have k0 := power_kern_pos h0 h1
  set c := kern (powerDensity γ) fun _ => 1 with hc
  let φ := h.vec one_pos le_rfl
  have r0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 k0).ne'
  refine ⟨_, inferInstance, inferInstance, fun s => (Real.sqrt c)⁻¹ • φ fun _ => x s, fun ν z => ?_⟩
  have kk : ∀ s t, inner ℝ (φ fun _ => x s) (φ fun _ => x t) = (‖φ fun _ => x s‖ ^ 2 + ‖φ fun _ => x t‖ ^ 2) / 2 - c * |x s - x t| ^ (1 + γ) := fun s t => by
    have a : ‖(φ fun _ => x s) - φ fun _ => x t‖ ^ 2 = 2 * kern (powerDensity γ) ((fun _ => x s) - fun _ => x t) := h.dist_vec one_pos le_rfl _ _
    have b := norm_sub_sq_real (φ fun _ => x s) (φ fun _ => x t)
    have e : ((fun _ : Fin 1 => x s) - fun _ => x t) = fun _ => x s - x t := rfl
    rw [e, power_kern h0] at a
    linarith
  have e : ∑ s, ν s • (Real.sqrt c)⁻¹ • (φ fun _ => x s) = (Real.sqrt c)⁻¹ • ∑ s, ν s • φ fun _ => x s := by
    rw [smul_sum]; exact sum_congr rfl fun s _ => smul_comm _ _ _
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt k0.le, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, kk]
  have p1 : ∑ s, ∑ t, ν s * ν t * ‖φ fun _ => x s‖ ^ 2 = 0 := by
    have : ∀ s, ∑ t, ν s * ν t * ‖φ fun _ => x s‖ ^ 2 = 0 := fun s => by
      calc _ = ν s * ‖φ fun _ => x s‖ ^ 2 * ∑ t, ν t := by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [z, mul_zero]
    exact sum_eq_zero fun s _ => this s
  have p2 : ∑ s, ∑ t, ν s * ν t * ‖φ fun _ => x t‖ ^ 2 = 0 := by rw [sum_comm, ← p1]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have e2 : ∑ s, ∑ t, ν t * (ν s * ((‖φ fun _ => x s‖ ^ 2 + ‖φ fun _ => x t‖ ^ 2) / 2 - c * |x s - x t| ^ (1 + γ))) =
      (∑ s, ∑ t, ν s * ν t * ‖φ fun _ => x s‖ ^ 2 + ∑ s, ∑ t, ν s * ν t * ‖φ fun _ => x t‖ ^ 2) / 2 - c * ∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + γ) := by
    simp only [← sum_add_distrib, sum_div, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  rw [e2, p1, p2]; field_simp; ring

/-- **Triangle inequality for the energy**, with weights. -/
lemma energy_split (h0 : 0 ≤ γ) (h1 : γ < 1) (x : S → ℝ) (n : ℕ) (μ : ℕ → S → ℝ) (zero : ∀ j < n, ∑ s, μ j s = 0) (a : ℕ → ℝ) (a0 : ∀ j < n, 0 < a j) (a1 : ∑ j ∈ range n, a j ≤ 1) {E : ℕ → ℝ}
    (hE : ∀ j < n, |∑ s, ∑ t, μ j s * μ j t * |x s - x t| ^ (1 + γ)| ≤ E j) :
    -∑ j ∈ range n, E j / a j ≤ ∑ s, ∑ t, (∑ j ∈ range n, μ j s) * (∑ j ∈ range n, μ j t) * |x s - x t| ^ (1 + γ) := by
  obtain ⟨H, i1, i2, φ, hφ⟩ := energy_norm h0 h1 x
  have z : ∑ s, ∑ j ∈ range n, μ j s = 0 := by rw [sum_comm]; exact sum_eq_zero fun j hj => zero j (mem_range.1 hj)
  have e := hφ _ z
  have s1 : ∑ s, (∑ j ∈ range n, μ j s) • φ s = ∑ j ∈ range n, ∑ s, μ j s • φ s := by simp only [sum_smul]; exact sum_comm
  rw [s1] at e
  have t := norm_sum_le (range n) fun j => ∑ s, μ j s • φ s
  have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  have w : (∑ j ∈ range n, ‖∑ s, μ j s • φ s‖) ^ 2 ≤ (∑ j ∈ range n, a j) * ∑ j ∈ range n, ‖∑ s, μ j s • φ s‖ ^ 2 / a j :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j hj => (a0 j (mem_range.1 hj)).le) (fun j hj => div_nonneg (sq_nonneg _) (a0 j (mem_range.1 hj)).le) fun j hj => by have := (a0 j (mem_range.1 hj)).ne'; exact le_of_eq (by field_simp)
  have u : ∑ j ∈ range n, ‖∑ s, μ j s • φ s‖ ^ 2 / a j ≤ ∑ j ∈ range n, E j / a j := sum_le_sum fun j hj => by
    have hj := mem_range.1 hj
    refine div_le_div_of_nonneg_right ?_ (a0 j hj).le
    rw [hφ _ (zero j hj)]; linarith [neg_abs_le (∑ s, ∑ t, μ j s * μ j t * |x s - x t| ^ (1 + γ)), hE j hj]
  have p : 0 ≤ ∑ j ∈ range n, ‖∑ s, μ j s • φ s‖ ^ 2 / a j := sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (a0 j (mem_range.1 hj)).le
  have q := mul_le_mul_of_nonneg_right a1 p
  linarith

end BlendAudit
