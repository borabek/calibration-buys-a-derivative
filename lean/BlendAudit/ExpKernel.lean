import BlendAudit.FieldTaylor

/-!
# The kernel `1 - exp (-|z| ^ q)`

A field `h (|z| ^ q) |z| ^ (q - 2) z` with a smooth function `h` satisfies the condition on cells. With `h u = (1 - exp (-u)) / u` it belongs to the kernel `1 - exp (-|z| ^ q)`, so the upper bound with
calibration error holds for this kernel and every `q > 1`.
-/

open Finset

namespace BlendAudit

variable {d : ℕ} {q : ℝ}

/-- A smooth function is close to its Taylor polynomials, uniformly on an interval. -/
lemma taylor_uniform {h : ℝ → ℝ} (hh : ∀ n : ℕ, ContDiff ℝ n h) (N : ℕ) (U : ℝ) : ∃ A, 0 < A ∧ ∀ a ∈ Set.Icc (0:ℝ) U, ∃ c : ℕ → ℝ, (∀ n ∈ range (N + 1), |c n| ≤ A) ∧
    ∀ u ∈ Set.Icc (0:ℝ) U, |h u - ∑ n ∈ range (N + 1), c n * (u - a) ^ n| ≤ A * |u - a| ^ (N + 1) := by
  have bd : ∀ n : ℕ, ∃ M, ∀ x ∈ Set.Icc (0:ℝ) U, ‖iteratedDeriv n h x‖ ≤ M := fun n =>
    isCompact_Icc.exists_bound_of_continuousOn ((hh n).continuous_iteratedDeriv n le_rfl).continuousOn
  choose M hM using bd
  have M0 : ∀ n, 0 ≤ |M n| := fun n => abs_nonneg _
  have S0 : 0 ≤ ∑ n ∈ range (N + 2), |M n| := sum_nonneg fun n _ => M0 n
  have big : ∀ n ∈ range (N + 2), |M n| ≤ ∑ n ∈ range (N + 2), |M n| + 1 := fun n hn => by
    have := single_le_sum (f := fun n => |M n|) (fun n _ => M0 n) hn
    linarith
  have fac : ∀ n : ℕ, |((Nat.factorial n : ℝ))⁻¹| ≤ 1 := fun n => by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
  refine ⟨∑ n ∈ range (N + 2), |M n| + 1, by positivity, fun a ha => ⟨fun n => (Nat.factorial n : ℝ)⁻¹ * iteratedDeriv n h a, fun n hn => ?_, fun u hu => ?_⟩⟩
  · rw [abs_mul]
    have b := (hM n a ha).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at b
    calc _ ≤ 1 * |M n| := mul_le_mul (fac n) b (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact big n (mem_range.2 (by have := mem_range.1 hn; omega))
  · have T := map_add_eq_sum_add_integral_iteratedFDeriv (n := N) (f := h) (x := a) (y := u - a) fun t _ => (hh (N + 1)).contDiffAt
    simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, add_sub_cancel] at T
    have e : h u - ∑ n ∈ range (N + 1), (Nat.factorial n : ℝ)⁻¹ * iteratedDeriv n h a * (u - a) ^ n = (Nat.factorial N : ℝ)⁻¹ * ∫ t in (0:ℝ)..1, (1 - t) ^ N * ((u - a) ^ (N + 1) * iteratedDeriv (N + 1) h (a + t * (u - a))) := by
      rw [sub_eq_iff_eq_add', T]; congr 1; exact sum_congr rfl fun n _ => by ring
    rw [e, abs_mul]
    have B : ‖∫ t in (0:ℝ)..1, (1 - t) ^ N * ((u - a) ^ (N + 1) * iteratedDeriv (N + 1) h (a + t * (u - a)))‖ ≤ |M (N + 1)| * |u - a| ^ (N + 1) * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have inn : a + t * (u - a) ∈ Set.Icc (0:ℝ) U := by
        have e : a + t * (u - a) = (1 - t) * a + t * u := by ring
        rw [e]; constructor
        · exact add_nonneg (mul_nonneg (by linarith [ht.2]) ha.1) (mul_nonneg ht.1.le hu.1)
        · nlinarith [mul_le_mul_of_nonneg_left ha.2 (by linarith [ht.2] : 0 ≤ 1 - t), mul_le_mul_of_nonneg_left hu.2 ht.1.le]
      have b := (hM (N + 1) _ inn).trans (le_abs_self _)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      have p : |1 - t| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      calc _ ≤ 1 * (|u - a| ^ (N + 1) * |M (N + 1)|) := mul_le_mul p (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity) zero_le_one
        _ = _ := by ring
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at B
    calc _ ≤ 1 * (|M (N + 1)| * |u - a| ^ (N + 1)) := mul_le_mul (fac N) B (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (big _ (mem_range.2 (by omega))) (by positivity)

lemma pow_near {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (B1 : 1 ≤ B) (n : ℕ) : |x ^ n - y ^ n| ≤ n * B ^ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    have B0 : 0 < B := by linarith
    have yn : |y ^ n| ≤ B ^ n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy n
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a : |x| * |x ^ n - y ^ n| ≤ B * (n * B ^ n * |x - y|) := mul_le_mul hx ih (abs_nonneg _) B0.le
    have b : |x - y| * |y ^ n| ≤ |x - y| * B ^ (n + 1) := by
      refine mul_le_mul_of_nonneg_left (yn.trans ?_) (abs_nonneg _)
      exact pow_le_pow_right₀ B1 (Nat.le_succ n)
    push_cast; rw [pow_succ] at b ⊢; nlinarith

lemma euclid_tri (x y : Fin d → ℝ) : |euclid x - euclid y| ≤ euclid (x - y) := by
  unfold euclid; rw [WithLp.toLp_sub]; exact abs_norm_sub_norm_le _ _

/-- Powers of numbers in an interval. -/
lemma rpow_lip (h1 : 1 < q) {R a b : ℝ} (ha : a ∈ Set.Icc 0 R) (hb : b ∈ Set.Icc 0 R) : |a ^ q - b ^ q| ≤ q * R ^ (q - 1) * |a - b| := by
  have := (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => x ^ q) (f' := fun x => q * x ^ (q - 1)) (C := q * R ^ (q - 1)) (x := b) (y := a)
    (fun x _ => (Real.hasDerivAt_rpow_const (.inr h1.le)).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.rpow_nonneg hx.1 (q - 1); nlinarith)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)) hb ha
  simpa [Real.norm_eq_abs] using this

/-- The field `h (|z| ^ q) |z| ^ (q - 2) z`. -/
noncomputable def warpField (h : ℝ → ℝ) (q : ℝ) (z : Fin d → ℝ) : Fin d → ℝ := h (euclid z ^ q) • powerField q z

lemma cube_far {X y : Fin d → ℝ} (hX : InCube X) (hy : InCube y) : ‖X - y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
  have a := hX i; have b := hy i
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]; constructor <;> linarith

/-- A smooth function of the kernel `|z| ^ q` is close to polynomials on cells. -/
lemma warp_cells (hd : 1 ≤ d) (h1 : 1 < q) {h : ℝ → ℝ} (hh : ∀ n : ℕ, ContDiff ℝ n h) (w : ℕ) : ∃ (D : ℕ) (C : ℝ), 0 < C ∧ Cellwise (fun z : Fin d → ℝ => h (euclid z ^ q)) (q - 1) w D C := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨D, C, C0, hu⟩ := radial_cellwise hd q none (by simp [sideDeg]; linarith) w
  simp only [axisPart, sideDeg, Option.elim, mul_one, Nat.cast_zero, add_zero] at hu
  obtain ⟨N, hN⟩ := exists_nat_ge (q - 1 + w)
  set U := (d:ℝ) ^ q with hU
  obtain ⟨A, A0, hA⟩ := taylor_uniform hh N U
  set L := q * (d:ℝ) ^ (q - 1) * d with hL
  have L0 : 0 < L := by positivity
  set B := L + C + 1 with hB
  have B1 : 1 ≤ B := by linarith
  set K := A * L ^ (N + 1) * 2 ^ w + ∑ n ∈ range (N + 1), A * (n * B ^ n) * C with hK
  have Ks : 0 ≤ ∑ n ∈ range (N + 1), A * (n * B ^ n) * C := sum_nonneg fun n _ => by positivity
  have K0 : 0 < K := by positivity
  refine ⟨N * D, K, K0, fun X c l hX hc l0 l1 => ?_⟩
  obtain ⟨P, dP, hP⟩ := hu X c l hX hc l0 l1
  have rng : ∀ {y}, InCube y → euclid (X - y) ∈ Set.Icc (0:ℝ) d := fun hy => ⟨euclid_nonneg _, (euclid_le_sup hd _).trans (mul_le_of_le_one_right (by linarith) (cube_far hX hy))⟩
  have uin : ∀ {y}, InCube y → euclid (X - y) ^ q ∈ Set.Icc (0:ℝ) U := fun hy => ⟨Real.rpow_nonneg (rng hy).1 _, Real.rpow_le_rpow (rng hy).1 (rng hy).2 (by linarith)⟩
  set a := euclid (X - c) ^ q with ha
  obtain ⟨co, hco, T⟩ := hA a (uin hc)
  refine ⟨∑ n ∈ range (N + 1), MvPolynomial.C (co n) * (P - MvPolynomial.C a) ^ n, MvPolynomial.totalDegree_finsetSum_le fun n hn => ?_, fun y hy hl => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (mem_range.1 hn)) ?_)
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le dP (by simp))
  · set v := 1 + ‖X - c‖ / l with hv
    have v0 : 0 ≤ ‖X - c‖ / l := by positivity
    have v1 : 1 ≤ v := by linarith
    have vl : v ≤ 2 / l := by
      have : ‖X - c‖ / l ≤ 1 / l := by gcongr; exact cube_far hX hc
      have : 1 ≤ 1 / l := by rw [le_div_iff₀ l0]; linarith
      have : 2 / l = 1 / l + 1 / l := by ring
      linarith
    set u := euclid (X - y) ^ q with hu'
    set E := l ^ (q - 1) / v ^ w with hE
    have E0 : 0 ≤ E := by positivity
    have E1 : E ≤ 1 := by
      rw [hE, div_le_one (by positivity)]
      exact (Real.rpow_le_one l0.le l1 (by linarith)).trans (one_le_pow₀ v1)
    -- the kernel on the cell
    have near : |u - MvPolynomial.eval y P| ≤ C * E := by
      refine (hP y hy hl).trans ?_
      rw [hE, mul_div_assoc]
      have : l ^ q ≤ l ^ (q - 1) := Real.rpow_le_rpow_of_exponent_ge l0 l1 (by linarith)
      gcongr
    have step : |u - a| ≤ L * l := by
      have t := euclid_tri (X - y) (X - c)
      have e : X - y - (X - c) = -(y - c) := by abel
      rw [e, euclid_neg] at t
      have s := (euclid_le_sup hd (y - c)).trans (mul_le_mul_of_nonneg_left hl (by linarith : (0:ℝ) ≤ d))
      refine (rpow_lip h1 (rng hy) (rng hc)).trans ?_
      calc _ ≤ q * (d:ℝ) ^ (q - 1) * (d * l) := by gcongr; exact t.trans s
        _ = _ := by rw [hL]; ring
    have cell : l ^ (N + 1) ≤ 2 ^ w * E := by
      have p : v ^ w ≤ (2 / l) ^ w := pow_le_pow_left₀ (by linarith) vl w
      have f : l ^ (N + 1) * v ^ w ≤ 2 ^ w * l ^ (q - 1) := by
        calc _ ≤ l ^ (N + 1) * (2 / l) ^ w := by gcongr
          _ = 2 ^ w * (l ^ ((N + 1 : ℕ) : ℝ) * l ^ (-(w:ℝ))) := by rw [Real.rpow_natCast, Real.rpow_neg l0.le, Real.rpow_natCast, div_pow]; field_simp
          _ = 2 ^ w * l ^ (((N + 1 : ℕ) : ℝ) - w) := by rw [← Real.rpow_add l0, sub_eq_add_neg]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge l0 l1 ?_) (by positivity)
              push_cast; linarith
      rw [hE, ← mul_div_assoc, le_div_iff₀ (by positivity)]; exact f
    have x1 : |u - a| ≤ B := step.trans (by nlinarith)
    have x2 : |MvPolynomial.eval y P - a| ≤ B := by
      have : |MvPolynomial.eval y P - a| ≤ |u - MvPolynomial.eval y P| + |u - a| := by
        have e : MvPolynomial.eval y P - a = -(u - MvPolynomial.eval y P) + (u - a) := by ring
        rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
      nlinarith
    have t1 : |h u - ∑ n ∈ range (N + 1), co n * (u - a) ^ n| ≤ A * L ^ (N + 1) * 2 ^ w * E := by
      refine (T u (uin hy)).trans ?_
      calc _ ≤ A * (L * l) ^ (N + 1) := by gcongr
        _ = A * L ^ (N + 1) * l ^ (N + 1) := by rw [mul_pow]; ring
        _ ≤ A * L ^ (N + 1) * (2 ^ w * E) := by gcongr
        _ = _ := by ring
    have t2 : |∑ n ∈ range (N + 1), co n * (u - a) ^ n - ∑ n ∈ range (N + 1), co n * (MvPolynomial.eval y P - a) ^ n| ≤ (∑ n ∈ range (N + 1), A * (n * B ^ n) * C) * E := by
      rw [← sum_sub_distrib, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      rw [← mul_sub, abs_mul]
      have r := pow_near x1 x2 B1 n
      rw [sub_sub_sub_cancel_right] at r
      calc _ ≤ A * (n * B ^ n * (C * E)) := mul_le_mul (hco n hn) (r.trans (by gcongr)) (abs_nonneg _) A0.le
        _ = _ := by ring
    simp only [map_sum, map_mul, map_pow, map_sub, MvPolynomial.eval_C]
    have fin : |h u - ∑ n ∈ range (N + 1), co n * (MvPolynomial.eval y P - a) ^ n| ≤ K * E := by
      refine (abs_sub_le _ (∑ n ∈ range (N + 1), co n * (u - a) ^ n) _).trans ?_
      rw [hK, add_mul]; exact add_le_add t1 t2
    refine fin.trans (le_of_eq ?_); rw [hE, mul_div_assoc]

/-- **Smooth functions of the length give fields.** -/
theorem warp_field (hd : 1 ≤ d) (h1 : 1 < q) {h : ℝ → ℝ} (hh : ∀ n : ℕ, ContDiff ℝ n h) : ∃ (D : ℕ) (C : ℝ), 0 < C ∧ IsField (warpField h q : (Fin d → ℝ) → Fin d → ℝ) (q - 1) D C := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨D₁, C₁, p1, H1⟩ := warp_cells hd h1 hh (2 * d + 1)
  obtain ⟨D₂, C₂, p2, H2⟩ := power_field (d := d) hd h1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (d:ℝ) ^ q)).exists_bound_of_continuousOn (hh 0).continuous.continuousOn
  have hb : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → |h (euclid z ^ q)| ≤ |M| := fun z hz => by
    have r : euclid z ≤ d := (euclid_le_sup hd z).trans (mul_le_of_le_one_right (by linarith) hz)
    exact (hM _ ⟨Real.rpow_nonneg (euclid_nonneg z) _, Real.rpow_le_rpow (euclid_nonneg z) r (by linarith)⟩).trans (le_abs_self M)
  have m0 := abs_nonneg M
  refine ⟨D₁ + D₂, C₁ * C₂ + (|M| + C₁) * C₂ + (|M| * C₂), by positivity, fun z => ?_, fun z hz i => ?_, fun i X c l hX hc l0 l1 => ?_⟩
  · simp only [warpField, euclid_neg, H2.odd]; rw [smul_neg]
  · simp only [warpField, Pi.smul_apply, smul_eq_mul]; rw [abs_mul]
    have := mul_le_mul (hb z hz) (H2.bdd z hz i) (abs_nonneg _) m0
    have : 0 ≤ C₁ * C₂ + (|M| + C₁) * C₂ := by positivity
    linarith
  · obtain ⟨P, dP, hP⟩ := H1 X c l hX hc l0 l1
    obtain ⟨R, dR, hR⟩ := H2.cells i X c l hX hc l0 l1
    refine ⟨P * R, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add dP dR), fun y hy hl => ?_⟩
    have a : |h (euclid (X - y) ^ q) - MvPolynomial.eval y P| ≤ _ := hP y hy hl
    have b := hR y hy hl
    have v0 : 0 ≤ ‖X - c‖ / l := by positivity
    obtain ⟨E, hE⟩ : ∃ E, E = l ^ (q - 1) / (1 + ‖X - c‖ / l) ^ (2 * d + 1) := ⟨_, rfl⟩
    have E0 : 0 ≤ E := by rw [hE]; positivity
    have E1 : E ≤ 1 := by
      rw [hE, div_le_one (by positivity)]
      exact (Real.rpow_le_one l0.le l1 (by linarith)).trans (one_le_pow₀ (by linarith))
    rw [mul_div_assoc, ← hE] at a b ⊢
    have n := cube_far hX hy
    have g := H2.bdd _ n i
    have f := hb _ n
    simp only at b
    simp only [warpField, Pi.smul_apply, smul_eq_mul, map_mul]
    obtain ⟨x, hx⟩ : ∃ x, x = h (euclid (X - y) ^ q) := ⟨_, rfl⟩
    rw [← hx] at a f ⊢
    have pb : |MvPolynomial.eval y P| ≤ |M| + C₁ := by
      have : |MvPolynomial.eval y P| ≤ |x - MvPolynomial.eval y P| + |x| := by
        have e : MvPolynomial.eval y P = -(x - MvPolynomial.eval y P) + x := by ring
        calc _ = |-(x - MvPolynomial.eval y P) + x| := by rw [← e]
          _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg])
      nlinarith
    have e : x * powerField q (X - y) i - MvPolynomial.eval y P * MvPolynomial.eval y R =
        (x - MvPolynomial.eval y P) * powerField q (X - y) i + MvPolynomial.eval y P * (powerField q (X - y) i - MvPolynomial.eval y R) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have r1 := mul_le_mul a g (abs_nonneg _) (by positivity)
    have r2 := mul_le_mul pb b (abs_nonneg _) (by positivity)
    have r3 : 0 ≤ |M| * C₂ * E := by positivity
    nlinarith

/-- The function `(1 - exp (-u)) / u`. -/
noncomputable def expSlope : ℝ → ℝ := dslope (fun u => -Real.exp (-u)) 0

lemma expSlope_smooth (n : ℕ) : ContDiff ℝ n expSlope := by
  have a : AnalyticOnNhd ℝ (fun u : ℝ => -Real.exp (-u)) Set.univ := fun x _ => by fun_prop
  exact (a.dslope 0).contDiff

lemma expSlope_mul (u : ℝ) : expSlope u * u = 1 - Real.exp (-u) := by
  have := sub_smul_dslope (fun u : ℝ => -Real.exp (-u)) 0 u
  simp only [sub_zero, smul_eq_mul, neg_zero, Real.exp_zero] at this
  rw [expSlope, mul_comm, this]; ring

/-- The field of the kernel `1 - exp (-|z| ^ q)`. -/
noncomputable def expField (q : ℝ) : (Fin d → ℝ) → Fin d → ℝ := warpField expSlope q

lemma exp_ker (h0 : 0 < q) (z : Fin d → ℝ) : fieldKer (expField q) z = 1 - Real.exp (-euclid z ^ q) := by
  have := power_ker h0 z
  unfold fieldKer at this ⊢
  rw [expField, warpField, dotProduct_smul, smul_eq_mul, this, expSlope_mul]

/-- **The kernel `1 - exp (-|z| ^ q)`** satisfies the conditions for the laws with calibration error, for every `q > 1`. -/
theorem exp_field (hd : 1 ≤ d) (h1 : 1 < q) : (∀ z : Fin d → ℝ, fieldKer (expField q) z = 1 - Real.exp (-euclid z ^ q)) ∧
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ IsField (expField q : (Fin d → ℝ) → Fin d → ℝ) (q - 1) D C :=
  ⟨exp_ker (by linarith), warp_field hd h1 expSlope_smooth⟩

end BlendAudit
