import BlendAudit.FieldLaw

/-!
# Smooth kernels give fields

The condition `IsField` asks for polynomials on all small cells, with a decay. Here it is derived from the condition that is printed in the paper: the field is the gradient of a function and belongs to an even
kernel, its derivatives of order `s + 1` are at most `C |z| ^ (q - 2 - s)` away from the origin, and near the origin the field is within `C l ^ (q - 1)` of polynomials of degree at most `s`. So the laws with
calibration error hold for all these kernels.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {d : ℕ} {Φ : (Fin d → ℝ) → Fin d → ℝ} {q C : ℝ} {s : ℕ}

/-- The printed condition on a field of order `q - 1`. -/
structure SmoothField (Φ : (Fin d → ℝ) → Fin d → ℝ) (q : ℝ) (s : ℕ) (C : ℝ) : Prop where
  potential : ∃ G : (Fin d → ℝ) → ℝ, ∀ z, HasFDerivAt G (∑ i, Φ z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) z
  even : ∀ z, fieldKer Φ (-z) = fieldKer Φ z
  smooth : ∀ z, z ≠ 0 → ContDiffAt ℝ (s + 1) Φ z
  far : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ (s + 1) Φ z‖ ≤ C * ‖z‖ ^ (q - 2 - s)
  near : ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ P : Fin d → MvPolynomial (Fin d) ℝ, (∀ i, (P i).totalDegree ≤ s) ∧ ∀ z, ‖z‖ ≤ 3 * l → ∀ i, |Φ z i - MvPolynomial.eval z (P i)| ≤ C * l ^ (q - 1)

lemma potential_apply (z w : Fin d → ℝ) : (∑ i, Φ z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) w = w ⬝ᵥ Φ z := by
  simp [dotProduct, mul_comm]

/-- A gradient field of an even kernel is odd. -/
lemma SmoothField.odd (h : SmoothField Φ q s C) (z : Fin d → ℝ) : Φ (-z) = -Φ z := by
  obtain ⟨G, hG⟩ := h.potential
  have sym : ∀ z, G (-z) = G z := fun z => by
    let f : ℝ → ℝ := fun t => G (t • z) - G (-(t • z))
    have d1 : ∀ t : ℝ, HasDerivAt f (z ⬝ᵥ Φ (t • z) + z ⬝ᵥ Φ (-(t • z))) t := fun t => by
      have a : HasDerivAt (fun t : ℝ => t • z) z t := by simpa using (hasDerivAt_id t).smul_const z
      have x := (hG (t • z)).comp_hasDerivAt t a
      have y := (hG (-(t • z))).comp_hasDerivAt t a.neg
      rw [potential_apply] at x y
      refine (x.sub y).congr_deriv ?_
      rw [neg_dotProduct]; ring
    have d0 : ∀ t ∈ Set.Ioo (0:ℝ) 1, z ⬝ᵥ Φ (t • z) + z ⬝ᵥ Φ (-(t • z)) = 0 := fun t ht => by
      have e := h.even (t • z)
      simp only [fieldKer, neg_dotProduct, smul_dotProduct, smul_eq_mul] at e
      have : t * (z ⬝ᵥ Φ (t • z) + z ⬝ᵥ Φ (-(t • z))) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left ht.1.ne'
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one (fun t _ => (d1 t).continuousAt.continuousWithinAt) fun t _ => d1 t
    rw [d0 c hc] at e
    simp only [f, one_smul, zero_smul, neg_zero, sub_self, sub_zero, div_one] at e
    linarith
  have a : HasFDerivAt (fun z => G (-z)) (-(∑ i, Φ (-z) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) z := by
    have := (hG (-z)).comp z (hasFDerivAt_id z).neg
    refine this.congr_fderiv ?_
    ext w; simp
  rw [show (fun z => G (-z)) = G from funext sym] at a
  have u := a.unique (hG z)
  funext i
  have v : -((∑ i, Φ (-z) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) (Pi.single i 1)) = (∑ i, Φ z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) (Pi.single i 1) :=
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) u
  rw [potential_apply, potential_apply, single_dotProduct, single_dotProduct, one_mul, one_mul] at v
  rw [Pi.neg_apply]; linarith

/-- A multilinear map on the diagonal is a polynomial. -/
lemma diagonal_poly {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) (Fin d → ℝ)) (c : Fin d → ℝ) (i : Fin d) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ y, MvPolynomial.eval y P = T (fun _ => c - y) i := by
  refine ⟨∑ r : Fin k → Fin d, MvPolynomial.C (T (fun a => Pi.single (r a) 1) i) * ∏ a, (MvPolynomial.C (c (r a)) - MvPolynomial.X (r a)), MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_, fun y => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _a : Fin k, 1 := sum_le_sum fun a _ => (MvPolynomial.totalDegree_sub _ _).trans (by simp)
      _ = k := by simp
  · have e : (fun _ : Fin k => c - y) = fun _ => ∑ j, (c j - y j) • (Pi.single j 1 : Fin d → ℝ) := funext fun _ => by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have m : T (fun _ => c - y) = ∑ r : Fin k → Fin d, (∏ a, (c (r a) - y (r a))) • T (fun a => Pi.single (r a) 1) := by
      rw [e]
      have := T.toMultilinearMap.map_sum (fun (_ : Fin k) (j : Fin d) => (c j - y j) • (Pi.single j 1 : Fin d → ℝ))
      simp only [ContinuousMultilinearMap.coe_coe] at this
      rw [this]
      exact sum_congr rfl fun r _ => T.map_smul_univ (fun a => c (r a) - y (r a)) fun a => Pi.single (r a) 1
    rw [m]; simp only [map_sum, map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun r _ => mul_comm _ _

/-- A polynomial at `X - y` is a polynomial in `y`. -/
lemma shift_poly (P : MvPolynomial (Fin d) ℝ) (X : Fin d → ℝ) {D : ℕ} (h : P.totalDegree ≤ D) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ D ∧ ∀ y, MvPolynomial.eval y Q = MvPolynomial.eval (X - y) P := by
  refine ⟨∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * ∏ i, (MvPolynomial.C (X i) - MvPolynomial.X i) ^ m i, MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_, fun y => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_).trans ((MvPolynomial.le_totalDegree hm).trans h)
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
    have : (MvPolynomial.C (X i) - MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    nlinarith
  · rw [MvPolynomial.eval_eq' (X - y) P]
    simp [map_sum, map_mul, map_prod]

/-- Taylor's formula away from the origin. -/
lemma SmoothField.taylor (h : SmoothField Φ q s C) (C0 : 0 ≤ C) (hq : q - 2 - s ≤ 0) {x y : Fin d → ℝ} {l : ℝ} (l0 : 0 < l) (hy : ‖y‖ ≤ l) (hx : 2 * l ≤ ‖x‖) (in1 : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖x + t • y‖ ≤ 1) (i : Fin d) :
    |Φ (x + y) i - ∑ k ∈ range (s + 1), (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k Φ x (fun _ => y) i| ≤ C * (‖x‖ / 2) ^ (q - 2 - s) * l ^ (s + 1) := by
  have low : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖x‖ / 2 ≤ ‖x + t • y‖ := fun t ht => by
    have a : ‖t • y‖ ≤ l := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg y]
    have b := norm_sub_norm_le x (-(t • y))
    rw [norm_neg, sub_neg_eq_add] at b; linarith
  have x0 : 0 < ‖x‖ / 2 := by linarith
  have ne : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • y ≠ 0 := fun t ht => norm_pos_iff.1 (x0.trans_le (low t ht))
  have T := map_add_eq_sum_add_integral_iteratedFDeriv (n := s) fun t ht => h.smooth _ (ne t ht)
  have T' := congrFun T i
  rw [Pi.add_apply, Finset.sum_apply] at T'
  simp only [Pi.smul_apply, smul_eq_mul] at T'
  rw [T', add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
  have B : ‖∫ t in (0:ℝ)..1, (1 - t) ^ s • iteratedFDeriv ℝ (s + 1) Φ (x + t • y) (fun _ => y)‖ ≤ C * (‖x‖ / 2) ^ (q - 2 - s) * l ^ (s + 1) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have f1 := h.far _ (ne t ht') (in1 t ht')
    have f2 := (iteratedFDeriv ℝ (s + 1) Φ (x + t • y)).le_opNorm fun _ => y
    rw [prod_const, card_univ, Fintype.card_fin] at f2
    have f3 : ‖x + t • y‖ ^ (q - 2 - s) ≤ (‖x‖ / 2) ^ (q - 2 - s) := Real.rpow_le_rpow_of_nonpos x0 (low t ht') hq
    have f4 : |(1 - t) ^ s| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2])
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 * (C * (‖x‖ / 2) ^ (q - 2 - s) * l ^ (s + 1)) := by
          refine mul_le_mul f4 (f2.trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul (f1.trans (mul_le_mul_of_nonneg_left f3 C0)) (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
      _ = _ := one_mul _
  rw [sub_zero, abs_one, mul_one] at B
  have B' := (norm_le_pi_norm _ i).trans B
  rw [Real.norm_eq_abs] at B'
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans B'
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s))

/-- **The printed condition gives the condition on cells.** -/
theorem SmoothField.isField (h : SmoothField Φ q s C) (C0 : 0 < C) (hs : (2 * d + q : ℝ) ≤ s + 1) : ∃ C', 0 < C' ∧ IsField Φ (q - 1) s C' := by
  -- a bound on the unit cube
  obtain ⟨P, dP, hP⟩ := h.near 1 one_pos le_rfl
  have bd : ∀ i, ∃ M, ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) 1, ‖MvPolynomial.eval z (P i)‖ ≤ M := fun i =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (MvPolynomial.continuous_eval (P i)).continuousOn
  choose M hM using bd
  set e := q - 2 - (s:ℝ) with he
  have e0 : e ≤ -(2 * d + 1 : ℕ) := by push_cast; linarith
  have e1 : e ≤ 0 := by
    have : (0:ℝ) ≤ d := Nat.cast_nonneg d
    push_cast at e0; linarith
  set C₁ := C * 3 ^ (2 * d + 1) with h1
  set C₂ := C * (1 / 4 : ℝ) ^ e with h2
  have p1 : 0 < C₁ := by positivity
  have p2 : 0 < C₂ := by positivity
  have p3 : 0 ≤ ∑ i, |M i| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C₁ + C₂ + (C + ∑ i, |M i|), by positivity, h.odd, fun z hz i => ?_, fun i X c l hX hc l0 l1 => ?_⟩
  · have a := hP z (by linarith) i
    have b := hM i z (by simpa using hz)
    rw [Real.one_rpow, mul_one] at a
    rw [Real.norm_eq_abs] at b
    have m := single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have t : |Φ z i| ≤ |Φ z i - MvPolynomial.eval z (P i)| + |MvPolynomial.eval z (P i)| := by
      have := abs_add_le (Φ z i - MvPolynomial.eval z (P i)) (MvPolynomial.eval z (P i)); rwa [sub_add_cancel] at this
    linarith [le_abs_self (M i)]
  · have up : ∀ {A : ℝ} (n : ℕ), A ≤ C₁ + C₂ + (C + ∑ i, |M i|) → A * l ^ (q - 1) / (1 + ‖X - c‖ / l) ^ n ≤ (C₁ + C₂ + (C + ∑ i, |M i|)) * l ^ (q - 1) / (1 + ‖X - c‖ / l) ^ n := fun n hA => by gcongr
    have u0 : 0 ≤ ‖X - c‖ / l := by positivity
    rcases lt_or_ge ‖X - c‖ (2 * l) with near | far
    · obtain ⟨P, dP, hP⟩ := h.near l l0 l1
      obtain ⟨Q, dQ, hQ⟩ := shift_poly (P i) X (dP i)
      refine ⟨Q, dQ, fun y hy hl => ?_⟩
      have n3 : ‖X - y‖ ≤ 3 * l := by
        have : X - y = (X - c) - (y - c) := by abel
        rw [this]; exact (norm_sub_le _ _).trans (by linarith)
      rw [hQ]
      refine (hP _ n3 i).trans (le_trans ?_ (up (2 * d + 1) (A := C₁) (by linarith)))
      rw [le_div_iff₀ (by positivity)]
      have b : 1 + ‖X - c‖ / l ≤ 3 := by
        have : ‖X - c‖ / l ≤ 2 := (div_le_iff₀ l0).2 near.le
        linarith
      calc _ ≤ C * l ^ (q - 1) * 3 ^ (2 * d + 1) := by gcongr
        _ = _ := by rw [h1]; ring
    · choose Q dQ hQ using fun k => diagonal_poly (iteratedFDeriv ℝ k Φ (X - c)) c i
      refine ⟨∑ k ∈ range (s + 1), MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) * Q k, MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_, fun y hy hl => ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (dQ k).trans (Nat.lt_succ_iff.1 (mem_range.1 hk))
      · have in1 : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖X - c + t • (c - y)‖ ≤ 1 := fun t ht => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
          have a := hX j; have b := hc j; have g := hy j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, mul_nonneg ht.1 b.1, mul_nonneg ht.1 g.1, mul_nonneg ht.1 (sub_nonneg.2 b.2), mul_nonneg ht.1 (sub_nonneg.2 g.2), mul_nonneg (sub_nonneg.2 ht.2) b.1, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 b.2)]
        have T := h.taylor C0.le e1 (x := X - c) (y := c - y) l0 (by rw [norm_sub_rev]; exact hl) far in1 i
        rw [show X - c + (c - y) = X - y by abel] at T
        simp only [map_sum, map_mul, MvPolynomial.eval_C, hQ]
        refine T.trans (le_trans ?_ (up (2 * d + 1) (A := C₂) (by linarith)))
        obtain ⟨u, hu⟩ : ∃ u, u = ‖X - c‖ / l := ⟨_, rfl⟩
        have nx : ‖X - c‖ / 2 = l * (u / 2) := by rw [hu]; field_simp
        have u2 : 2 ≤ u := by rw [hu, le_div_iff₀ l0]; exact far
        rw [nx, ← hu, le_div_iff₀ (by positivity), Real.mul_rpow l0.le (by linarith)]
        have a : (u / 2) ^ e ≤ (1 / 4 * (1 + u)) ^ e := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) e1
        rw [Real.mul_rpow (by norm_num) (by linarith)] at a
        have b : (1 + u) ^ e * (1 + u) ^ (2 * d + 1) ≤ 1 := by
          rw [← Real.rpow_natCast (1 + u) (2 * d + 1), ← Real.rpow_add (by linarith)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have g : l ^ e * l ^ (s + 1) = l ^ (q - 1) := by
          rw [← Real.rpow_natCast l (s + 1), ← Real.rpow_add l0]; congr 1; rw [he]; push_cast; ring
        have w0 : (0:ℝ) < (1 / 4) ^ e := by positivity
        calc _ = C * (l ^ e * l ^ (s + 1)) * ((u / 2) ^ e * (1 + u) ^ (2 * d + 1)) := by ring
          _ ≤ C * l ^ (q - 1) * ((1 / 4) ^ e * ((1 + u) ^ e * (1 + u) ^ (2 * d + 1))) := by
              rw [g, ← mul_assoc ((1 / 4 : ℝ) ^ e)]; have : 0 ≤ 1 + u := by linarith
              gcongr
          _ ≤ C * l ^ (q - 1) * ((1 / 4) ^ e * 1) := by gcongr
          _ = _ := by rw [h2]; ring

/-- **The kernel law with calibration error, upper bound**, under the printed condition. -/
theorem printed_error_upper (hd : 1 ≤ d) (h1 : 1 < q) (h : SmoothField Φ q s C) (C0 : 0 < C) (hs : (2 * d + q : ℝ) ≤ s + 1) : ∃ c, 0 < c ∧
    ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (x : S → Fin d → ℝ) (y : T → Fin d → ℝ), (∀ s, InCube (x s)) → (∀ t, InCube (y t)) →
    ∀ (β : ι → S → ℝ) (α : ι → T → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g t, 0 ≤ α g t) → (∀ g, ∑ s, β g s = 1) → (∀ g, ∑ t, α g t = 1) →
    ∀ (u : ι → S → Fin d → ℝ) (o : ι → T → Fin d → ℝ) (ε : ℝ), (∀ g, ∑ s, β g s * euclid (u g s - x s) ≤ ε) → (∀ g, ∑ t, α g t * euclid (o g t - y t) ≤ ε) →
    ∀ (k : ℕ) (D : ℝ), 1 ≤ k → (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β u v - fieldConc Φ y α o v ≤ D) →
    ∀ w, IsBlend w → fieldConc Φ x β u w - fieldConc Φ y α o w ≤ D + c * ((k:ℝ) ^ (-(1 + q / d)) + ε * (k:ℝ) ^ (-(1 + (q - 1) / d))) := by
  obtain ⟨C', p, hΦ⟩ := h.isField C0 hs
  obtain ⟨c, c0, H⟩ := field_error_upper hd (by linarith : 0 < q - 1) p s
  refine ⟨c, c0, fun ι S T _ _ _ x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hE w hw => ?_⟩
  have := H _ hΦ ι S T x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hE w hw
  rwa [sub_add_cancel] at this

/-- **The kernel law with calibration error, lower bound**, under the printed conditions. The kernel has a density of order `σ` with `2 σ = d + q`. -/
theorem printed_error_lower {σ c₁ c₂ : ℝ} {dens : (Fin d → ℝ) → ℝ} (hd : 1 ≤ d) (h1 : 1 < q) (hσ : 2 * σ = d + q) (c1 : 0 < c₁) (c2 : 0 < c₂) (spec : Spectrum σ c₁ c₂ dens)
    (h : SmoothField Φ q s C) (C0 : 0 < C) (hs : (2 * d + q : ℝ) ≤ s + 1) (ker : ∀ z, fieldKer Φ z = kern dens z) : ∃ c, 0 < c ∧ ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ) (u : S → Fin d → ℝ), (∀ s, InCube (x s)) ∧ (∀ s, InCube (u s)) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * u s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ g, ∑ s, β g s * euclid (u s - x s) ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β (fun _ => u) v - fieldConc Φ x α (fun _ => x) v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * ((k:ℝ) ^ (-(2 * σ / d)) + ε * (k:ℝ) ^ (-((2 * σ - 1) / d))) ≤ fieldConc Φ x β (fun _ => u) w - fieldConc Φ x α (fun _ => x) w := by
  obtain ⟨C', p, hΦ⟩ := h.isField C0 hs
  rw [show q - 1 = 2 * σ - d - 1 by rw [hσ]; ring] at hΦ
  exact kernel_error_lower hd (by linarith) c1 c2 spec p hΦ ker

end BlendAudit
