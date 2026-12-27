import BlendAudit.CellSizes

/-!
# Moments on cells that fit a law

A function is *cellwise smooth* of order `a` if on every small cube of side `ℓ` it is close to a polynomial, up to `C ℓ ^ a` times a factor that decays with the distance of the cube. If two laws
have the same moments on the cells of `CellSizes`, their convolutions with such a function differ by at most a constant times `m ^ (-(1 + a / d))`, at every place. There are at most a constant times
`m` conditions.
-/

open Finset

namespace BlendAudit

variable {d : ℕ}

/-- A point of the unit cube. -/
def InCube (x : Fin d → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Close to a polynomial of degree at most `D` on every small cube, with a decay of power `p` in the distance. -/
def Cellwise (f : (Fin d → ℝ) → ℝ) (a : ℝ) (p D : ℕ) (C : ℝ) : Prop := ∀ (X c : Fin d → ℝ) (l : ℝ), InCube X → InCube c → 0 < l → l ≤ 1 →
  ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ D ∧ ∀ y, InCube y → ‖y - c‖ ≤ l → |f (X - y) - MvPolynomial.eval y P| ≤ C * l ^ a / (1 + ‖X - c‖ / l) ^ p

lemma Cellwise.mono {f : (Fin d → ℝ) → ℝ} {a : ℝ} {p p' D D' : ℕ} {C C' : ℝ} (h : Cellwise f a p D C) (hp : p' ≤ p) (hD : D ≤ D') (hC : C ≤ C') (C0 : 0 ≤ C) : Cellwise f a p' D' C' := fun X c l hX hc l0 l1 => by
  obtain ⟨P, dP, hP⟩ := h X c l hX hc l0 l1
  refine ⟨P, dP.trans hD, fun y hy hl => (hP y hy hl).trans ?_⟩
  have n := norm_nonneg (X - c)
  have : 1 ≤ 1 + ‖X - c‖ / l := by have : 0 ≤ ‖X - c‖ / l := by positivity
                                   linarith
  have C0' : 0 ≤ C' := C0.trans hC
  have : 0 ≤ C' * l ^ a := by positivity
  gcongr

lemma poly_rows {S : Type*} (A : Finset S) (x : S → Fin d → ℝ) (u : S → ℝ) {D : ℕ} (h : ∀ e : Fin d → Fin (D + 1), ∑ s ∈ A, u s * ∏ i, x s i ^ (e i : ℕ) = 0) {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ D) :
    ∑ s ∈ A, u s * MvPolynomial.eval (x s) P = 0 := by
  classical
  simp only [MvPolynomial.eval_eq', mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm => ?_
  have b : ∀ i, m i < D + 1 := fun i => by
    have h1 := (MvPolynomial.le_totalDegree hm).trans hP
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have := single_le_sum (f := fun i => m i) (fun j _ => Nat.zero_le _) (mem_univ i)
    omega
  have := h fun i => ⟨m i, b i⟩
  calc _ = P.coeff m * ∑ s ∈ A, u s * ∏ i, x s i ^ (m i) := by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
    _ = 0 := by rw [this, mul_zero]

section match_
variable {S : Type*} [Fintype S] {x : S → Fin d → ℝ} {M : S → ℝ} {i₀ : ℕ} {α τ : ℝ}

open Classical in
/-- One row for each cell and each monomial. -/
noncomputable def cellRow (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) (D : ℕ) (j : (univ.image (cellKey h)) × (Fin d → Fin (D + 1))) (s : S) : ℝ :=
  if cellKey h s = j.1.1 then ∏ i, x s i ^ (j.2 i : ℕ) else 0

/-- **Matching moments on the cells makes the convolution small everywhere.** -/
lemma cells_match {C₀ : ℝ} (hC₀ : ∀ (F : Finset (Fin d → ℤ)) (X : Fin d → ℝ), ∑ z ∈ F, 1 / (1 + ‖X - fun i => (z i : ℝ)‖) ^ (2 * d) ≤ C₀) (M0 : ∀ s, 0 ≤ M s) (hα : 0 < α) (hτ : 0 < τ)
    (cube : ∀ s, InCube (x s)) (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) {D : ℕ} {b : S → ℝ} (b0 : ∀ s, 0 ≤ b s) (rows : ∀ j, ∑ s, cellRow h D j s * b s = ∑ s, cellRow h D j s * M s)
    {f : (Fin d → ℝ) → ℝ} {C : ℝ} (C0 : 0 ≤ C) (hf : Cellwise f (2 * α) (2 * d) D C) {X : Fin d → ℝ} (hX : InCube X) :
    |∑ s, f (X - x s) * (b s - M s)| ≤ 2 * C * τ * C₀ * (((2:ℝ) ^ i₀)⁻¹ ^ α / (1 - ((2:ℝ)⁻¹) ^ α)) := by
  classical
  have C00 : 0 ≤ C₀ := by simpa using hC₀ ∅ 0
  set K := univ.image (cellKey h) with hK
  let A : ℕ × (Fin d → ℤ) → Finset S := fun κ => univ.filter fun s => cellKey h s = κ
  let l : ℕ → ℝ := fun i => ((2:ℝ) ^ i)⁻¹
  have l0 : ∀ i, 0 < l i := fun i => by positivity
  have l1 : ∀ i, l i ≤ 1 := fun i => inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have rows' : ∀ κ ∈ K, ∀ e : Fin d → Fin (D + 1), ∑ s ∈ A κ, (b s - M s) * ∏ i, x s i ^ (e i : ℕ) = 0 := fun κ hκ e => by
    have r := rows (⟨κ, hκ⟩, e)
    simp only [A, sum_filter]
    rw [← sub_eq_zero, ← sum_sub_distrib] at r
    refine Eq.trans (sum_congr rfl fun s _ => ?_) r
    simp only [cellRow]; split_ifs <;> ring
  have mass : ∀ κ ∈ K, ∑ s ∈ A κ, b s = ∑ s ∈ A κ, M s := fun κ hκ => by
    have := rows' κ hκ fun _ => 0
    simp only [Fin.val_zero, pow_zero, prod_const_one, mul_one, sum_sub_distrib] at this; linarith
  have one : ∀ κ ∈ K, |∑ s ∈ A κ, f (X - x s) * (b s - M s)| ≤ 2 * C * τ * (l κ.1 ^ α * (1 / (1 + ‖(2:ℝ) ^ κ.1 • X - fun i => (κ.2 i : ℝ)‖) ^ (2 * d))) := fun κ hκ => by
    obtain ⟨s₀, -, e₀⟩ := mem_image.1 hκ
    have ek : κ.1 = cellLevel h s₀ := by rw [← e₀]; rfl
    have eb : κ.2 = box x κ.1 s₀ := by rw [ek, ← e₀]; rfl
    let c : Fin d → ℝ := fun i => l κ.1 * κ.2 i
    have p2 : (0:ℝ) < 2 ^ κ.1 := by positivity
    have lp : l κ.1 * 2 ^ κ.1 = 1 := inv_mul_cancel₀ p2.ne'
    have near : ∀ s ∈ A κ, ‖x s - c‖ ≤ l κ.1 := fun s hs => by
      have ks : cellKey h s = κ := (mem_filter.1 hs).2
      have bs : box x κ.1 s = κ.2 := by
        have a := congrArg Prod.fst ks; have b := congrArg Prod.snd ks; simp only [cellKey] at a b; rw [← b, a]
      refine (pi_norm_le_iff_of_nonneg (l0 _).le).2 fun i => ?_
      have z : κ.2 i = ⌊(2:ℝ) ^ κ.1 * x s i⌋ := by rw [← bs]; rfl
      have f1 := Int.floor_le ((2:ℝ) ^ κ.1 * x s i)
      have f2 := Int.lt_floor_add_one ((2:ℝ) ^ κ.1 * x s i)
      rw [← z] at f1 f2
      have e : (x s - c) i = l κ.1 * (2 ^ κ.1 * x s i - κ.2 i) := by simp only [Pi.sub_apply, c]; linear_combination (-(x s i)) * lp
      rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (l0 _).le (by linarith))]
      exact mul_le_of_le_one_right (l0 _).le (by linarith)
    have hc : InCube c := fun i => by
      have z : κ.2 i = ⌊(2:ℝ) ^ κ.1 * x s₀ i⌋ := by rw [eb]; rfl
      have f1 := Int.floor_le ((2:ℝ) ^ κ.1 * x s₀ i)
      have f0 : 0 ≤ κ.2 i := by rw [z]; exact Int.floor_nonneg.2 (mul_nonneg p2.le (cube s₀ i).1)
      rw [← z] at f1
      refine ⟨mul_nonneg (l0 _).le (by exact_mod_cast f0), ?_⟩
      calc l κ.1 * κ.2 i ≤ l κ.1 * (2 ^ κ.1 * x s₀ i) := mul_le_mul_of_nonneg_left f1 (l0 _).le
        _ = x s₀ i := by rw [← mul_assoc, lp, one_mul]
        _ ≤ 1 := (cube s₀ i).2
    obtain ⟨P, dP, hP⟩ := hf X c (l κ.1) hX hc (l0 _) (l1 _)
    set E := C * l κ.1 ^ (2 * α) / (1 + ‖X - c‖ / l κ.1) ^ (2 * d) with hE
    have E0 : 0 ≤ E := by have := l0 κ.1; positivity
    have z := poly_rows (A κ) x (fun s => b s - M s) (rows' κ hκ) dP
    have dist : ‖X - c‖ / l κ.1 = ‖(2:ℝ) ^ κ.1 • X - fun i => (κ.2 i : ℝ)‖ := by
      have : (2:ℝ) ^ κ.1 • X - (fun i => (κ.2 i : ℝ)) = (2:ℝ) ^ κ.1 • (X - c) := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]; linear_combination (κ.2 i : ℝ) * lp
      rw [this, norm_smul, Real.norm_of_nonneg p2.le, div_eq_mul_inv, mul_comm]; simp only [l, inv_inv]
    have light : (∑ s ∈ A κ, M s) * l κ.1 ^ α ≤ τ := by
      have := (level_light h s₀).2
      rw [← key_mass h s₀, e₀, ← ek, ← sum_filter] at this; exact this
    calc _ = |∑ s ∈ A κ, (f (X - x s) - MvPolynomial.eval (x s) P) * (b s - M s)| := by
          congr 1; simp only [sub_mul, sum_sub_distrib]
          have : ∑ s ∈ A κ, MvPolynomial.eval (x s) P * (b s - M s) = 0 := by rw [← z]; exact sum_congr rfl fun s _ => mul_comm _ _
          rw [this, sub_zero]
      _ ≤ ∑ s ∈ A κ, E * (b s + M s) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => by
          rw [abs_mul]; refine mul_le_mul (hP _ (cube s) (near s hs)) ?_ (abs_nonneg _) E0
          rw [abs_le]; have := b0 s; have := M0 s; constructor <;> linarith)
      _ = 2 * E * ∑ s ∈ A κ, M s := by rw [← mul_sum, sum_add_distrib, mass κ hκ]; ring
      _ = 2 * C * ((∑ s ∈ A κ, M s) * l κ.1 ^ α) * (l κ.1 ^ α * (1 / (1 + ‖X - c‖ / l κ.1) ^ (2 * d))) := by
          rw [hE, two_mul α, Real.rpow_add (l0 _)]; ring
      _ ≤ 2 * C * τ * (l κ.1 ^ α * (1 / (1 + ‖X - c‖ / l κ.1) ^ (2 * d))) := by have := l0 κ.1; gcongr
      _ = _ := by rw [dist]
  obtain ⟨n, hn⟩ : ∃ n, ∀ s, cellLevel h s < n := ⟨univ.sup (cellLevel h) + 1, fun s => Nat.lt_succ_of_le (le_sup (f := cellLevel h) (mem_univ s))⟩
  have split : ∑ s, f (X - x s) * (b s - M s) = ∑ κ ∈ K, ∑ s ∈ A κ, f (X - x s) * (b s - M s) :=
    (sum_fiberwise_of_maps_to (fun s _ => mem_image_of_mem (cellKey h) (mem_univ s)) _).symm
  have lv : ∀ κ ∈ K, κ.1 ∈ Finset.Ico i₀ n := fun κ hκ => by
    obtain ⟨s, -, e⟩ := mem_image.1 hκ
    have : κ.1 = cellLevel h s := by rw [← e]; rfl
    rw [this]; exact mem_Ico.2 ⟨(level_light h s).1, hn s⟩
  have T0 : 0 ≤ 2 * C * τ := by positivity
  calc _ ≤ ∑ κ ∈ K, |∑ s ∈ A κ, f (X - x s) * (b s - M s)| := by rw [split]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ κ ∈ K, 2 * C * τ * (l κ.1 ^ α * (1 / (1 + ‖(2:ℝ) ^ κ.1 • X - fun i => (κ.2 i : ℝ)‖) ^ (2 * d))) := sum_le_sum one
    _ = 2 * C * τ * ∑ i ∈ Finset.Ico i₀ n, ∑ κ ∈ K with κ.1 = i, l κ.1 ^ α * (1 / (1 + ‖(2:ℝ) ^ κ.1 • X - fun i => (κ.2 i : ℝ)‖) ^ (2 * d)) := by
        rw [← mul_sum, sum_fiberwise_of_maps_to lv]
    _ ≤ 2 * C * τ * ∑ i ∈ Finset.Ico i₀ n, l i ^ α * C₀ := by
        gcongr with i hi
        have : ∑ κ ∈ K with κ.1 = i, l κ.1 ^ α * (1 / (1 + ‖(2:ℝ) ^ κ.1 • X - fun i => (κ.2 i : ℝ)‖) ^ (2 * d)) =
            l i ^ α * ∑ z ∈ (K.filter fun κ => κ.1 = i).image Prod.snd, 1 / (1 + ‖(2:ℝ) ^ i • X - fun i => (z i : ℝ)‖) ^ (2 * d) := by
          rw [sum_image, mul_sum]
          · exact sum_congr rfl fun κ hκ => by rw [(mem_filter.1 hκ).2]
          · intro κ hκ κ' hκ' e
            exact Prod.ext ((mem_filter.1 hκ).2.trans (mem_filter.1 hκ').2.symm) e
        rw [this]; have := l0 i; gcongr; exact hC₀ _ _
    _ ≤ 2 * C * τ * (((2:ℝ) ^ i₀)⁻¹ ^ α / (1 - ((2:ℝ)⁻¹) ^ α) * C₀) := by
        rw [← sum_mul]; gcongr; exact ratio_sum hα n
    _ = _ := by ring

end match_

/-- **Few rows for all cellwise smooth functions of one order.** -/
theorem moment_rows (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (D : ℕ) : ∃ (B : ℕ) (K : ℝ), 0 < K ∧ ∀ (S : Type) [Fintype S] (x : S → Fin d → ℝ) (M : S → ℝ), (∀ s, InCube (x s)) → (∀ s, 0 ≤ M s) → ∑ s, M s ≤ 1 →
    ∀ m : ℕ, 1 ≤ m → ∃ (J : Type) (_ : Fintype J) (R : J → S → ℝ), Fintype.card J ≤ B * m ∧ ∀ b : S → ℝ, (∀ s, 0 ≤ b s) → (∀ j, ∑ s, R j s * b s = ∑ s, R j s * M s) →
      ∀ (f : (Fin d → ℝ) → ℝ) (C : ℝ), 0 ≤ C → Cellwise f a (2 * d) D C → ∀ X, InCube X → |∑ s, f (X - x s) * (b s - M s)| ≤ K * C * (m:ℝ) ^ (-(1 + a / d)) := by
  classical
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨C₀, C00, hC₀⟩ := lattice_sum d
  set α := a / 2 with hα
  have α0 : 0 < α := by positivity
  set g := 1 - ((2:ℝ)⁻¹) ^ α with hg
  have g0 : 0 < g := by have := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) α0; linarith
  refine ⟨⌈(3:ℝ) ^ d + 2 ^ d / g⌉₊ * (D + 1) ^ d, 2 * C₀ / g, by positivity, fun S _ x M cube M0 M1 m hm => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set r := (m:ℝ) ^ ((d:ℝ)⁻¹) with hr
  have r1 : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
  have rd : r ^ d = m := Real.rpow_inv_natCast_pow m0.le (by omega)
  obtain ⟨i₀, lo, hi⟩ : ∃ i : ℕ, r ≤ 2 ^ i ∧ (2:ℝ) ^ i ≤ 2 * r := by
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near r1 (by norm_num : (1:ℝ) < 2)
    exact ⟨n + 1, h2.le, by rw [pow_succ]; linarith⟩
  set τ := (m:ℝ) ^ (-(1 + α / d)) with hτ
  have τ0 : 0 < τ := by positivity
  have h := light_exists (x := x) (i₀ := i₀) M0 M1 α0 τ0
  have side : ((2:ℝ) ^ i₀)⁻¹ ^ α ≤ (m:ℝ) ^ (-(α / d)) := by
    calc ((2:ℝ) ^ i₀)⁻¹ ^ α ≤ r⁻¹ ^ α := by gcongr
      _ = _ := by rw [hr, ← Real.rpow_neg m0.le, ← Real.rpow_mul m0.le]; congr 1; field_simp
  refine ⟨(univ.image (cellKey h)) × (Fin d → Fin (D + 1)), inferInstance, cellRow h D, ?_, fun b b0 rows f C C0 hf X hX => ?_⟩
  · have c := key_count M0 M1 α0 τ0 cube h
    have : ((univ.image (cellKey h)).card : ℝ) ≤ ⌈(3:ℝ) ^ d + 2 ^ d / g⌉₊ * m := by
      refine c.trans ?_
      calc _ ≤ (3 * r) ^ d + 2 ^ d * ((m:ℝ) ^ (-(α / d)) / g) / τ := by gcongr; linarith
        _ = ((3:ℝ) ^ d + 2 ^ d / g) * m := by
            have pos : 0 < α / d := by positivity
            have : (m:ℝ) ^ (-(α / d)) = m * τ := by
              rw [hτ, ← Real.rpow_one_add' m0.le (by linarith)]; congr 1; ring
            rw [mul_pow, rd, this]; field_simp
        _ ≤ _ := by gcongr; exact Nat.le_ceil _
    have := (by exact_mod_cast this : (univ.image (cellKey h)).card ≤ ⌈(3:ℝ) ^ d + 2 ^ d / g⌉₊ * m)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc _ ≤ (⌈(3:ℝ) ^ d + 2 ^ d / g⌉₊ * m) * (D + 1) ^ d := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  · have := cells_match hC₀ M0 α0 τ0 cube h b0 rows C0 (by rwa [hα, mul_div_cancel₀ _ (two_ne_zero)]) hX
    refine this.trans ?_
    calc _ ≤ 2 * C * τ * C₀ * ((m:ℝ) ^ (-(α / d)) / g) := by gcongr
      _ = 2 * C₀ / g * C * (τ * (m:ℝ) ^ (-(α / d))) := by ring
      _ = _ := by rw [hτ, ← Real.rpow_add m0]; congr 2; rw [hα]; ring

end BlendAudit
