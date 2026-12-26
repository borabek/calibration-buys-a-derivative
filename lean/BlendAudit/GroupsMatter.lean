import BlendAudit.ManyDirections

/-!
# How many groups a win needs in a random model

All vectors of the groups are independent normal vectors in `m` directions, with variance `r / m` for the first model and `1 / m` for the second, and `r < 1`. A blend of `k` groups looks at a normal matrix with `k` columns.
If `k log n` is small compared with `m`, all such matrices stretch every vector by nearly the same factor. So no blend of `k` groups wins.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BlendAudit

/-! ### Linear forms of normal numbers -/

/-- A linear form of independent standard normal numbers is normal. -/
lemma linear_law {ι : Type*} [Fintype ι] (u : ι → ℝ) (h : ∑ i, u i ^ 2 = 1) : HasLaw (fun x : ι → ℝ => ∑ i, u i * x i) (gaussianReal 0 1) (normals ι) := by
  have mea : Measurable fun x : ι → ℝ => ∑ i, u i * x i := by fun_prop
  refine ⟨mea.aemeasurable, ?_⟩
  have : IsProbabilityMeasure ((normals ι).map fun x : ι → ℝ => ∑ i, u i * x i) := (Measure.isProbabilityMeasure_map_iff mea.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map mea.aemeasurable (by fun_prop), charFun_gaussianReal]
  have e : ∀ x : ι → ℝ, Complex.exp ((t:ℂ) * ((∑ i, u i * x i : ℝ) : ℂ) * Complex.I) = ∏ i, Complex.exp (((t * u i : ℝ) : ℂ) * (x i : ℂ) * Complex.I) := fun x => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) => Complex.exp (((t * u i : ℝ) : ℂ) * (y : ℂ) * Complex.I))]
  have o : ∀ i, ∫ y, Complex.exp (((t * u i : ℝ) : ℂ) * (y : ℂ) * Complex.I) ∂(gaussianReal 0 1) = Complex.exp (-(((t * u i : ℝ) : ℂ) ^ 2) / 2) := fun i => by
    rw [← charFun_apply_real, charFun_gaussianReal]; congr 1; simp; ring
  simp only [o]
  rw [← Complex.exp_sum]; congr 1
  have : (∑ i, (u i : ℂ) ^ 2) = 1 := by exact_mod_cast h
  simp only [Complex.ofReal_mul, mul_pow, neg_div, sum_neg_distrib, ← sum_div, ← mul_sum, this]; simp

/-! ### Quadratic forms on a grid -/

section grid
variable {n m : ℕ}

/-- Excess of the mean squared stretch of `u` over its squared length. -/
noncomputable def stretch' (x : Fin m → Fin n → ℝ) (u : Fin n → ℝ) : ℝ := (∑ i, (∑ g, u g * x i g) ^ 2) / m - ∑ g, u g ^ 2

/-- The vector with index `σ`: the entries are multiples of `1/N`, at `k` places. -/
noncomputable def gridVec {k N : ℕ} (σ : Fin k → Fin n × Fin (2 * N + 1)) (g : Fin n) : ℝ := ∑ j, if (σ j).1 = g then (((σ j).2 : ℝ) - N) / N else 0

lemma stretch_diff (x : Fin m → Fin n → ℝ) (u z : Fin n → ℝ) {s : ℝ} (hs : s ≠ 0) :
    stretch' x u - stretch' x z = (stretch' x (fun g => s * (u g - z g) + (u g + z g) / s) - stretch' x (fun g => s * (u g - z g) - (u g + z g) / s)) / 4 := by
  have l : ∀ i, (∑ g, (s * (u g - z g) + (u g + z g) / s) * x i g) ^ 2 - (∑ g, (s * (u g - z g) - (u g + z g) / s) * x i g) ^ 2 = 4 * ((∑ g, u g * x i g) ^ 2 - (∑ g, z g * x i g) ^ 2) := fun i => by
    have a : ∑ g, (s * (u g - z g) + (u g + z g) / s) * x i g = s * (∑ g, u g * x i g - ∑ g, z g * x i g) + (∑ g, u g * x i g + ∑ g, z g * x i g) / s := by
      rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum, sum_div, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
    have b : ∑ g, (s * (u g - z g) - (u g + z g) / s) * x i g = s * (∑ g, u g * x i g - ∑ g, z g * x i g) - (∑ g, u g * x i g + ∑ g, z g * x i g) / s := by
      rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
    rw [a, b]; field_simp; ring
  have p : ∀ g, (s * (u g - z g) + (u g + z g) / s) ^ 2 - (s * (u g - z g) - (u g + z g) / s) ^ 2 = 4 * (u g ^ 2 - z g ^ 2) := fun g => by field_simp; ring
  have L := sum_congr rfl fun i (_ : i ∈ univ) => l i
  have P := sum_congr rfl fun g (_ : g ∈ univ) => p g
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at L P
  have : stretch' x (fun g => s * (u g - z g) + (u g + z g) / s) - stretch' x (fun g => s * (u g - z g) - (u g + z g) / s) = 4 * (stretch' x u - stretch' x z) := by
    unfold stretch'
    have h : ∀ a b c d e f : ℝ, a - b = 4 * (e - f) → (a / m - c) - (b / m - d) = 4 * ((e / m) - (f / m)) - (c - d) := fun a b c d e f h => by
      have : a / m - b / m = 4 * (e / m - f / m) := by rw [← sub_div, h]; ring
      linarith
    rw [h _ _ _ _ _ _ L, P]; ring
  rw [this]; ring

/-- If the form is at most `η` on the grid, it is at most `2 η` on all vectors with at most `k` entries. -/
lemma from_grid (x : Fin m → Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ σ : Fin k → Fin n × Fin (2 * (4 * k) + 1), |stretch' x (gridVec σ)| ≤ η * ∑ g, gridVec σ g ^ 2) {u : Fin n → ℝ} (hu : (supp u).card ≤ k) : |stretch' x u| ≤ 2 * η * ∑ g, u g ^ 2 := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  -- all vectors on one set of places
  let T := supp u
  let Bd : Set ℝ := {K | 0 ≤ K ∧ ∀ y : Fin n → ℝ, (∀ g, g ∉ T → y g = 0) → |stretch' x y| ≤ K * ∑ g, y g ^ 2}
  have ne : Bd.Nonempty := by
    refine ⟨(∑ i, ∑ g, x i g ^ 2) / m + 1, by positivity, fun y _ => ?_⟩
    have c : (∑ i, (∑ g, y g * x i g) ^ 2) / m ≤ (∑ i, ∑ g, x i g ^ 2) / m * ∑ g, y g ^ 2 := by
      rw [div_mul_eq_mul_div, sum_mul]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => by rw [mul_comm]; exact sum_mul_sq_le_sq_mul_sq _ _ _) (Nat.cast_nonneg _)
    have p1 : 0 ≤ (∑ i, (∑ g, y g * x i g) ^ 2) / m := by positivity
    have p2 : 0 ≤ ∑ g, y g ^ 2 := by positivity
    have p3 : 0 ≤ (∑ i, ∑ g, x i g ^ 2) / m * ∑ g, y g ^ 2 := by positivity
    unfold stretch'; exact abs_le.2 ⟨by linarith, by linarith⟩
  have bb : BddBelow Bd := ⟨0, fun K hK => hK.1⟩
  set K := sInf Bd with hK
  have K0 : 0 ≤ K := le_csInf ne fun K hK => hK.1
  have best : ∀ y : Fin n → ℝ, (∀ g, g ∉ T → y g = 0) → |stretch' x y| ≤ K * ∑ g, y g ^ 2 := fun y hy => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have p2 : 0 ≤ ∑ g, y g ^ 2 := by positivity
    have pos : 0 < ε / (∑ g, y g ^ 2 + 1) := by positivity
    have above : sInf Bd < K + ε / (∑ g, y g ^ 2 + 1) := by linarith
    obtain ⟨K', hK', lt⟩ := exists_lt_of_csInf_lt ne above
    refine (hK'.2 y hy).trans ((mul_le_mul_of_nonneg_right lt.le p2).trans ?_)
    rw [add_mul]
    have : ε / (∑ g, y g ^ 2 + 1) * ∑ g, y g ^ 2 ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have step : η + K / 2 ∈ Bd := by
    refine ⟨by positivity, fun y hy => ?_⟩
    -- scale to length one
    set S := ∑ g, y g ^ 2 with hS
    have S0 : 0 ≤ S := by positivity
    rcases S0.eq_or_lt with z | S0
    · have : ∀ g, y g = 0 := fun g => by
        have := (sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg (y g)).1 z.symm g (mem_univ _); simpa using this
      rw [show stretch' x y = 0 by simp [stretch', this], abs_zero]; exact mul_nonneg (by positivity) z.le
    set q := √S with hq
    have q0 : 0 < q := Real.sqrt_pos.2 S0
    have q2 : q ^ 2 = S := Real.sq_sqrt S0.le
    let v : Fin n → ℝ := fun g => y g / q
    have vT : ∀ g, g ∉ T → v g = 0 := fun g hg => by simp [v, hy g hg]
    have v1 : ∑ g, v g ^ 2 = 1 := by simp only [v, div_pow, ← sum_div, q2]; exact div_self S0.ne'
    have sc : stretch' x y = S * stretch' x v := by
      have : ∀ i, ∑ g, v g * x i g = (∑ g, y g * x i g) / q := fun i => by rw [sum_div]; exact sum_congr rfl fun g _ => by simp only [v]; ring
      simp only [stretch', this, div_pow, ← sum_div, q2, v1, ← hS]; field_simp
    have vb : ∀ g, |v g| ≤ 1 := fun g => by
      have := single_le_sum (f := fun g => v g ^ 2) (fun g _ => sq_nonneg _) (mem_univ g)
      rw [v1] at this; exact (sq_le_one_iff_abs_le_one _).1 this
    -- round toward zero
    let N : ℕ := 4 * k
    have N0 : (0:ℝ) < N := by simp only [N]; push_cast; linarith
    have rd : ∀ g, ∃ a : Fin (2 * N + 1), |v g - ((a:ℝ) - N) / N| ≤ 1 / N ∧ |((a:ℝ) - N) / N| ≤ |v g| ∧ (v g = 0 → ((a:ℝ) - N) / N = 0) := fun g => by
      have f1 := Nat.floor_le (show 0 ≤ (N:ℝ) * |v g| by positivity)
      have f2 := (Nat.lt_floor_add_one ((N:ℝ) * |v g|)).le
      have f3 : ⌊(N:ℝ) * |v g|⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith [vb g])
      have f4 : ((⌊(N:ℝ) * |v g|⌋₊:ℕ):ℝ) / N ≤ |v g| := by rw [div_le_iff₀ N0]; linarith
      have f5 : |v g| - ((⌊(N:ℝ) * |v g|⌋₊:ℕ):ℝ) / N ≤ 1 / N := by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ N0]; linarith
      have f6 : (0:ℝ) ≤ ((⌊(N:ℝ) * |v g|⌋₊:ℕ):ℝ) / N := by positivity
      rcases le_total 0 (v g) with c | c
      · refine ⟨⟨N + ⌊(N:ℝ) * |v g|⌋₊, by omega⟩, ?_, ?_, fun z => by simp [z]⟩
        · push_cast; rw [add_sub_cancel_left]; rw [abs_of_nonneg c] at f4 f5 ⊢; rw [abs_of_nonneg (by linarith)]; exact f5
        · push_cast; rw [add_sub_cancel_left, abs_of_nonneg f6]; exact f4
      · refine ⟨⟨N - ⌊(N:ℝ) * |v g|⌋₊, by omega⟩, ?_, ?_, fun z => by simp [z]⟩
        · push_cast [Nat.cast_sub f3]; rw [sub_sub_cancel_left, neg_div, sub_neg_eq_add]; rw [abs_of_nonpos c] at f4 f5 f6 ⊢; exact abs_le.2 ⟨by linarith, by linarith⟩
        · push_cast [Nat.cast_sub f3]; rw [sub_sub_cancel_left, neg_div, abs_neg, abs_of_nonneg f6]; exact f4
    choose a a1 a2 a3 using rd
    let z : Fin n → ℝ := fun g => ((a g:ℝ) - N) / N
    have zT : ∀ g, g ∉ T → z g = 0 := fun g hg => a3 g (vT g hg)
    -- the rounded vector is on the grid
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin k → Fin n × Fin (2 * N + 1), gridVec σ = z := by
      have nn : T.Nonempty := by
        by_contra c; rw [not_nonempty_iff_eq_empty] at c
        have : ∑ g, v g ^ 2 = 0 := sum_eq_zero fun g _ => by rw [vT g (by rw [c]; simp)]; norm_num
        linarith
      obtain ⟨g₀, -⟩ := nn
      let em := T.equivFin.symm
      refine ⟨fun j => if hj : j.val < T.card then ((em ⟨j, hj⟩).1, a (em ⟨j, hj⟩).1) else (g₀, ⟨N, by omega⟩), funext fun g => ?_⟩
      unfold gridVec
      by_cases hg : g ∈ T
      · let j₀ : Fin k := ⟨(T.equivFin ⟨g, hg⟩).val, lt_of_lt_of_le (T.equivFin ⟨g, hg⟩).2 hu⟩
        rw [sum_eq_single j₀ (fun j _ hj => ?_) fun h => absurd (mem_univ _) h]
        · have : j₀.val < T.card := (T.equivFin ⟨g, hg⟩).2
          have e : em ⟨j₀.val, this⟩ = ⟨g, hg⟩ := by simp only [em, j₀]; exact T.equivFin.symm_apply_apply _
          simp only [this, dif_pos, e, if_true, z]
        · by_cases c : j.val < T.card
          · simp only [c, dif_pos]
            have ng : (em ⟨j, c⟩).1 ≠ g := fun e => by
              have h1 : (⟨j, c⟩ : Fin T.card) = T.equivFin ⟨g, hg⟩ := by rw [← T.equivFin.symm_apply_eq]; exact Subtype.ext e
              have h2 : j.val = (T.equivFin ⟨g, hg⟩).val := by rw [← h1]
              exact hj (Fin.ext h2)
            rw [if_neg ng]
          · simp [c]
      · rw [zT g hg]
        refine sum_eq_zero fun j _ => ?_
        by_cases c : j.val < T.card
        · have ng : (em ⟨j, c⟩).1 ≠ g := fun e => hg (by rw [← e]; exact (em ⟨j, c⟩).2)
          simp only [c, dif_pos]; rw [if_neg ng]
        · simp [c]
    have zs : ∑ g, z g ^ 2 ≤ 1 := by rw [← v1]; exact sum_le_sum fun g _ => sq_le_sq.2 (a2 g)
    have dz : ∑ g, (v g - z g) ^ 2 ≤ 1 / 16 := by
      calc _ = ∑ g ∈ T, (v g - z g) ^ 2 := (sum_subset (subset_univ _) fun g _ hg => by rw [vT g hg, zT g hg]; norm_num).symm
        _ ≤ ∑ _g ∈ T, (1 / (N:ℝ)) ^ 2 := sum_le_sum fun g _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (a1 g) 2
        _ = T.card * (1 / (N:ℝ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ k * (1 / (N:ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)
        _ ≤ _ := by simp only [N]; push_cast; rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have par : ∑ g, (v g + z g) ^ 2 ≤ 4 := by
      have e : ∑ g, (v g + z g) ^ 2 = 2 * ∑ g, v g ^ 2 + 2 * ∑ g, z g ^ 2 - ∑ g, (v g - z g) ^ 2 := by simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
      have : 0 ≤ ∑ g, (v g - z g) ^ 2 := by positivity
      rw [e, v1]; linarith
    set s := √8 with hs
    have s2 : s ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have s0 : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have b1 := abs_le.1 (best (fun g => s * (v g - z g) + (v g + z g) / s) fun g hg => by simp [vT g hg, zT g hg])
    have b2 := abs_le.1 (best (fun g => s * (v g - z g) - (v g + z g) / s) fun g hg => by simp [vT g hg, zT g hg])
    have tot : ∑ g, (s * (v g - z g) + (v g + z g) / s) ^ 2 + ∑ g, (s * (v g - z g) - (v g + z g) / s) ^ 2 ≤ 2 := by
      have e : ∑ g, (s * (v g - z g) + (v g + z g) / s) ^ 2 + ∑ g, (s * (v g - z g) - (v g + z g) / s) ^ 2 = 2 * s ^ 2 * ∑ g, (v g - z g) ^ 2 + 2 / s ^ 2 * ∑ g, (v g + z g) ^ 2 := by
        rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by field_simp; ring
      rw [e, s2]; linarith
    have tK := mul_le_mul_of_nonneg_left tot K0
    have df := stretch_diff x v z s0
    have hz := h σ
    rw [show gridVec σ = z from hσ] at hz
    have hz := abs_le.1 (hz.trans (mul_le_mul_of_nonneg_left zs hη))
    rw [sc, abs_mul, abs_of_pos S0, mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) S0.le <;> linarith
  have := csInf_le bb step
  have K2 : K ≤ 2 * η := by linarith
  exact (best u fun g hg => by simpa [T, supp] using hg).trans (mul_le_mul_of_nonneg_right K2 (by positivity))

/-- One vector: the form is small with high probability. -/
lemma stretch_tail (hm : 1 ≤ m) (b : Bool) (u : Fin n → ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    (gaussNoise n m).real {ω | η * ∑ g, u g ^ 2 < |stretch' (fun i g => ω i (b, g)) u|} ≤ 2 * Real.exp (-(m * η ^ 2 / 8)) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set S := ∑ g, u g ^ 2 with hS
  have S0 : 0 ≤ S := by positivity
  rcases S0.eq_or_lt with z | S0
  · have : ∀ g, u g = 0 := fun g => by
      have := (sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg (u g)).1 z.symm g (mem_univ _); simpa using this
    have : {ω : Fin m → Bool × Fin n → ℝ | η * S < |stretch' (fun i g => ω i (b, g)) u|} = ∅ := by
      ext ω; simp [stretch', this, ← z]
    rw [this, measureReal_empty]; positivity
  set q := √S with hq
  have q0 : 0 < q := Real.sqrt_pos.2 S0
  have q2 : q ^ 2 = S := Real.sq_sqrt S0.le
  let c : Bool × Fin n → ℝ := fun p => if p.1 = b then u p.2 / q else 0
  have form : ∀ y : Bool × Fin n → ℝ, ∑ p, c p * y p = (∑ g, u g * y (b, g)) / q := fun y => by
    rw [Fintype.sum_prod_type, sum_eq_single b (fun b' _ hb => by simp [c, hb]) fun h => absurd (mem_univ _) h, sum_div]
    exact sum_congr rfl fun g _ => by simp [c]; ring
  have c1 : ∑ p, c p ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, sum_eq_single b (fun b' _ hb => by simp [c, hb]) fun h => absurd (mem_univ _) h]
    simp only [c, if_true, div_pow, ← sum_div, q2]; exact div_self S0.ne'
  refine (measureReal_mono fun ω hω => ?_).trans (squares_tail (noise_indep (n := n) (m := m) (φ := fun y => ∑ p, c p * y p) (by fun_prop)) (fun i => by fun_prop) (noise_law (linear_law c c1)) h0.le h1)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have e : stretch' (fun i g => ω i (b, g)) u = S * (∑ i, ((∑ p, c p * ω i p) ^ 2 - 1)) / m := by
    simp only [form, stretch', div_pow, sum_sub_distrib, ← sum_div, q2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← hS]; field_simp
  rw [e, abs_div, abs_mul, abs_of_pos S0, abs_of_pos m0, lt_div_iff₀ m0] at hω
  refine le_of_mul_le_mul_left ?_ S0
  nlinarith

end grid

/-! ### The theorem -/

section
variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared length of a blend in terms of the numbers. -/
lemma groupVec_sq (hm : 1 ≤ m) {e : Fin m → H} (he : Orthonormal ℝ e) {r : ℝ} (hr : 0 < r) (ω : Fin m → Bool × Fin n → ℝ) (v : Fin n → ℝ) (b : Bool) :
    ‖∑ g, v g • groupVec e r (fun _ => 0) ω b g‖ ^ 2 = size r b * (stretch' (fun i g => ω i (b, g)) v + ∑ g, v g ^ 2) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have s0 : 0 < size r b := by cases b <;> simp [size, hr]
  have e1 : ∑ g, v g • groupVec e r (fun _ => 0) ω b g = ∑ i, (√(size r b / m) * ∑ g, v g * ω i (b, g)) • e i := by
    simp only [groupVec, zero_add, smul_sum, smul_smul, mul_sum, sum_smul]; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by congr 1; ring
  have ip := he.inner_sum (fun i => √(size r b / m) * ∑ g, v g * ω i (b, g)) (fun i => √(size r b / m) * ∑ g, v g * ω i (b, g)) univ
  rw [e1, ← real_inner_self_eq_norm_sq, ip]
  simp only [conj_trivial, stretch', sub_add_cancel]
  rw [← mul_div_assoc, mul_div_right_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have sq := Real.mul_self_sqrt (div_nonneg s0.le m0.le)
  calc _ = √(size r b / m) * √(size r b / m) * (∑ g, v g * ω i (b, g)) ^ 2 := by ring
    _ = _ := by rw [sq]

/-- The win in terms of the numbers. -/
lemma noiseWin_eq (hm : 1 ≤ m) {e : Fin m → H} (he : Orthonormal ℝ e) {r : ℝ} (hr : 0 < r) (ω : Fin m → Bool × Fin n → ℝ) (v : Fin n → ℝ) :
    noiseWin e r (fun _ => 0) ω v = 2 * (r * (stretch' (fun i g => ω i (true, g)) v + ∑ g, v g ^ 2) - (stretch' (fun i g => ω i (false, g)) v + ∑ g, v g ^ 2)) := by
  rw [noiseWin, groupVec_sq hm he hr, groupVec_sq hm he hr]; simp [size]

/-- With high probability the form is small on the whole grid, for both models. -/
lemma all_grids {n m k : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) (kp : 0 < k) (kn : k ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h1 : (k:ℝ) * Real.log n ≤ (1 - r) ^ 2 / 1000 * m) :
    1 - 1 / (n:ℝ) ≤ (gaussNoise n m).real {ω | ∀ (b : Bool) (σ : Fin k → Fin n × Fin (2 * (4 * k) + 1)), |stretch' (fun i g => ω i (b, g)) (gridVec σ)| ≤ (1 - r) / 4 * ∑ g, gridVec σ g ^ 2} := by
  classical
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set L := Real.log n with hL
  set η := (1 - r) / 4 with hη
  have η0 : 0 < η := by rw [hη]; linarith
  let B : Bool × (Fin k → Fin n × Fin (2 * (4 * k) + 1)) → Set (Fin m → Bool × Fin n → ℝ) := fun j => {ω | η * ∑ g, gridVec j.2 g ^ 2 < |stretch' (fun i g => ω i (j.1, g)) (gridVec j.2)|}
  have mB : ∀ j, MeasurableSet (B j) := fun j => measurableSet_lt measurable_const (by unfold stretch'; fun_prop)
  have ex : 2 * Real.exp (-(m * η ^ 2 / 8)) ≤ 2 * (1 / (n:ℝ) ^ (7 * k)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [show (1:ℝ) / (n:ℝ) ^ (7 * k) = Real.exp (-(((7 * k : ℕ) : ℝ) * L)) by rw [Real.exp_neg, Real.exp_nat_mul, hL, Real.exp_log n0, one_div]]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : m * η ^ 2 / 8 = (1 - r) ^ 2 / 128 * m := by rw [hη]; ring
    rw [this]; push_cast
    have : 0 ≤ (1 - r) ^ 2 * m := by positivity
    nlinarith
  have bad : (gaussNoise n m).real (⋃ j, B j) ≤ 1 / n := by
    refine (measureReal_iUnion_fintype_le B).trans ((sum_le_sum fun j _ => (stretch_tail hm j.1 (gridVec j.2) η0 (by rw [hη]; linarith)).trans ex).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have c1 : ((n * (2 * (4 * k) + 1) : ℕ):ℝ) ≤ (n:ℝ) ^ 4 := by
      have : n * (2 * (4 * k) + 1) ≤ n ^ 4 := by
        have h1 : 2 * (4 * k) + 1 ≤ 9 * n := by omega
        have h2 : 9 * n ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_right n (Nat.mul_le_mul hn hn)]
        calc _ ≤ n * n ^ 3 := Nat.mul_le_mul_left _ (h1.trans h2)
          _ = _ := by ring
      exact_mod_cast this
    have c2 : (((n * (2 * (4 * k) + 1)) ^ k : ℕ):ℝ) ≤ (n:ℝ) ^ (4 * k) := by
      rw [Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) c1 k
    rw [Nat.cast_mul]
    calc _ ≤ ((2:ℕ):ℝ) * (n:ℝ) ^ (4 * k) * (2 * (1 / (n:ℝ) ^ (7 * k))) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c2 (by norm_num)) (by positivity)
      _ = 4 / (n:ℝ) ^ (3 * k) := by rw [show 7 * k = 4 * k + 3 * k by ring, pow_add]; push_cast; field_simp; norm_num
      _ ≤ 4 / (n:ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
      _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) n0]; nlinarith [mul_le_mul n3 n3 (by norm_num) n0.le, mul_nonneg n0.le n0.le]
  have good : 1 - 1 / (n:ℝ) ≤ (gaussNoise n m).real (⋃ j, B j)ᶜ := by rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion mB)]; linarith
  exact good.trans (measureReal_mono fun ω hω b σ => not_lt.1 fun h => hω (Set.mem_iUnion.2 ⟨(b, σ), h⟩))

/-- **A win needs many groups.** Let `r < 1`. With probability at least `1 - 1/n`, every blend on which the second model loses uses at least `(1 - r)² / 1000 · m / log n` groups. -/
theorem win_needs_groups (hn : 3 ≤ n) (hm : 1 ≤ m) {e : Fin m → H} (he : Orthonormal ℝ e) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 - 1 / (n:ℝ) ≤ (gaussNoise n m).real {ω | ∀ v, IsBlend v → 0 < noiseWin e r (fun _ => 0) ω v → (1 - r) ^ 2 / 1000 * (m / Real.log n) ≤ (supp v).card} := by
  classical
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set L := Real.log n with hL
  have L0 : 0 < L := Real.log_pos (by linarith)
  set K := (1 - r) ^ 2 / 1000 * (m / L) with hK
  have r0 : 0 < 1 - r := by linarith
  have K0 : 0 < K := by positivity
  set k := min (⌈K⌉₊ - 1) n with hk
  have big : ∀ c : ℕ, c ≤ n → k < c → K ≤ c := fun c hc h => by
    have : ⌈K⌉₊ ≤ c := by omega
    exact Nat.ceil_le.1 this
  rcases Nat.eq_zero_or_pos k with z | kp
  · -- one group is enough for the claim
    have : {ω : Fin m → Bool × Fin n → ℝ | ∀ v, IsBlend v → 0 < noiseWin e r (fun _ => 0) ω v → K ≤ (supp v).card} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω v hv _ => big _ (by simpa using card_le_univ (supp v)) ?_
      rw [z]
      by_contra c
      have c : supp v = ∅ := card_eq_zero.1 (by omega)
      have z : ∀ g, v g = 0 := fun g => by
        by_contra h
        have : g ∈ supp v := by simp [supp, h]
        rw [c] at this; simp at this
      have : ∑ g, v g = 0 := sum_eq_zero fun g _ => z g
      linarith [hv.2]
    rw [this, probReal_univ]; have : 0 < 1 / (n:ℝ) := by positivity
    linarith
  have kn : k ≤ n := min_le_right _ _
  have kK : (k:ℝ) ≤ K := by
    have h1 : k + 1 ≤ ⌈K⌉₊ := by omega
    have h2 : ((k:ℕ):ℝ) + 1 ≤ ⌈K⌉₊ := by exact_mod_cast h1
    linarith [Nat.ceil_lt_add_one K0.le]
  set η := (1 - r) / 4 with hη
  have η0 : 0 < η := by rw [hη]; linarith
  have h1 : (k:ℝ) * L ≤ (1 - r) ^ 2 / 1000 * m := by
    calc _ ≤ K * L := mul_le_mul_of_nonneg_right kK L0.le
      _ = _ := by rw [hK]; field_simp
  refine (all_grids hn hm kp kn hr hr1 h1).trans (measureReal_mono fun ω hω v hv win => ?_)
  have ctl : ∀ b, (supp v).card ≤ k → |stretch' (fun i g => ω i (b, g)) v| ≤ 2 * η * ∑ g, v g ^ 2 := fun b c =>
    from_grid _ kp η0.le (hω b) c
  by_contra c
  have c : (supp v).card ≤ k := by by_contra h; exact c (big _ (by simpa using card_le_univ (supp v)) (by omega))
  rw [noiseWin_eq hm he hr] at win
  have a := (abs_le.1 (ctl true c)).2; have b := (abs_le.1 (ctl false c)).1
  have S0 : 0 ≤ ∑ g, v g ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left a hr.le
  have key : r * (2 * η * ∑ g, v g ^ 2) + 2 * η * ∑ g, v g ^ 2 ≤ (1 - r) * ∑ g, v g ^ 2 := by
    have : r * (2 * η) + 2 * η ≤ 1 - r := by rw [hη]; nlinarith
    nlinarith
  linarith

end

end BlendAudit
