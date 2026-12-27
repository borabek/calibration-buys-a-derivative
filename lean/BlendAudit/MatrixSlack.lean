import BlendAudit.GaussPairs

/-!
# The matrix condition of the random model

`defect T S = tr S_T - log det S_T - |T|` for the block `S_T` of a matrix on the set `T`. It is the price of a tuple whose empirical covariance on `T` is `S_T`.
-/

open Matrix Filter Topology Set
open scoped MatrixOrder

namespace BlendAudit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal projection to `T`. -/
def proj (T : ι → Prop) [DecidablePred T] : Matrix ι ι ℝ := diagonal fun i => if T i then 1 else 0

variable (T : ι → Prop) [DecidablePred T]

lemma proj_sq : proj T * proj T = proj T := by
  rw [proj, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

lemma onSet_eq (S : Matrix ι ι ℝ) : onSet T S = 1 + proj T * (S - 1) * proj T := rfl

lemma onSet_quad (S : Matrix ι ι ℝ) (x : ι → ℝ) : x ⬝ᵥ onSet T S *ᵥ x = x ⬝ᵥ x + ((proj T *ᵥ x) ⬝ᵥ S *ᵥ (proj T *ᵥ x) - (proj T *ᵥ x) ⬝ᵥ (proj T *ᵥ x)) := by
  have tr : (proj T)ᵀ = proj T := by rw [proj, diagonal_transpose]
  rw [onSet_eq, add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (proj T), ← mulVec_transpose, tr, sub_mulVec, one_mulVec, dotProduct_sub]

variable {T} in
lemma onSet_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) : (onSet T S).PosDef := by
  have tr : (proj T)ᵀ = proj T := by rw [proj, diagonal_transpose]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · have h : Sᵀ = S := by have := hS.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, onSet_eq]
    simp only [transpose_add, transpose_one, transpose_mul, transpose_sub, h, tr, Matrix.mul_assoc]
  · rw [star_trivial, onSet_quad]
    have e : ∀ i, (proj T *ᵥ x) i = if T i then x i else 0 := fun i => by rw [proj, mulVec_diagonal]; split_ifs <;> simp
    have le : (proj T *ᵥ x) ⬝ᵥ (proj T *ᵥ x) ≤ x ⬝ᵥ x := Finset.sum_le_sum fun i _ => by rw [e]; split_ifs; exacts [le_rfl, by rw [zero_mul]; exact mul_self_nonneg _]
    by_cases h : proj T *ᵥ x = 0
    · rw [h]; simp only [zero_dotProduct, sub_zero, add_zero]
      have := dotProduct_star_self_pos_iff.2 hx; rwa [star_trivial] at this
    · have := hS.dotProduct_mulVec_pos h
      rw [star_trivial] at this; linarith

/-- The price of the matrix `S` on the set `T`. -/
noncomputable def defect (S : Matrix ι ι ℝ) : ℝ := (onSet T S).trace - Fintype.card ι - Real.log (onSet T S).det

variable {T} in
/-- The matrix `1 - M⁻¹` lives on `T`. -/
lemma lives {S : Matrix ι ι ℝ} (hS : S.PosDef) : proj T * (1 - (onSet T S)⁻¹) * proj T = 1 - (onSet T S)⁻¹ := by
  set M := onSet T S with hM
  have u := isUnit_iff_ne_zero.2 (onSet_pos (T := T) hS).det_pos.ne'
  have pM : proj T * (M - 1) = M - 1 := by rw [hM, onSet_eq, add_sub_cancel_left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_sq]
  have Mp : (M - 1) * proj T = M - 1 := by rw [hM, onSet_eq, add_sub_cancel_left, Matrix.mul_assoc, proj_sq]
  have l : 1 - M⁻¹ = (M - 1) * M⁻¹ := by rw [Matrix.sub_mul, mul_nonsing_inv _ u, Matrix.one_mul]
  have r : 1 - M⁻¹ = M⁻¹ * (M - 1) := by rw [Matrix.mul_sub, nonsing_inv_mul _ u, Matrix.mul_one]
  have a : proj T * (1 - M⁻¹) = 1 - M⁻¹ := by rw [l, ← Matrix.mul_assoc, pM]
  rw [a, r, Matrix.mul_assoc, Mp]

variable {T} in
lemma slope_self {S : Matrix ι ι ℝ} (hS : S.PosDef) : slope (onSet T S) S = defect T S := by
  set M := onSet T S with hM
  have u := isUnit_iff_ne_zero.2 (onSet_pos (T := T) hS).det_pos.ne'
  have e : proj T * S * proj T = proj T * M * proj T := by
    rw [hM, onSet_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc, proj_sq]
    simp only [Matrix.mul_assoc, proj_sq]; abel
  have t : ∀ G : Matrix ι ι ℝ, ((1 - M⁻¹) * G).trace = ((1 - M⁻¹) * (proj T * G * proj T)).trace := fun G => by
    conv_lhs => rw [hM, ← lives hS, ← hM]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [slope, defect, ← hM, t, e, ← t, Matrix.sub_mul, nonsing_inv_mul _ u, Matrix.one_mul, trace_sub, trace_one]

variable {T} in
/-- The slope only sees the entries on `T`. -/
lemma slope_congr {S : Matrix ι ι ℝ} (hS : S.PosDef) {G G' : Matrix ι ι ℝ} (h : ∀ i j, T i → T j → G i j = G' i j) : slope (onSet T S) G = slope (onSet T S) G' := by
  have e : proj T * G * proj T = proj T * G' * proj T := by
    ext i j; simp only [proj, diagonal_mul, mul_diagonal]
    by_cases hi : T i <;> by_cases hj : T j <;> simp [hi, hj, h]
  have t : ∀ G : Matrix ι ι ℝ, ((1 - (onSet T S)⁻¹) * G).trace = ((1 - (onSet T S)⁻¹) * (proj T * G * proj T)).trace := fun G => by
    conv_lhs => rw [← lives hS]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [slope, slope, t, e, ← t]

lemma onSet_cont : Continuous fun S : Matrix ι ι ℝ => onSet T S := by unfold onSet; fun_prop

lemma slope_cont (S : Matrix ι ι ℝ) : Continuous fun G : Matrix ι ι ℝ => slope S G := by
  unfold slope; exact (Continuous.matrix_trace (by fun_prop)).sub continuous_const

variable {T} in
/-- **A test for a matrix that costs too much.** -/
theorem price_test {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {c : ℝ} (h : (onSet T G).det < Real.exp ((onSet T G).trace - Fintype.card ι - c)) :
    ∃ δ : ℝ, 0 < δ ∧ (G + δ • (1 : Matrix ι ι ℝ)).PosDef ∧ ∃ d, c < d ∧ d < slope (onSet T (G + δ • 1)) G := by
  let R : ℝ → Matrix ι ι ℝ := fun δ => G + δ • 1
  have pos : ∀ δ, 0 < δ → (R δ).PosDef := fun δ δ0 => PosDef.posSemidef_add hG (PosDef.one.smul δ0)
  have cR : Continuous fun δ => onSet T (R δ) := (onSet_cont T).comp (by simp only [R]; fun_prop)
  have R0 : R 0 = G := by simp [R]
  have low : ∀ δ, 0 < δ → (onSet T (R δ)).trace - Fintype.card ι - Real.log (onSet T (R δ)).det - δ * Fintype.card ι ≤ slope (onSet T (R δ)) G := fun δ δ0 => by
    have s := slope_self (T := T) (pos δ δ0)
    have e : slope (onSet T (R δ)) (R δ) = slope (onSet T (R δ)) G + δ * (1 - (onSet T (R δ))⁻¹).trace := by
      simp only [slope, R]; rw [Matrix.mul_add, trace_add, mul_smul_comm, Matrix.mul_one, trace_smul, smul_eq_mul]; ring
    have t : 0 ≤ ((onSet T (R δ))⁻¹).trace := (onSet_pos (T := T) (pos δ δ0)).inv.posSemidef.trace_nonneg
    rw [trace_sub, trace_one] at e
    rw [e, defect] at s
    nlinarith [mul_nonneg δ0.le t]
  -- a number between
  have lim : ∀ᶠ δ in 𝓝[>] (0:ℝ), (onSet T (R δ)).det < Real.exp ((onSet T (R δ)).trace - Fintype.card ι - δ * Fintype.card ι - (c + δ)) := by
    have c1 : Continuous fun δ => (onSet T (R δ)).det := cR.matrix_det
    have c2 : Continuous fun δ => Real.exp ((onSet T (R δ)).trace - Fintype.card ι - δ * Fintype.card ι - (c + δ)) := by have := cR.matrix_trace; fun_prop
    refine nhdsWithin_le_nhds ((c1.continuousAt (x := 0)).eventually_lt (c2.continuousAt (x := 0)) ?_)
    simp only [R0, zero_mul, sub_zero, add_zero]; exact h
  obtain ⟨δ, h1, δ0⟩ := (lim.and self_mem_nhdsWithin).exists
  have δ0 : 0 < δ := δ0
  refine ⟨δ, δ0, pos δ δ0, c + δ, by linarith, ?_⟩
  change _ < slope (onSet T (R δ)) G
  have := (Real.log_lt_iff_lt_exp (onSet_pos (T := T) (pos δ δ0)).det_pos).2 h1
  linarith [low δ δ0]

/-! ### Mixing with the identity makes the price smaller -/

lemma onSet_mix (S : Matrix ι ι ℝ) (s : ℝ) : onSet T ((1 - s) • S + s • 1) = (1 - s) • onSet T S + s • 1 := by
  rw [onSet_eq, onSet_eq]
  have : (1 - s) • S + s • (1 : Matrix ι ι ℝ) - 1 = (1 - s) • (S - 1) := by rw [smul_sub, sub_smul 1 s (1 : Matrix ι ι ℝ), one_smul]; abel
  rw [this, mul_smul_comm, smul_mul_assoc, smul_add, sub_smul 1 s (1 : Matrix ι ι ℝ), one_smul]; abel

lemma det_mix {M : Matrix ι ι ℝ} (hM : M.PosDef) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : (1 - s) * Real.log M.det ≤ Real.log ((1 - s) • M + s • (1 : Matrix ι ι ℝ)).det := by
  have h := hM.isHermitian
  have ev := hM.eigenvalues_pos
  have d1 : M.det = ∏ i, h.eigenvalues i := by simpa using h.det_eq_prod_eigenvalues
  have spec := h.spectral_theorem
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have UU : U * star U = 1 := Unitary.mul_star_self_of_mem h.eigenvectorUnitary.2
  have M' : M = U * diagonal h.eigenvalues * star U := by
    have := spec; simpa [Unitary.conjStarAlgAut_apply] using this
  have e : (1 - s) • M + s • (1 : Matrix ι ι ℝ) = U * diagonal (fun i => (1 - s) * h.eigenvalues i + s) * star U := by
    have : diagonal (fun i => (1 - s) * h.eigenvalues i + s) = (1 - s) • diagonal h.eigenvalues + s • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases k : i = j
      · subst k; simp
      · simp [k]
    rw [this, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, UU, ← M']
  have d2 : ((1 - s) • M + s • (1 : Matrix ι ι ℝ)).det = ∏ i, ((1 - s) * h.eigenvalues i + s) := by
    have du : U.det * (star U).det = 1 := by rw [← det_mul, UU, det_one]
    rw [e, det_mul, det_mul, det_diagonal]; linear_combination (∏ i, ((1 - s) * h.eigenvalues i + s)) * du
  have p : ∀ i, 0 < (1 - s) * h.eigenvalues i + s := fun i => by
    rcases s0.eq_or_lt with k | k
    · rw [← k]; simpa using ev i
    · have := mul_nonneg (sub_nonneg.2 s1) (ev i).le; linarith
  rw [d1, d2, Real.log_prod fun i _ => (ev i).ne', Real.log_prod fun i _ => (p i).ne', Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (ev i)) (Set.mem_Ioi.2 one_pos) (sub_nonneg.2 s1) s0 (by ring)
  simpa [Real.log_one] using this

variable {T} in
theorem defect_mix {S : Matrix ι ι ℝ} (hS : S.PosDef) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : defect T ((1 - s) • S + s • 1) ≤ (1 - s) * defect T S := by
  have := det_mix (onSet_pos (T := T) hS) s0 s1
  rw [defect, defect, onSet_mix, trace_add, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  nlinarith

end BlendAudit
