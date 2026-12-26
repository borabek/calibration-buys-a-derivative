import BlendAudit.NearUnbiased

/-!
# Copositive matrices of order at most four

Diananda's theorem: such a matrix is a positive semidefinite matrix plus a matrix with nonnegative entries. So with at most four groups the conic certificate is exact.

The proof is by duality. A positive semidefinite matrix with nonnegative entries is a Gram matrix of vectors `V i`. In the plane these vectors fit into a quadrant. In higher dimension there is a symmetric direction with trace zero that keeps the zeros of the matrix, and moving along it in both directions lowers the dimension or adds a zero.
-/

open Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace BlendAudit

/-- The quadratic form is nonnegative on nonnegative vectors. -/
def CoPos {n : ℕ} (Q : Fin n → Fin n → ℝ) : Prop := ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) → 0 ≤ ∑ i, ∑ j, y i * y j * Q i j

/-- Gram matrix. -/
def gramOf {n : ℕ} {κ : Type} [Fintype κ] (V : Fin n → κ → ℝ) (i j : Fin n) : ℝ := ∑ c, V i c * V j c

section dual
variable {n : ℕ} {Q : Fin n → Fin n → ℝ} {κ : Type} [Fintype κ]

lemma gramOf_comm (V : Fin n → κ → ℝ) (i j : Fin n) : gramOf V i j = gramOf V j i := sum_congr rfl fun _ _ => mul_comm _ _

lemma gramOf_self (V : Fin n → κ → ℝ) (i : Fin n) : 0 ≤ gramOf V i i := sum_nonneg fun _ _ => mul_self_nonneg _

/-- **Dimension two.** The vectors fit into a quadrant. -/
lemma plane_good (hQ : CoPos Q) (z : Fin n → ℂ) (h : ∀ i j, 0 ≤ (z i * star (z j)).re) : 0 ≤ ∑ i, ∑ j, (z i * star (z j)).re * Q i j := by
  classical
  by_cases zero : ∀ i, z i = 0
  · simp [zero]
  push Not at zero
  obtain ⟨a, ha⟩ := zero
  -- the vectors as seen from the first one
  let p : Fin n → ℂ := fun i => z i * star (z a)
  have pa : p a ≠ 0 := mul_ne_zero ha (star_ne_zero.2 ha)
  have p0 : ∀ i, 0 ≤ (p i).re := fun i => h i a
  have pp : ∀ i j, (p i * star (p j)).re = Complex.normSq (z a) * (z i * star (z j)).re := fun i j => by
    simp only [p, Complex.star_def, map_mul, Complex.conj_conj, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  -- the one with the least angle
  obtain ⟨b, hb, least⟩ := exists_min_image (univ.filter fun i => p i ≠ 0) (fun i => (p i).arg) ⟨a, by simpa using pa⟩
  have pb : p b ≠ 0 := (mem_filter.1 hb).2
  let w : Fin n → ℂ := fun i => p i * star (p b)
  have na : 0 < Complex.normSq (z a) := Complex.normSq_pos.2 ha
  have nb : 0 < Complex.normSq (p b) := Complex.normSq_pos.2 pb
  have re0 : ∀ i, 0 ≤ (w i).re := fun i => by show 0 ≤ (p i * star (p b)).re; rw [pp]; exact mul_nonneg na.le (h i b)
  have im0 : ∀ i, 0 ≤ (w i).im := fun i => by
    by_cases c : p i = 0
    · simp [w, c]
    have ang : ∀ j, p j ≠ 0 → |(p j).arg| ≤ Real.pi / 2 := fun j _ => Complex.abs_arg_le_pi_div_two_iff.2 (p0 j)
    have a1 := abs_le.1 (ang i c); have a2 := abs_le.1 (ang b pb)
    have le := least i (mem_filter.2 ⟨mem_univ _, c⟩)
    have s : 0 ≤ Real.sin ((p i).arg - (p b).arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have e : (w i).im = ‖p i‖ * ‖p b‖ * Real.sin ((p i).arg - (p b).arg) := by
      have r1 := Complex.norm_mul_cos_arg (p i); have r2 := Complex.norm_mul_sin_arg (p i)
      have r3 := Complex.norm_mul_cos_arg (p b); have r4 := Complex.norm_mul_sin_arg (p b)
      show (p i * star (p b)).im = _
      rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Real.sin_sub, ← r1, ← r2, ← r3, ← r4]; ring
    rw [e]; positivity
  have e : ∀ i j, Complex.normSq (z a) * Complex.normSq (p b) * (z i * star (z j)).re = (w i).re * (w j).re + (w i).im * (w j).im := fun i j => by
    have : (w i).re * (w j).re + (w i).im * (w j).im = Complex.normSq (p b) * (p i * star (p j)).re := by
      simp only [w, Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [this, pp]; ring
  have total : 0 ≤ Complex.normSq (z a) * Complex.normSq (p b) * ∑ i, ∑ j, (z i * star (z j)).re * Q i j := by
    have x := hQ (fun i => (w i).re) re0; have y := hQ (fun i => (w i).im) im0
    have : Complex.normSq (z a) * Complex.normSq (p b) * ∑ i, ∑ j, (z i * star (z j)).re * Q i j = ∑ i, ∑ j, (w i).re * (w j).re * Q i j + ∑ i, ∑ j, (w i).im * (w j).im * Q i j := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [← mul_assoc, e]; ring
    rw [this]; exact add_nonneg x y
  exact nonneg_of_mul_nonneg_right total (mul_pos na nb)

/-- The pairs with a positive entry. -/
noncomputable def pairsOf (X : Fin n → Fin n → ℝ) : Finset (Fin n × Fin n) := by classical exact univ.filter fun p => p.1 < p.2 ∧ X p.1 p.2 ≠ 0

lemma mem_pairsOf {X : Fin n → Fin n → ℝ} {p : Fin n × Fin n} : p ∈ pairsOf X ↔ p.1 < p.2 ∧ X p.1 p.2 ≠ 0 := by unfold pairsOf; simp

/-- **At most one pair.** -/
lemma pair_good (hQ : CoPos Q) (V : Fin n → κ → ℝ) (h : ∀ i j, 0 ≤ gramOf V i j) (one : (pairsOf (gramOf V)).card ≤ 1) : 0 ≤ ∑ i, ∑ j, gramOf V i j * Q i j := by
  classical
  let X := gramOf V
  have diag : ∀ i, 0 ≤ Q i i := fun i => by
    have := hQ (Pi.single i 1) fun j => by by_cases c : j = i <;> simp [Pi.single_apply, c]
    simpa [Pi.single_apply] using this
  have off : ∀ i j, i ≠ j → (i, j) ∉ pairsOf X → (j, i) ∉ pairsOf X → X i j = 0 := fun i j ne a b => by
    by_contra c
    rcases lt_or_gt_of_ne ne with l | l
    · exact a (mem_pairsOf.2 ⟨l, c⟩)
    · exact b (mem_pairsOf.2 ⟨l, by rwa [show X (j, i).1 (j, i).2 = X i j from gramOf_comm V j i]⟩)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 one with z | z
  · have none : ∀ p, p ∉ pairsOf X := fun p hp => by rw [card_eq_zero.1 z] at hp; simp at hp
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    by_cases c : i = j
    · subst c; exact mul_nonneg (h i i) (diag i)
    · show 0 ≤ X i j * Q i j; rw [off i j c (none _) (none _), zero_mul]
  · obtain ⟨⟨a, b⟩, hp⟩ := card_eq_one.1 z
    have ab : a < b := (mem_pairsOf.1 (by rw [hp]; exact mem_singleton_self _ : (a, b) ∈ pairsOf (gramOf V))).1
    -- a nonnegative vector whose square is below the matrix off the diagonal
    let y : Fin n → ℝ := fun i => if i = a ∨ i = b then Real.sqrt (X i i) else 0
    have y0 : ∀ i, 0 ≤ y i := fun i => by simp only [y]; split_ifs <;> positivity
    have cs : X a b ≤ Real.sqrt (X a a) * Real.sqrt (X b b) := by
      rw [← Real.sqrt_mul (h a a)]
      refine Real.le_sqrt_of_sq_le ?_
      have := sum_mul_sq_le_sq_mul_sq univ (V a) (V b)
      simpa only [X, gramOf, sq] using this
    have one : ∀ (a b : Fin n) (v : ℝ), ∑ i, ∑ j, (if i = a ∧ j = b then v else 0) = v := fun a b v => by
      rw [sum_eq_single a (fun i _ hi => by simp [hi]) (by simp), sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]; simp
    have e : ∀ i j, X i j * Q i j = (if i = j then X i i * Q i i else 0) + ((if i = a ∧ j = b then X a b * Q a b else 0) + if i = b ∧ j = a then X a b * Q b a else 0) := fun i j => by
      by_cases c : i = j
      · subst c
        have n1 : ¬ (i = a ∧ i = b) := fun t => ab.ne (t.1.symm.trans t.2)
        have n2 : ¬ (i = b ∧ i = a) := fun t => ab.ne (t.2.symm.trans t.1)
        simp [n1, n2]
      · by_cases c1 : i = a ∧ j = b
        · obtain ⟨rfl, rfl⟩ := c1; simp [c, ab.ne']
        · by_cases c2 : i = b ∧ j = a
          · obtain ⟨rfl, rfl⟩ := c2; simp [c, ab.ne, show X i j = X j i from gramOf_comm V i j]
          · have : X i j = 0 := off i j c (by rw [show pairsOf X = {(a, b)} from hp]; simpa using c1) (by rw [show pairsOf X = {(a, b)} from hp]; simpa [and_comm] using c2)
            simp [c, c1, c2, this]
    have tot : ∑ i, ∑ j, X i j * Q i j = ∑ i, X i i * Q i i + X a b * (Q a b + Q b a) := by
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
      simp only [sum_add_distrib, one, sum_ite_eq, mem_univ, if_true]; ring
    by_cases s : 0 ≤ Q a b + Q b a
    · show 0 ≤ ∑ i, ∑ j, X i j * Q i j
      rw [tot]; exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (h i i) (diag i)) (mul_nonneg (h a b) s)
    · push Not at s
      have form : 0 ≤ X a a * Q a a + X b b * Q b b + Real.sqrt (X a a) * Real.sqrt (X b b) * (Q a b + Q b a) := by
        have := hQ y y0
        have e : ∑ i, ∑ j, y i * y j * Q i j = X a a * Q a a + X b b * Q b b + Real.sqrt (X a a) * Real.sqrt (X b b) * (Q a b + Q b a) := by
          have out : ∀ i, i ∉ ({a, b} : Finset (Fin n)) → y i = 0 := fun i hi => by simp only [mem_insert, mem_singleton] at hi; simp [y, hi]
          have ya : y a = Real.sqrt (X a a) := by simp [y]
          have yb : y b = Real.sqrt (X b b) := by simp [y]
          rw [← sum_subset (subset_univ {a, b}) fun i _ hi => by simp [out i hi]]
          have : ∀ i, ∑ j, y i * y j * Q i j = ∑ j ∈ {a, b}, y i * y j * Q i j := fun i => (sum_subset (subset_univ {a, b}) fun j _ hj => by simp [out j hj]).symm
          simp only [this, sum_pair ab.ne, ya, yb]
          have r1 := Real.mul_self_sqrt (h a a); have r2 := Real.mul_self_sqrt (h b b)
          change Real.sqrt (X a a) * Real.sqrt (X a a) = X a a at r1
          change Real.sqrt (X b b) * Real.sqrt (X b b) = X b b at r2
          rw [r1, r2]; ring
        rwa [e] at this
      have : X a a * Q a a + X b b * Q b b + X a b * (Q a b + Q b a) ≤ ∑ i, ∑ j, X i j * Q i j := by
        rw [tot]
        have : ∑ i ∈ ({a, b} : Finset (Fin n)), X i i * Q i i ≤ ∑ i, X i i * Q i i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (h i i) (diag i)
        rw [sum_pair ab.ne] at this; linarith
      show 0 ≤ ∑ i, ∑ j, X i j * Q i j
      nlinarith

/-- **The first wall.** Affine functions that start positive, one of which falls. -/
lemma first_wall {K : Type} [Fintype K] (a b : K → ℝ) (ha : ∀ k, 0 < a k) (hb : ∃ k, b k < 0) : ∃ t, 0 < t ∧ (∀ k, 0 ≤ a k + t * b k) ∧ ∃ k, a k + t * b k = 0 := by
  classical
  obtain ⟨k₀, h₀⟩ := hb
  obtain ⟨k, hk, least⟩ := exists_min_image (univ.filter fun k => b k < 0) (fun k => a k / -b k) ⟨k₀, by simpa using h₀⟩
  have bk : b k < 0 := (mem_filter.1 hk).2
  refine ⟨a k / -b k, div_pos (ha k) (by linarith), fun j => ?_, k, by have := bk.ne; field_simp; ring⟩
  rcases lt_or_ge (b j) 0 with c | c
  · have := least j (mem_filter.2 ⟨mem_univ _, c⟩)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  · exact add_nonneg (ha j).le (mul_nonneg (div_pos (ha k) (by linarith)).le c)

/-- **A direction.** Coordinates in which it is diagonal, with trace zero. -/
lemma direction [DecidableEq κ] (V : Fin n → κ → ℝ) (Z : Finset (Fin n × Fin n)) (small : Z.card + 1 < (Fintype.card κ + 1).choose 2) :
    ∃ (W : Fin n → κ → ℝ) (l : κ → ℝ), gramOf W = gramOf V ∧ (∑ c, l c = 0) ∧ l ≠ 0 ∧ ∀ p ∈ Z, ∑ c, l c * (W p.1 c * W p.2 c) = 0 := by
  classical
  let mat : (Sym2 κ → ℝ) → Matrix κ κ ℝ := fun f => Matrix.of fun c d => f s(c, d)
  let L : (Sym2 κ → ℝ) →ₗ[ℝ] (Option Z → ℝ) :=
    { toFun := fun f o => o.elim (∑ c, f s(c, c)) fun p => ∑ c, ∑ d, f s(c, d) * (V p.1.1 c * V p.1.2 d)
      map_add' := fun f g => by
        funext o; cases o with
        | none => simp [sum_add_distrib]
        | some p => simp [add_mul, sum_add_distrib]
      map_smul' := fun r f => by
        funext o; cases o with
        | none => simp [mul_sum]
        | some p => simp [mul_sum, mul_assoc] }
  have ker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_option, Fintype.card_coe]; exact small)
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 ker
  have kf := LinearMap.mem_ker.1 hf
  have her : (mat f).IsHermitian := by ext c d; simp [mat, Matrix.conjTranspose_apply, Sym2.eq_swap]
  let U : Matrix κ κ ℝ := her.eigenvectorUnitary
  have UU : U * U.transpose = 1 := by
    have := (Matrix.mem_unitaryGroup_iff (A := U)).1 her.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have dia : mat f = U * Matrix.diagonal her.eigenvalues * U.transpose := by
    have := her.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    simpa [U, Function.comp_def] using this
  let A : Matrix (Fin n) κ ℝ := Matrix.of V
  refine ⟨fun i c => (A * U) i c, her.eigenvalues, ?_, ?_, fun e => f0 ?_, fun p hp => ?_⟩
  · funext i j
    have a : gramOf (fun i c => (A * U) i c) i j = ((A * U) * (A * U).transpose) i j := by rw [Matrix.mul_apply]; rfl
    have b : gramOf V i j = (A * A.transpose) i j := by simp [gramOf, A, Matrix.mul_apply, Matrix.transpose_apply]
    rw [a, b, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, UU, Matrix.one_mul]
  · have t := her.trace_eq_sum_eigenvalues
    have : (mat f).trace = 0 := by simpa [Matrix.trace, mat, L] using congrFun kf none
    rw [this] at t; simpa using t.symm
  · have : mat f = 0 := by rw [dia, e]; simp
    funext z; induction z with
    | _ c d => exact congrFun (congrFun this c) d
  · have k := congrFun kf (some ⟨p, hp⟩)
    change ∑ c, ∑ d, f s(c, d) * (V p.1 c * V p.2 d) = 0 at k
    have a : ∑ c, ∑ d, f s(c, d) * (V p.1 c * V p.2 d) = (A * mat f * A.transpose) p.1 p.2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
      rw [sum_comm]; exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by simp only [A, mat, Matrix.of_apply]; ring
    have b : ∑ c, her.eigenvalues c * ((A * U) p.1 c * (A * U) p.2 c) = ((A * U) * Matrix.diagonal her.eigenvalues * (A * U).transpose) p.1 p.2 := by
      rw [Matrix.mul_apply]; exact sum_congr rfl fun c _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    have m : A * U * Matrix.diagonal her.eigenvalues * (A * U).transpose = A * (U * Matrix.diagonal her.eigenvalues * U.transpose) * A.transpose := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [b, m, ← dia, ← a, k]

lemma pairs_le (hn : n ≤ 4) : (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card ≤ 6 := by
  interval_cases n <;> decide

end dual

/-- **Nonnegative Gram matrices** of at most four vectors pair well with copositive matrices. -/
theorem gram_good {n : ℕ} (hn : n ≤ 4) {Q : Fin n → Fin n → ℝ} (hQ : CoPos Q) : ∀ (N : ℕ) (κ : Type) [Fintype κ] (V : Fin n → κ → ℝ), Fintype.card κ + (pairsOf (gramOf V)).card ≤ N → (∀ i j, 0 ≤ gramOf V i j) →
    0 ≤ ∑ i, ∑ j, gramOf V i j * Q i j := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro κ _ V size h
  by_cases one : (pairsOf (gramOf V)).card ≤ 1
  · exact pair_good hQ V h one
  by_cases two : Fintype.card κ ≤ 2
  · -- the plane
    obtain ⟨φ⟩ : Nonempty (κ ↪ Fin 2) := Function.Embedding.nonempty_of_card_le (by simpa using two)
    let E : Fin n → Fin 2 → ℝ := fun i => Function.extend φ (V i) 0
    have eE : ∀ i j, gramOf E i j = gramOf V i j := fun i j => by
      have : ∀ c, E i c * E j c = Function.extend φ (fun c => V i c * V j c) 0 c := fun c => by
        by_cases hc : ∃ d, φ d = c
        · obtain ⟨d, rfl⟩ := hc; simp [E, φ.injective.extend_apply]
        · simp [E, Function.extend_apply' _ _ _ hc]
      unfold gramOf; simp only [this]; exact sum_extend φ _
    have e : ∀ i j, ((⟨E i 0, E i 1⟩ : ℂ) * star (⟨E j 0, E j 1⟩ : ℂ)).re = gramOf V i j := fun i j => by
      rw [← eE]; simp [gramOf, Fin.sum_univ_two]
    have := plane_good hQ (fun i => (⟨E i 0, E i 1⟩ : ℂ)) fun i j => by rw [e]; exact h i j
    simpa only [e] using this
  push Not at one two
  -- a direction that keeps the zeros
  let Z : Finset (Fin n × Fin n) := (univ.filter fun p : Fin n × Fin n => p.1 < p.2) \ pairsOf (gramOf V)
  have sub : pairsOf (gramOf V) ⊆ univ.filter fun p : Fin n × Fin n => p.1 < p.2 := fun p hp => mem_filter.2 ⟨mem_univ _, (mem_pairsOf.1 hp).1⟩
  have cZ : Z.card ≤ 4 := by rw [card_sdiff_of_subset sub]; have := pairs_le hn; omega
  obtain ⟨W, l, gW, tr, l0, keep⟩ := direction V Z (by
    have : (3 + 1).choose 2 ≤ (Fintype.card κ + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have e : (3 + 1).choose 2 = 6 := by decide
    omega)
  let D : (κ → ℝ) → Fin n → Fin n → ℝ := fun l i j => ∑ c, l c * (W i c * W j c)
  -- one side
  have side : ∀ l : κ → ℝ, (∃ c, l c < 0) → (∀ p ∈ Z, D l p.1 p.2 = 0) → ∃ t, 0 < t ∧ 0 ≤ ∑ i, ∑ j, (gramOf V i j + t * D l i j) * Q i j := fun l neg keep => by
    let a : κ ⊕ pairsOf (gramOf V) → ℝ := Sum.elim (fun _ => 1) fun p => gramOf V p.1.1 p.1.2
    let b : κ ⊕ pairsOf (gramOf V) → ℝ := Sum.elim l fun p => D l p.1.1 p.1.2
    obtain ⟨t, t0, all, wall⟩ := first_wall a b (fun k => by
      rcases k with c | p
      · exact one_pos
      · exact lt_of_le_of_ne (h _ _) (mem_pairsOf.1 p.2).2.symm) (by obtain ⟨c, hc⟩ := neg; exact ⟨.inl c, hc⟩)
    refine ⟨t, t0, ?_⟩
    have pos : ∀ c, 0 ≤ 1 + t * l c := fun c => all (.inl c)
    let R : Fin n → κ → ℝ := fun i c => Real.sqrt (1 + t * l c) * W i c
    have gR : ∀ i j, gramOf R i j = gramOf V i j + t * D l i j := fun i j => by
      rw [← gW]; simp only [gramOf, R, D, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      have := Real.mul_self_sqrt (pos c)
      calc _ = Real.sqrt (1 + t * l c) * Real.sqrt (1 + t * l c) * (W i c * W j c) := by ring
        _ = _ := by rw [this]; ring
    have low : ∀ p : Fin n × Fin n, p.1 < p.2 → 0 ≤ gramOf R p.1 p.2 ∧ (p ∉ pairsOf (gramOf V) → gramOf R p.1 p.2 = 0) := fun p hp => by
      by_cases c : p ∈ pairsOf (gramOf V)
      · exact ⟨by rw [gR]; exact all (.inr ⟨p, c⟩), fun x => absurd c x⟩
      · have z : gramOf V p.1 p.2 = 0 := by by_contra x; exact c (mem_pairsOf.2 ⟨hp, x⟩)
        have : gramOf R p.1 p.2 = 0 := by rw [gR, z, keep p (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hp⟩, c⟩)]; ring
        exact ⟨this.ge, fun _ => this⟩
    have hR : ∀ i j, 0 ≤ gramOf R i j := fun i j => by
      rcases lt_trichotomy i j with c | rfl | c
      · exact (low (i, j) c).1
      · exact gramOf_self R i
      · rw [gramOf_comm]; exact (low (j, i) c).1
    have subR : pairsOf (gramOf R) ⊆ pairsOf (gramOf V) := fun p hp => by
      by_contra c; exact (mem_pairsOf.1 hp).2 ((low p (mem_pairsOf.1 hp).1).2 c)
    simp only [← gR]
    obtain ⟨k, hk⟩ := wall
    rcases k with c₀ | p
    · -- a coordinate drops out
      let R' : Fin n → {c // c ≠ c₀} → ℝ := fun i c => R i c
      have z : ∀ i, R i c₀ = 0 := fun i => by have : 1 + t * l c₀ = 0 := hk
                                              simp [R, this]
      have e : gramOf R' = gramOf R := by
        funext i j; unfold gramOf
        rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => R i c * R j c) c₀]; simp [z, R']
      have card : Fintype.card {c // c ≠ c₀} < Fintype.card κ := Fintype.card_subtype_lt (x := c₀) (by simp)
      have := ih (Fintype.card {c // c ≠ c₀} + (pairsOf (gramOf R')).card) (by rw [e]; have := card_le_card subR; omega) _ R' le_rfl (by rw [e]; exact hR)
      rwa [e] at this
    · have z : gramOf R p.1.1 p.1.2 = 0 := by rw [gR]; exact hk
      have lt : (pairsOf (gramOf R)).card < (pairsOf (gramOf V)).card := card_lt_card ⟨subR, fun c => (mem_pairsOf.1 (c p.2)).2 z⟩
      exact ih (Fintype.card κ + (pairsOf (gramOf R)).card) (by omega) κ R le_rfl hR
  have both : (∃ c, l c < 0) ∧ ∃ c, (-l) c < 0 := by
    constructor
    · by_contra c; push Not at c
      exact l0 (funext fun d => (sum_eq_zero_iff_of_nonneg fun d _ => c d).1 tr d (mem_univ d))
    · by_contra c; push Not at c
      have : ∑ c, (-l) c = 0 := by simp [tr]
      have := fun d => (sum_eq_zero_iff_of_nonneg fun d _ => c d).1 this d (mem_univ d)
      exact l0 (funext fun d => by simpa using this d)
  obtain ⟨t, t0, h1⟩ := side l both.1 keep
  obtain ⟨s, s0, h2⟩ := side (-l) both.2 fun p hp => by
    have := keep p hp; simp only [D, Pi.neg_apply, neg_mul, sum_neg_distrib]; rw [this, neg_zero]
  have neg : ∀ i j, D (-l) i j = -D l i j := fun i j => by simp only [D, Pi.neg_apply, neg_mul, sum_neg_distrib]
  simp only [neg, add_mul, sum_add_distrib, mul_neg, neg_mul, sum_neg_distrib, mul_assoc, ← mul_sum] at h1 h2
  have := mul_nonneg s0.le h1; have := mul_nonneg t0.le h2
  have : 0 ≤ (s + t) * ∑ i, ∑ j, gramOf V i j * Q i j := by nlinarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

/-- Positive semidefinite, for symmetric arrays. -/
def SemiPos {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop := (∀ i j, P i j = P j i) ∧ ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * P i j

lemma SemiPos.entry {n : ℕ} {P : Fin n → Fin n → ℝ} (h : SemiPos P) (i j : Fin n) : |P i j| ≤ (P i i + P j j) / 2 := by
  classical
  by_cases c : i = j
  · subst c
    have := h.2 (Pi.single i 1)
    have : 0 ≤ P i i := by simpa [Pi.single_apply] using this
    rw [abs_of_nonneg this]; linarith
  have form : ∀ r : ℝ, 0 ≤ P i i + r * P i j + r * P j i + r ^ 2 * P j j := fun r => by
    have := h.2 fun g => (if g = i then 1 else 0) + if g = j then r else 0
    have e : ∑ g, ∑ g', ((if g = i then 1 else 0) + if g = j then r else 0) * ((if g' = i then 1 else 0) + if g' = j then r else 0) * P g g' = P i i + r * P i j + r * P j i + r ^ 2 * P j j := by
      simp only [add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, sum_ite_eq', mem_univ, if_true]
      ring
    rwa [e] at this
  have a := form 1; have b := form (-1)
  rw [h.1 j i] at a b
  rw [abs_le]; constructor <;> linarith

/-- The arrays above a positive semidefinite one form a closed set. -/
lemma semiPos_closed (n : ℕ) : IsClosed {Q : Fin n → Fin n → ℝ | ∃ P, SemiPos P ∧ ∀ i j, P i j ≤ Q i j} := by
  refine IsSeqClosed.isClosed fun q Q hq lim => ?_
  choose P hP le using hq
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto q lim).exists_norm_le
  have qR : ∀ k i, q k i i ≤ R := fun k i => (le_abs_self _).trans ((norm_le_pi_norm (q k i) i).trans ((norm_le_pi_norm (q k) i).trans (hR _ ⟨k, rfl⟩)))
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨0, rfl⟩)
  have bd : ∀ k, P k ∈ Metric.closedBall (0 : Fin n → Fin n → ℝ) R := fun k => by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg R0).2 fun i => (pi_norm_le_iff_of_nonneg R0).2 fun j => ?_
    have := (hP k).entry i j
    rw [Real.norm_eq_abs]; linarith [le k i i, le k j j, qR k i, qR k j]
  obtain ⟨P₀, -, φ, mono, conv⟩ := (isCompact_closedBall (0 : Fin n → Fin n → ℝ) R).tendsto_subseq bd
  have pt : ∀ i j, Filter.Tendsto (fun k => P (φ k) i j) Filter.atTop (nhds (P₀ i j)) := fun i j => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 conv i)) j
  have qt : ∀ i j, Filter.Tendsto (fun k => q (φ k) i j) Filter.atTop (nhds (Q i j)) := fun i j => ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim i)) j).comp mono.tendsto_atTop
  refine ⟨P₀, ⟨fun i j => tendsto_nhds_unique (pt i j) (by simpa only [(hP _).1 i j] using pt j i), fun y => ?_⟩, fun i j => le_of_tendsto_of_tendsto' (pt i j) (qt i j) fun k => le _ i j⟩
  exact ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (pt i j).const_mul (y i * y j)) fun k => (hP (φ k)).2 y

/-- **Diananda's theorem.** A symmetric copositive matrix of order at most four is a positive semidefinite matrix plus a symmetric matrix with nonnegative entries. -/
theorem copositive_small {n : ℕ} (hn : n ≤ 4) {Q : Fin n → Fin n → ℝ} (sym : ∀ i j, Q i j = Q j i) (hQ : CoPos Q) :
    ∃ P N : Fin n → Fin n → ℝ, SemiPos P ∧ (∀ i j, 0 ≤ N i j) ∧ (∀ i j, N i j = N j i) ∧ ∀ i j, Q i j = P i j + N i j := by
  classical
  suffices H : Q ∈ {Q : Fin n → Fin n → ℝ | ∃ P, SemiPos P ∧ ∀ i j, P i j ≤ Q i j} by
    obtain ⟨P, hP, le⟩ := H
    exact ⟨P, fun i j => Q i j - P i j, hP, fun i j => sub_nonneg.2 (le i j), fun i j => by simp only [sym i j, hP.1 i j], fun i j => by ring⟩
  by_contra out
  have conv : Convex ℝ {Q : Fin n → Fin n → ℝ | ∃ P, SemiPos P ∧ ∀ i j, P i j ≤ Q i j} := by
    rintro x ⟨P, hP, le⟩ y ⟨P', hP', le'⟩ a b a0 b0 -
    refine ⟨fun i j => a * P i j + b * P' i j, ⟨fun i j => by simp only [hP.1 i j, hP'.1 i j], fun y => ?_⟩, fun i j => add_le_add (mul_le_mul_of_nonneg_left (le i j) a0) (mul_le_mul_of_nonneg_left (le' i j) b0)⟩
    have e : ∑ i, ∑ j, y i * y j * (a * P i j + b * P' i j) = a * ∑ i, ∑ j, y i * y j * P i j + b * ∑ i, ∑ j, y i * y j * P' i j := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]; exact add_nonneg (mul_nonneg a0 (hP.2 y)) (mul_nonneg b0 (hP'.2 y))
  obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_closed_point conv (semiPos_closed n) out
  have u0 : 0 < u := by
    have := below 0 ⟨0, ⟨fun _ _ => rfl, fun y => by simp⟩, fun _ _ => le_rfl⟩
    rwa [map_zero] at this
  -- the functional is not positive on the cone
  have cone : ∀ x : Fin n → Fin n → ℝ, (∃ P, SemiPos P ∧ ∀ i j, P i j ≤ x i j) → f x ≤ 0 := fun x ⟨P, hP, le⟩ => by
    by_contra c; push Not at c
    have r0 : 0 < u / f x := div_pos u0 c
    have := below ((u / f x) • x) ⟨(u / f x) • P, ⟨fun i j => by simp [hP.1 i j], fun y => by
      have e : ∑ i, ∑ j, y i * y j * ((u / f x) • P) i j = u / f x * ∑ i, ∑ j, y i * y j * P i j := by
        simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e]; exact mul_nonneg r0.le (hP.2 y)⟩, fun i j => mul_le_mul_of_nonneg_left (le i j) r0.le⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ c.ne'] at this
    exact lt_irrefl _ this
  let unit : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j a b => if a = i ∧ b = j then 1 else 0
  let F : Fin n → Fin n → ℝ := fun i j => f (unit i j)
  have expand : ∀ x : Fin n → Fin n → ℝ, f x = ∑ i, ∑ j, x i j * F i j := fun x => by
    have e : x = ∑ i, ∑ j, x i j • unit i j := by
      funext a b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unit, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single a (fun i _ hi => by simp [hi.symm]) (by simp), sum_eq_single b (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
    conv_lhs => rw [e]
    simp only [map_sum, map_smul, smul_eq_mul, F]
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => -(F i j + F j i) / 2
  have semi : Y.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [Y, Matrix.conjTranspose_apply, add_comm]) fun y => ?_
    have c := cone (fun i j => y i * y j) ⟨fun i j => y i * y j, ⟨fun i j => mul_comm _ _, fun z => by
      have : ∑ i, ∑ j, z i * z j * (y i * y j) = (∑ i, z i * y i) ^ 2 := by rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [this]; exact sq_nonneg _⟩, fun _ _ => le_rfl⟩
    rw [expand] at c
    have sw : ∑ i, ∑ j, y i * y j * F j i = ∑ i, ∑ j, y i * y j * F i j := by rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e : star y ⬝ᵥ Y.mulVec y = -(∑ i, ∑ j, y i * y j * F i j) := by
      have : star y ⬝ᵥ Y.mulVec y = -((∑ i, ∑ j, y i * y j * F i j + ∑ i, ∑ j, y i * y j * F j i) / 2) := by
        simp only [dotProduct, Matrix.mulVec, mul_sum, ← sum_add_distrib, sum_div, ← sum_neg_distrib, Pi.star_apply, star_trivial, Y, Matrix.of_apply]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [this, sw]; ring
    rw [e]; linarith
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 semi.nonneg
  have gr : ∀ i j, gramOf (fun i c => B c i) i j = -(F i j + F j i) / 2 := fun i j => by
    have : Y i j = _ := congrFun (congrFun hB i) j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply] at this
    simpa [Y, gramOf] using this.symm
  have good := gram_good hn hQ _ _ (fun i c => B c i) le_rfl fun i j => by
    rw [gr]
    have one : ∀ a b, F a b ≤ 0 := fun a b => cone _ ⟨0, ⟨fun _ _ => rfl, fun y => by simp⟩, fun i j => by simp only [unit, Pi.zero_apply]; split_ifs <;> norm_num⟩
    linarith [one i j, one j i]
  have last : ∑ i, ∑ j, gramOf (fun i c => B c i) i j * Q i j = -f Q := by
    have sw : ∑ i, ∑ j, Q i j * F j i = ∑ i, ∑ j, Q i j * F i j := by rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym]
    have : ∑ i, ∑ j, gramOf (fun i c => B c i) i j * Q i j = -((∑ i, ∑ j, Q i j * F i j + ∑ i, ∑ j, Q i j * F j i) / 2) := by
      simp only [gr, ← sum_add_distrib, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, sw, expand]; ring
  rw [last] at good
  linarith

/-- **The conic certificate is exact for at most four groups.** If `U - t P` is not positive on any blend, some `N` with nonnegative entries makes `-(U - t P + N)` positive semidefinite, so the certificate with `s = 0` proves the bound `t`. -/
theorem certificate_exact {n : ℕ} (hn : n ≤ 4) (U P : Fin n → Fin n → ℝ) (sU : ∀ i j, U i j = U j i) (sP : ∀ i j, P i j = P j i) {t : ℝ}
    (best : ∀ w : Fin n → ℝ, IsBlend w → ∑ i, ∑ j, w i * w j * U i j ≤ t * ∑ i, ∑ j, w i * w j * P i j) :
    ∃ N : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ N i j) ∧ (∀ i j, N i j = N j i) ∧ ∀ y : Fin n → ℝ, ∑ i, ∑ j, y i * y j * (U i j - t * P i j + N i j) ≤ 0 := by
  have co : CoPos fun i j => t * P i j - U i j := fun y y0 => by
    have split : ∀ z : Fin n → ℝ, ∑ i, ∑ j, z i * z j * (t * P i j - U i j) = t * ∑ i, ∑ j, z i * z j * P i j - ∑ i, ∑ j, z i * z j * U i j := fun z => by
      simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rcases (sum_nonneg fun i (_ : i ∈ univ) => y0 i).eq_or_lt with z | z
    · have : ∀ i, y i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => y0 i).1 z.symm i (mem_univ i)
      simp [this]
    · set c := ∑ i, y i with hc
      have b := best (fun i => y i / c) ⟨fun i => div_nonneg (y0 i) z.le, by rw [← sum_div, div_self z.ne']⟩
      have e : ∑ i, ∑ j, y i * y j * (t * P i j - U i j) = c ^ 2 * ∑ i, ∑ j, y i / c * (y j / c) * (t * P i j - U i j) := by
        simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp
      rw [e, split]; exact mul_nonneg (sq_nonneg _) (by linarith)
  obtain ⟨S, N, hS, N0, sN, e⟩ := copositive_small hn (fun i j => by rw [sU, sP]) co
  refine ⟨N, N0, sN, fun y => ?_⟩
  have : ∑ i, ∑ j, y i * y j * (U i j - t * P i j + N i j) = -∑ i, ∑ j, y i * y j * S i j := by
    simp only [← sum_neg_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      have : U i j - t * P i j + N i j = -S i j := by linarith [e i j]
      rw [this]; ring
  rw [this]; linarith [hS.2 y]

end BlendAudit
