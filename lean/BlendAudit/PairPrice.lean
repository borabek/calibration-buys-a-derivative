import BlendAudit.TupleEvents

/-!
# The admissible pairs of the random model

A tuple of groups has two empirical covariance matrices, `A` for the first vectors and `B` for the second ones. The pair is admissible at `l` if its price on every set `T` of groups is at most `2 |T| / l`.
The admissible pairs form a compact set, and with high probability all tuples have a pair close to this set.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Topology Set
open scoped RealInnerProductSpace ENNReal

namespace BlendAudit

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The price of one number. -/
noncomputable def logExcess (x : ℝ) : ℝ := x - 1 - Real.log x

lemma excess_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ logExcess x := by
  have := Real.log_le_sub_one_of_pos hx; unfold logExcess; linarith

/-- The two matrices as one matrix without mixed entries. -/
def join (p : Matrix K K ℝ × Matrix K K ℝ) : Matrix (K ⊕ K) (K ⊕ K) ℝ := fromBlocks p.1 0 0 p.2

/-- The two covariance matrices inside a large one. -/
def unjoin (G : Matrix (K ⊕ K) (K ⊕ K) ℝ) : Matrix K K ℝ × Matrix K K ℝ := (G.toBlocks₁₁, G.toBlocks₂₂)

/-- The set of pairs that the random model can show. -/
def admissible (K : Type*) [Fintype K] [DecidableEq K] (l : ℝ) : Set (Matrix K K ℝ × Matrix K K ℝ) :=
  {p | p.1.PosDef ∧ p.2.PosDef ∧ ∀ T : Finset K, defect (· ∈ T) p.1 + defect (· ∈ T) p.2 ≤ 2 * T.card / l}

lemma join_onSet (T : Finset K) (p : Matrix K K ℝ × Matrix K K ℝ) : onSet (fun z => grp z ∈ T) (join p) = join (onSet (· ∈ T) p.1, onSet (· ∈ T) p.2) := by
  ext i j
  have g1 : ∀ i : K, grp (.inl i) ∈ T ↔ i ∈ T := fun i => Iff.rfl
  have g2 : ∀ i : K, grp (.inr i) ∈ T ↔ i ∈ T := fun i => Iff.rfl
  rcases i with i | i <;> rcases j with j | j <;> by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [onSet, join, mul_diagonal, diagonal_mul, Matrix.one_apply, g1, g2, hi, hj]

lemma join_quad (p : Matrix K K ℝ × Matrix K K ℝ) (x : K ⊕ K → ℝ) : x ⬝ᵥ join p *ᵥ x = (x ∘ Sum.inl) ⬝ᵥ p.1 *ᵥ (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ p.2 *ᵥ (x ∘ Sum.inr) := by
  simp [join, dotProduct, mulVec, Fintype.sum_sum_type]

lemma sym_of {ι : Type*} {S : Matrix ι ι ℝ} (h : S.IsHermitian) : Sᵀ = S := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

lemma join_sym {p : Matrix K K ℝ × Matrix K K ℝ} (h1 : p.1ᵀ = p.1) (h2 : p.2ᵀ = p.2) : (join p).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, join, fromBlocks_transpose, h1, h2]; simp

lemma join_pos {p : Matrix K K ℝ × Matrix K K ℝ} (h1 : p.1.PosDef) (h2 : p.2.PosDef) : (join p).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (join_sym (sym_of h1.isHermitian) (sym_of h2.isHermitian)) fun x hx => ?_
  rw [star_trivial, join_quad]
  have n1 := h1.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have n2 := h2.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  rw [star_trivial] at n1 n2
  by_cases h : x ∘ Sum.inl = 0
  · have h' : x ∘ Sum.inr ≠ 0 := fun h' => hx (by funext z; rcases z with z | z; exacts [congrFun h z, congrFun h' z])
    have := h2.dotProduct_mulVec_pos h'; rw [star_trivial] at this; linarith
  · have := h1.dotProduct_mulVec_pos h; rw [star_trivial] at this; linarith

lemma join_semi {p : Matrix K K ℝ × Matrix K K ℝ} (h1 : p.1.PosSemidef) (h2 : p.2.PosSemidef) : (join p).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (join_sym (sym_of h1.isHermitian) (sym_of h2.isHermitian)) fun x => ?_
  rw [star_trivial, join_quad]
  have n1 := h1.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have n2 := h2.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  rw [star_trivial] at n1 n2; linarith

lemma join_trace (p : Matrix K K ℝ × Matrix K K ℝ) : (join p).trace = p.1.trace + p.2.trace := by simp [join, trace, Fintype.sum_sum_type]

lemma join_det (p : Matrix K K ℝ × Matrix K K ℝ) : (join p).det = p.1.det * p.2.det := det_fromBlocks_zero₂₁ _ _ _

lemma join_defect {p : Matrix K K ℝ × Matrix K K ℝ} (h1 : p.1.PosDef) (h2 : p.2.PosDef) (T : Finset K) : defect (fun z => grp z ∈ T) (join p) = defect (· ∈ T) p.1 + defect (· ∈ T) p.2 := by
  rw [defect, join_onSet, join_trace, join_det, Real.log_mul (onSet_pos h1).det_pos.ne' (onSet_pos h2).det_pos.ne', Fintype.card_sum, defect, defect]; push_cast; ring

lemma join_slope {S : Matrix K K ℝ × Matrix K K ℝ} (h1 : S.1.PosDef) (h2 : S.2.PosDef) (G : Matrix (K ⊕ K) (K ⊕ K) ℝ) : slope (join S) G = slope (join S) (join (unjoin G)) := by
  have u1 := mul_nonsing_inv S.1 (isUnit_iff_ne_zero.2 h1.det_pos.ne')
  have u2 := mul_nonsing_inv S.2 (isUnit_iff_ne_zero.2 h2.det_pos.ne')
  have inv : (join S)⁻¹ = join (S.1⁻¹, S.2⁻¹) := by
    refine inv_eq_right_inv ?_
    simp only [join]; rw [fromBlocks_multiply]; simp [u1, u2]
  have one : (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ) - join (S.1⁻¹, S.2⁻¹) = fromBlocks (1 - S.1⁻¹) 0 0 (1 - S.2⁻¹) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [join, Matrix.one_apply]
  rw [slope, slope, inv, one]
  conv_lhs => rw [← fromBlocks_toBlocks G]
  simp only [join, unjoin]; rw [fromBlocks_multiply, fromBlocks_multiply]; simp [trace, Fintype.sum_sum_type]

/-! ### A closed form of the condition -/

lemma onSet_semi {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Prop) [DecidablePred T] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : (onSet T S).PosSemidef := by
  have c : Continuous fun δ : ℝ => onSet T (S + δ • 1) := (onSet_cont T).comp (by fun_prop)
  have h : (onSet T S)ᵀ = onSet T S := by
    have tr : (proj T)ᵀ = proj T := by rw [proj, diagonal_transpose]
    rw [onSet_eq]; simp only [transpose_add, transpose_one, transpose_mul, transpose_sub, sym_of hS.isHermitian, tr, Matrix.mul_assoc]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, h]) fun x => ?_
  rw [star_trivial]
  have c2 : Continuous fun δ : ℝ => x ⬝ᵥ onSet T (S + δ • 1) *ᵥ x := continuous_const.dotProduct (c.matrix_mulVec continuous_const)
  have lim : Tendsto (fun δ : ℝ => x ⬝ᵥ onSet T (S + δ • 1) *ᵥ x) (𝓝[>] 0) (𝓝 (x ⬝ᵥ onSet T S *ᵥ x)) := by
    have := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ δ0
  have p : (S + δ • (1 : Matrix ι ι ℝ)).PosDef := PosDef.posSemidef_add hS (PosDef.one.smul δ0)
  have := (onSet_pos (T := T) p).posSemidef.dotProduct_mulVec_nonneg x
  rwa [star_trivial] at this

lemma onSet_univ (S : Matrix K K ℝ) : onSet (· ∈ (Finset.univ : Finset K)) S = S := by simp [onSet]

lemma pos_of_det {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : 0 < S.det) : S.PosDef := by
  exact hS.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.ne'))

theorem admissible_iff {l : ℝ} (p : Matrix K K ℝ × Matrix K K ℝ) : p ∈ admissible K l ↔ p.1.PosSemidef ∧ p.2.PosSemidef ∧
    ∀ T : Finset K, Real.exp ((onSet (fun z => grp z ∈ T) (join p)).trace - Fintype.card (K ⊕ K) - 2 * T.card / l) ≤ (onSet (fun z => grp z ∈ T) (join p)).det := by
  have key : ∀ (_ : p.1.PosDef) (_ : p.2.PosDef) (T : Finset K), (defect (· ∈ T) p.1 + defect (· ∈ T) p.2 ≤ 2 * T.card / l ↔ Real.exp ((onSet (fun z => grp z ∈ T) (join p)).trace - Fintype.card (K ⊕ K) - 2 * T.card / l) ≤ (onSet (fun z => grp z ∈ T) (join p)).det) := fun h1 h2 T => by
    rw [← join_defect h1 h2, defect, ← Real.le_log_iff_exp_le (onSet_pos (join_pos h1 h2)).det_pos]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h1, h2, h⟩
    exact ⟨h1.posSemidef, h2.posSemidef, fun T => (key h1 h2 T).1 (h T)⟩
  · rintro ⟨h1, h2, h⟩
    have u := (Real.exp_pos _).trans_le (h Finset.univ)
    rw [join_onSet, onSet_univ, onSet_univ, join_det] at u
    have d1 : 0 < p.1.det := h1.det_nonneg.lt_of_ne fun e => by rw [← e, zero_mul] at u; exact lt_irrefl _ u
    have d2 : 0 < p.2.det := h2.det_nonneg.lt_of_ne fun e => by rw [← e, mul_zero] at u; exact lt_irrefl _ u
    have p1 := pos_of_det h1 d1
    have p2 := pos_of_det h2 d2
    exact ⟨p1, p2, fun T => (key p1 p2 T).2 (h T)⟩

lemma one_admissible {l : ℝ} (l0 : 0 < l) : (1, 1) ∈ admissible K l := by
  refine ⟨PosDef.one, PosDef.one, fun T => ?_⟩
  have : onSet (· ∈ T) (1 : Matrix K K ℝ) = 1 := by simp [onSet]
  simp only [defect, this]; simp; positivity

/-! ### One group -/

lemma onSet_single (A : Matrix K K ℝ) (i : K) : onSet (· ∈ ({i} : Finset K)) A = diagonal fun j => if j = i then A i i else 1 := by
  ext a b
  simp only [onSet, Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.sub_apply, diagonal_apply, Matrix.one_apply, Finset.mem_singleton]
  by_cases h : a = b
  · subst h; by_cases h2 : a = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : a = i
    · subst h2; simp [h, Ne.symm h]
    · simp [h, h2]

lemma defect_single (A : Matrix K K ℝ) (i : K) : defect (· ∈ ({i} : Finset K)) A = logExcess (A i i) := by
  rw [defect, onSet_single, trace_diagonal, det_diagonal]
  have s : ∑ j, (if j = i then A i i else 1) = A i i - 1 + Fintype.card K := by
    have : ∀ j, (if j = i then A i i else 1) = (if j = i then A i i - 1 else 0) + 1 := fun j => by split_ifs <;> ring
    simp only [this]; rw [Finset.sum_add_distrib]; simp
  have q : ∏ j, (if j = i then A i i else 1) = A i i := by simp
  rw [s, q, logExcess]; ring

/-- The diagonal entries of an admissible pair. -/
lemma admissible_diag {l : ℝ} {p : Matrix K K ℝ × Matrix K K ℝ} (h : p ∈ admissible K l) (i : K) : 0 < p.1 i i ∧ 0 < p.2 i i ∧ logExcess (p.1 i i) + logExcess (p.2 i i) ≤ 2 / l := by
  have := h.2.2 {i}
  rw [defect_single, defect_single, Finset.card_singleton] at this
  exact ⟨h.1.diag_pos, h.2.1.diag_pos, by simpa using this⟩

lemma excess_big {x c : ℝ} (hx : 0 < x) (h : logExcess x ≤ c) : x ≤ 2 * (c + 1) := by
  have := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at this
  have := Real.log_two_lt_d9
  unfold logExcess at h; linarith

lemma semi_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) : 2 * |S i j| ≤ S i i + S j j := by
  have sy : S j i = S i j := congrFun (congrFun (sym_of hS.isHermitian) i) j
  by_cases h : i = j
  · subst h; rw [abs_of_nonneg hS.diag_nonneg]; linarith
  have q : ∀ s : ℝ, (Pi.single i 1 + Pi.single j s) ⬝ᵥ S *ᵥ (Pi.single i 1 + Pi.single j s) = S i i + s * S i j + s * S j i + s * s * S j j := fun s => by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, col_apply]; ring
  have a := hS.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := hS.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j (-1))
  rw [star_trivial, q, sy] at a b
  rcases abs_cases (S i j) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

lemma semi_closed {ι : Type*} [Fintype ι] [DecidableEq ι] : IsClosed {S : Matrix ι ι ℝ | S.PosSemidef} := by
  have : {S : Matrix ι ι ℝ | S.PosSemidef} = {S | Sᵀ = S} ∩ ⋂ x : ι → ℝ, {S | 0 ≤ x ⬝ᵥ S *ᵥ x} := by
    ext S; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨sym_of h.isHermitian, fun x => by have := h.dotProduct_mulVec_nonneg x; rwa [star_trivial] at this⟩, fun h => PosSemidef.of_dotProduct_mulVec_nonneg (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h.1) fun x => by rw [star_trivial]; exact h.2 x⟩
  rw [this]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter (isClosed_iInter fun x => isClosed_le continuous_const (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

/-- Bounded semidefinite matrices. -/
lemma semi_compact {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ℝ) : IsCompact {S : Matrix ι ι ℝ | S.PosSemidef ∧ ∀ i, S i i ≤ R} := by
  have cl : IsClosed {S : Matrix ι ι ℝ | S.PosSemidef ∧ ∀ i, S i i ≤ R} := by
    have e : {S : Matrix ι ι ℝ | S.PosSemidef ∧ ∀ i, S i i ≤ R} = {S | S.PosSemidef} ∩ ⋂ i, {S | S i i ≤ R} := by ext S; simp
    rw [e]; exact semi_closed.inter (isClosed_iInter fun i => isClosed_le (continuous_id.matrix_elem i i) continuous_const)
  have big : IsCompact (univ.pi fun _ : ι => univ.pi fun _ : ι => Icc (-R) R : Set (ι → ι → ℝ)) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine big.of_isClosed_subset cl ?_
  rintro S ⟨h, d⟩ i - j -
  have := semi_entry h i j
  exact abs_le.1 (by linarith [d i, d j])

lemma join_cont : Continuous (join (K := K)) := by unfold join; exact continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd

lemma split_cont : Continuous (unjoin (K := K)) := by unfold unjoin toBlocks₁₁ toBlocks₂₂; fun_prop

theorem admissible_compact {l : ℝ} : IsCompact (admissible K l) := by
  let R := 2 * (2 / l + 1)
  refine ((semi_compact (ι := K) R).prod (semi_compact (ι := K) R)).of_isClosed_subset ?_ ?_
  · have e : admissible K l = ({p | p.1.PosSemidef} ∩ {p | p.2.PosSemidef}) ∩ ⋂ T : Finset K, {p | Real.exp ((onSet (fun z => grp z ∈ T) (join p)).trace - Fintype.card (K ⊕ K) - 2 * T.card / l) ≤ (onSet (fun z => grp z ∈ T) (join p)).det} := by
      ext p; rw [admissible_iff]; simp [and_assoc]
    rw [e]
    refine ((semi_closed.preimage continuous_fst).inter (semi_closed.preimage continuous_snd)).inter (isClosed_iInter fun T => ?_)
    have c : Continuous fun p : Matrix K K ℝ × Matrix K K ℝ => onSet (fun z => grp z ∈ T) (join p) := (onSet_cont _).comp join_cont
    exact isClosed_le (((c.matrix_trace.sub continuous_const).sub continuous_const).rexp) c.matrix_det
  · intro p hp
    refine ⟨⟨hp.1.posSemidef, fun i => ?_⟩, ⟨hp.2.1.posSemidef, fun i => ?_⟩⟩ <;> obtain ⟨a, b, c⟩ := admissible_diag hp i
    · exact excess_big a (by linarith [excess_nonneg b])
    · exact excess_big b (by linarith [excess_nonneg a])

/-! ### All tuples are close to the admissible set -/

lemma gram_semi {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (x : ι × Fin m → ℝ) : (empCov (m := m) x).PosSemidef := by
  let X : Matrix ι (Fin m) ℝ := of fun i l => x (i, l)
  have e : empCov (m := m) x = (m:ℝ)⁻¹ • (X * Xᵀ) := by
    ext i j; simp only [empCov, of_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, X, smul_eq_mul]; rw [div_eq_inv_mul]
  have := posSemidef_self_mul_conjTranspose X
  rw [conjTranspose_eq_transpose_of_trivial] at this
  rw [e]; exact this.smul (by positivity)

lemma split_semi {G : Matrix (K ⊕ K) (K ⊕ K) ℝ} (h : G.PosSemidef) : (unjoin G).1.PosSemidef ∧ (unjoin G).2.PosSemidef := ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩

/-- The test with the matrix `2` at one place. -/
lemma size_test (G : Matrix (K ⊕ K) (K ⊕ K) ℝ) (i : K) : slope (onSet (fun z => grp z ∈ ({i} : Finset K)) ((2:ℝ) • 1)) G = (G (.inl i) (.inl i) + G (.inr i) (.inr i)) / 2 - Real.log 4 := by
  have e : onSet (fun z => grp z ∈ ({i} : Finset K)) ((2:ℝ) • (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ)) = diagonal fun z => if grp z = i then 2 else 1 := by
    ext a b
    simp only [onSet, Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply, Finset.mem_singleton, smul_eq_mul]
    by_cases h : a = b
    · subst h; by_cases h2 : grp a = i <;> simp [h2] <;> norm_num
    · simp [h]
  have v : (diagonal fun z : K ⊕ K => if grp z = i then (2:ℝ) else 1)⁻¹ = diagonal fun z => if grp z = i then 1 / 2 else 1 := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext z; split_ifs <;> norm_num
  have d : (diagonal fun z : K ⊕ K => if grp z = i then (2:ℝ) else 1).det = 4 := by
    have p1 : ∏ a : K, (if grp (Sum.inl a : K ⊕ K) = i then (2:ℝ) else 1) = 2 := by
      have h : ∀ a : K, (if grp (Sum.inl a : K ⊕ K) = i then (2:ℝ) else 1) = if a = i then 2 else 1 := fun a => by
        by_cases h : a = i
        · rw [if_pos h, if_pos (show grp (Sum.inl a : K ⊕ K) = i from h)]
        · rw [if_neg h, if_neg (show ¬ grp (Sum.inl a : K ⊕ K) = i from h)]
      rw [Finset.prod_congr rfl fun a _ => h a]; simp
    have p2 : ∏ a : K, (if grp (Sum.inr a : K ⊕ K) = i then (2:ℝ) else 1) = 2 := by
      have h : ∀ a : K, (if grp (Sum.inr a : K ⊕ K) = i then (2:ℝ) else 1) = if a = i then 2 else 1 := fun a => by
        by_cases h : a = i
        · rw [if_pos h, if_pos (show grp (Sum.inr a : K ⊕ K) = i from h)]
        · rw [if_neg h, if_neg (show ¬ grp (Sum.inr a : K ⊕ K) = i from h)]
      rw [Finset.prod_congr rfl fun a _ => h a]; simp
    rw [det_diagonal, Fintype.prod_sum_type, p1, p2]; norm_num
  rw [slope, e, v, d]
  congr 1
  have o : (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ) - (diagonal fun z => if grp z = i then 1 / 2 else 1) = diagonal fun z => if grp z = i then 1 / 2 else 0 := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.one_apply, diagonal_apply]
    by_cases h : a = b
    · subst h; by_cases h2 : grp a = i <;> simp [h2] <;> norm_num
    · simp [h]
  have s1 : ∑ a : K, (if grp (Sum.inl a : K ⊕ K) = i then (1 / 2 : ℝ) else 0) * G (.inl a) (.inl a) = G (.inl i) (.inl i) / 2 := by
    have h : ∀ a : K, (if grp (Sum.inl a : K ⊕ K) = i then (1 / 2 : ℝ) else 0) * G (.inl a) (.inl a) = if a = i then G (.inl a) (.inl a) / 2 else 0 := fun a => by
      by_cases h : a = i
      · rw [if_pos h, if_pos (show grp (Sum.inl a : K ⊕ K) = i from h)]; ring
      · rw [if_neg h, if_neg (show ¬ grp (Sum.inl a : K ⊕ K) = i from h), zero_mul]
    rw [Finset.sum_congr rfl fun a _ => h a]; simp
  have s2 : ∑ a : K, (if grp (Sum.inr a : K ⊕ K) = i then (1 / 2 : ℝ) else 0) * G (.inr a) (.inr a) = G (.inr i) (.inr i) / 2 := by
    have h : ∀ a : K, (if grp (Sum.inr a : K ⊕ K) = i then (1 / 2 : ℝ) else 0) * G (.inr a) (.inr a) = if a = i then G (.inr a) (.inr a) / 2 else 0 := fun a => by
      by_cases h : a = i
      · rw [if_pos h, if_pos (show grp (Sum.inr a : K ⊕ K) = i from h)]; ring
      · rw [if_neg h, if_neg (show ¬ grp (Sum.inr a : K ⊕ K) = i from h), zero_mul]
    rw [Finset.sum_congr rfl fun a _ => h a]; simp
  rw [o]; simp only [trace, diag_apply, diagonal_mul]
  rw [Fintype.sum_sum_type, s1, s2]; ring

/-- **All tuples are close to the admissible pairs.** -/
theorem no_outside {m : ℕ → ℕ} {l : ℝ} (l0 : 0 < l) (lim : Tendsto (fun n : ℕ => (m n : ℝ) / Real.log n) atTop (𝓝 l)) {O : Set (Matrix K K ℝ × Matrix K K ℝ)} (hO : IsOpen O) (sub : admissible K l ⊆ O) :
    Tendsto (fun n : ℕ => model (Fin n ⊕ Fin n) (m n) {x | ∃ a : K → Fin n, Function.Injective a ∧ unjoin (tupleGram (dbl a) x) ∉ O}) atTop (𝓝 0) := by
  classical
  let d₀ := 2 / l + 1
  let R := 2 * (d₀ + Real.log 4)
  let C : Set (Matrix (K ⊕ K) (K ⊕ K) ℝ) := {S | S.PosSemidef ∧ ∀ z, S z z ≤ R} ∩ unjoin ⁻¹' Oᶜ
  have cC : IsCompact C := (semi_compact R).inter_right (hO.isClosed_compl.preimage split_cont)
  let Q := {q : Finset K × Matrix (K ⊕ K) (K ⊕ K) ℝ × ℝ // q.2.1.PosDef ∧ (q.1.card : ℝ) < l * q.2.2 / 2}
  let W : Q → Set (Matrix (K ⊕ K) (K ⊕ K) ℝ) := fun q => {G | q.1.2.2 < slope (onSet (fun z => grp z ∈ q.1.1) q.1.2.1) G}
  have cover : C ⊆ ⋃ q, W q := by
    rintro G ⟨⟨hG, -⟩, out⟩
    obtain ⟨s1, s2⟩ := split_semi hG
    have na : unjoin G ∉ admissible K l := fun h => out (sub h)
    rw [admissible_iff] at na; push Not at na
    obtain ⟨T, hT⟩ := na s1 s2
    obtain ⟨δ, δ0, pδ, d, cd, h⟩ := price_test (join_semi s1 s2) hT
    refine mem_iUnion.2 ⟨⟨(T, join (unjoin G) + δ • 1, d), pδ, ?_⟩, ?_⟩
    · have : 2 * (T.card : ℝ) / l < d := cd
      rw [div_lt_iff₀ l0] at this; simp only; linarith
    · have e : join (unjoin G) + δ • (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ) = join ((unjoin G).1 + δ • 1, (unjoin G).2 + δ • 1) := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [join, Matrix.one_apply]
      have p1 : ((unjoin G).1 + δ • (1 : Matrix K K ℝ)).PosDef := PosDef.posSemidef_add s1 (PosDef.one.smul δ0)
      have p2 : ((unjoin G).2 + δ • (1 : Matrix K K ℝ)).PosDef := PosDef.posSemidef_add s2 (PosDef.one.smul δ0)
      have goal : d < slope (onSet (fun z => grp z ∈ T) (join (unjoin G) + δ • 1)) G := by
        rw [e, join_onSet, join_slope (onSet_pos p1) (onSet_pos p2)]
        rw [e, join_onSet] at h; exact h
      exact goal
  obtain ⟨t, ht⟩ := cC.elim_finite_subcover W (fun q => isOpen_lt continuous_const (slope_cont _)) cover
  let E : ∀ n, Finset K → Matrix (K ⊕ K) (K ⊕ K) ℝ → ℝ → Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (m n))) := fun n T S d => {x | ∃ a : K → Fin n, Function.Injective a ∧ d ≤ slope (onSet (fun z => grp z ∈ T) S) (tupleGram (dbl a) x)}
  have two : ((2:ℝ) • (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ)).PosDef := PosDef.one.smul two_pos
  have g1 : Tendsto (fun n => ∑ i : K, model (Fin n ⊕ Fin n) (m n) (E n {i} ((2:ℝ) • 1) d₀)) atTop (𝓝 0) := by
    have : (0 : ℝ≥0∞) = ∑ i : K, 0 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun i _ => no_expensive l0 lim {i} two ?_
    rw [Finset.card_singleton]; simp only [d₀]; field_simp; push_cast; linarith
  have g2 : Tendsto (fun n => ∑ q ∈ t, model (Fin n ⊕ Fin n) (m n) (E n q.1.1 q.1.2.1 q.1.2.2)) atTop (𝓝 0) := by
    have : (0 : ℝ≥0∞) = ∑ q ∈ t, 0 := by simp
    rw [this]
    exact tendsto_finsetSum _ fun q _ => no_expensive l0 lim q.1.1 q.2.1 q.2.2
  have g := g1.add g2; rw [add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g (fun _ => bot_le) fun n => ?_
  have inc : {x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (m n)) | ∃ a : K → Fin n, Function.Injective a ∧ unjoin (tupleGram (dbl a) x) ∉ O} ⊆ (⋃ i : K, E n {i} ((2:ℝ) • 1) d₀) ∪ ⋃ q ∈ t, E n q.1.1 q.1.2.1 q.1.2.2 := by
    rintro x ⟨a, ha, out⟩
    by_cases h : ∃ i : K, d₀ ≤ slope (onSet (fun z => grp z ∈ ({i} : Finset K)) ((2:ℝ) • 1)) (tupleGram (dbl a) x)
    · obtain ⟨i, hi⟩ := h
      exact .inl (mem_iUnion.2 ⟨i, a, ha, hi⟩)
    · push Not at h
      have ps : (tupleGram (dbl a) x).PosSemidef := gram_semi _
      have dg : ∀ z, tupleGram (dbl a) x z z ≤ R := fun z => by
        rcases z with i | i
        all_goals
          have := h i
          rw [size_test] at this
          have n1 : 0 ≤ tupleGram (dbl a) x (.inl i) (.inl i) := ps.diag_nonneg
          have n2 : 0 ≤ tupleGram (dbl a) x (.inr i) (.inr i) := ps.diag_nonneg
          simp only [R]; linarith
      obtain ⟨q, hq, w⟩ := mem_iUnion₂.1 (ht ⟨⟨ps, dg⟩, out⟩)
      exact .inr (mem_iUnion₂.2 ⟨q, hq, a, ha, le_of_lt w⟩)
  calc _ ≤ _ := measure_mono inc
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_iUnion_fintype_le _ _) (measure_biUnion_finset_le _ _))

end BlendAudit
