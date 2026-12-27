import BlendAudit.BlendDraws

/-!
# The value of the random model

`limitWin r l k` is the largest win of a blend on `k` groups over all admissible pairs. We give its value for one group, a lower bound by equal parts, and its size when `l` is small.
-/

open Matrix Set Filter Topology

namespace BlendAudit

/-- The win of a blend for a pair of covariance matrices. -/
noncomputable def pairWin {K : Type*} [Fintype K] (r : ℝ) (p : Matrix K K ℝ × Matrix K K ℝ) (v : K → ℝ) : ℝ := v ⬝ᵥ (r • p.1 - p.2) *ᵥ v

/-- The best win on `k` groups. -/
noncomputable def limitWin (r l : ℝ) (k : ℕ) : ℝ := sSup ((fun q : (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) × (Fin k → ℝ) => pairWin r q.1 q.2) '' (admissible (Fin k) l ×ˢ stdSimplex ℝ (Fin k)))

/-- The best win on any number of groups. -/
noncomputable def limitAll (r l : ℝ) : ℝ := ⨆ k : ℕ, limitWin r l (k + 1)

lemma pairWin_eq {K : Type*} [Fintype K] (r : ℝ) (p : Matrix K K ℝ × Matrix K K ℝ) (v : K → ℝ) : pairWin r p v = r * (v ⬝ᵥ p.1 *ᵥ v) - v ⬝ᵥ p.2 *ᵥ v := by
  rw [pairWin, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma pairWin_cont {K : Type*} [Fintype K] (r : ℝ) : Continuous fun q : (Matrix K K ℝ × Matrix K K ℝ) × (K → ℝ) => pairWin r q.1 q.2 := by
  unfold pairWin
  exact continuous_snd.dotProduct (((continuous_fst.fst.const_smul r).sub continuous_fst.snd).matrix_mulVec continuous_snd)

lemma pairWin_left {K : Type*} [Fintype K] (r : ℝ) (v : K → ℝ) : Continuous fun p : Matrix K K ℝ × Matrix K K ℝ => pairWin r p v := by
  unfold pairWin
  exact continuous_const.dotProduct (((continuous_fst.const_smul r).sub continuous_snd).matrix_mulVec continuous_const)

lemma pairWin_right {K : Type*} [Fintype K] (r : ℝ) (p : Matrix K K ℝ × Matrix K K ℝ) : Continuous fun v : K → ℝ => pairWin r p v := by
  unfold pairWin
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

lemma limit_bdd (r l : ℝ) (k : ℕ) : BddAbove ((fun q : (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) × (Fin k → ℝ) => pairWin r q.1 q.2) '' (admissible (Fin k) l ×ˢ stdSimplex ℝ (Fin k))) :=
  ((admissible_compact.prod (isCompact_stdSimplex ℝ _)).image (pairWin_cont r)).bddAbove

lemma le_limit {r l : ℝ} {k : ℕ} {p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ} (hp : p ∈ admissible (Fin k) l) {v : Fin k → ℝ} (hv : v ∈ stdSimplex ℝ (Fin k)) : pairWin r p v ≤ limitWin r l k :=
  le_csSup (limit_bdd r l k) ⟨(p, v), ⟨hp, hv⟩, rfl⟩

lemma simplex_ne {k : ℕ} (k0 : 0 < k) : (stdSimplex ℝ (Fin k)).Nonempty := ⟨_, single_mem_stdSimplex ℝ ⟨0, k0⟩⟩

lemma limit_nonempty (r : ℝ) {l : ℝ} (l0 : 0 < l) {k : ℕ} (k0 : 0 < k) : ((fun q : (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) × (Fin k → ℝ) => pairWin r q.1 q.2) '' (admissible (Fin k) l ×ˢ stdSimplex ℝ (Fin k))).Nonempty :=
  (Nonempty.prod ⟨_, one_admissible l0⟩ (simplex_ne k0)).image _

/-! ### One group -/

lemma one_group {l a b : ℝ} (l0 : 0 < l) (ha : 0 < a) (hb : 0 < b) (h : logExcess a + logExcess b ≤ 2 / l) : ((a • 1, b • 1) : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) ∈ admissible (Fin 1) l := by
  refine ⟨PosDef.one.smul ha, PosDef.one.smul hb, fun T => ?_⟩
  rcases T.eq_empty_or_nonempty with e | ⟨i, hi⟩
  · subst e; simp [defect, onSet]
  · have : T = {i} := by ext j; rw [Subsingleton.elim j i]; simp [hi]
    subst this
    rw [defect_single, defect_single, Finset.card_singleton]; simpa using h

/-- **The best single group.** -/
theorem limit_one (r : ℝ) {l : ℝ} (l0 : 0 < l) : limitWin r l 1 = sSup {y | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (a - 1 - Real.log a) + (b - 1 - Real.log b) ≤ 2 / l ∧ y = r * a - b} := by
  rw [limitWin]; congr 1; ext y
  simp only [mem_image, mem_prod, Prod.exists, mem_ofPred_eq]
  have val : ∀ (A B : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ), v ∈ stdSimplex ℝ (Fin 1) → pairWin r (A, B) v = r * A 0 0 - B 0 0 := fun A B v hv => by
    have : v 0 = 1 := by simpa using hv.2
    rw [pairWin_eq]; simp [dotProduct, mulVec, this]
  constructor
  · rintro ⟨A, B, v, ⟨h, hv⟩, rfl⟩
    obtain ⟨a, b, c⟩ := admissible_diag h 0
    exact ⟨_, _, a, b, c, val A B v hv⟩
  · rintro ⟨a, b, a0, b0, c, rfl⟩
    refine ⟨a • 1, b • 1, _, ⟨one_group l0 a0 b0 c, single_mem_stdSimplex ℝ 0⟩, ?_⟩
    rw [val _ _ _ (single_mem_stdSimplex ℝ 0)]; simp

lemma one_le {r l a b : ℝ} (l0 : 0 < l) (ha : 0 < a) (hb : 0 < b) (h : logExcess a + logExcess b ≤ 2 / l) : r * a - b ≤ limitWin r l 1 := by
  have := le_limit (r := r) (one_group l0 ha hb h) (single_mem_stdSimplex ℝ 0)
  rw [pairWin_eq] at this; simpa [dotProduct, mulVec] using this

/-- More groups add less than one to the best single win. -/
theorem limit_le_one {r l : ℝ} (r0 : 0 < r) (l0 : 0 < l) {k : ℕ} (k0 : 0 < k) : limitWin r l k ≤ limitWin r l 1 + 1 := by
  refine csSup_le (limit_nonempty r l0 k0) ?_
  rintro _ ⟨⟨p, v⟩, ⟨hp, hv⟩, rfl⟩
  have d : ∀ i, r * p.1 i i ≤ limitWin r l 1 + 1 := fun i => by
    obtain ⟨a, b, c⟩ := admissible_diag hp i
    have e1 : logExcess 1 = 0 := by simp [logExcess]
    have := one_le (r := r) l0 a one_pos (by rw [e1]; linarith [excess_nonneg b])
    linarith
  have h1 := mean_square hp.1.posSemidef hv
  have h2 := hp.2.1.posSemidef.dotProduct_mulVec_nonneg v; rw [star_trivial] at h2
  have h3 : r * ∑ g, v g * p.1 g g ≤ limitWin r l 1 + 1 := by
    calc _ = ∑ g, v g * (r * p.1 g g) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
      _ ≤ ∑ g, v g * (limitWin r l 1 + 1) := Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (d g) (hv.1 g)
      _ = _ := by rw [← Finset.sum_mul, hv.2, one_mul]
  simp only [pairWin_eq]
  linarith [mul_le_mul_of_nonneg_left h1 r0.le]

lemma limitAll_bdd {r l : ℝ} (r0 : 0 < r) (l0 : 0 < l) : BddAbove (range fun k : ℕ => limitWin r l (k + 1)) := ⟨limitWin r l 1 + 1, by rintro _ ⟨k, rfl⟩; exact limit_le_one r0 l0 k.succ_pos⟩

lemma limit_le_all {r l : ℝ} (r0 : 0 < r) (l0 : 0 < l) {k : ℕ} (k0 : 0 < k) : limitWin r l k ≤ limitAll r l := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
  exact le_ciSup (limitAll_bdd r0 l0) j

/-! ### Equal parts -/

/-- The matrix with the variance `a` in the direction of the equal blend of `j` groups. -/
noncomputable def evenCov (j : ℕ) (a : ℝ) : Matrix (Fin j) (Fin j) ℝ := 1 + ((a - 1) / j) • vecMulVec 1 1

lemma spread_quad (j : ℕ) (a : ℝ) (x : Fin j → ℝ) : x ⬝ᵥ evenCov j a *ᵥ x = ∑ i, x i ^ 2 + (a - 1) / j * (∑ i, x i) ^ 2 := by
  have : vecMulVec (1 : Fin j → ℝ) 1 *ᵥ x = fun _ => ∑ i, x i := by funext i; simp [mulVec, dotProduct, vecMulVec_apply]
  rw [evenCov, add_mulVec, one_mulVec, dotProduct_add, smul_mulVec, this, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct]; rw [← Finset.sum_mul]; congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma spread_pos {j : ℕ} (j0 : 0 < j) {a : ℝ} (ha : 0 < a) : (evenCov j a).PosDef := by
  have jr : (0:ℝ) < j := by exact_mod_cast j0
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; ext i i'; simp [evenCov, vecMulVec_apply, Matrix.one_apply, eq_comm]
  · rw [star_trivial, spread_quad]
    have cs : (∑ i, x i) ^ 2 ≤ j * ∑ i, x i ^ 2 := by have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x); simpa using this
    have pos : 0 < ∑ i, x i ^ 2 := by
      have := dotProduct_star_self_pos_iff.2 hx; rw [star_trivial] at this
      simpa only [dotProduct, sq] using this
    have e : (a - 1) / j * (∑ i, x i) ^ 2 = a * ((∑ i, x i) ^ 2 / j) - (∑ i, x i) ^ 2 / j := by ring
    have q : (∑ i, x i) ^ 2 / j ≤ ∑ i, x i ^ 2 := by rw [div_le_iff₀ jr]; linarith
    have q0 : 0 ≤ (∑ i, x i) ^ 2 / j := by positivity
    rw [e]
    rcases q0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos ha h; linarith

lemma spread_defect {j : ℕ} (j0 : 0 < j) {a : ℝ} (ha : 0 < a) (T : Finset (Fin j)) : defect (· ∈ T) (evenCov j a) ≤ T.card / j * logExcess a := by
  have jr : (0:ℝ) < j := by exact_mod_cast j0
  let u : Fin j → ℝ := fun i => if i ∈ T then 1 else 0
  have e : onSet (· ∈ T) (evenCov j a) = 1 + vecMulVec (((a - 1) / j) • u) u := by
    ext i i'; simp only [onSet, evenCov, Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, u]; ring
  have dot : u ⬝ᵥ (((a - 1) / j) • u) = (a - 1) * (T.card / j) := by
    rw [dotProduct_smul]; simp [dotProduct, u]; ring
  have tr : (1 + vecMulVec (((a - 1) / j) • u) u).trace = j + (a - 1) * (T.card / j) := by
    rw [trace_add, trace_one, Fintype.card_fin, trace_vecMulVec, dotProduct_comm, dot]
  have dt : (1 + vecMulVec (((a - 1) / j) • u) u).det = 1 + (a - 1) * (T.card / j) := by rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dot]
  set t : ℝ := T.card / j with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one jr]; exact_mod_cast (Finset.card_le_univ T).trans (by simp)
  have cc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 ha) (sub_nonneg.2 t1) t0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at cc
  rw [show 1 - t + t * a = 1 + (a - 1) * t by ring] at cc
  rw [defect, e, tr, dt, Fintype.card_fin, logExcess]; linarith

/-- **Equal parts.** -/
theorem limit_equal {r l : ℝ} (l0 : 0 < l) {j : ℕ} (j0 : 0 < j) : limitWin r (l / j) 1 / j ≤ limitWin r l j := by
  have jr : (0:ℝ) < j := by exact_mod_cast j0
  rw [div_le_iff₀ jr, limit_one r (div_pos l0 jr)]
  refine csSup_le ⟨_, 1, 1, one_pos, one_pos, by simp; positivity, rfl⟩ ?_
  rintro _ ⟨a, b, a0, b0, h, rfl⟩
  have ad : (evenCov j a, evenCov j b) ∈ admissible (Fin j) l := by
    refine ⟨spread_pos j0 a0, spread_pos j0 b0, fun T => (add_le_add (spread_defect j0 a0 T) (spread_defect j0 b0 T)).trans ?_⟩
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left (h : logExcess a + logExcess b ≤ _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have eq : (fun _ => (j:ℝ)⁻¹) ∈ stdSimplex ℝ (Fin j) := ⟨fun _ => by positivity, by simp [jr.ne']⟩
  have := le_limit (r := r) ad eq
  rw [pairWin_eq, spread_quad, spread_quad] at this
  have v : ∀ a : ℝ, ∑ _i : Fin j, ((j:ℝ)⁻¹) ^ 2 + (a - 1) / j * (∑ _i : Fin j, (j:ℝ)⁻¹) ^ 2 = a / j := fun a => by simp; field_simp; ring
  rw [v, v] at this
  calc r * a - b = (r * (a / j) - b / j) * j := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right this jr.le

lemma excess_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : logExcess y + (1 - 1 / y) * (x - y) ≤ logExcess x := by
  have := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at this
  have e : (1 - 1 / y) * (x - y) = x - y - (x / y - 1) := by field_simp
  unfold logExcess; rw [e]; linarith

/-- **An exact number of equal parts.** -/
theorem limit_exact {r l : ℝ} (r0 : 0 < r) (r1 : r < 1) (l0 : 0 < l) {j : ℕ} (hj : (j:ℝ) = (1 - r) ^ 2 * l / (2 * r)) : limitWin r (l / j) 1 / j = 2 * r / ((1 - r) * l) ∧ 2 * r / ((1 - r) * l) ≤ limitWin r l j := by
  have s0 : 0 < 1 - r := by linarith
  have jr : (0:ℝ) < j := by rw [hj]; positivity
  have j0 : 0 < j := by exact_mod_cast jr
  have two : 2 / (l / j) = (1 - r) ^ 2 / r := by rw [hj]; field_simp
  have ex : logExcess (1 / r) + logExcess r = (1 - r) ^ 2 / r := by unfold logExcess; rw [one_div, Real.log_inv]; field_simp; ring
  have w : limitWin r (l / j) 1 = 1 - r := by
    refine le_antisymm ?_ ?_
    · rw [limit_one r (div_pos l0 jr)]
      refine csSup_le ⟨_, 1, 1, one_pos, one_pos, by simp; positivity, rfl⟩ ?_
      rintro _ ⟨a, b, a0, b0, h, rfl⟩
      have h : logExcess a + logExcess b ≤ (1 - r) ^ 2 / r := by rw [← two]; exact h
      have t1 := excess_tangent a0 (one_div_pos.2 r0)
      have t2 := excess_tangent b0 r0
      have e1 : (1 - 1 / (1 / r)) * (a - 1 / r) + (1 - 1 / r) * (b - r) = (1 - r) / r * (r * a - b - (1 - r)) := by field_simp; ring
      have : (1 - r) / r * (r * a - b - (1 - r)) ≤ 0 := by rw [← e1]; linarith
      have := nonpos_of_mul_nonpos_right this (div_pos s0 r0); linarith
    · have := one_le (r := r) (div_pos l0 jr) (one_div_pos.2 r0) r0 (by rw [ex, two])
      rwa [mul_one_div_cancel r0.ne'] at this
  have v : limitWin r (l / j) 1 / j = 2 * r / ((1 - r) * l) := by rw [w, hj]; field_simp
  exact ⟨v, v ▸ limit_equal l0 j0⟩

lemma limitAll_pos {r l : ℝ} (r0 : 0 < r) (l0 : 0 < l) : 0 < limitAll r l := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max 1 (l * logExcess (2 / r) / 2))
  have j1 : (1:ℝ) < j := (le_max_left _ _).trans_lt hj
  have j2 := (le_max_right _ _).trans_lt hj
  have j0 : 0 < j := by have : (0:ℝ) < j := by linarith
                        exact_mod_cast this
  have jr : (0:ℝ) < j := by linarith
  have e1 : logExcess 1 = 0 := by simp [logExcess]
  have := one_le (r := r) (div_pos l0 jr) (div_pos two_pos r0) one_pos (by rw [e1, add_zero, div_div_eq_mul_div, le_div_iff₀ l0]; linarith)
  rw [mul_div_cancel₀ _ r0.ne'] at this
  have h2 : 0 < limitWin r (l / j) 1 / j := div_pos (by linarith) jr
  exact h2.trans_le ((limit_equal l0 j0).trans (limit_le_all r0 l0 j0))

/-- The least number of groups that reaches the share `1 - η` in the limit. -/
noncomputable def limitFewest (r l η : ℝ) : ℕ := sInf {k | 1 ≤ k ∧ (1 - η) * limitAll r l ≤ limitWin r l k}

/-- **For small `l` one group is enough.** -/
theorem limit_small {r η : ℝ} (r0 : 0 < r) (h0 : 0 < η) (h1 : η < 1) : ∃ l₀ > 0, ∀ l, 0 < l → l < l₀ → limitFewest r l η = 1 := by
  let a := (1 / η + 1) / r
  have a0 : 0 < a := by positivity
  refine ⟨2 / (logExcess a + 1), div_pos two_pos (by linarith [excess_nonneg a0]), fun l l0 hl => ?_⟩
  have e1 : logExcess 1 = 0 := by simp [logExcess]
  have ex : logExcess a + logExcess 1 ≤ 2 / l := by
    rw [lt_div_iff₀ (by linarith [excess_nonneg a0])] at hl
    rw [e1, add_zero, le_div_iff₀ l0]; nlinarith
  have w := one_le (r := r) l0 a0 one_pos ex
  rw [show r * a - 1 = 1 / η by simp only [a]; field_simp; ring] at w
  have up : limitAll r l ≤ limitWin r l 1 + 1 := ciSup_le fun k => limit_le_one r0 l0 k.succ_pos
  have good : (1 - η) * limitAll r l ≤ limitWin r l 1 := by
    have : 1 ≤ η * limitWin r l 1 := by rw [div_le_iff₀ h0] at w; linarith
    nlinarith [mul_le_mul_of_nonneg_left up (sub_nonneg.2 h1.le)]
  exact le_antisymm (Nat.sInf_le ⟨le_rfl, good⟩) (Nat.sInf_mem (s := {k | 1 ≤ k ∧ (1 - η) * limitAll r l ≤ limitWin r l k}) ⟨1, le_rfl, good⟩).1

end BlendAudit
