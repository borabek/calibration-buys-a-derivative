import BlendAudit.CircleWin
import BlendAudit.EqualPartsUpper
import BlendAudit.SpreadLaw

/-!
# Groups with one order on the left and another on the right

Below a cut the laws of the groups increase along one list, above it along another list. The two lists need not be related. Some blend of `k` equal parts serves both sides: cut the groups into `k` cells along each list, and choose one group for every cell of both lists at once. This is possible without bias by the theorem of Birkhoff.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι : Type*} [Fintype ι]

/-- `k` cells of equal weight along the list `r`. -/
lemma exists_cells {n : ℕ} (r : ι ≃ Fin n) {w : ι → ℝ} (hw : IsBlend w) (k : ℕ) :
    ∃ X : Fin k → ι → ℝ, (∀ i g, 0 ≤ X i g) ∧ (∀ i, ∑ g, X i g = 1) ∧ (∀ g, ∑ i, X i g = k * w g) ∧ ∀ i j, i < j → ∀ g h, X i g ≠ 0 → X j h ≠ 0 → r g ≤ r h := by
  classical
  let a : ℕ → ℝ := fun j => k * ∑ m ∈ range j, if h : m < n then w (r.symm ⟨m, h⟩) else 0
  let C : ℕ → ℝ → ℝ := fun i x => max 0 (min 1 (x - i))
  have Cm : ∀ i, Monotone (C i) := fun i x y h => max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h _))
  have am : Monotone a := monotone_nat_of_le_succ fun j => by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rw [sum_range_succ]
    refine le_add_of_nonneg_right ?_
    split_ifs
    · exact hw.1 _
    · exact le_rfl
  have a0 : a 0 = 0 := by simp [a]
  have an : a n = k := by
    have : ∑ m ∈ range n, (if h : m < n then w (r.symm ⟨m, h⟩) else 0) = 1 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => if h : m < n then w (r.symm ⟨m, h⟩) else 0) n, ← hw.2, ← r.symm.sum_comp]
      exact sum_congr rfl fun i _ => by simp
    simp only [a, this, mul_one]
  have step : ∀ g, a (r g + 1) - a (r g) = k * w g := fun g => by
    simp only [a, sum_range_succ, dif_pos (r g).2, Fin.eta, Equiv.symm_apply_apply]; ring
  have Csum : ∀ (K : ℕ) (x : ℝ), 0 ≤ x → ∑ i ∈ range K, C i x = min x K := fun K x x0 => by
    induction K with
    | zero => simp [x0]
    | succ K ih =>
      rw [sum_range_succ, ih]; push_cast
      simp only [C]
      rcases le_total x K with h | h
      · rw [min_eq_left h, min_eq_left (by linarith : x ≤ K + 1), max_eq_left ((min_le_right _ _).trans (by linarith)), add_zero]
      · rw [min_eq_right h, max_eq_right (le_min zero_le_one (by linarith))]
        rcases le_total x (K + 1) with h' | h'
        · rw [min_eq_right (by linarith), min_eq_left h']; ring
        · rw [min_eq_left (by linarith), min_eq_right h']
  have ge0 : ∀ j, 0 ≤ a j := fun j => a0 ▸ am (Nat.zero_le j)
  refine ⟨fun i g => C i (a (r g + 1)) - C i (a (r g)), fun i g => sub_nonneg.2 (Cm _ (am (Nat.le_succ _))), fun i => ?_, fun g => ?_, fun i j hij g h hg hh => ?_⟩
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
    have i0 : (0:ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [← r.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m => C i (a (m + 1)) - C i (a m)) n, sum_range_sub fun m => C i (a m), a0, an]
    simp only [C]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left ((min_le_right _ _).trans (by linarith)), sub_zero]
  · rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => C i (a (r g + 1))) k, Fin.sum_univ_eq_sum_range (fun i => C i (a (r g))) k, Csum _ _ (ge0 _), Csum _ _ (ge0 _), min_eq_left (an ▸ am (r g).2), min_eq_left (an ▸ am (r g).2.le), step]
  · by_contra hc
    rw [not_le] at hc
    have hij' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have p1 : a (r g) < i + 1 := by
      by_contra q; rw [not_lt] at q
      refine hg ?_
      have q' : (i:ℝ) + 1 ≤ a (r g + 1) := q.trans (am (Nat.le_succ _))
      simp only [C]; rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self]
    have p2 : (j:ℝ) < a (r h + 1) := by
      by_contra q; rw [not_lt] at q
      refine hh ?_
      have q' : a (r h) ≤ (j:ℝ) := (am (Nat.le_succ _)).trans q
      simp only [C]; rw [max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self]
    have : a (r h + 1) ≤ a (r g) := am (by exact_mod_cast hc)
    linarith

/-- One group from every cell: the sum of a monotone function changes by at most its range. -/
lemma cells_range {n : ℕ} (r : ι ≃ Fin n) {k : ℕ} {X : Fin k → ι → ℝ} (ord : ∀ i j, i < j → ∀ g h, X i g ≠ 0 → X j h ≠ 0 → r g ≤ r h)
    {f : ι → ℝ} (mono : ∀ g h, r g ≤ r h → f g ≤ f h) {p : ℝ} (osc : ∀ g h, f g - f h ≤ p) (p0 : 0 ≤ p) {τ τ' : Fin k → ι} (hτ : ∀ i, X i (τ i) ≠ 0) (hτ' : ∀ i, X i (τ' i) ≠ 0) :
    ∑ i, f (τ i) - ∑ i, f (τ' i) ≤ p := by
  cases k with
  | zero => simpa using p0
  | succ K =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ fun i => f (τ' i)]
    have : ∑ i : Fin K, f (τ i.castSucc) ≤ ∑ i : Fin K, f (τ' i.succ) := sum_le_sum fun i _ => mono _ _ (ord _ _ (Fin.castSucc_lt_succ) _ _ (hτ _) (hτ' _))
    linarith [osc (τ (Fin.last K)) (τ' 0)]

/-- A random number in an interval of length `p` has variance at most `p² / 4`. -/
lemma range_variance {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (W0 : ∀ ω, 0 ≤ W ω) (W1 : ∑ ω, W ω = 1) (Y : Ω → ℝ) {p : ℝ} (hY : ∀ ω ω', W ω ≠ 0 → W ω' ≠ 0 → Y ω - Y ω' ≤ p) :
    ∑ ω, W ω * (Y ω - ∑ ω, W ω * Y ω) ^ 2 ≤ p ^ 2 / 4 := by
  classical
  have ne : (univ.filter fun ω => W ω ≠ 0).Nonempty := by
    by_contra h
    have : ∀ ω, W ω = 0 := fun ω => by by_contra hω; exact h ⟨ω, by simp [hω]⟩
    simp [this] at W1
  obtain ⟨u, hu, mu⟩ := exists_max_image _ Y ne
  obtain ⟨l, hl, ml⟩ := exists_min_image _ Y ne
  set c := (Y u + Y l) / 2 with hc
  set e := ∑ ω, W ω * Y ω with he
  have d := hY u l (by simpa using hu) (by simpa using hl)
  have split : ∑ ω, W ω * (Y ω - c) ^ 2 = ∑ ω, W ω * (Y ω - e) ^ 2 + (e - c) ^ 2 := by
    have : ∀ ω, W ω * (Y ω - c) ^ 2 = W ω * (Y ω - e) ^ 2 + (2 * (e - c) * (W ω * Y ω) + (c ^ 2 - e ^ 2) * W ω) := fun ω => by ring
    simp only [this, sum_add_distrib, ← mul_sum, W1, ← he]; ring
  have : ∑ ω, W ω * (Y ω - c) ^ 2 ≤ p ^ 2 / 4 := by
    calc _ ≤ ∑ ω, W ω * (p ^ 2 / 4) := sum_le_sum fun ω _ => by
          by_cases h : W ω = 0
          · simp [h]
          have m : ω ∈ univ.filter fun ω => W ω ≠ 0 := by simp [h]
          have a := mu ω m; have b := ml ω m
          exact mul_le_mul_of_nonneg_left (by nlinarith) (W0 ω)
      _ = _ := by rw [← sum_mul, W1, one_mul]
  linarith [sq_nonneg (e - c)]

/-- Independent choices, one for each place: what a function of one choice sees. -/
lemma product_marginal {k : ℕ} [DecidableEq ι] (π : Fin k → ι → ℝ) (one : ∀ i, ∑ g, π i g = 1) (i : Fin k) (φ : ι → ℝ) : ∑ τ : Fin k → ι, (∏ j, π j (τ j)) * φ (τ i) = ∑ g, π i g * φ g := by
  have e : ∀ τ : Fin k → ι, (∏ j, π j (τ j)) * φ (τ i) = ∏ j, π j (τ j) * if j = i then φ (τ j) else 1 := fun τ => by rw [prod_mul_distrib, prod_ite_eq' univ i, if_pos (mem_univ i)]
  simp only [e]
  rw [← Fintype.prod_sum fun j g => π j g * if j = i then φ g else 1, prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj, one]
  · simp

/-- **One choice for two lists.** -/
lemma exists_coupling {k : ℕ} {w : ι → ℝ} (w0 : ∀ g, 0 ≤ w g) {X Y : Fin k → ι → ℝ} (X0 : ∀ i g, 0 ≤ X i g) (Y0 : ∀ i g, 0 ≤ Y i g) (X1 : ∀ i, ∑ g, X i g = 1) (Y1 : ∀ i, ∑ g, Y i g = 1)
    (Xw : ∀ g, ∑ i, X i g = k * w g) (Yw : ∀ g, ∑ i, Y i g = k * w g) :
    ∃ W : Equiv.Perm (Fin k) × (Fin k → ι) → ℝ, (∀ ω, 0 ≤ W ω) ∧ ∑ ω, W ω = 1 ∧ (∀ i (φ : ι → ℝ), ∑ ω, W ω * φ (ω.2 i) = ∑ g, X i g * φ g) ∧ (∀ j (φ : ι → ℝ), ∑ ω, W ω * φ (ω.2 (ω.1.symm j)) = ∑ g, Y j g * φ g) := by
  classical
  have Xz : ∀ i g, k * w g = 0 → X i g = 0 := fun i g h => (sum_eq_zero_iff_of_nonneg fun i _ => X0 i g).1 ((Xw g).trans h) i (mem_univ i)
  have Yz : ∀ i g, k * w g = 0 → Y i g = 0 := fun i g h => (sum_eq_zero_iff_of_nonneg fun i _ => Y0 i g).1 ((Yw g).trans h) i (mem_univ i)
  have kw : ∀ g, 0 ≤ k * w g := fun g => mul_nonneg (Nat.cast_nonneg k) (w0 g)
  let Z : Fin k → Fin k → ι → ℝ := fun i j g => X i g * Y j g / (k * w g)
  have Z0 : ∀ i j g, 0 ≤ Z i j g := fun i j g => div_nonneg (mul_nonneg (X0 i g) (Y0 j g)) (kw g)
  have Zx : ∀ i g, ∑ j, Z i j g = X i g := fun i g => by
    by_cases h : k * w g = 0
    · simp [Z, h, Xz i g h]
    · simp only [Z]; rw [← sum_div, ← mul_sum, Yw, mul_div_assoc, div_self h, mul_one]
  have Zy : ∀ j g, ∑ i, Z i j g = Y j g := fun j g => by
    by_cases h : k * w g = 0
    · simp [Z, h, Yz j g h]
    · simp only [Z]; rw [← sum_div, ← sum_mul, Xw, mul_comm, mul_div_assoc, div_self h, mul_one]
  let M : Matrix (Fin k) (Fin k) ℝ := fun i j => ∑ g, Z i j g
  have M0 : ∀ i j, 0 ≤ M i j := fun i j => sum_nonneg fun g _ => Z0 i j g
  have hM : M ∈ doublyStochastic ℝ (Fin k) := mem_doublyStochastic_iff_sum.2 ⟨M0, fun i => by
    show ∑ j, ∑ g, Z i j g = 1
    rw [sum_comm]; simp only [Zx, X1], fun j => by
    show ∑ i, ∑ g, Z i j g = 1
    rw [sum_comm]; simp only [Zy, Y1]⟩
  obtain ⟨c, c0, c1, cM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have cM' : ∀ i j, ∑ σ : Equiv.Perm (Fin k), (if σ i = j then c σ else 0) = M i j := fun i j => by
    rw [← cM, Matrix.sum_apply]
    exact sum_congr rfl fun σ _ => by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  let π : Fin k → Fin k → ι → ℝ := fun i j g => if M i j = 0 then X i g else Z i j g / M i j
  have π0 : ∀ i j g, 0 ≤ π i j g := fun i j g => by
    simp only [π]; split_ifs
    · exact X0 i g
    · exact div_nonneg (Z0 i j g) (M0 i j)
  have π1 : ∀ i j, ∑ g, π i j g = 1 := fun i j => by
    by_cases h : M i j = 0
    · simp only [π, h, if_true, X1]
    · simp only [π, h, if_false]; rw [← sum_div]; exact div_self h
  have πM : ∀ i j g, M i j * π i j g = Z i j g := fun i j g => by
    by_cases h : M i j = 0
    · rw [h, zero_mul]; exact ((sum_eq_zero_iff_of_nonneg fun g _ => Z0 i j g).1 h g (mem_univ g)).symm
    · simp only [π, h, if_false]; field_simp
  -- a sum over permutations sees only one entry of the matrix
  have see : ∀ i (F : Fin k → ℝ), ∑ σ : Equiv.Perm (Fin k), c σ * F (σ i) = ∑ j, M i j * F j := fun i F => by
    simp only [← cM', sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => by simp [ite_mul]
  have see' : ∀ j (F : Fin k → ℝ), ∑ σ : Equiv.Perm (Fin k), c σ * F (σ.symm j) = ∑ i, M i j * F i := fun j F => by
    simp only [← cM', sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_eq_single (σ.symm j)]
    · simp
    · intro i _ hi
      have : σ i ≠ j := fun h => hi (by rw [← h]; simp)
      simp [this]
    · simp
  refine ⟨fun ω => c ω.1 * ∏ i, π i (ω.1 i) (ω.2 i), fun ω => mul_nonneg (c0 _) (prod_nonneg fun i _ => π0 _ _ _), ?_, fun i φ => ?_, fun j φ => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    have : ∀ σ : Equiv.Perm (Fin k), ∑ τ : Fin k → ι, ∏ i, π i (σ i) (τ i) = 1 := fun σ => by
      rw [← Fintype.prod_sum fun i g => π i (σ i) g]; simp [π1]
    simp [this, c1]
  · rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum]
    have : ∀ σ : Equiv.Perm (Fin k), ∑ τ : Fin k → ι, (∏ i, π i (σ i) (τ i)) * φ (τ i) = ∑ g, π i (σ i) g * φ g := fun σ => product_marginal (fun i g => π i (σ i) g) (fun i => π1 i _) i φ
    simp only [this]
    rw [see i fun j => ∑ g, π i j g * φ g]
    simp only [mul_sum, ← mul_assoc, πM]
    rw [sum_comm]; simp only [← sum_mul, Zx]
  · rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum]
    have : ∀ σ : Equiv.Perm (Fin k), ∑ τ : Fin k → ι, (∏ i, π i (σ i) (τ i)) * φ (τ (σ.symm j)) = ∑ g, π (σ.symm j) j g * φ g := fun σ => by
      rw [product_marginal (fun i g => π i (σ i) g) (fun i => π1 i _) (σ.symm j) φ]; simp
    simp only [this]
    rw [see' j fun i => ∑ g, π i j g * φ g]
    simp only [mul_sum, ← mul_assoc, πM]
    rw [sum_comm]; simp only [← sum_mul, Zy]

/-- What the choice does to a function that is monotone along the list. -/
lemma cells_variance {n k : ℕ} (r : ι ≃ Fin n) {w : ι → ℝ} {X : Fin k → ι → ℝ} (X0 : ∀ i g, 0 ≤ X i g) (Xw : ∀ g, ∑ i, X i g = k * w g) (ord : ∀ i j, i < j → ∀ g h, X i g ≠ 0 → X j h ≠ 0 → r g ≤ r h)
    {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (W0 : ∀ ω, 0 ≤ W ω) (W1 : ∑ ω, W ω = 1) (τ : Ω → Fin k → ι) (mar : ∀ i (φ : ι → ℝ), ∑ ω, W ω * φ (τ ω i) = ∑ g, X i g * φ g)
    {f : ι → ℝ} (mono : ∀ g h, r g ≤ r h → f g ≤ f h) {p : ℝ} (osc : ∀ g h, f g - f h ≤ p) (p0 : 0 ≤ p) :
    (∀ ω i, W ω ≠ 0 → X i (τ ω i) ≠ 0) ∧ ∑ ω, W ω * (∑ i, f (τ ω i) - k * ∑ g, w g * f g) ^ 2 ≤ p ^ 2 / 4 := by
  classical
  have pos : ∀ ω i, W ω ≠ 0 → X i (τ ω i) ≠ 0 := fun ω i hω hX => by
    have := mar i fun g => if g = τ ω i then 1 else 0
    rw [sum_eq_single (τ ω i) (fun g _ hg => by simp [hg]) (by simp), hX, zero_mul] at this
    have := (sum_eq_zero_iff_of_nonneg fun ω' _ => mul_nonneg (W0 ω') (by split_ifs <;> norm_num)).1 this ω (mem_univ ω)
    simp [hω] at this
  refine ⟨pos, ?_⟩
  have mean : ∑ ω, W ω * ∑ i, f (τ ω i) = k * ∑ g, w g * f g := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [mar]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => by rw [← sum_mul, Xw]; ring
  rw [← mean]
  exact range_variance W0 W1 _ fun ω ω' h h' => cells_range r ord mono osc p0 (fun i => pos ω i h) fun i => pos ω' i h'

/-- **Two unrelated lists.** Let the functions `F g` increase along the list `r₁` below `c`, where they differ by at most `p`, and along the list `r₂` above `c`, where they differ by at most `q`. Then some blend of `k` equal parts is within
`(c p² + (1 - c) q²) / (4 k²)` of `w`. -/
theorem two_orders [DecidableEq ι] {n₁ n₂ : ℕ} (r₁ : ι ≃ Fin n₁) (r₂ : ι ≃ Fin n₂) {F : ι → ℝ → ℝ} (nF : ∀ g, Nice (F g)) {c p q : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (mono₁ : ∀ t < c, ∀ g h, r₁ g ≤ r₁ h → F g t ≤ F h t) (mono₂ : ∀ t > c, ∀ g h, r₂ g ≤ r₂ h → F g t ≤ F h t)
    (osc₁ : ∀ t < c, ∀ g h, F g t - F h t ≤ p) (osc₂ : ∀ t > c, ∀ g h, F g t - F h t ≤ q) {w : ι → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ τ : Fin k → ι, (∀ i, w (τ i) ≠ 0) ∧ ∫ t in (0:ℝ)..1, (∑ g, ofList τ g * F g t - ∑ g, w g * F g t) ^ 2 ≤ (c * p ^ 2 + (1 - c) * q ^ 2) / (4 * (k:ℝ) ^ 2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨X, X0, X1, Xw, Xo⟩ := exists_cells r₁ hw k
  obtain ⟨Y, Y0, Y1, Yw, Yo⟩ := exists_cells r₂ hw k
  obtain ⟨W, W0, W1, mx, my⟩ := exists_coupling hw.1 X0 Y0 X1 Y1 Xw Yw
  let e : (Equiv.Perm (Fin k) × (Fin k → ι)) → ℝ → ℝ := fun ω t => (∑ g, ofList ω.2 g * F g t - ∑ g, w g * F g t) ^ 2
  have form : ∀ ω t, e ω t = (∑ i, F (ω.2 i) t - k * ∑ g, w g * F g t) ^ 2 / (k:ℝ) ^ 2 := fun ω t => by
    simp only [e]; rw [ofList_sum ω.2 fun g => F g t]; field_simp
  have left : ∀ t < c, ∑ ω, W ω * e ω t ≤ p ^ 2 / (4 * (k:ℝ) ^ 2) := fun t ht => by
    have := (cells_variance r₁ X0 Xw Xo W0 W1 (fun ω => ω.2) mx (mono₁ t ht) (osc₁ t ht) p0).2
    calc _ = (∑ ω, W ω * (∑ i, F (ω.2 i) t - k * ∑ g, w g * F g t) ^ 2) / (k:ℝ) ^ 2 := by rw [sum_div]; exact sum_congr rfl fun ω _ => by rw [form]; ring
      _ ≤ p ^ 2 / 4 / (k:ℝ) ^ 2 := by gcongr
      _ = _ := by rw [div_div]
  have right : ∀ t > c, ∑ ω, W ω * e ω t ≤ q ^ 2 / (4 * (k:ℝ) ^ 2) := fun t ht => by
    have := (cells_variance r₂ Y0 Yw Yo W0 W1 (fun ω j => ω.2 (ω.1.symm j)) my (mono₂ t ht) (osc₂ t ht) q0).2
    calc _ = (∑ ω, W ω * (∑ j, F (ω.2 (ω.1.symm j)) t - k * ∑ g, w g * F g t) ^ 2) / (k:ℝ) ^ 2 := by
          rw [sum_div]; exact sum_congr rfl fun ω _ => by rw [form, ω.1.symm.sum_comp fun i => F (ω.2 i) t]; ring
      _ ≤ q ^ 2 / 4 / (k:ℝ) ^ 2 := by gcongr
      _ = _ := by rw [div_div]
  have nl : ∀ v : ι → ℝ, Nice fun t => ∑ g, v g * F g t := fun v => Nice.sum _ fun g _ => (Nice.const _).mul (nF g)
  have ne : ∀ ω, Nice (e ω) := fun ω => by
    have := ((nl (ofList ω.2)).sub (nl w)).mul ((nl (ofList ω.2)).sub (nl w))
    simp only [e, pow_two]; exact this
  have ns : Nice fun t => ∑ ω, W ω * e ω t := Nice.sum _ fun ω _ => (Nice.const _).mul (ne ω)
  have ii : ∀ a b, IntervalIntegrable (fun t => ∑ ω, W ω * e ω t) volume a b := fun a b => ns.on a b
  have total : ∑ ω, W ω * ∫ t in (0:ℝ)..1, e ω t ≤ (c * p ^ 2 + (1 - c) * q ^ 2) / (4 * (k:ℝ) ^ 2) := by
    have a : ∑ ω, W ω * ∫ t in (0:ℝ)..1, e ω t = ∫ t in (0:ℝ)..1, ∑ ω, W ω * e ω t := by
      rw [intervalIntegral.integral_finsetSum fun ω _ => ((Nice.const (W ω)).mul (ne ω)).on 0 1]
      exact sum_congr rfl fun ω _ => (intervalIntegral.integral_const_mul _ _).symm
    rw [a, ← intervalIntegral.integral_add_adjacent_intervals (ii 0 c) (ii c 1)]
    have l : ∫ t in (0:ℝ)..c, ∑ ω, W ω * e ω t ≤ ∫ t in (0:ℝ)..c, p ^ 2 / (4 * (k:ℝ) ^ 2) := intervalIntegral.integral_mono_on_of_le_Ioo c0 (ii _ _) (by simp) fun t ht => left t ht.2
    have r : ∫ t in c..1, ∑ ω, W ω * e ω t ≤ ∫ t in c..1, q ^ 2 / (4 * (k:ℝ) ^ 2) := intervalIntegral.integral_mono_on_of_le_Ioo c1 (ii _ _) (by simp) fun t ht => right t ht.1
    refine (add_le_add l r).trans (le_of_eq ?_)
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  obtain ⟨ω, hω, hle⟩ : ∃ ω, W ω ≠ 0 ∧ ∫ t in (0:ℝ)..1, e ω t ≤ (c * p ^ 2 + (1 - c) * q ^ 2) / (4 * (k:ℝ) ^ 2) := by
    by_contra hc
    push Not at hc
    set b := (c * p ^ 2 + (1 - c) * q ^ 2) / (4 * (k:ℝ) ^ 2)
    obtain ⟨ω₀, h₀⟩ : ∃ ω, W ω ≠ 0 := by
      by_contra h; push Not at h; simp [h] at W1
    have : ∑ ω, W ω * b < ∑ ω, W ω * ∫ t in (0:ℝ)..1, e ω t := sum_lt_sum (fun ω _ => by
      by_cases h : W ω = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hc ω h).le (W0 ω)) ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (hc ω₀ h₀) (lt_of_le_of_ne (W0 ω₀) (Ne.symm h₀))⟩
    rw [← sum_mul, W1, one_mul] at this
    linarith
  refine ⟨ω.2, fun i hi => ?_, hle⟩
  have px : X i (ω.2 i) ≠ 0 := by
    have := (cells_variance (f := fun _ => 0) (p := 0) r₁ X0 Xw Xo W0 W1 (fun ω => ω.2) mx (fun _ _ _ => le_rfl) (fun _ _ => by simp) le_rfl).1 ω i hω
    exact this
  exact px ((sum_eq_zero_iff_of_nonneg fun i _ => X0 i _).1 ((Xw _).trans (by rw [hi, mul_zero])) i (mem_univ i))

section win
variable {S T : Type*} [Fintype S] [Fintype T]

/-- **What the audit misses.** The laws of `B` increase along one list of the groups below `c` and along another list above `c`, and differ by at most `p` and `q` there. The best blend has outcome rate `1 / 2`. If `B` wins by at most `D ≥ 0`
on every blend of at most `k` groups, it wins by at most `D + max p q ² / (2 k²)` on the best one. -/
theorem two_orders_win [DecidableEq ι] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {n₁ n₂ : ℕ} (r₁ : ι ≃ Fin n₁) (r₂ : ι ≃ Fin n₂) {c p q : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (mono₁ : ∀ t < c, ∀ g h, r₁ g ≤ r₁ h → upto B.x (B.toScore.β g) t ≤ upto B.x (B.toScore.β h) t) (mono₂ : ∀ t > c, ∀ g h, r₂ g ≤ r₂ h → upto B.x (B.toScore.β g) t ≤ upto B.x (B.toScore.β h) t)
    (osc₁ : ∀ t < c, ∀ g h, upto B.x (B.toScore.β g) t - upto B.x (B.toScore.β h) t ≤ p) (osc₂ : ∀ t > c, ∀ g h, upto B.x (B.toScore.β g) t - upto B.x (B.toScore.β h) t ≤ q)
    {w : ι → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2) (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D) (Hk : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) :
    B.auroc w - A.auroc w ≤ D + max p q ^ 2 / (2 * (k:ℝ) ^ 2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨τ, τw, hτ⟩ := two_orders r₁ r₂ (F := fun g => upto B.x (B.toScore.β g)) (fun g => nice_upto _ _) c0 c1 p0 q0 mono₁ mono₂ osc₁ osc₂ hw hk
  have hv := ofList_blend (by omega : 0 < k) τ
  have zero : ∀ g, (∀ i, τ i ≠ g) → ofList τ g = 0 := fun g hg => by
    have : (univ.filter fun i => τ i = g) = ∅ := filter_eq_empty_iff.2 fun i _ => hg i
    simp [ofList, this]
  have card : (supp (ofList τ)).card ≤ k := by
    refine (card_le_card fun g hg => ?_).trans ((card_image_le (s := univ) (f := τ)).trans (by simp))
    by_contra h
    exact (mem_filter.1 hg).2 (zero g fun i hi => h (mem_image.2 ⟨i, mem_univ _, hi⟩))
  have E : ∫ t in (0:ℝ)..1, (upto B.x (mix B.toScore.β (ofList τ)) t - upto B.x (mix B.toScore.β w) t - 0) ^ 2 ≤ max p q ^ 2 / (4 * (k:ℝ) ^ 2) := by
    simp only [sub_zero, upto_mix]
    refine hτ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have a : p ^ 2 ≤ max p q ^ 2 := pow_le_pow_left₀ p0 (le_max_left _ _) 2
    have b : q ^ 2 ≤ max p q ^ 2 := pow_le_pow_left₀ q0 (le_max_right _ _) 2
    nlinarith [mul_le_mul_of_nonneg_left a c0, mul_le_mul_of_nonneg_left b (sub_nonneg.2 c1)]
  have := win_le_near A B hAB hw half H hv (fun g hg => zero g fun i hi => τw i (by rw [hi, hg])) hD (Hk _ hv card) E
  refine this.trans (le_of_eq ?_)
  ring

/-- With two halves of equal mass, or masses that change by at most `1 / √3`, the conjectured bound holds for every `k`. -/
theorem two_orders_conjecture [DecidableEq ι] {n₁ n₂ : ℕ} (r₁ : ι ≃ Fin n₁) (r₂ : ι ≃ Fin n₂) {F : ι → ℝ → ℝ} (nF : ∀ g, Nice (F g)) {c p : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (p0 : 0 ≤ p) (hp : 3 * p ^ 2 ≤ 1)
    (mono₁ : ∀ t < c, ∀ g h, r₁ g ≤ r₁ h → F g t ≤ F h t) (mono₂ : ∀ t > c, ∀ g h, r₂ g ≤ r₂ h → F g t ≤ F h t)
    (osc₁ : ∀ t < c, ∀ g h, F g t - F h t ≤ p) (osc₂ : ∀ t > c, ∀ g h, F g t - F h t ≤ p) {w : ι → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ τ : Fin k → ι, (∀ i, w (τ i) ≠ 0) ∧ ∫ t in (0:ℝ)..1, (∑ g, ofList τ g * F g t - ∑ g, w g * F g t) ^ 2 ≤ 1 / (12 * (k:ℝ) ^ 2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨τ, a, b⟩ := two_orders r₁ r₂ nF c0 c1 p0 p0 mono₁ mono₂ osc₁ osc₂ hw hk
  refine ⟨τ, a, b.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (k:ℝ))]
end win

end BlendAudit
