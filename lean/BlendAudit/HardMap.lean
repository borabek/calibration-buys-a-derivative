import BlendAudit.SharpLower

/-!
# The hardness map

Every rational matrix `M` is turned into two calibrated scores on the grid `j / (4 K)`, with outcome
rate `1/2` in each of `K` groups, such that the AUROC difference on every blend `v` is a positive
multiple of `vᵀ M v`. The tables of masses are computable functions in exact fractions. For a graph
`G` the matrix can be chosen such that `B` wins on some blend exactly when `G` has a clique of `k`
vertices. The needed bound for graphs (Motzkin and Straus) is proved here.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Scores on a regular grid -/

/-- Distribution functions with values `F g j` on the cells `[j/n, (j+1)/n)`, and mean score `1/2`. -/
structure Stair (ι : Type*) (n : ℕ) where
  F : ι → ℕ → ℚ
  pos : 1 ≤ n
  mono : ∀ g j, j + 1 < n → F g j ≤ F g (j + 1)
  lo : ∀ g, 0 ≤ F g 0
  hi : ∀ g, F g (n - 1) ≤ 1
  mean : ∀ g, ∑ j ∈ range n, F g j = n / 2

/-- The distribution function before the point `s / n`. -/
def edge (n : ℕ) (f : ℕ → ℚ) (s : ℕ) : ℚ := if s = 0 then 0 else if s ≤ n then f (s - 1) else 1

/-- The mass at the point `s / n`. -/
def jump (n : ℕ) (f : ℕ → ℚ) (s : ℕ) : ℚ := edge n f (s + 1) - edge n f s

lemma edge_succ {n : ℕ} (f : ℕ → ℚ) {j : ℕ} (h : j < n) : edge n f (j + 1) = f j := by
  rw [edge, ite_eq_right (Nat.succ_ne_zero j), ite_eq_left (by omega)]; rfl

lemma sum_jump (n : ℕ) (f : ℕ → ℚ) (j : ℕ) : ∑ s ∈ range j, jump n f s = edge n f j := by
  simp only [jump]; rw [sum_range_sub]; simp [edge]

lemma sum_jump_mul (e : ℕ → ℚ) (m : ℕ) : ∑ s ∈ range (m + 1), (s:ℚ) * (e (s + 1) - e s) =
    m * e (m + 1) - ∑ s ∈ range m, e (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ (fun s => e (s + 1))]; push_cast; ring

namespace Stair
variable {ι : Type*} {n : ℕ} (S : Stair ι n)

lemma jump_nonneg (g : ι) (s : ℕ) (hs : s ≤ n) : 0 ≤ jump n (S.F g) s := by
  have hn := S.pos
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · rw [jump, edge_succ _ hn]; simpa [edge] using S.lo g
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  rw [jump, edge_succ (j := j) _ (by omega)]
  by_cases h : j + 1 < n
  · rw [edge_succ _ h]; exact sub_nonneg.mpr (S.mono g j h)
  · have e : j = n - 1 := by omega
    have : edge n (S.F g) (j + 1 + 1) = 1 := by
      rw [edge, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this, e]; exact sub_nonneg.mpr (S.hi g)

lemma sum_mass (g : ι) : ∑ s ∈ range (n + 1), jump n (S.F g) s = 1 := by
  rw [sum_jump, edge, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma sum_mean (g : ι) : ∑ s ∈ range (n + 1), (s:ℚ) / n * jump n (S.F g) s = 1 / 2 := by
  have hn : (n:ℚ) ≠ 0 := by have := S.pos; positivity
  have h := sum_jump_mul (edge n (S.F g)) n
  rw [sum_congr rfl fun s hs => edge_succ (S.F g) (mem_range.mp hs), S.mean g, edge,
    ite_eq_right (by omega), ite_eq_right (by omega)] at h
  have : ∑ s ∈ range (n + 1), (s:ℚ) / n * jump n (S.F g) s =
      (∑ s ∈ range (n + 1), (s:ℚ) * (edge n (S.F g) (s + 1) - edge n (S.F g) s)) / n := by
    rw [sum_div]; exact sum_congr rfl fun s _ => by rw [jump]; ring
  rw [this, h]; field_simp; ring

/-- The calibrated score. -/
noncomputable def model [Fintype ι] : Model ι (Fin (n + 1)) :=
  calibratedModel (fun s => (s.val:ℝ) / n) (fun g s => ((jump n (S.F g) s.val : ℚ) : ℝ))
    (fun s => by positivity)
    (fun s => div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp s.2) (Nat.cast_nonneg _))
    (fun g s => by exact_mod_cast S.jump_nonneg g s.val (Nat.lt_succ_iff.mp s.2))
    (fun g => by
      rw [Fin.sum_univ_eq_sum_range (fun s => ((jump n (S.F g) s : ℚ) : ℝ))]
      exact_mod_cast S.sum_mass g)

variable [Fintype ι]

lemma rate (g : ι) : ∑ s, S.model.pos g s = 1 / 2 := by
  show ∑ s : Fin (n + 1), (s.val:ℝ) / n * ((jump n (S.F g) s.val : ℚ) : ℝ) = 1 / 2
  rw [Fin.sum_univ_eq_sum_range (fun s => (s:ℝ) / n * ((jump n (S.F g) s : ℚ) : ℝ))]
  have := congrArg (fun q : ℚ => (q:ℝ)) (S.sum_mean g)
  push_cast at this ⊢
  exact this

lemma cdf_cell (v : ι → ℝ) {j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Set.Ioo ((j:ℝ) / n) (((j + 1 : ℕ):ℝ) / n)) :
    S.model.cdf v t = ∑ g, v g * (S.F g j : ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast S.pos
  rw [model, calibrated_cdf]
  refine sum_congr rfl fun g _ => ?_
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun s => ((jump n (S.F g) s : ℚ) : ℝ) * step ((s:ℝ) / n) t)]
  rw [← sum_subset (range_subset_range.mpr (by omega : j + 1 ≤ n + 1)) fun s _ h => ?_]
  · rw [← edge_succ (S.F g) hj, ← sum_jump]
    push_cast
    refine sum_congr rfl fun s hs => ?_
    have : (s:ℝ) / n ≤ j / n := div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hs)) hn.le
    rw [step, ite_eq_left (this.trans ht.1.le), mul_one]
  · have : ((j + 1 : ℕ):ℝ) / n ≤ s / n := div_le_div_of_nonneg_right
      (by exact_mod_cast not_lt.mp fun h' => h (mem_range.mpr h')) hn.le
    rw [step, ite_eq_right (not_le.mpr (ht.2.trans_le this)), mul_zero]

/-- The AUROC on every blend. -/
lemma auroc_eq {v : ι → ℝ} (hv : IsBlend v) : S.model.auroc v =
    1 - 2 / n * ∑ j ∈ range n, (∑ g, v g * (S.F g j : ℝ) - 1 / 2) ^ 2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast S.pos
  have hp : S.model.prev v = 1 / 2 := by
    simp only [Model.prev, rate, ← sum_mul, hv.2, one_mul]
  have le : ∀ j : ℕ, (j:ℝ) / n ≤ ((j + 1 : ℕ):ℝ) / n := fun j =>
    div_le_div_of_nonneg_right (by push_cast; linarith) hn.le
  have hN := (S.model.nice_cdf v).sub ((S.model.nice_cdf v).mul (S.model.nice_cdf v))
  have hint : ∀ j < n, IntervalIntegrable (fun t => S.model.cdf v t -
      S.model.cdf v t * S.model.cdf v t) volume ((j:ℝ) / n) (((j + 1 : ℕ):ℝ) / n) := fun j hj => by
    refine hN.integrable.mono_set ?_
    rw [Set.uIcc_of_le (le j), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hj) hn.le)
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ) / n) hint
  simp only [Nat.cast_zero, zero_div, div_self hn.ne'] at h
  rw [S.model.auroc_eq hv (by rw [hp]; norm_num) (by rw [hp]; norm_num), hp, ← h]
  have e : ∀ j ∈ range n, ∫ t in ((j:ℝ) / n)..(((j + 1 : ℕ):ℝ) / n), (S.model.cdf v t -
      S.model.cdf v t * S.model.cdf v t) =
        1 / n * (1 / 4) - 1 / n * (∑ g, v g * (S.F g j : ℝ) - 1 / 2) ^ 2 := fun j hj => by
    rw [integral_const_on (c := 1 / 4 - (∑ g, v g * (S.F g j : ℝ) - 1 / 2) ^ 2) (le j)
      fun t ht => by rw [S.cdf_cell v (mem_range.mp hj) ht]; ring]
    push_cast; ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  field_simp; ring

end Stair

/-! ### From a matrix to two scores -/

/-- The signs `+ - - +` inside a block of four cells. -/
def pat (r : ℕ) : ℤ := if r = 1 ∨ r = 2 then -1 else 1

section matrix
variable {K : ℕ}

/-- The change of cell `j`: block `j / 4` carries the entry of `M`, plus `σ` on the diagonal. -/
def bump (M : Fin K → Fin K → ℚ) (R σ : ℚ) (g : Fin K) (j : ℕ) : ℚ :=
  if h : j / 4 < K then
    (M g ⟨j / 4, h⟩ + σ * if g.val = j / 4 then 1 else 0) * pat (j % 4) / (8 * K * (R + 1)) else 0

/-- Regular steps with the change added. -/
def level (M : Fin K → Fin K → ℚ) (R σ : ℚ) (g : Fin K) (j : ℕ) : ℚ :=
  (2 * j + 1) / (8 * K) + bump M R σ g j

lemma sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (K : ℕ) : ∑ j ∈ range (4 * K), f j =
    ∑ i ∈ range K, (f (4 * i) + f (4 * i + 1) + f (4 * i + 2) + f (4 * i + 3)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 4 * (K + 1) = 4 * K + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [add_assoc]

lemma bump_cell (M : Fin K → Fin K → ℚ) (R σ : ℚ) (g i : Fin K) (r : ℕ) (hr : r < 4) :
    bump M R σ g (4 * i + r) =
      (M g i + σ * if g = i then 1 else 0) * pat r / (8 * K * (R + 1)) := by
  have h1 : (4 * i.val + r) / 4 = i := by omega
  have h2 : (4 * i.val + r) % 4 = r := by omega
  have h3 : (4 * i.val + r) / 4 < K := by rw [h1]; exact i.2
  have h4 : (⟨(4 * i.val + r) / 4, h3⟩ : Fin K) = i := Fin.ext h1
  rw [bump, dite_eq_left h3, h4, h2, h1]
  simp only [Fin.ext_iff]

lemma bump_le {M : Fin K → Fin K → ℚ} {R σ : ℚ} (hR : ∀ g i, |M g i| ≤ R) (hσ : |σ| ≤ 1)
    (g : Fin K) (j : ℕ) : |bump M R σ g j| ≤ 1 / (8 * K) := by
  have hK : (0:ℚ) < K := by exact_mod_cast g.pos
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR g g)
  rw [bump]
  split_ifs with h h'
  all_goals try (simp; done)
  all_goals
    have hp : |((pat (j % 4) : ℤ) : ℚ)| = 1 := by rw [pat]; split_ifs <;> simp
    rw [abs_div, abs_mul, hp, mul_one, abs_of_pos (by positivity : 0 < 8 * (K:ℚ) * (R + 1)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := abs_le.mp (hR g ⟨j / 4, h⟩)
    have h2 := abs_le.mp hσ
    simp only [mul_one, mul_zero, add_zero]
  · have : |M g ⟨j / 4, h⟩ + σ| ≤ R + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  · have : |M g ⟨j / 4, h⟩| ≤ R + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith

lemma sum_odd (m : ℕ) : ∑ j ∈ range m, (2 * (j:ℚ) + 1) = (m:ℚ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The staircase of `M`. -/
def matrixStair (hK : 1 ≤ K) (M : Fin K → Fin K → ℚ) (R σ : ℚ) (hR : ∀ g i, |M g i| ≤ R)
    (hσ : |σ| ≤ 1) : Stair (Fin K) (4 * K) where
  F := level M R σ
  pos := by omega
  mono g j _ := by
    have hK0 : (0:ℚ) < K := by exact_mod_cast hK
    have h1 := abs_le.mp (bump_le hR hσ g j)
    have h2 := abs_le.mp (bump_le hR hσ g (j + 1))
    have e : (2 * ((j + 1 : ℕ):ℚ) + 1) / (8 * K) = (2 * j + 1) / (8 * K) + 1 / (8 * K) + 1 / (8 * K) := by
      push_cast; ring
    rw [level, level, e]; linarith
  lo g := by
    have h1 := abs_le.mp (bump_le hR hσ g 0)
    rw [level]; simp only [Nat.cast_zero, mul_zero, zero_add]; linarith
  hi g := by
    have hK0 : (0:ℚ) < K := by exact_mod_cast hK
    have h1 := abs_le.mp (bump_le hR hσ g (4 * K - 1))
    have e : (2 * ((4 * K - 1 : ℕ):ℚ) + 1) / (8 * K) = 1 - 1 / (8 * K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    rw [level, e]; linarith
  mean g := by
    have hK0 : (0:ℚ) < K := by exact_mod_cast hK
    have h0 : ∑ j ∈ range (4 * K), bump M R σ g j = 0 := by
      rw [sum_blocks]
      refine sum_eq_zero fun i hi => ?_
      have b := bump_cell M R σ g ⟨i, mem_range.mp hi⟩
      have b0 := b 0 (by norm_num)
      rw [add_zero] at b0
      rw [b0, b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num)]
      simp [pat]; ring
    simp only [level]
    rw [sum_add_distrib, h0, ← sum_div, sum_odd]
    push_cast; field_simp; ring

/-- The quadratic form of `M`. -/
noncomputable def quad (M : Fin K → Fin K → ℚ) (v : Fin K → ℝ) : ℝ := ∑ g, ∑ i, v g * M g i * v i

/-- The two scores of a matrix. -/
noncomputable def matrixA (hK : 1 ≤ K) (M : Fin K → Fin K → ℚ) (R : ℚ) (hR : ∀ g i, |M g i| ≤ R) :
    Model (Fin K) (Fin (4 * K + 1)) := (matrixStair hK M R 1 hR (by norm_num)).model
noncomputable def matrixB (hK : 1 ≤ K) (M : Fin K → Fin K → ℚ) (R : ℚ) (hR : ∀ g i, |M g i| ≤ R) :
    Model (Fin K) (Fin (4 * K + 1)) := (matrixStair hK M R (-1) hR (by norm_num)).model

lemma stair_energy (hK : 1 ≤ K) (M : Fin K → Fin K → ℚ) (R σ : ℚ) (hR : ∀ g i, |M g i| ≤ R)
    (hσ : |σ| ≤ 1) {v : Fin K → ℝ} (hv : IsBlend v) :
    ∑ j ∈ range (4 * K), (∑ g, v g * ((matrixStair hK M R σ hR hσ).F g j : ℝ) - 1 / 2) ^ 2 =
      ∑ j ∈ range (4 * K), ((2 * (j:ℝ) + 1) / (8 * K) - 1 / 2) ^ 2 +
        4 / (8 * K * (R + 1)) ^ 2 * ∑ i, (∑ g, v g * M g i + σ * v i) ^ 2 := by
  set z : ℝ := 1 / (8 * K * (R + 1)) with hz
  have cell : ∀ (i : Fin K) (r : ℕ), r < 4 →
      ∑ g, v g * ((matrixStair hK M R σ hR hσ).F g (4 * i + r) : ℝ) - 1 / 2 =
        ((2 * ((4 * i.val + r : ℕ):ℝ) + 1) / (8 * K) - 1 / 2) +
          z * (∑ g, v g * M g i + σ * v i) * pat r := fun i r hr => by
    have e : ∀ g, v g * ((matrixStair hK M R σ hR hσ).F g (4 * i + r) : ℝ) =
        v g * ((2 * ((4 * i.val + r : ℕ):ℝ) + 1) / (8 * K)) + v g * M g i * (z * pat r) +
          (v g * if g = i then 1 else 0) * (σ * z * pat r) := fun g => by
      show v g * ((level M R σ g (4 * i + r) : ℚ) : ℝ) = _
      rw [level, bump_cell M R σ g i r hr, hz]
      push_cast
      split_ifs <;> push_cast <;> ring
    simp only [e, sum_add_distrib, ← sum_mul, hv.2, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true]
    ring
  rw [sum_blocks, sum_blocks, ← Fin.sum_univ_eq_sum_range (fun i => (_ : ℝ) + _ + _ + _),
    ← Fin.sum_univ_eq_sum_range (fun i => (_ : ℝ) + _ + _ + _), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have c0 := cell i 0 (by norm_num)
  rw [add_zero] at c0
  rw [c0, cell i 1 (by norm_num), cell i 2 (by norm_num), cell i 3 (by norm_num)]
  have hz2 : 4 / (8 * K * ((R:ℝ) + 1)) ^ 2 = 4 * z ^ 2 := by
    rw [hz, div_pow, one_pow, mul_one_div]
  rw [hz2]
  simp only [pat]
  push_cast
  norm_num
  ring

/-- **Every quadratic form is an AUROC difference.** Both scores are calibrated in every group, all
outcome rates are `1/2`, and `M` need not be symmetric. -/
theorem matrix_law (hK : 1 ≤ K) (M : Fin K → Fin K → ℚ) (R : ℚ) (hR : ∀ g i, |M g i| ≤ R) :
    (∀ g, ∑ s, (matrixA hK M R hR).pos g s = 1 / 2) ∧
    (∀ g, ∑ s, (matrixB hK M R hR).pos g s = 1 / 2) ∧
    ∀ v, IsBlend v → (matrixB hK M R hR).auroc v - (matrixA hK M R hR).auroc v =
      quad M v / (8 * (K:ℝ) ^ 3 * (R + 1) ^ 2) := by
  refine ⟨Stair.rate _, Stair.rate _, fun v hv => ?_⟩
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hR0 : (0:ℝ) ≤ R := by
    exact_mod_cast (abs_nonneg _).trans (hR ⟨0, hK⟩ ⟨0, hK⟩)
  rw [matrixA, matrixB, Stair.auroc_eq _ hv, Stair.auroc_eq _ hv, stair_energy hK M R _ hR _ hv,
    stair_energy hK M R _ hR _ hv]
  have q : ∑ i, (∑ g, v g * (M g i:ℝ) + (1:ℚ) * v i) ^ 2 -
      ∑ i, (∑ g, v g * (M g i:ℝ) + (-1:ℚ) * v i) ^ 2 = 4 * quad M v := by
    rw [← sum_sub_distrib, quad, sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]; push_cast; ring
  have hR1 : (R:ℝ) + 1 ≠ 0 := by linarith
  have q' := eq_add_of_sub_eq q
  rw [q']
  push_cast
  field_simp
  ring

end matrix
end BlendAudit
