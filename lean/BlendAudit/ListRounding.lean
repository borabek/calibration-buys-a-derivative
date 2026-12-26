import BlendAudit.CircleRates

/-!
# A rounding without bias

Running weights that go from `0` to `m` are rounded to a random step function. It has the right values at both ends, no bias at any place, a mean square error of at most `1 / 12 + 1 / (4 L²)`, and
at most `m + 3 L + 1` jumps. In the middle it is the usual rounding with a random shift. At the two ends it has a random slope, and the steps there are multiples of `1 / L`.
The two random numbers are chosen one after the other, each at least as good as the mean for a given sum of squares and linear terms.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- Rounding down after a random carry: the error is `1 - f` or `-f`, where `f` is the fractional part. -/
lemma carry_error (y : ℝ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) : (⌊y + φ⌋ : ℝ) - y = if φ < 1 - Int.fract y then -Int.fract y else 1 - Int.fract y := by
  have f0 := Int.fract_nonneg y; have f1 := Int.fract_lt_one y
  have e : y = ⌊y⌋ + Int.fract y := (Int.floor_add_fract y).symm
  split_ifs with h
  · have : ⌊y + φ⌋ = ⌊y⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [this]; linarith
  · have : ⌊y + φ⌋ = ⌊y⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; push_cast; linarith

lemma integral_two (p A B : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∫ φ in Set.Ico (0:ℝ) 1, (if φ < p then A else B) = p * A + (1 - p) * B := by
  have u : Set.Ico (0:ℝ) 1 = Set.Ico 0 p ∪ Set.Ico p 1 := (Set.Ico_union_Ico_eq_Ico h0 h1).symm
  have d : Disjoint (Set.Ico (0:ℝ) p) (Set.Ico p 1) := Set.disjoint_left.2 fun x a b => absurd a.2 (not_lt.2 b.1)
  have e1 : Set.EqOn (fun φ => if φ < p then A else B) (fun _ => A) (Set.Ico 0 p) := fun x hx => by simp [hx.2]
  have e2 : Set.EqOn (fun φ => if φ < p then A else B) (fun _ => B) (Set.Ico p 1) := fun x hx => by simp [not_lt.2 hx.1]
  have i1 : IntegrableOn (fun φ => if φ < p then A else B) (Set.Ico 0 p) := (integrableOn_const (by simp)).congr_fun e1.symm measurableSet_Ico
  have i2 : IntegrableOn (fun φ => if φ < p then A else B) (Set.Ico p 1) := (integrableOn_const (by simp)).congr_fun e2.symm measurableSet_Ico
  rw [u, setIntegral_union d measurableSet_Ico i1 i2, setIntegral_congr_fun measurableSet_Ico e1, setIntegral_congr_fun measurableSet_Ico e2]
  simp [h0, h1]

/-- One carry is good for a sum of squares and linear terms. -/
lemma exists_carry (n : ℕ) (y c a : ℕ → ℝ) (hc : ∀ g, 0 ≤ c g) :
    ∃ φ, 0 ≤ φ ∧ φ < 1 ∧ ∑ g ∈ range n, (c g * ((⌊y g + φ⌋ : ℝ) - y g) ^ 2 + a g * ((⌊y g + φ⌋ : ℝ) - y g)) ≤ 1 / 4 * ∑ g ∈ range n, c g := by
  let f : ℕ → ℝ := fun g => Int.fract (y g)
  let h : ℕ → ℝ → ℝ := fun g φ => if φ < 1 - f g then c g * (-f g) ^ 2 + a g * (-f g) else c g * (1 - f g) ^ 2 + a g * (1 - f g)
  have f0 : ∀ g, 0 ≤ f g := fun g => Int.fract_nonneg _
  have f1 : ∀ g, f g < 1 := fun g => Int.fract_lt_one _
  have ih : ∀ g, IntegrableOn (h g) (Set.Ico 0 1) := fun g => by
    refine Integrable.of_bound (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      (|c g * (-f g) ^ 2 + a g * (-f g)| + |c g * (1 - f g) ^ 2 + a g * (1 - f g)|) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; simp only [h]; split_ifs
    · linarith [abs_nonneg (c g * (1 - f g) ^ 2 + a g * (1 - f g))]
    · linarith [abs_nonneg (c g * (-f g) ^ 2 + a g * (-f g))]
  obtain ⟨φ, hφ, le⟩ := exists_le_setAverage (μ := volume) (s := Set.Ico (0:ℝ) 1) (by simp) (by simp) (integrable_finsetSum (range n) fun g _ => ih g)
  refine ⟨φ, hφ.1, hφ.2, ?_⟩
  have e : ∀ g, c g * ((⌊y g + φ⌋ : ℝ) - y g) ^ 2 + a g * ((⌊y g + φ⌋ : ℝ) - y g) = h g φ := fun g => by
    rw [carry_error (y g) hφ.1 hφ.2]; simp only [h, f]; split_ifs <;> rfl
  simp only [e]
  refine le.trans ?_
  rw [setAverage_eq, integral_finsetSum _ fun g _ => ih g]
  simp only [h, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, inv_one, one_smul]
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [integral_two _ _ _ (by linarith [f1 g]) (by linarith [f0 g])]
  nlinarith [mul_nonneg (hc g) (sq_nonneg (f g - 1 / 2))]

lemma saw_bounds (y : ℝ) : -(1 / 2) ≤ saw y ∧ saw y < 1 / 2 := by
  have h0 := Int.fract_nonneg (y + 1 / 2); have h1 := Int.fract_lt_one (y + 1 / 2)
  exact ⟨by rw [saw]; linarith, by rw [saw]; linarith⟩

lemma sub_saw (y : ℝ) : y - saw y = ⌊y + 1 / 2⌋ := by rw [saw, Int.fract]; ring

/-- **A rounding without bias.** `X` runs from `0` to `m`. -/
theorem list_rounding (n L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 2 ≤ m) (q : ℤ) (hq : (L:ℝ) * m = q) (X : ℕ → ℝ) (X0 : X 0 = 0) (Xn : X n = m) (Xm : Monotone X)
    (c a : ℕ → ℝ) (hc : ∀ g, 0 ≤ c g) :
    ∃ U : ℕ → ℝ, U 0 = 0 ∧ U n = m ∧ (∀ g < n, U g ≤ U (g + 1)) ∧ (∀ g h, X g = X h → U g = U h) ∧
      (((range n).filter fun g => U (g + 1) ≠ U g).card : ℝ) ≤ m + 3 * L + 1 ∧
      ∑ g ∈ range n, (c g * (U (g + 1) - X (g + 1)) ^ 2 + a g * (U (g + 1) - X (g + 1))) ≤ (1 / 12 + 1 / (4 * L ^ 2)) * ∑ g ∈ range n, c g := by
  classical
  have L0 : (0:ℝ) < L := by exact_mod_cast hL
  have X01 : ∀ g ≤ n, 0 ≤ X g ∧ X g ≤ m := fun g hg => ⟨X0 ▸ Xm (Nat.zero_le g), Xn ▸ Xm hg⟩
  let lam : ℝ → ℝ := fun x => min 1 (min x (m - x))
  let y : ℝ → ℝ := fun x => max 1 (min x (m - 1))
  have lam01 : ∀ x, 0 ≤ x → x ≤ m → 0 ≤ lam x ∧ lam x ≤ 1 := fun x h0 h1 => ⟨le_min zero_le_one (le_min h0 (sub_nonneg.2 h1)), min_le_left _ _⟩
  obtain ⟨ϑ, -, -, hϑ⟩ := exists_saw_shift n (fun g => y (X (g + 1))) (fun g => lam (X (g + 1)) ^ 2 * c g) fun g => -(lam (X (g + 1)) * a g)
  let V : ℝ → ℝ := fun x => x - lam x * saw (y x - ϑ)
  have hV : ∑ g ∈ range n, (c g * (V (X (g + 1)) - X (g + 1)) ^ 2 + a g * (V (X (g + 1)) - X (g + 1))) ≤ 1 / 12 * ∑ g ∈ range n, c g := by
    have e : ∀ g, c g * (V (X (g + 1)) - X (g + 1)) ^ 2 + a g * (V (X (g + 1)) - X (g + 1)) =
        near (y (X (g + 1)) - ϑ) * (lam (X (g + 1)) ^ 2 * c g) + saw (y (X (g + 1)) - ϑ) * -(lam (X (g + 1)) * a g) := fun g => by
      rw [near_saw]; simp only [V]; ring
    simp only [e]
    refine hϑ.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun g hg => ?_) (by norm_num))
    obtain ⟨l0, l1⟩ := lam01 _ (X01 (g + 1) (mem_range.1 hg)).1 (X01 (g + 1) (mem_range.1 hg)).2
    exact mul_le_of_le_one_left (hc g) (pow_le_one₀ l0 l1)
  obtain ⟨φ, p0, p1, hφ⟩ := exists_carry n (fun g => L * V (X (g + 1))) (fun g => c g / L ^ 2) (fun g => (2 * c g * (V (X (g + 1)) - X (g + 1)) + a g) / L)
    fun g => div_nonneg (hc g) (by positivity)
  let s₁ := saw (1 - ϑ); let s₂ := saw (m - 1 - ϑ)
  have b₁ : -(1 / 2) ≤ s₁ ∧ s₁ < 1 / 2 := saw_bounds _
  have b₂ : -(1 / 2) ≤ s₂ ∧ s₂ < 1 / 2 := saw_bounds _
  -- the three parts of `V`
  let P : ℝ → ℝ := fun x => min x 1 * (1 - s₁)
  let M : ℝ → ℝ := fun x => y x - saw (y x - ϑ)
  let R : ℝ → ℝ := fun x => m - (m - max x (m - 1)) * (1 + s₂)
  let fl : ℝ → ℤ := fun z => ⌊L * z + φ⌋
  have flm : ∀ {z z'}, z ≤ z' → fl z ≤ fl z' := fun h => Int.floor_mono (by have := mul_le_mul_of_nonneg_left h L0.le; linarith)
  have My : ∀ x, M x = ⌊y x - ϑ + 1 / 2⌋ + ϑ := fun x => by have := sub_saw (y x - ϑ); simp only [M]; linarith
  have Pm : ∀ {x x'}, x ≤ x' → P x ≤ P x' := fun h => mul_le_mul_of_nonneg_right (min_le_min_right _ h) (by linarith)
  have Mm : ∀ {x x'}, x ≤ x' → M x ≤ M x' := fun {x x'} h => by
    rw [My, My]
    have : ⌊y x - ϑ + 1 / 2⌋ ≤ ⌊y x' - ϑ + 1 / 2⌋ := Int.floor_mono (by have : y x ≤ y x' := max_le_max_left _ (min_le_min_right _ h); linarith)
    have : (⌊y x - ϑ + 1 / 2⌋ : ℝ) ≤ ⌊y x' - ϑ + 1 / 2⌋ := by exact_mod_cast this
    linarith
  have Mj : ∀ {x x'}, x ≤ x' → M x ≠ M x' → M x + 1 ≤ M x' := fun {x x'} h ne => by
    have lt := lt_of_le_of_ne (Mm h) ne
    rw [My, My] at lt ⊢
    have : ⌊y x - ϑ + 1 / 2⌋ < ⌊y x' - ϑ + 1 / 2⌋ := by exact_mod_cast (by linarith : (⌊y x - ϑ + 1 / 2⌋ : ℝ) < ⌊y x' - ϑ + 1 / 2⌋)
    have : (⌊y x - ϑ + 1 / 2⌋ : ℝ) + 1 ≤ ⌊y x' - ϑ + 1 / 2⌋ := by exact_mod_cast this
    linarith
  have Rm : ∀ {x x'}, x ≤ x' → R x ≤ R x' := fun {x x'} h => by
    have := mul_le_mul_of_nonneg_right (max_le_max_right (m - 1) h) (by linarith : 0 ≤ 1 + s₂)
    simp only [R]; linarith
  have key : ∀ x, 0 ≤ x → x ≤ m → fl (V x) = fl (P x) + fl (M x) + fl (R x) - fl (1 - s₁) - fl (m - 1 - s₂) := fun x x0 x1 => by
    rcases le_total x 1 with h | h
    · have e1 : y x = 1 := by simp only [y]; rw [min_eq_left (by linarith), max_eq_left h]
      have e2 : lam x = x := by simp only [lam]; rw [min_eq_left (a := x) (by linarith), min_eq_right h]
      have a1 : V x = P x := by simp only [V, P, e1, e2, min_eq_left h, s₁]; ring
      have a2 : M x = 1 - s₁ := by simp only [M, e1, s₁]
      have a3 : R x = m - 1 - s₂ := by simp only [R]; rw [max_eq_right (by linarith)]; ring
      rw [a1, a2, a3]; ring
    rcases le_total x (m - 1) with h' | h'
    · have e1 : y x = x := by simp only [y]; rw [min_eq_left h', max_eq_right h]
      have e2 : lam x = 1 := by simp only [lam]; rw [min_eq_left (le_min h (by linarith))]
      have a1 : V x = M x := by simp only [V, M, e1, e2]; ring
      have a2 : P x = 1 - s₁ := by simp only [P, min_eq_right h, one_mul]
      have a3 : R x = m - 1 - s₂ := by simp only [R]; rw [max_eq_right h']; ring
      rw [a1, a2, a3]; ring
    · have e1 : y x = m - 1 := by simp only [y]; rw [min_eq_right h', max_eq_right (by linarith)]
      have e2 : lam x = m - x := by simp only [lam]; rw [min_eq_right (a := x) (by linarith), min_eq_right (by linarith)]
      have a1 : V x = R x := by simp only [V, R, e1, e2, max_eq_left h', s₂]; ring
      have a2 : P x = 1 - s₁ := by simp only [P, min_eq_right h, one_mul]
      have a3 : M x = m - 1 - s₂ := by simp only [M, e1, s₂]
      rw [a1, a2, a3]; ring
  have Fm : ∀ g < n, fl (V (X g)) ≤ fl (V (X (g + 1))) := fun g hg => by
    have h : X g ≤ X (g + 1) := Xm (Nat.le_succ g)
    rw [key _ (X01 g hg.le).1 (X01 g hg.le).2, key _ (X01 (g + 1) hg).1 (X01 (g + 1) hg).2]
    have := flm (Pm h); have := flm (Mm h); have := flm (Rm h); omega
  -- a function that grows by one at every jump
  let C : ℝ → ℝ := fun x => fl (P x) + M x + fl (R x)
  have Cm : ∀ {x x'}, x ≤ x' → C x ≤ C x' := fun {x x'} h => by
    have a : (fl (P x) : ℝ) ≤ fl (P x') := by exact_mod_cast flm (Pm h)
    have b : (fl (R x) : ℝ) ≤ fl (R x') := by exact_mod_cast flm (Rm h)
    simp only [C]; linarith [Mm h]
  have Cj : ∀ g < n, fl (V (X g)) ≠ fl (V (X (g + 1))) → C (X g) + 1 ≤ C (X (g + 1)) := fun g hg ne => by
    have h : X g ≤ X (g + 1) := Xm (Nat.le_succ g)
    have a := flm (Pm h); have b := flm (Rm h); have d := Mm h
    have a' : (fl (P (X g)) : ℝ) ≤ fl (P (X (g + 1))) := by exact_mod_cast a
    have b' : (fl (R (X g)) : ℝ) ≤ fl (R (X (g + 1))) := by exact_mod_cast b
    simp only [C]
    by_cases h1 : fl (P (X g)) = fl (P (X (g + 1)))
    · by_cases h2 : fl (R (X g)) = fl (R (X (g + 1)))
      · by_cases h3 : M (X g) = M (X (g + 1))
        · exact absurd (by rw [key _ (X01 g hg.le).1 (X01 g hg.le).2, key _ (X01 (g + 1) hg).1 (X01 (g + 1) hg).2, h1, h2, h3]) ne
        · linarith [Mj h h3]
      · have : (fl (R (X g)) : ℝ) + 1 ≤ fl (R (X (g + 1))) := by exact_mod_cast lt_of_le_of_ne b h2
        linarith
    · have : (fl (P (X g)) : ℝ) + 1 ≤ fl (P (X (g + 1))) := by exact_mod_cast lt_of_le_of_ne a h1
      linarith
  have V0 : V 0 = 0 := by simp only [V, lam]; rw [min_eq_left (a := (0:ℝ)) (by linarith), min_eq_right zero_le_one]; ring
  have Vm : V m = m := by simp only [V, lam]; rw [sub_self, min_eq_right (a := m) (by linarith), min_eq_right zero_le_one]; ring
  have flq : fl m = q := by simp only [fl]; rw [hq, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨p0, p1⟩, add_zero]
  have total : C m - C 0 ≤ m + 3 * L + 1 := by
    have P0 : fl (P 0) = 0 := by simp only [P, min_eq_left zero_le_one, zero_mul, fl, mul_zero, zero_add]; exact Int.floor_eq_zero_iff.2 ⟨p0, p1⟩
    have P1 : (fl (P m) : ℝ) ≤ 3 / 2 * L + 1 := by
      have e : P m = 1 - s₁ := by simp only [P]; rw [min_eq_right (by linarith), one_mul]
      have := Int.floor_le (L * P m + φ)
      rw [e] at this ⊢; simp only [fl]; nlinarith
    have R1 : R m = m := by simp only [R]; rw [max_eq_left (by linarith)]; ring
    have R0 : R 0 = m - 1 - s₂ := by simp only [R]; rw [max_eq_right (by linarith)]; ring
    have R2 : (L:ℝ) * m - (3 / 2 * L + 1) ≤ fl (R 0) := by
      have := Int.lt_floor_add_one (L * R 0 + φ)
      rw [R0] at this ⊢; simp only [fl]; nlinarith
    have M1 : M m = m - 1 - s₂ := by simp only [M, y, s₂]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have M0 : M 0 = 1 - s₁ := by simp only [M, y, s₁]; rw [min_eq_left (by linarith), max_eq_left zero_le_one]
    simp only [C]; rw [P0, M1, M0, R1, flq, ← hq]; push_cast; linarith
  refine ⟨fun g => fl (V (X g)) / L, ?_, ?_, fun g hg => ?_, fun g h e => by simp only [e], ?_, ?_⟩
  · simp only [X0, V0, fl, mul_zero, zero_add, Int.floor_eq_zero_iff.2 ⟨p0, p1⟩]; simp
  · simp only [Xn, Vm, flq, ← hq]; field_simp
  · have : (fl (V (X g)) : ℝ) ≤ fl (V (X (g + 1))) := by exact_mod_cast Fm g hg
    exact div_le_div_of_nonneg_right this L0.le
  · have one : ∀ g ∈ (range n).filter (fun g => (fl (V (X (g + 1))) : ℝ) / L ≠ fl (V (X g)) / L), 1 ≤ C (X (g + 1)) - C (X g) := fun g hg => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hg
      have := Cj g (mem_range.1 h1) fun e => h2 (by rw [e])
      linarith
    have a := card_nsmul_le_sum _ _ _ one
    have b : ∑ g ∈ (range n).filter (fun g => (fl (V (X (g + 1))) : ℝ) / L ≠ fl (V (X g)) / L), (C (X (g + 1)) - C (X g)) ≤ ∑ g ∈ range n, (C (X (g + 1)) - C (X g)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => sub_nonneg.2 (Cm (Xm (Nat.le_succ g)))
    rw [sum_range_sub fun g => C (X g), X0, Xn] at b
    rw [nsmul_eq_mul, mul_one] at a
    exact a.trans (b.trans total)
  · have e : ∀ g, c g * ((fl (V (X (g + 1))) : ℝ) / L - X (g + 1)) ^ 2 + a g * ((fl (V (X (g + 1))) : ℝ) / L - X (g + 1)) =
        (c g * (V (X (g + 1)) - X (g + 1)) ^ 2 + a g * (V (X (g + 1)) - X (g + 1))) +
        (c g / L ^ 2 * ((⌊L * V (X (g + 1)) + φ⌋ : ℝ) - L * V (X (g + 1))) ^ 2 + (2 * c g * (V (X (g + 1)) - X (g + 1)) + a g) / L * ((⌊L * V (X (g + 1)) + φ⌋ : ℝ) - L * V (X (g + 1)))) := fun g => by
      simp only [fl]; field_simp; ring
    simp only [e]
    rw [sum_add_distrib]
    refine (add_le_add hV hφ).trans (le_of_eq ?_)
    rw [← sum_div]; field_simp

end BlendAudit
