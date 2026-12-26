import BlendAudit.NormalTails
import BlendAudit.SmallTools

/-!
# Many directions

Every group has two vectors, a common one plus independent normal gaussNoise in `m` orthogonal directions. If the gaussNoise of the first model is larger, a single group is best with high probability.
If it is smaller, every best blend uses many groups.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BlendAudit

/-! ### What the size of the numbers gives -/

section fixed
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variance identity: a blend is shorter than the mean of the squared lengths by half the mean squared distance. -/
lemma blend_sq (x : Fin n → H) {v : Fin n → ℝ} (hv : ∑ g, v g = 1) : ‖∑ g, v g • x g‖ ^ 2 = ∑ g, v g * ‖x g‖ ^ 2 - (∑ g, ∑ h, v g * v h * ‖x g - x h‖ ^ 2) / 2 := by
  have e : ∀ g h, v g * v h * ‖x g - x h‖ ^ 2 = v h * (v g * ‖x g‖ ^ 2) + v g * (v h * ‖x h‖ ^ 2) - 2 * (v g * (v h * ⟪x g, x h⟫)) := fun g h => by rw [norm_sub_sq_real]; ring
  have s : ‖∑ g, v g • x g‖ ^ 2 = ∑ g, ∑ h, v g * (v h * ⟪x g, x h⟫) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; exact sum_congr rfl fun g _ => by rw [inner_sum]; exact sum_congr rfl fun h _ => by rw [inner_smul_left, inner_smul_right]; simp
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hv, one_mul]
  have s' : ∑ g, ∑ h, v g * (v h * ⟪x g, x h⟫) = ∑ g, v g * ∑ h, v h * ⟪x g, x h⟫ := by simp only [mul_sum]
  rw [s, s']; ring

/-- Nearly orthogonal vectors of nearly equal length. -/
lemma near_square (x₀ : H) (d : Fin n → H) {s θ : ℝ} (h1 : ∀ g, |‖d g‖ ^ 2 - s| ≤ θ) (h2 : ∀ g h, g ≠ h → |⟪d g, d h⟫| ≤ θ) (h3 : ∀ g, |2 * ⟪x₀, d g⟫| ≤ θ) {v : Fin n → ℝ} (hv : IsBlend v) :
    |‖∑ g, v g • (x₀ + d g)‖ ^ 2 - (‖x₀‖ ^ 2 + s * ∑ g, v g ^ 2)| ≤ 2 * θ := by
  classical
  have e0 : ∑ g, v g • (x₀ + d g) = x₀ + ∑ g, v g • d g := by simp only [smul_add, sum_add_distrib, ← sum_smul, hv.2, one_smul]
  have e1 : ‖∑ g, v g • d g‖ ^ 2 = ∑ g, ∑ h, v g * (v h * ⟪d g, d h⟫) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; exact sum_congr rfl fun g _ => by rw [inner_sum]; exact sum_congr rfl fun h _ => by rw [inner_smul_left, inner_smul_right]; simp
  have e2 : 2 * ⟪x₀, ∑ g, v g • d g⟫ = ∑ g, v g * (2 * ⟪x₀, d g⟫) := by rw [inner_sum, mul_sum]; exact sum_congr rfl fun g _ => by rw [inner_smul_right]; ring
  have e3 : s * ∑ g, v g ^ 2 = ∑ g, ∑ h, v g * (v h * if g = h then s else 0) := by rw [mul_sum]; exact sum_congr rfl fun g _ => by simp; ring
  have total : ∑ g, ∑ h, v g * (v h * θ) = θ := by simp only [← mul_sum, ← sum_mul, hv.2, one_mul]
  have b1 : |∑ g, ∑ h, v g * (v h * ⟪d g, d h⟫) - ∑ g, ∑ h, v g * (v h * if g = h then s else 0)| ≤ θ := by
    rw [← sum_sub_distrib]; simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun g _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)).trans total.le)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hv.1 g), abs_of_nonneg (hv.1 h)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hv.1 h)) (hv.1 g)
    by_cases c : g = h
    · subst c; rw [if_pos rfl, real_inner_self_eq_norm_sq]; exact h1 g
    · rw [if_neg c, sub_zero]; exact h2 g h c
  have b2 : |∑ g, v g * (2 * ⟪x₀, d g⟫)| ≤ θ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun g => v g * θ) fun g _ => ?_).trans (by rw [← sum_mul, hv.2, one_mul]))
    rw [abs_mul, abs_of_nonneg (hv.1 g)]; exact mul_le_mul_of_nonneg_left (h3 g) (hv.1 g)
  rw [e0, norm_add_sq_real, e1, e2, e3]
  have a1 := abs_le.1 b1; have a2 := abs_le.1 b2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma near_far (x₀ : H) (d : Fin n → H) {s θ : ℝ} (h1 : ∀ g, |‖d g‖ ^ 2 - s| ≤ θ) (h2 : ∀ g h, g ≠ h → |⟪d g, d h⟫| ≤ θ) {g h : Fin n} (c : g ≠ h) : |‖(x₀ + d g) - (x₀ + d h)‖ ^ 2 - 2 * s| ≤ 4 * θ := by
  rw [add_sub_add_left_eq_sub, norm_sub_sq_real]
  have a := abs_le.1 (h1 g); have b := abs_le.1 (h1 h); have e := abs_le.1 (h2 g h c)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If the vectors of the first model lie farther apart, a single group is best. -/
lemma single_best (a b : Fin n → H) (far : ∀ g h, g ≠ h → ‖b g - b h‖ ^ 2 < ‖a g - a h‖ ^ 2) {v : Fin n → ℝ} (hv : IsBlend v) :
    ∃ g, ‖∑ h, v h • a h‖ ^ 2 - ‖∑ h, v h • b h‖ ^ 2 ≤ ‖a g‖ ^ 2 - ‖b g‖ ^ 2 ∧ (2 ≤ (supp v).card → ‖∑ h, v h • a h‖ ^ 2 - ‖∑ h, v h • b h‖ ^ 2 < ‖a g‖ ^ 2 - ‖b g‖ ^ 2) := by
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra c; rw [not_nonempty_iff_eq_empty] at c; have := hv.2; rw [c] at this; simp at this
  obtain ⟨g, -, hg⟩ := exists_max_image univ (fun g => ‖a g‖ ^ 2 - ‖b g‖ ^ 2) ne
  have m : ∑ h, v h * (‖a h‖ ^ 2 - ‖b h‖ ^ 2) ≤ ‖a g‖ ^ 2 - ‖b g‖ ^ 2 := by
    calc _ ≤ ∑ h, v h * (‖a g‖ ^ 2 - ‖b g‖ ^ 2) := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hg h (mem_univ _)) (hv.1 h)
      _ = _ := by rw [← sum_mul, hv.2, one_mul]
  have e : ‖∑ h, v h • a h‖ ^ 2 - ‖∑ h, v h • b h‖ ^ 2 = ∑ h, v h * (‖a h‖ ^ 2 - ‖b h‖ ^ 2) - (∑ g, ∑ h, v g * v h * (‖a g - a h‖ ^ 2 - ‖b g - b h‖ ^ 2)) / 2 := by
    rw [blend_sq a hv.2, blend_sq b hv.2]; simp only [mul_sub, sum_sub_distrib]; ring
  have nn : ∀ g h, 0 ≤ v g * v h * (‖a g - a h‖ ^ 2 - ‖b g - b h‖ ^ 2) := fun g h => by
    refine mul_nonneg (mul_nonneg (hv.1 g) (hv.1 h)) ?_
    by_cases c : g = h
    · subst c; simp
    · linarith [far g h c]
  refine ⟨g, ?_, fun two => ?_⟩
  · rw [e]; have := sum_nonneg fun g (_ : g ∈ univ) => sum_nonneg fun h (_ : h ∈ univ) => nn g h; linarith
  · obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 two
    have pos : ∀ {i}, i ∈ supp v → 0 < v i := fun {i} hi => lt_of_le_of_ne (hv.1 i) (Ne.symm (by simpa [supp] using hi))
    have : 0 < ∑ g, ∑ h, v g * v h * (‖a g - a h‖ ^ 2 - ‖b g - b h‖ ^ 2) := by
      refine sum_pos' (fun g _ => sum_nonneg fun h _ => nn g h) ⟨p, mem_univ _, sum_pos' (fun h _ => nn p h) ⟨q, mem_univ _, ?_⟩⟩
      exact mul_pos (mul_pos (pos hp) (pos hq)) (by linarith [far p q pq])
    rw [e]; linarith

end fixed

/-! ### The random numbers -/

section chance
variable {n m : ℕ}

/-- For each direction, one standard normal number for every model and every group. All are independent. -/
noncomputable abbrev gaussNoise (n m : ℕ) : Measure (Fin m → Bool × Fin n → ℝ) := Measure.pi fun _ => normals (Bool × Fin n)

lemma noise_indep {φ : (Bool × Fin n → ℝ) → ℝ} (hφ : Measurable φ) : iIndepFun (fun (i : Fin m) (ω : Fin m → Bool × Fin n → ℝ) => φ (ω i)) (gaussNoise n m) := iIndepFun_pi (X := fun _ => φ) fun _ => hφ.aemeasurable

lemma noise_law {φ : (Bool × Fin n → ℝ) → ℝ} (law : HasLaw φ (gaussianReal 0 1) (normals (Bool × Fin n))) (i : Fin m) : HasLaw (fun ω : Fin m → Bool × Fin n → ℝ => φ (ω i)) (gaussianReal 0 1) (gaussNoise n m) :=
  HasLaw.comp law ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin m => normals (Bool × Fin n)) i).map_eq⟩

lemma half_sum_law {p q : Bool × Fin n} (h : p ≠ q) : HasLaw (fun x : Bool × Fin n → ℝ => (x p + x q) / √2) (gaussianReal 0 1) (normals (Bool × Fin n)) := by
  have ind := (normals_indep (Bool × Fin n)).indepFun h
  have s := gaussianReal_add_gaussianReal_of_indepFun ind (normals_law p) (normals_law q)
  have l : HasLaw (fun x : Bool × Fin n → ℝ => x p + x q) (gaussianReal (0 + 0) (1 + 1)) (normals (Bool × Fin n)) := ⟨by fun_prop, s⟩
  have := gaussianReal_div_const l (√2)
  convert this using 2
  · simp
  · ext; simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variance of the gaussNoise in all directions together: `r` for the first model and `1` for the second. -/
def size (r : ℝ) (b : Bool) : ℝ := if b then r else 1

/-- The vector of a group: the common vector plus gaussNoise in the directions `e`. -/
noncomputable def groupVec (e : Fin m → H) (r : ℝ) (x₀ : Bool → H) (ω : Fin m → Bool × Fin n → ℝ) (b : Bool) (g : Fin n) : H := x₀ b + ∑ i, (√(size r b / m) * ω i (b, g)) • e i

/-- The win on a blend, at outcome rate one half. -/
noncomputable def noiseWin (e : Fin m → H) (r : ℝ) (x₀ : Bool → H) (ω : Fin m → Bool × Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  2 * (‖∑ g, v g • groupVec e r x₀ ω true g‖ ^ 2 - ‖∑ g, v g • groupVec e r x₀ ω false g‖ ^ 2)

/-- **Many directions.** With probability at least `1 - 1/n`: if `r > 1 + ε` a single group is best, and strictly better than every blend of two or more groups; if `r < 1` every best blend uses at least `min (n, (1 - r) / ε) / 3` groups. Here `ε` is a constant times `√(log n / m)`. -/
theorem normal_directions (hn : 2 ≤ n) (hm : 1 ≤ m) {e : Fin m → H} (he : Orthonormal ℝ e) (x₀ : Bool → H) {r ε : ℝ} (hr : 0 < r) (hε : ε = 120 * max r 1 * (1 + ‖x₀ true‖ + ‖x₀ false‖) * √(Real.log n / m)) (h1 : ε ≤ 1) :
    1 - 1 / (n:ℝ) ≤ (gaussNoise n m).real {ω |
      (1 + ε < r → ∀ v, IsBlend v → ∃ g, noiseWin e r x₀ ω v ≤ noiseWin e r x₀ ω (Pi.single g 1) ∧ (2 ≤ (supp v).card → noiseWin e r x₀ ω v < noiseWin e r x₀ ω (Pi.single g 1))) ∧
      (r < 1 → ∀ v, IsBlend v → (∀ w, IsBlend w → noiseWin e r x₀ ω w ≤ noiseWin e r x₀ ω v) → 1 / 3 * min (n:ℝ) ((1 - r) / ε) ≤ (supp v).card)} := by
  classical
  let μ := gaussNoise n m
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set R := max r 1 with hR
  have R1 : 1 ≤ R := le_max_right _ _
  have R0 : 0 < R := by linarith
  set A := 1 + ‖x₀ true‖ + ‖x₀ false‖ with hA
  have A1 : 1 ≤ A := by have := norm_nonneg (x₀ true); have := norm_nonneg (x₀ false); linarith
  have A0 : 0 < A := by linarith
  set L := Real.log n with hL
  have L0 : 0 < L := Real.log_pos (by linarith)
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε2 : ε ^ 2 = 14400 * R ^ 2 * A ^ 2 * (L / m) := by rw [hε, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have s0 : ∀ b, 0 < size r b := fun b => by cases b <;> simp [size, hr]
  have sR : ∀ b, size r b ≤ R := fun b => by cases b <;> simp [size, hR]
  have xA : ∀ b, ‖x₀ b‖ ≤ A := fun b => by have := norm_nonneg (x₀ true); have := norm_nonneg (x₀ false); cases b <;> linarith
  set η := ε / (16 * R) with hη
  have η0 : 0 ≤ η := by positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  let N : Bool → Fin n → (Fin m → Bool × Fin n → ℝ) → ℝ := fun b g ω => ∑ i, (ω i (b, g) ^ 2 - 1)
  let P : Bool → Fin n → Fin n → (Fin m → Bool × Fin n → ℝ) → ℝ := fun b g h ω => ∑ i, (((ω i (b, g) + ω i (b, h)) / √2) ^ 2 - 1)
  let c : Bool → Fin m → ℝ := fun b i => 2 * √(size r b / m) * ⟪x₀ b, e i⟫
  let Q : Bool → Fin n → (Fin m → Bool × Fin n → ℝ) → ℝ := fun b g ω => ∑ i, c b i * ω i (b, g)
  let B : (Bool × Fin n) ⊕ (Bool × Fin n × Fin n) ⊕ (Bool × Fin n) → Set (Fin m → Bool × Fin n → ℝ) := fun j => match j with
    | .inl (b, g) => {ω | m * η ≤ |N b g ω|}
    | .inr (.inl (b, g, h)) => if g = h then ∅ else {ω | m * η ≤ |P b g h ω|}
    | .inr (.inr (b, g)) => {ω | ε / 8 ≤ |Q b g ω|}
  have pow7 : Real.exp (-(7 * L)) = 1 / (n:ℝ) ^ 7 := by
    rw [Real.exp_neg, show 7 * L = ((7:ℕ):ℝ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log n0, one_div]
  have t1 : Real.exp (-(m * η ^ 2 / 8)) ≤ 1 / (n:ℝ) ^ 7 := by
    rw [← pow7]; refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : m * η ^ 2 / 8 = 14400 / 2048 * A ^ 2 * L := by rw [hη, div_pow, ε2]; field_simp; norm_num
    rw [this]; have : 1 ≤ A ^ 2 := one_le_pow₀ A1
    nlinarith
  have each : ∀ j, μ.real (B j) ≤ 2 * (1 / (n:ℝ) ^ 7) := fun j => by
    match j with
    | .inl (b, g) =>
      exact (squares_tail (noise_indep (φ := fun x => x (b, g)) (by fun_prop)) (fun i => by fun_prop) (noise_law (normals_law (b, g))) η0 η1).trans (by linarith)
    | .inr (.inl (b, g, h)) =>
      by_cases c : g = h
      · simp only [B, if_pos c, measureReal_empty]; positivity
      · simp only [B, if_neg c]
        exact (squares_tail (noise_indep (φ := fun x => (x (b, g) + x (b, h)) / √2) (by fun_prop)) (fun i => by fun_prop) (noise_law (half_sum_law (by simpa using c))) η0 η1).trans (by linarith)
    | .inr (.inr (b, g)) =>
      have A' : 0 < 2 * A * √(R / m) := by positivity
      have cs : ∑ i, c b i ^ 2 ≤ (2 * A * √(R / m)) ^ 2 := by
        have bes := he.sum_inner_products_le (s := univ) (x := x₀ b)
        have e1 : ∑ i, c b i ^ 2 = 4 * (size r b / m) * ∑ i, ‖⟪e i, x₀ b⟫‖ ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          simp only [c]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (s0 b).le m0.le), Real.norm_eq_abs, sq_abs, real_inner_comm]; ring
        rw [e1, mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : ∑ i, ‖⟪e i, x₀ b⟫‖ ^ 2 ≤ A ^ 2 := bes.trans (pow_le_pow_left₀ (norm_nonneg _) (xA b) 2)
        calc _ ≤ 4 * (R / m) * A ^ 2 := mul_le_mul (by have := div_le_div_of_nonneg_right (sR b) m0.le; linarith) h1 (sum_nonneg fun i _ => by positivity) (by positivity)
          _ = _ := by ring
      refine (linear_tail (noise_indep (φ := fun x => x (b, g)) (by fun_prop)) (fun i => by fun_prop) (noise_law (normals_law (b, g))) (c b) A' cs (by positivity)).trans ?_
      rw [← pow7]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      have : (ε / 8) ^ 2 / (2 * (2 * A * √(R / m)) ^ 2) = 14400 / 512 * R * L := by
        rw [div_pow, ε2, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num
      rw [this]; nlinarith
  have mB : ∀ j, MeasurableSet (B j) := fun j => by
    match j with
    | .inl (b, g) => exact measurableSet_le measurable_const (by simp only [N]; fun_prop)
    | .inr (.inl (b, g, h)) =>
      by_cases c : g = h
      · simp [B, c]
      · simp only [B, if_neg c]; exact measurableSet_le measurable_const (by simp only [P]; fun_prop)
    | .inr (.inr (b, g)) => exact measurableSet_le measurable_const (by simp only [Q]; fun_prop)
  have bad : μ.real (⋃ j, B j) ≤ 1 / n := by
    refine (measureReal_iUnion_fintype_le B).trans ((sum_le_sum fun j _ => each j).trans ?_)
    rw [sum_const, card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) n0]
    have a1 : (n:ℝ) ^ 2 * 2 ^ 4 ≤ n ^ 2 * n ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) n2 4) (by positivity)
    have a2 : (n:ℝ) * 2 ≤ n * n := mul_le_mul_of_nonneg_left n2 n0.le
    nlinarith [mul_le_mul_of_nonneg_left a1 n0.le, mul_le_mul_of_nonneg_left a2 n0.le]
  have good : 1 - 1 / (n:ℝ) ≤ μ.real (⋃ j, B j)ᶜ := by rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion mB)]; linarith
  refine good.trans (measureReal_mono fun ω hω => ?_)
  have out : ∀ j, ω ∉ B j := fun j hj => hω (Set.mem_iUnion.2 ⟨j, hj⟩)
  have oN : ∀ b g, |N b g ω| ≤ m * η := fun b g => (not_le.1 (out (.inl (b, g)))).le
  have oP : ∀ b g h, g ≠ h → |P b g h ω| ≤ m * η := fun b g h c => by have := out (.inr (.inl (b, g, h))); simp only [B, if_neg c] at this; exact (not_le.1 this).le
  have oQ : ∀ b g, |Q b g ω| ≤ ε / 8 := fun b g => (not_le.1 (out (.inr (.inr (b, g))))).le
  let d : Bool → Fin n → H := fun b g => ∑ i, (√(size r b / m) * ω i (b, g)) • e i
  have ip : ∀ b g h, ⟪d b g, d b h⟫ = size r b / m * ∑ i, ω i (b, g) * ω i (b, h) := fun b g h => by
    have := he.inner_sum (fun i => √(size r b / m) * ω i (b, g)) (fun i => √(size r b / m) * ω i (b, h)) univ
    simp only [d]; rw [this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have sq := Real.mul_self_sqrt (div_nonneg (s0 b).le m0.le)
    simp only [conj_trivial]
    calc _ = √(size r b / m) * √(size r b / m) * (ω i (b, g) * ω i (b, h)) := by ring
      _ = _ := by rw [sq]
  have small : ∀ b, size r b * η ≤ ε / 16 := fun b => by
    calc _ ≤ R * η := mul_le_mul_of_nonneg_right (sR b) η0
      _ = _ := by rw [hη]; field_simp
  have scale : ∀ b x, |x| ≤ m * η → |size r b / m * x| ≤ ε / 16 := fun b x hx => by
    rw [abs_mul, abs_of_pos (div_pos (s0 b) m0)]
    calc _ ≤ size r b / m * (m * η) := mul_le_mul_of_nonneg_left hx (div_nonneg (s0 b).le m0.le)
      _ = size r b * η := by field_simp
      _ ≤ _ := small b
  have q1 : ∀ b g, |‖d b g‖ ^ 2 - size r b| ≤ ε / 8 := fun b g => by
    have : ‖d b g‖ ^ 2 - size r b = size r b / m * N b g ω := by
      rw [← real_inner_self_eq_norm_sq, ip]; simp only [N, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← sq]; field_simp
    rw [this]; exact (scale b _ (oN b g)).trans (by linarith)
  have q2 : ∀ b g h, g ≠ h → |⟪d b g, d b h⟫| ≤ ε / 8 := fun b g h c => by
    have e1 : ∑ i, ω i (b, g) * ω i (b, h) = P b g h ω - N b g ω / 2 - N b h ω / 2 := by
      simp only [P, N, sum_div, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    have e2 : ⟪d b g, d b h⟫ = size r b / m * P b g h ω - size r b / m * N b g ω / 2 - size r b / m * N b h ω / 2 := by rw [ip, e1]; ring
    have a := abs_le.1 (scale b _ (oP b g h c)); have a' := abs_le.1 (scale b _ (oN b g)); have a'' := abs_le.1 (scale b _ (oN b h))
    rw [e2]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have q3 : ∀ b g, |2 * ⟪x₀ b, d b g⟫| ≤ ε / 8 := fun b g => by
    have : 2 * ⟪x₀ b, d b g⟫ = Q b g ω := by
      simp only [d, Q, c, inner_sum, inner_smul_right, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]; exact oQ b g
  have win1 : ∀ g, noiseWin e r x₀ ω (Pi.single g 1) = 2 * (‖groupVec e r x₀ ω true g‖ ^ 2 - ‖groupVec e r x₀ ω false g‖ ^ 2) := fun g => by
    have : ∀ b, ∑ h, (Pi.single g 1 : Fin n → ℝ) h • groupVec e r x₀ ω b h = groupVec e r x₀ ω b g := fun b => by
      rw [sum_eq_single g (fun h _ hn => by simp [hn]) fun h => absurd (mem_univ _) h]; simp
    simp only [noiseWin, this]
  constructor
  · intro big v hv
    obtain ⟨g, le, lt⟩ := single_best (groupVec e r x₀ ω true) (groupVec e r x₀ ω false) (fun g h c => by
      have a := abs_le.1 (near_far (x₀ true) (d true) (q1 true) (q2 true) c)
      have b := abs_le.1 (near_far (x₀ false) (d false) (q1 false) (q2 false) c)
      simp only [size, if_true] at a
      simp only [size, Bool.false_eq_true, if_false] at b
      show ‖(x₀ false + d false g) - (x₀ false + d false h)‖ ^ 2 < ‖(x₀ true + d true g) - (x₀ true + d true h)‖ ^ 2
      linarith [a.1, b.2]) hv
    refine ⟨g, ?_, fun two => ?_⟩
    · rw [win1]; unfold noiseWin; linarith
    · rw [win1]; unfold noiseWin; linarith [lt two]
  · intro lt v hv best
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have near : ∀ v, IsBlend v → |noiseWin e r x₀ ω v / 2 - ((‖x₀ true‖ ^ 2 - ‖x₀ false‖ ^ 2) - (1 - r) * ∑ g, v g ^ 2)| ≤ ε := fun v hv => by
      have a := abs_le.1 (near_square (x₀ true) (d true) (q1 true) (q2 true) (q3 true) hv)
      have b := abs_le.1 (near_square (x₀ false) (d false) (q1 false) (q2 false) (q3 false) hv)
      simp only [size, if_true] at a
      simp only [size, Bool.false_eq_true, if_false] at b
      have w : noiseWin e r x₀ ω v / 2 = ‖∑ g, v g • (x₀ true + d true g)‖ ^ 2 - ‖∑ g, v g • (x₀ false + d false g)‖ ^ 2 := by unfold noiseWin; simp only [groupVec, d]; ring
      rw [w]; exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    have := many_directions_step lt ε0 (fun v => noiseWin e r x₀ ω v / 2) near hv (by have := best (fun _ => 1 / (Fintype.card (Fin n) : ℝ)) ⟨fun _ => by positivity, by simp; field_simp⟩; linarith)
    simpa using this

end chance

end BlendAudit
