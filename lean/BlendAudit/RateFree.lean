import BlendAudit.CalibrationError

/-!
# The AUROC law without a factor `1 / p`

Cut the law of a score at the levels `sin² (π j / (2 m))`. On the cell `[c, d]` between two levels
`(y - c) (d - y) ≤ sin² (π / (2 m)) y (1 - y)`, so the loss is at most a share
`sin² (π / (2 m))` of the energy `∫ F (1 - F)`. For calibrated scores that energy is
`p (1 - p) (2 AUROC - 1)`, and the outcome rate cancels.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### One equation per level -/

section cut
variable {ι S : Type*} [Fintype ι] [Fintype S] {x b : S → ℝ} {n : ℕ}

/-- Weight up to a cut that takes a share `θ` of the people at the value `τ` itself. -/
noncomputable def split (x b : S → ℝ) (τ θ : ℝ) : ℝ := (1 - θ) * lower x b τ + θ * upto x b τ

lemma split_mix (x : S → ℝ) (f : ι → S → ℝ) (w : ι → ℝ) (τ θ : ℝ) :
    split x (mix f w) τ θ = ∑ g, w g * split x (f g) τ θ := by
  simp only [split, upto_mix, lower_mix, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by ring

/-- The cuts reach the levels `Q 1, …, Q n`. -/
def Reach (x b : S → ℝ) (τ θ : Fin n → ℝ) (Q : ℕ → ℝ) : Prop :=
  ∀ j : Fin n, split x b (τ j) (θ j) = Q (j.val + 1)

lemma exists_reach [Nonempty S] (hb : ∀ s, 0 ≤ b s) (Q : ℕ → ℝ) (h0 : ∀ j ≤ n, 0 ≤ Q j)
    (h1 : ∀ j ≤ n, Q j ≤ ∑ s, b s) :
    ∃ τ θ : Fin n → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ 1) ∧ Reach x b τ θ Q := by
  have : ∀ j : Fin n, ∃ τ θ : ℝ, (0 ≤ θ ∧ θ ≤ 1) ∧ split x b τ θ = Q (j.val + 1) := fun j => by
    obtain ⟨τ, h2, h3⟩ := exists_cut (x := x) hb (h0 (j.val + 1) j.isLt) (h1 (j.val + 1) j.isLt)
    refine ⟨τ, (Q (j.val + 1) - lower x b τ) / (upto x b τ - lower x b τ),
      ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩, ?_⟩
    rw [split]
    by_cases h : upto x b τ - lower x b τ = 0
    · rw [h, div_zero]; linarith
    · field_simp; ring
  choose τ θ h2 h3 using this
  exact ⟨τ, θ, h2, h3⟩

lemma cell_core (s : Finset (Fin n)) {v : ℝ} (Q : ℕ → ℝ)
    (hQ : ∀ i j, i ≤ j → j ≤ n + 1 → Q i ≤ Q j) (h0 : Q 0 ≤ v) (h1 : v ≤ Q (n + 1))
    (lo : ∀ j ∈ s, Q (j.val + 1) ≤ v) (hi : ∀ j ∉ s, v ≤ Q (j.val + 1)) :
    Q s.card ≤ v ∧ v ≤ Q (s.card + 1) := by
  constructor
  · by_cases hne : s.Nonempty
    · obtain ⟨j, hj, hcard⟩ := exists_large s hne
      exact (hQ _ _ hcard (by omega)).trans (lo j hj)
    · rw [not_nonempty_iff_eq_empty.mp hne]; simpa using h0
  · have hcc : s.card + sᶜ.card = n := by simp
    by_cases hne : (sᶜ).Nonempty
    · obtain ⟨j, hj, hcard⟩ := exists_small sᶜ hne
      exact (hi j (mem_compl.mp hj)).trans (hQ _ _ (by omega) (by omega))
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, add_zero] at hcc
      rwa [hcc]

/-- The cell of a value: how many cuts lie at or below it, and how many below it. -/
noncomputable def idx (τ : Fin n → ℝ) (t : ℝ) : ℕ := (univ.filter fun j => τ j ≤ t).card
noncomputable def idx' (τ : Fin n → ℝ) (t : ℝ) : ℕ := (univ.filter fun j => τ j < t).card

lemma Reach.cell {τ θ : Fin n → ℝ} {Q : ℕ → ℝ} (h : Reach x b τ θ Q)
    (hθ : ∀ j, 0 ≤ θ j ∧ θ j ≤ 1) (hb : ∀ s, 0 ≤ b s)
    (hQ : ∀ i j, i ≤ j → j ≤ n + 1 → Q i ≤ Q j) (hQ0 : Q 0 = 0) (hQ1 : ∑ s, b s = Q (n + 1))
    (t : ℝ) :
    (Q (idx τ t) ≤ upto x b t ∧ upto x b t ≤ Q (idx τ t + 1)) ∧
      (Q (idx' τ t) ≤ lower x b t ∧ lower x b t ≤ Q (idx' τ t + 1)) := by
  have a1 : ∀ j, Q (j.val + 1) ≤ upto x b (τ j) := fun j => by
    rw [← h j, split]
    nlinarith [lower_le_upto (x := x) hb (τ j), hθ j]
  have a2 : ∀ j, lower x b (τ j) ≤ Q (j.val + 1) := fun j => by
    rw [← h j, split]
    nlinarith [lower_le_upto (x := x) hb (τ j), hθ j]
  constructor
  · refine cell_core _ Q hQ (hQ0 ▸ upto_nonneg hb t) (hQ1 ▸ upto_le hb t) (fun j hj => ?_)
      fun j hj => ?_
    · exact (a1 j).trans (upto_mono hb (by simpa using hj))
    · exact (upto_le_lower hb (by simpa using hj)).trans (a2 j)
  · refine cell_core _ Q hQ (hQ0 ▸ lower_nonneg hb t)
      (hQ1 ▸ (lower_le_upto hb t).trans (upto_le hb t)) (fun j hj => ?_) fun j hj => ?_
    · exact (a1 j).trans (upto_le_lower hb (by simpa using hj))
    · exact (lower_mono hb (by simpa using hj)).trans (a2 j)

/-- Twice the share of people that a value beats, read off from its cell. -/
noncomputable def mid (τ : Fin n → ℝ) (Q : ℕ → ℝ) (t : ℝ) : ℝ :=
  (Q (idx τ t) + Q (idx τ t + 1)) / 2 + (Q (idx' τ t) + Q (idx' τ t + 1)) / 2

lemma idx_le (τ : Fin n → ℝ) (t : ℝ) : idx τ t ≤ n := by
  simpa [idx] using card_le_univ (univ.filter fun j => τ j ≤ t)
lemma idx'_le (τ : Fin n → ℝ) (t : ℝ) : idx' τ t ≤ n := by
  simpa [idx'] using card_le_univ (univ.filter fun j => τ j < t)

lemma Reach.test {τ θ : Fin n → ℝ} {Q : ℕ → ℝ} (h : Reach x b τ θ Q)
    (hθ : ∀ j, 0 ≤ θ j ∧ θ j ≤ 1) (hb : ∀ s, 0 ≤ b s)
    (hQ : ∀ i j, i ≤ j → j ≤ n + 1 → Q i ≤ Q j) (hQ0 : Q 0 = 0) (hQ1 : ∑ s, b s = Q (n + 1))
    {u : ℝ} (hu : ∀ i ≤ n, Q (i + 1) - Q i ≤ u) (hu0 : 0 ≤ u)
    (e : S → ℝ) {E : ℝ} (hE : ∑ s, |e s| ≤ E) :
    |∑ s, e s * (upto x b (x s) + lower x b (x s)) - ∑ s, e s * mid τ Q (x s)| ≤ E * u := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hE hu0))
  rw [sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h.cell hθ hb hQ hQ0 hQ1 (x s)
  have k5 := hu _ (idx_le τ (x s))
  have k6 := hu _ (idx'_le τ (x s))
  rw [mid, abs_le]
  constructor <;> linarith

/-- A blend that keeps the rate and one number per row, and does not lower a convex function. -/
lemma exists_sparse_rows {J : Type*} [Fintype J] (r : ι → ℝ) (R : J → ι → ℝ) (G : (ι → ℝ) → ℝ)
    (hG : ConvexOn ℝ Set.univ G) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J + 2 ∧ ∑ g, v g * r g = ∑ g, w g * r g ∧
      (∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g) ∧ G w ≤ G v := by
  let ℓ : Bool ⊕ J → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl true => total
    | .inl false => lin r
    | .inr j => lin (R j)
  have hcv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i)
      have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl true)
    (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1
    (hG.subset (Set.subset_univ _) hcv)
  have hcard : Fintype.card (Bool ⊕ J) = Fintype.card J + 2 := by
    rw [Fintype.card_sum, Fintype.card_bool, add_comm]
  refine ⟨v, ⟨v1, ?_⟩, hcard ▸ v3, ?_, fun j => ?_, v4⟩
  · have := v2 (.inl true)
    simpa [ℓ, hw.2] using this
  · have := v2 (.inl false)
    simpa [ℓ] using this
  · have := v2 (.inr j)
    simpa [ℓ] using this

end cut

/-! ### The levels -/

/-- The level `sin² (π i / (2 (n + 1)))`. -/
noncomputable def lvl (n i : ℕ) : ℝ := (1 - Real.cos (i * (Real.pi / (n + 1)))) / 2

/-- The rate of the law, `sin (π / (2 (n + 1)))`. -/
noncomputable def sn (n : ℕ) : ℝ := Real.sin (Real.pi / (2 * (n + 1)))

section levels
variable (n : ℕ)

lemma lvl_zero : lvl n 0 = 0 := by simp [lvl]

lemma lvl_top : lvl n (n + 1) = 1 := by
  have : ((n + 1 : ℕ) : ℝ) * (Real.pi / (n + 1)) = Real.pi := by push_cast; field_simp
  rw [lvl, this, Real.cos_pi]; norm_num

lemma lvl_mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n + 1) : lvl n i ≤ lvl n j := by
  have h1 : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h2 : (j:ℝ) ≤ (n:ℝ) + 1 := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have h3 : (0:ℝ) < Real.pi / (n + 1) := by positivity
  have h4 : (j:ℝ) * (Real.pi / (n + 1)) ≤ Real.pi := by
    calc (j:ℝ) * (Real.pi / (n + 1)) ≤ ((n:ℝ) + 1) * (Real.pi / (n + 1)) :=
          mul_le_mul_of_nonneg_right h2 h3.le
      _ = Real.pi := by field_simp
  have := Real.cos_le_cos_of_nonneg_of_le_pi (x := i * (Real.pi / (n + 1)))
    (y := j * (Real.pi / (n + 1))) (by positivity) h4 (mul_le_mul_of_nonneg_right h1 h3.le)
  unfold lvl; linarith

lemma sn_nonneg : 0 ≤ sn n := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]

lemma lvl_angles (i : ℕ) : ∃ α δ : ℝ, sn n = Real.sin δ ∧
    lvl n i = (1 - Real.cos (α - δ)) / 2 ∧ lvl n (i + 1) = (1 - Real.cos (α + δ)) / 2 := by
  refine ⟨(2 * i + 1) * (Real.pi / (2 * (n + 1))), Real.pi / (2 * (n + 1)), rfl, ?_, ?_⟩
  · rw [lvl]; congr 3; field_simp; ring
  · rw [lvl]; congr 3; push_cast; field_simp; ring

/-- **The cell inequality.** The difference of the two sides is a square. -/
lemma cell_ineq (i : ℕ) (y : ℝ) :
    (y - lvl n i) * (lvl n (i + 1) - y) ≤ sn n ^ 2 * (y - y * y) := by
  obtain ⟨α, δ, h1, h2, h3⟩ := lvl_angles n i
  rw [h1, h2, h3, Real.cos_sub, Real.cos_add]
  have a := Real.sin_sq_add_cos_sq α
  have d := Real.sin_sq_add_cos_sq δ
  have e : Real.sin δ ^ 2 * (y - y * y) - (y - (1 - (Real.cos α * Real.cos δ + Real.sin α * Real.sin δ)) / 2) *
      ((1 - (Real.cos α * Real.cos δ - Real.sin α * Real.sin δ)) / 2 - y) =
      (Real.cos α - (1 - 2 * y) * Real.cos δ) ^ 2 / 4 := by
    have a' : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith
    have d' : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by linarith
    linear_combination (y - y * y - Real.sin α ^ 2 / 4) * d' - (1 - Real.cos δ ^ 2) / 4 * a'
  linarith [sq_nonneg (Real.cos α - (1 - 2 * y) * Real.cos δ)]

lemma lvl_gap (i : ℕ) : lvl n (i + 1) - lvl n i ≤ sn n := by
  obtain ⟨α, δ, h1, h2, h3⟩ := lvl_angles n i
  have h0 := sn_nonneg n
  rw [h1] at h0 ⊢
  rw [h2, h3, Real.cos_sub, Real.cos_add]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr (Real.sin_le_one α))]

lemma sn_le : sn n ≤ Real.pi / 2 / ((n:ℝ) + 1) := by
  have : Real.pi / (2 * ((n:ℝ) + 1)) = Real.pi / 2 / ((n:ℝ) + 1) := by field_simp
  rw [← this]
  exact Real.sin_le (by positivity)

lemma sn_le_one : sn n ≤ 1 := Real.sin_le_one _

lemma sn_sq_le : sn n ^ 2 ≤ 5 / 2 / ((n:ℝ) + 1) ^ 2 := by
  have h1 := pow_le_pow_left₀ (sn_nonneg n) (sn_le n) 2
  refine h1.trans ?_
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- The level of the cell of `t`, as a function of `t`. -/
lemma nice_lvl (τ : Fin n → ℝ) (i : ℕ) : Nice fun t => lvl n (idx τ t + i) := by
  have e : (fun t => lvl n (idx τ t + i)) =
      fun t => (1 - Real.cos ((∑ j, step (τ j) t + i) * (Real.pi / (n + 1)))) / 2 := by
    funext t
    have : ∑ j, step (τ j) t = (idx τ t : ℝ) := by simp [step, idx, sum_boole]
    rw [this, lvl]; push_cast; rfl
  rw [e]
  refine ⟨?_, 1, fun t => ?_⟩
  · have h1 : Measurable fun t => ∑ j, step (τ j) t := (Nice.sum univ fun j _ => Nice.step (τ j)).1
    exact ((measurable_const.sub (Real.measurable_cos.comp
      ((h1.add_const _).mul_const _))).div_const _)
  · have h1 := Real.cos_le_one ((∑ j, step (τ j) t + i) * (Real.pi / (n + 1)))
    have h2 := Real.neg_one_le_cos ((∑ j, step (τ j) t + i) * (Real.pi / (n + 1)))
    rw [abs_le]; constructor <;> linarith

end levels

/-! ### Energy -/

section energy
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] {n : ℕ}

/-- `∫ F (1 - F)` for the distribution function `F` of the weights `b`. -/
noncomputable def energy (x b : S → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (upto x b t - upto x b t * upto x b t)

/-- The win in energy after removing `(F - c) (d - F)` on the cell `[c, d]` of `B`. What is left of
`B` is linear in the blend, so the whole is convex. -/
noncomputable def bent (τ : Fin n → ℝ) (xA : S → ℝ) (fA : ι → S → ℝ) (xB : T → ℝ) (fB : ι → T → ℝ)
    (v : ι → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ((upto xB (mix fB v) t - upto xB (mix fB v) t * upto xB (mix fB v) t) -
    (upto xA (mix fA v) t - upto xA (mix fA v) t * upto xA (mix fA v) t) -
    (upto xB (mix fB v) t - lvl n (idx τ t + 0)) * (lvl n (idx τ t + 1) - upto xB (mix fB v) t))

variable {τ : Fin n → ℝ} {xA : S → ℝ} {fA : ι → S → ℝ} {xB : T → ℝ} {fB : ι → T → ℝ}

lemma nice_energy (x b : S → ℝ) : Nice fun t => upto x b t - upto x b t * upto x b t :=
  (nice_upto x b).sub ((nice_upto x b).mul (nice_upto x b))

lemma nice_cell (τ : Fin n → ℝ) (x b : S → ℝ) :
    Nice fun t => (upto x b t - lvl n (idx τ t + 0)) * (lvl n (idx τ t + 1) - upto x b t) :=
  ((nice_upto x b).sub (nice_lvl n τ 0)).mul ((nice_lvl n τ 1).sub (nice_upto x b))

lemma energy_sub (v : ι → ℝ) : energy xB (mix fB v) - energy xA (mix fA v) =
    ∫ t in (0:ℝ)..1, ((upto xB (mix fB v) t - upto xB (mix fB v) t * upto xB (mix fB v) t) -
      (upto xA (mix fA v) t - upto xA (mix fA v) t * upto xA (mix fA v) t)) :=
  (intervalIntegral.integral_sub (nice_energy _ _).integrable (nice_energy _ _).integrable).symm

lemma le_bent (v : ι → ℝ) : energy xB (mix fB v) - energy xA (mix fA v) -
    sn n ^ 2 * energy xB (mix fB v) ≤ bent τ xA fA xB fB v := by
  rw [energy_sub, energy, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((nice_energy _ _).sub (nice_energy _ _)).integrable
    ((Nice.const _).mul (nice_energy _ _)).integrable]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((nice_energy _ _).sub (nice_energy _ _)).sub
      ((Nice.const _).mul (nice_energy _ _))).integrable
    (((nice_energy _ _).sub (nice_energy _ _)).sub (nice_cell _ _ _)).integrable fun t _ => ?_
  have := cell_ineq n (idx τ t) (upto xB (mix fB v) t)
  rw [add_zero]
  linarith

lemma bent_le (v : ι → ℝ) (h : ∀ t, lvl n (idx τ t) ≤ upto xB (mix fB v) t ∧
      upto xB (mix fB v) t ≤ lvl n (idx τ t + 1)) :
    bent τ xA fA xB fB v ≤ energy xB (mix fB v) - energy xA (mix fA v) := by
  rw [energy_sub]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((nice_energy _ _).sub (nice_energy _ _)).sub (nice_cell _ _ _)).integrable
    ((nice_energy _ _).sub (nice_energy _ _)).integrable fun t _ => ?_
  have := mul_nonneg (sub_nonneg.mpr (h t).1) (sub_nonneg.mpr (h t).2)
  rw [add_zero]
  linarith

lemma upto_comb (x : S → ℝ) (f : ι → S → ℝ) (v z : ι → ℝ) (a b t : ℝ) :
    upto x (mix f (a • v + b • z)) t = a * upto x (mix f v) t + b * upto x (mix f z) t := by
  simp only [upto_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]

lemma bent_convex (τ : Fin n → ℝ) (xA : S → ℝ) (fA : ι → S → ℝ) (xB : T → ℝ) (fB : ι → T → ℝ) :
    ConvexOn ℝ Set.univ (bent τ xA fA xB fB) := by
  have N : ∀ v : ι → ℝ, Nice fun t =>
      ((upto xB (mix fB v) t - upto xB (mix fB v) t * upto xB (mix fB v) t) -
      (upto xA (mix fA v) t - upto xA (mix fA v) t * upto xA (mix fA v) t) -
      (upto xB (mix fB v) t - lvl n (idx τ t + 0)) *
        (lvl n (idx τ t + 1) - upto xB (mix fB v) t)) := fun v =>
    ((nice_energy _ _).sub (nice_energy _ _)).sub (nice_cell _ _ _)
  refine ⟨convex_univ, fun v _ z _ a b ha hb hab => ?_⟩
  simp only [bent, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((Nice.const a).mul (N v)).integrable
      ((Nice.const b).mul (N z)).integrable]
  refine intervalIntegral.integral_mono_on zero_le_one (N _).integrable
    (((Nice.const a).mul (N v)).add ((Nice.const b).mul (N z))).integrable fun t _ => ?_
  rw [upto_comb, upto_comb]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb)
    (mul_self_nonneg (upto xA (mix fA v) t - upto xA (mix fA z) t))]

end energy

/-! ### The upper bounds -/

namespace Score
variable {ι S : Type*} [Fintype ι] [Fintype S] (M : Score ι S) {z : ι → ℝ} {p : ℝ}

/-- The part of the AUROC that comes from the calibration error. -/
noncomputable def drift (z : ι → ℝ) : ℝ :=
  ∑ s, mix M.err z s * (upto M.x (mix M.β z) (M.x s) + lower M.x (mix M.β z) (M.x s)) -
    ∑ s, mix M.err z s

lemma auroc_energy (hz : IsBlend z) (hzp : M.prev z = p) (h0 : 0 < p) (h1 : p < 1) :
    M.auroc z = 1 / 2 + (energy M.x (mix M.β z) + M.drift z) / (2 * (p * (1 - p))) := by
  have hne : p * (1 - p) ≠ 0 := (mul_pos h0 (by linarith)).ne'
  rw [M.num_beats, M.num_error hz hzp, hzp, energy, drift]
  field_simp

lemma auroc_le_one (hz : IsBlend z) (h0 : 0 < M.prev z) (h1 : M.prev z < 1) : M.auroc z ≤ 1 := by
  have hP : 0 < M.prev z * (1 - M.prev z) := mul_pos h0 (by linarith)
  rw [M.num_beats, div_le_one hP]
  calc ∑ s, mix M.pos z s * beats M.x (mix M.neg z) (M.x s)
      ≤ ∑ s, mix M.pos z s * (1 - M.prev z) := sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (by
          have a := upto_le (x := M.x) (mix_nonneg M.neg_nonneg hz.1) (M.x s)
          have b := lower_le_upto (x := M.x) (mix_nonneg M.neg_nonneg hz.1) (M.x s)
          rw [M.sum_neg hz] at a
          rw [beats_eq]; linarith) (mix_nonneg M.pos_nonneg hz.1 s)
    _ = _ := by rw [← sum_mul, M.sum_pos]

lemma drift_abs (hz : IsBlend z) {ε : ℝ} (hε : ∀ g, M.calErr g ≤ ε) : |M.drift z| ≤ ε := by
  have h := M.sum_err hz hε
  rw [drift, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun s _ => ?_) h)
  have b0 := mix_nonneg M.β_nonneg hz.1
  have a1 := upto_le (x := M.x) b0 (M.x s)
  rw [M.sum_β hz] at a1
  have a2 := lower_le_upto (x := M.x) b0 (M.x s)
  have a3 := lower_nonneg (x := M.x) b0 (M.x s)
  rw [show ∀ a b : ℝ, a * b - a = a * (b - 1) from fun a b => by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The drift is nearly linear in the blend. -/
lemma drift_close {n : ℕ} {τ θ : Fin n → ℝ} {ε : ℝ} (hz : IsBlend z) (hε : ∀ g, M.calErr g ≤ ε)
    (hθ : ∀ j, 0 ≤ θ j ∧ θ j ≤ 1) (h : Reach M.x (mix M.β z) τ θ (lvl n)) :
    |M.drift z - ∑ g, z g * (∑ s, M.err g s * (mid τ (lvl n) (M.x s) - 1))| ≤ ε * sn n := by
  have h2 := h.test hθ (mix_nonneg M.β_nonneg hz.1) (lvl_mono n) (lvl_zero n)
    ((M.sum_β hz).trans (lvl_top n).symm) (fun i _ => lvl_gap n i) (sn_nonneg n)
    (mix M.err z) (M.sum_err hz hε)
  rw [← sum_mix M.err (fun s => mid τ (lvl n) (M.x s) - 1), drift]
  refine le_trans (le_of_eq ?_) h2
  congr 1
  simp only [mul_sub, mul_one, sum_sub_distrib]
  ring

end Score

section upper
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- **The calibrated law without the outcome rate.** Blends of at most `m + 1` groups lose at most
`sin² (π / (2 m)) / 2 * (2 AUROC(B) - 1)`. -/
theorem rate_free_law (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 1 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v +
        Real.sin (Real.pi / (2 * m)) ^ 2 / 2 * (2 * B.auroc w - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hs : Real.sin (Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) = sn n := by rw [sn]; push_cast; rfl
  rw [hs]
  let A' := A.toScore
  let B' := B.toScore
  set p := B.prev w with hp
  have hprev : ∀ v, A'.prev v = B'.prev v := fun v => sum_congr rfl fun g _ => by
    rw [show ∑ s, A'.pos g s = ∑ s, B'.pos g s from hAB g]
  have dA : ∀ v, IsBlend v → A'.drift v = 0 := fun v hv =>
    abs_nonpos_iff.mp (A'.drift_abs hv fun g => (A.toScore_calErr g).le)
  have dB : ∀ v, IsBlend v → B'.drift v = 0 := fun v hv =>
    abs_nonpos_iff.mp (B'.drift_abs hv fun g => (B.toScore_calErr g).le)
  have := B'.nonempty hw
  have hb := mix_nonneg B'.β_nonneg hw.1
  have le1 : ∀ j ≤ n, lvl n j ≤ ∑ s, mix B'.β w s := fun j hj => by
    rw [B'.sum_β hw, ← lvl_top n]; exact lvl_mono n _ _ (by omega) le_rfl
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := B'.x) hb (lvl n)
    (fun j hj => by rw [← lvl_zero n]; exact lvl_mono n _ _ (by omega) (by omega)) le1
  obtain ⟨v, hv, hcard, hr, hrow, hG⟩ := exists_sparse_rows (fun g => ∑ s, B'.pos g s)
    (fun j g => split B'.x (B'.β g) (τ j) (θ j)) (bent τ A'.x A'.β B'.x B'.β)
    (bent_convex _ _ _ _ _) w hw
  have hpv : B'.prev v = p := hr
  have hRv : Reach B'.x (mix B'.β v) τ θ (lvl n) := fun j => by
    rw [← hR j, split_mix, split_mix]; exact hrow j
  have k1 := le_bent (τ := τ) (xA := A'.x) (fA := A'.β) (xB := B'.x) (fB := B'.β) w
  have k2 := bent_le (τ := τ) (xA := A'.x) (fA := A'.β) (xB := B'.x) (fB := B'.β) v fun t =>
    (hRv.cell hθ (mix_nonneg B'.β_nonneg hv.1) (lvl_mono n) (lvl_zero n)
      ((B'.sum_β hv).trans (lvl_top n).symm) t).1
  refine ⟨v, hv, by simpa using hcard, hpv, ?_⟩
  rw [← A.toScore_auroc, ← B.toScore_auroc, ← A.toScore_auroc, ← B.toScore_auroc,
    A'.auroc_energy (p := p) hw (hprev w) h0 h1, B'.auroc_energy (p := p) hw rfl h0 h1,
    A'.auroc_energy hv ((hprev v).trans hpv) h0 h1, B'.auroc_energy hv hpv h0 h1,
    dA w hw, dA v hv, dB w hw, dB v hv]
  have hP : 0 < 2 * (p * (1 - p)) := by have := mul_pos h0 (sub_pos.mpr h1); linarith
  have key : (energy B'.x (mix B'.β w) - energy A'.x (mix A'.β w)) / (2 * (p * (1 - p))) ≤
      (energy B'.x (mix B'.β v) - energy A'.x (mix A'.β v) +
        sn n ^ 2 * energy B'.x (mix B'.β w)) / (2 * (p * (1 - p))) :=
    div_le_div_of_nonneg_right (by linarith) hP.le
  rw [add_div, sub_div, sub_div, mul_div_assoc] at key
  simp only [add_zero]
  rw [show ∀ X : ℝ, sn n ^ 2 / 2 * (2 * (1 / 2 + X) - 1) = sn n ^ 2 * X from fun X => by ring]
  linarith

/-- The same with a plain constant: blends of at most `m + 1` groups lose at most `5 / (4 m²)`. -/
theorem rate_free_bound (A : Model ι S) (B : Model ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 1 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 5 / (4 * (m:ℝ) ^ 2) := by
  obtain ⟨v, hv, h2, h3, h4⟩ := rate_free_law A B hAB w hw h0 h1 m hm
  refine ⟨v, hv, h2, h3, h4.trans ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hs : Real.sin (Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) = sn n := by rw [sn]; push_cast; rfl
  have h5 : B.auroc w ≤ 1 := B.toScore.auroc_le_one hw h0 h1
  have h6 := sn_sq_le n
  have h7 := sq_nonneg (sn n)
  have h8 : 5 / (4 * (((n + 1 : ℕ)) : ℝ) ^ 2) = 5 / 2 / ((n:ℝ) + 1) ^ 2 / 2 := by
    push_cast; field_simp; norm_num
  rw [hs, h8]
  nlinarith

/-- **The law with a calibration error**, on blends of at most `2 m` groups. -/
theorem rate_free_error_law (A : Score ι S) (B : Score ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (εA εB : ℝ) (hA : ∀ g, A.calErr g ≤ εA)
    (hB : ∀ g, B.calErr g ≤ εB) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 2 * m ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v +
        Real.sin (Real.pi / (2 * m)) ^ 2 / 2 * (1 + εB / (B.prev w * (1 - B.prev w))) +
        Real.sin (Real.pi / (2 * m)) * (εA + εB) / (B.prev w * (1 - B.prev w)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hs : Real.sin (Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) = sn n := by rw [sn]; push_cast; rfl
  rw [hs]
  set p := B.prev w with hp
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have := A.nonempty hw
  have := B.nonempty hw
  have ge0 : ∀ j ≤ n, 0 ≤ lvl n j := fun j hj => by
    rw [← lvl_zero n]; exact lvl_mono n _ _ (by omega) (by omega)
  have le1 : ∀ j ≤ n, lvl n j ≤ 1 := fun j hj => by
    rw [← lvl_top n]; exact lvl_mono n _ _ (by omega) le_rfl
  obtain ⟨τA, θA, hθA, cA⟩ := exists_reach (x := A.x) (mix_nonneg A.β_nonneg hw.1) (lvl n) ge0
    (by rw [A.sum_β hw]; exact le1)
  obtain ⟨τB, θB, hθB, cB⟩ := exists_reach (x := B.x) (mix_nonneg B.β_nonneg hw.1) (lvl n) ge0
    (by rw [B.sum_β hw]; exact le1)
  let G : (ι → ℝ) → ℝ := fun v => bent τB A.x A.β B.x B.β v +
    (1 * ∑ g, v g * (∑ s, B.err g s * (mid τB (lvl n) (B.x s) - 1)) +
      (-1) * ∑ g, v g * (∑ s, A.err g s * (mid τA (lvl n) (A.x s) - 1)))
  let R : Fin n ⊕ Fin n → ι → ℝ
    | .inl j => fun g => split A.x (A.β g) (τA j) (θA j)
    | .inr j => fun g => split B.x (B.β g) (τB j) (θB j)
  obtain ⟨v, hv, hcard, hr, hrow, hG⟩ := exists_sparse_rows (fun g => ∑ s, B.pos g s) R G
    ((bent_convex _ _ _ _ _).add ((lin_convex _ 1).add (lin_convex _ (-1)))) w hw
  have hpv : B.prev v = p := hr
  have cA' : Reach A.x (mix A.β v) τA θA (lvl n) := fun j => by
    rw [← cA j, split_mix, split_mix]; exact hrow (.inl j)
  have cB' : Reach B.x (mix B.β v) τB θB (lvl n) := fun j => by
    rw [← cB j, split_mix, split_mix]; exact hrow (.inr j)
  have k1 := le_bent (τ := τB) (xA := A.x) (fA := A.β) (xB := B.x) (fB := B.β) w
  have k2 := bent_le (τ := τB) (xA := A.x) (fA := A.β) (xB := B.x) (fB := B.β) v fun t =>
    (cB'.cell hθB (mix_nonneg B.β_nonneg hv.1) (lvl_mono n) (lvl_zero n)
      ((B.sum_β hv).trans (lvl_top n).symm) t).1
  have d1 := A.drift_close hw hA hθA cA
  have d2 := B.drift_close hw hB hθB cB
  have d3 := A.drift_close hv hA hθA cA'
  have d4 := B.drift_close hv hB hθB cB'
  refine ⟨v, hv, by simp at hcard; omega, hpv, ?_⟩
  have hP : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have hE : energy B.x (mix B.β w) ≤ p * (1 - p) + εB := by
    have a := B.auroc_le_one hw h0 h1
    rw [B.auroc_energy hw rfl h0 h1] at a
    have b := (abs_le.mp (B.drift_abs hw hB)).1
    have c : (energy B.x (mix B.β w) + B.drift w) / (2 * (p * (1 - p))) ≤ 1 / 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at c
    linarith
  have hE' := mul_le_mul_of_nonneg_left hE (sq_nonneg (sn n))
  rw [A.auroc_energy hw (hprev w) h0 h1, B.auroc_energy hw rfl h0 h1,
    A.auroc_energy hv ((hprev v).trans hpv) h0 h1, B.auroc_energy hv hpv h0 h1]
  simp only [G] at hG
  rw [abs_le] at d1 d2 d3 d4
  have key : (energy B.x (mix B.β w) + B.drift w - (energy A.x (mix A.β w) + A.drift w)) /
      (2 * (p * (1 - p))) ≤ (energy B.x (mix B.β v) + B.drift v -
        (energy A.x (mix A.β v) + A.drift v) +
        (sn n ^ 2 * (p * (1 - p) + εB) + 2 * (sn n * (εA + εB)))) / (2 * (p * (1 - p))) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have e : (sn n ^ 2 * (p * (1 - p) + εB) + 2 * (sn n * (εA + εB))) / (2 * (p * (1 - p))) =
      sn n ^ 2 / 2 * (1 + εB / (p * (1 - p))) + sn n * (εA + εB) / (p * (1 - p)) := by
    field_simp
  rw [add_div, e, sub_div, sub_div] at key
  linarith

/-- Any scores: blends of at most `2 m` groups lose at most `2 / m`. -/
theorem rough_law' (A : Score ι S) (B : Score ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 2 * m ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 2 / m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have hn0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  set p := B.prev w with hp
  set u : ℝ := (1 - p) / ((n:ℝ) + 1) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hn0.le
  have hnu : ((n:ℝ) + 1) * u = 1 - p := by rw [hu]; field_simp
  let Q : ℕ → ℝ := fun i => i * u
  have hQ : ∀ i j, i ≤ j → j ≤ n + 1 → Q i ≤ Q j := fun i j hij _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hu0
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hQ1 : Q (n + 1) = 1 - p := by simp only [Q]; push_cast; exact hnu
  have ge0 : ∀ j ≤ n, 0 ≤ Q j := fun j hj => hQ0 ▸ hQ _ _ (by omega) (by omega)
  have le1 : ∀ j ≤ n, Q j ≤ 1 - p := fun j hj => hQ1 ▸ hQ _ _ (by omega) le_rfl
  have hgap : ∀ i ≤ n, Q (i + 1) - Q i ≤ u := fun i _ => by
    simp only [Q]; push_cast; linarith
  have := A.nonempty hw
  have := B.nonempty hw
  obtain ⟨τA, θA, hθA, cA⟩ := exists_reach (x := A.x) (mix_nonneg A.neg_nonneg hw.1) Q ge0
    (by rw [A.sum_neg hw, hprev]; exact le1)
  obtain ⟨τB, θB, hθB, cB⟩ := exists_reach (x := B.x) (mix_nonneg B.neg_nonneg hw.1) Q ge0
    (by rw [B.sum_neg hw]; exact le1)
  let G : (ι → ℝ) → ℝ := fun v => 1 * ∑ g, v g * (∑ s, B.pos g s * mid τB Q (B.x s)) +
    (-1) * ∑ g, v g * (∑ s, A.pos g s * mid τA Q (A.x s))
  let R : Fin n ⊕ Fin n → ι → ℝ
    | .inl j => fun g => split A.x (A.neg g) (τA j) (θA j)
    | .inr j => fun g => split B.x (B.neg g) (τB j) (θB j)
  obtain ⟨v, hv, hcard, hr, hrow, hG⟩ := exists_sparse_rows (fun g => ∑ s, B.pos g s) R G
    ((lin_convex _ 1).add (lin_convex _ (-1))) w hw
  have hpv : B.prev v = p := hr
  have cA' : Reach A.x (mix A.neg v) τA θA Q := fun j => by
    rw [← cA j, split_mix, split_mix]; exact hrow (.inl j)
  have cB' : Reach B.x (mix B.neg v) τB θB Q := fun j => by
    rw [← cB j, split_mix, split_mix]; exact hrow (.inr j)
  have estA : ∀ z, IsBlend z → A.prev z = p → Reach A.x (mix A.neg z) τA θA Q →
      |2 * (∑ s, mix A.pos z s * beats A.x (mix A.neg z) (A.x s)) -
        ∑ g, z g * (∑ s, A.pos g s * mid τA Q (A.x s))| ≤ p * u := fun z hz hzp hc => by
    have h2 := hc.test hθA (mix_nonneg A.neg_nonneg hz.1) hQ hQ0
      (by rw [A.sum_neg hz, hzp, hQ1]) hgap hu0 (mix A.pos z) (E := p) (le_of_eq (by
        rw [← hzp, ← A.sum_pos z]
        exact sum_congr rfl fun s _ => abs_of_nonneg (mix_nonneg A.pos_nonneg hz.1 s)))
    rw [sum_mix A.pos (fun s => mid τA Q (A.x s))] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by rw [beats_eq]; ring
  have estB : ∀ z, IsBlend z → B.prev z = p → Reach B.x (mix B.neg z) τB θB Q →
      |2 * (∑ s, mix B.pos z s * beats B.x (mix B.neg z) (B.x s)) -
        ∑ g, z g * (∑ s, B.pos g s * mid τB Q (B.x s))| ≤ p * u := fun z hz hzp hc => by
    have h2 := hc.test hθB (mix_nonneg B.neg_nonneg hz.1) hQ hQ0
      (by rw [B.sum_neg hz, hzp, hQ1]) hgap hu0 (mix B.pos z) (E := p) (le_of_eq (by
        rw [← hzp, ← B.sum_pos z]
        exact sum_congr rfl fun s _ => abs_of_nonneg (mix_nonneg B.pos_nonneg hz.1 s)))
    rw [sum_mix B.pos (fun s => mid τB Q (B.x s))] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by rw [beats_eq]; ring
  have k1 := estA w hw (hprev w) cA
  have k2 := estB w hw rfl cB
  have k3 := estA v hv ((hprev v).trans hpv) cA'
  have k4 := estB v hv hpv cB'
  refine ⟨v, hv, by simp at hcard; omega, hpv, ?_⟩
  have hP : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have e2 : (2:ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (p * u) / (p * (1 - p)) := by
    have h4 : (1 - p) ≠ 0 := by linarith
    have h5 : p ≠ 0 := h0.ne'
    rw [hu]; push_cast; field_simp
  rw [A.num_beats, B.num_beats, A.num_beats, B.num_beats, hprev, hprev, hpv, e2, ← sub_div,
    ← sub_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hP.le
  simp only [G] at hG
  rw [abs_le] at k1 k2 k3 k4
  linarith

/-- **The AUROC law, upper bound.** If both calibration errors are at most `ε` in every group,
blends of at most `2 m` groups lose at most
`5 / (4 m²) + 4 min (1, ε / (p (1 - p))) / m`. The constants are absolute. -/
theorem auroc_law_upper (A : Score ι S) (B : Score ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (ε : ℝ) (hA : ∀ g, A.calErr g ≤ ε)
    (hB : ∀ g, B.calErr g ≤ ε) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 2 * m ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 5 / (4 * (m:ℝ) ^ 2) +
        4 * min 1 (ε / (B.prev w * (1 - B.prev w))) / m := by
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (by linarith)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hε : 0 ≤ ε := (abs_nonneg _).trans (B.drift_abs hw hB)
  rcases le_total 1 (ε / (B.prev w * (1 - B.prev w))) with h | h
  · obtain ⟨v, hv, h2, h3, h4⟩ := rough_law' A B hAB w hw h0 h1 m hm
    refine ⟨v, hv, h2, h3, ?_⟩
    rw [min_eq_left h]
    have a : 0 ≤ 5 / (4 * (m:ℝ) ^ 2) := by positivity
    have b : (2:ℝ) / m ≤ 4 * 1 / m := div_le_div_of_nonneg_right (by norm_num) hm0.le
    linarith
  · obtain ⟨v, hv, h2, h3, h4⟩ := rate_free_error_law A B hAB ε ε hA hB w hw h0 h1 m hm
    refine ⟨v, hv, h2, h3, ?_⟩
    rw [min_eq_right h]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hs : Real.sin (Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) = sn n := by rw [sn]; push_cast; rfl
    rw [hs] at h4
    set r := ε / (B.prev w * (1 - B.prev w)) with hr
    have hr0 : 0 ≤ r := div_nonneg hε hP.le
    have a1 := sn_sq_le n
    have a2 := sn_nonneg n
    have a3 := sn_le_one n
    have a4 : sn n ≤ 8 / 5 / ((n:ℝ) + 1) := (sn_le n).trans
      (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity))
    have e1 : 5 / (4 * (((n + 1 : ℕ)) : ℝ) ^ 2) = 5 / 2 / ((n:ℝ) + 1) ^ 2 / 2 := by
      push_cast; field_simp; norm_num
    have e2 : sn n * (ε + ε) / (B.prev w * (1 - B.prev w)) = 2 * (sn n * r) := by rw [hr]; ring
    have e3 : 4 * r / ((n + 1 : ℕ) : ℝ) = 5 / 2 * (8 / 5 / ((n:ℝ) + 1) * r) := by
      push_cast; ring
    rw [e2] at h4
    rw [e1, e3]
    have b1 : sn n ^ 2 * r ≤ sn n * r := mul_le_mul_of_nonneg_right (by nlinarith) hr0
    have b2 := mul_le_mul_of_nonneg_right a4 hr0
    linarith

end upper

/-! ### The lower bound at every outcome rate -/

section lower
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- Multiply a calibrated score by `r` and remove a share `1 - r` of the positives. -/
def Model.thin (M : Model ι S) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Model ι S where
  x s := r * M.x s
  pos g s := r * M.pos g s
  neg g s := M.neg g s + (1 - r) * M.pos g s
  x_nonneg s := mul_nonneg h0 (M.x_nonneg s)
  x_le_one s := (mul_le_of_le_one_right h0 (M.x_le_one s)).trans h1
  pos_nonneg g s := mul_nonneg h0 (M.pos_nonneg g s)
  neg_nonneg g s := add_nonneg (M.neg_nonneg g s) (mul_nonneg (by linarith) (M.pos_nonneg g s))
  mass g := (sum_congr rfl fun s _ => by ring).trans (M.mass g)
  calibrated g s := by
    have := M.calibrated g s
    linear_combination r * this

/-- Thinning keeps the comparison of two scores, up to a positive factor. -/
lemma Model.thin_auroc (M : Model ι S) {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 2)
    (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) {w : ι → ℝ} (hw : IsBlend w) :
    (M.thin (2 * p) (by linarith) (by linarith)).auroc w =
      1 / 2 + (M.auroc w - 1 / 2) / (2 * (1 - p)) := by
  set N := M.thin (2 * p) (by linarith) (by linarith) with hN
  have e1 : M.prev w = 1 / 2 := by simp only [Model.prev, hM, ← sum_mul, hw.2, one_mul]
  have e2 : N.prev w = p := by
    have : ∀ g, ∑ s, N.pos g s = p := fun g => by
      show ∑ s, 2 * p * M.pos g s = p
      rw [← mul_sum, hM]; ring
    simp only [Model.prev, this, ← sum_mul, hw.2, one_mul]
  have e3 : N.gini w = 2 * p * M.gini w := by
    have hβ : ∀ s, N.βw w s = M.βw w s := fun s => sum_congr rfl fun g _ => by
      show w g * (2 * p * M.pos g s + (M.neg g s + (1 - 2 * p) * M.pos g s)) =
        w g * (M.pos g s + M.neg g s)
      ring
    simp only [Model.gini, hβ, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    show |2 * p * M.x s - 2 * p * M.x t| * _ * _ = _
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * p)]
    ring
  rw [N.auroc_gini hw (by rw [e2]; exact h0) (by rw [e2]; linarith),
    M.auroc_gini hw (by rw [e1]; norm_num) (by rw [e1]; norm_num), e1, e2, e3]
  have h3 : (1 - p) ≠ 0 := by linarith
  field_simp
  ring

/-- **An invisible reversal at every outcome rate.** For `p ≤ 1/2` there are `2 k` groups with
outcome rate `p` and two calibrated scores, such that `B` does not win on a blend of at most `k`
groups and wins by `1 / (1024 (1 - p) k²)` on some blend. -/
theorem invisible_reversal_rate (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1 / 2) :
    ∃ (A : Model (Fin (2 * k)) ((Fin (2 * k) × Bool) ⊕ (Fin (2 * k) ⊕ Unit)))
      (B : Model (Fin (2 * k)) (Fin (2 * k) ⊕ (Fin (2 * k) ⊕ Bool))),
      (∀ g, ∑ s, A.pos g s = p) ∧ (∀ g, ∑ s, B.pos g s = p) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ B.auroc w - A.auroc w = 1 / (1024 * (1 - p) * (k : ℝ) ^ 2) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨A, B, a1, a2, a3, w, hw, a4⟩ := invisible_reversal k hk
  have hq : 0 < 2 * (1 - p) := by linarith
  refine ⟨A.thin (2 * p) (by linarith) (by linarith), B.thin (2 * p) (by linarith) (by linarith),
    fun g => ?_, fun g => ?_, fun v hv hc => ?_, w, hw, ?_⟩
  · show ∑ s, 2 * p * A.pos g s = p
    rw [← mul_sum, a1]; ring
  · show ∑ s, 2 * p * B.pos g s = p
    rw [← mul_sum, a2]; ring
  · rw [A.thin_auroc h0 h1 a1 hv, B.thin_auroc h0 h1 a2 hv]
    have := div_le_div_of_nonneg_right (sub_le_sub_right (a3 v hv hc) (1 / 2)) hq.le
    linarith
  · rw [A.thin_auroc h0 h1 a1 hw, B.thin_auroc h0 h1 a2 hw]
    have : 1 / 2 + (B.auroc w - 1 / 2) / (2 * (1 - p)) - (1 / 2 + (A.auroc w - 1 / 2) / (2 * (1 - p))) =
        (B.auroc w - A.auroc w) / (2 * (1 - p)) := by ring
    rw [this, a4]
    have h3 : (1 - p) ≠ 0 := by linarith
    field_simp; norm_num

/-- **The AUROC law, lower bound.** For every outcome rate `p ≤ 1/2` and every `ε ∈ [0, 1]` there
are `2 k` groups with rate `p` and two scores with calibration error at most `ε` in every group,
such that `B` does not win on a blend of at most `k` groups and wins by at least
`1 / (2048 k²) + min (1, ε / (2 p)) / (8 k)` on some blend. -/
theorem auroc_law_lower (k : ℕ) (hk : 1 ≤ k) (p ε : ℝ) (h0 : 0 < p) (h1 : p ≤ 1 / 2)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (A : Score (Fin (2 * k)) S)
      (B : Score (Fin (2 * k)) T),
      (∀ g, ∑ s, A.pos g s = p) ∧ (∀ g, ∑ s, B.pos g s = p) ∧
      (∀ g, A.calErr g ≤ ε) ∧ (∀ g, B.calErr g ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ 1 / (2048 * (k:ℝ) ^ 2) + min 1 (ε / (2 * p)) / (8 * k) ≤
        B.auroc w - A.auroc w := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set α := min 1 (ε / (2 * p)) with hα
  have ha0 : 0 ≤ α := le_min zero_le_one (by positivity)
  have half1 : α / (4 * k) = α / (8 * k) + α / (8 * k) := by ring
  have half2 : 1 / (1024 * (k:ℝ) ^ 2) = 1 / (2048 * (k:ℝ) ^ 2) + 1 / (2048 * (k:ℝ) ^ 2) := by
    field_simp; norm_num
  rcases le_total (α / (4 * k)) (1 / (1024 * (k:ℝ) ^ 2)) with h | h
  · obtain ⟨A, B, a1, a2, a3, w, hw, a4⟩ := invisible_reversal_rate k hk p h0 h1
    refine ⟨_, _, inferInstance, inferInstance, A.toScore, B.toScore, a1, a2,
      fun g => by rw [A.toScore_calErr]; exact hε, fun g => by rw [B.toScore_calErr]; exact hε,
      a3, w, hw, ?_⟩
    rw [A.toScore_auroc, B.toScore_auroc, a4]
    have : 1 / (1024 * (k:ℝ) ^ 2) ≤ 1 / (1024 * (1 - p) * (k:ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (mul_pos (by linarith) (by positivity)) ?_
      nlinarith [mul_pos h0 (pow_pos hk0 2)]
    linarith
  · have hα0 : 0 < α := by
      have : 0 < α / (4 * k) := lt_of_lt_of_le (by positivity) h
      by_contra hc
      rw [le_antisymm (not_lt.mp hc) ha0, zero_div] at this
      exact lt_irrefl _ this
    have hε0 : 0 < ε := by
      have : 0 < ε / (2 * p) := lt_of_lt_of_le hα0 (min_le_right _ _)
      by_contra hc
      rw [le_antisymm (not_lt.mp hc) hε, zero_div] at this
      exact lt_irrefl _ this
    obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := calibration_error_reversal k hk p ε h0 (by linarith)
      hε0 hε1
    rw [← hα] at a5
    refine ⟨_, _, inferInstance, inferInstance, A, B, a1, a2, a3, a4, fun v hv hc => ?_,
      fun _ => 1 / ((2 * k : ℕ) : ℝ), ?_⟩
    · have k1 := one_le_card_mul_sq v hv
      have k2 : ((supp v).card : ℝ) ≤ k := by exact_mod_cast hc
      have k3 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      have k4 : 1 ≤ (k : ℝ) * ∑ i, v i ^ 2 := k1.trans (mul_le_mul_of_nonneg_right k2 k3)
      have k5 : 1 / (k : ℝ) ≤ ∑ i, v i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
      have := mul_nonneg (by linarith : 0 ≤ α / 2) (sub_nonneg.mpr k5)
      have := a5 v hv
      linarith
    · have hw : IsBlend (fun _ : Fin (2 * k) => 1 / ((2 * k : ℕ) : ℝ)) :=
        ⟨fun _ => by positivity, by simp; field_simp⟩
      refine ⟨hw, ?_⟩
      have e : ∑ _i : Fin (2 * k), (1 / ((2 * k : ℕ) : ℝ)) ^ 2 = 1 / (2 * (k:ℝ)) := by
        simp; field_simp
      rw [a5 _ hw, e]
      have h8 : α / 2 * (1 / (k:ℝ) - 1 / (2 * k)) = α / (4 * k) := by field_simp; norm_num
      rw [h8]
      linarith

end lower

end BlendAudit
