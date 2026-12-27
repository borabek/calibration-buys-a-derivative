import BlendAudit.PowerCellwise
import BlendAudit.SharpUpper

/-!
# Hidden wins with calibration error, upper bound

A field `Φ` on `ℝ ^ d` gives a concordance: the mean of `⟨Y - Y', Φ (X - X')⟩` over two people of a blend. The field is odd, and on small cubes of side `ℓ` it is close to polynomials up to
`C ℓ ^ a`, with a decay away from the origin. If the calibration error of both forecasts is at most `ε` in every group, a win on some blend is at most the best win on blends of at most `k`
groups, plus a constant times `k ^ (-(1 + (a + 1) / d)) + ε k ^ (-(1 + a / d))`. The sparse blend keeps the moments of the forecasts on cells that fit the law of the forecasts in the full blend.
-/

open Finset

namespace BlendAudit

variable {d : ℕ} {Φ : (Fin d → ℝ) → Fin d → ℝ}

/-- The kernel of a field. -/
def fieldKer (Φ : (Fin d → ℝ) → Fin d → ℝ) (z : Fin d → ℝ) : ℝ := z ⬝ᵥ Φ z

/-- The conditions on a field of order `a`. -/
structure IsField (Φ : (Fin d → ℝ) → Fin d → ℝ) (a : ℝ) (D : ℕ) (C : ℝ) : Prop where
  odd : ∀ z, Φ (-z) = -Φ z
  bdd : ∀ z, ‖z‖ ≤ 1 → ∀ i, |Φ z i| ≤ C
  cells : ∀ i, Cellwise (fun z => Φ z i) a (2 * d + 1) D C

section conc
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- The mean kernel of two independent draws from the blend `v` of the laws `β g`. -/
def fieldSpread (Φ : (Fin d → ℝ) → Fin d → ℝ) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) : ℝ := ∑ s, ∑ t, (∑ g, v g * β g s) * (∑ g, v g * β g t) * fieldKer Φ (x s - x t)

/-- The concordance of forecasts `x` with outcomes, where the people of group `g` with forecast `x s` have mean outcome `y g s`. -/
def fieldConc (Φ : (Fin d → ℝ) → Fin d → ℝ) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (y : ι → S → Fin d → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ g, ∑ h, v g * β g s * (v h * β h t) * ((y g s - y h t) ⬝ᵥ Φ (x s - x t))

lemma fieldConc_calibrated (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) : fieldConc Φ x β (fun _ s => x s) v = fieldSpread Φ x β v := by
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [fieldKer, ← sum_mul, ← mul_sum]

end conc

lemma fieldKer_neg (odd : ∀ z, Φ (-z) = -Φ z) (z : Fin d → ℝ) : fieldKer Φ (-z) = fieldKer Φ z := by simp [fieldKer, odd]

lemma fieldKer_zero : fieldKer Φ 0 = 0 := by simp [fieldKer]

/-- The kernel is one order smoother than the field, and loses one power of the decay. -/
lemma ker_cells (hd : 1 ≤ d) {a C : ℝ} {D : ℕ} (C0 : 0 ≤ C) (h : ∀ i, Cellwise (fun z => Φ z i) a (2 * d + 1) D C) : Cellwise (fieldKer Φ) (a + 1) (2 * d) (D + 1) (d * C) := fun X c l hX hc l0 l1 => by
  choose P dP hP using fun i => h i X c l hX hc l0 l1
  refine ⟨∑ i, (MvPolynomial.C (X i) - MvPolynomial.X i) * P i, MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_, fun y hy hl => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have : (MvPolynomial.C (X i) - MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    have := dP i; omega
  · set r := 1 + ‖X - c‖ / l with hr
    have r0 : 0 < r := by have : 0 ≤ ‖X - c‖ / l := by positivity
                          linarith
    have n : ∀ i, |X i - y i| ≤ l * r := fun i => by
      have e : l * r = ‖X - c‖ + l := by rw [hr]; field_simp; ring
      calc |X i - y i| ≤ ‖X - y‖ := by have := norm_le_pi_norm (X - y) i; rwa [Pi.sub_apply, Real.norm_eq_abs] at this
        _ = ‖(X - c) - (y - c)‖ := by congr 1; abel
        _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (by linarith)
    simp only [fieldKer, dotProduct, map_sum, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.sub_apply]
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _i : Fin d, l * r * (C * l ^ a / r ^ (2 * d + 1)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [← mul_sub, abs_mul]; exact mul_le_mul (n i) (hP i y hy hl) (abs_nonneg _) (by positivity))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_add_one l0.ne']; field_simp; ring

section expand
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- The concordance is the spread plus twice the interaction of errors and slopes. -/
lemma conc_errors (odd : ∀ z, Φ (-z) = -Φ z) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (y : ι → S → Fin d → ℝ) (v : ι → ℝ) :
    fieldConc Φ x β y v = fieldSpread Φ x β v + 2 * ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * ∑ h, v h * β h t := by
  let E : S → S → ℝ := fun s t => ∑ g, ∑ h, v g * β g s * (v h * β h t) * ∑ i, (y g s - x s) i * Φ (x s - x t) i
  have split : fieldConc Φ x β y v = fieldConc Φ x β (fun _ s => x s) v + (∑ s, ∑ t, E s t + ∑ s, ∑ t, E t s) := by
    simp only [fieldConc, E]
    rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_
    have sw : ∑ g, ∑ h, v g * β g t * (v h * β h s) * ∑ i, (y g t - x t) i * Φ (x t - x s) i = ∑ g, ∑ h, v h * β h t * (v g * β g s) * ∑ i, (y h t - x t) i * Φ (x t - x s) i := sum_comm
    rw [sw]; simp only [← sum_add_distrib]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    have a : (y g s - y h t) ⬝ᵥ Φ (x s - x t) = (x s - x t) ⬝ᵥ Φ (x s - x t) +
        ((∑ i, (y g s - x s) i * Φ (x s - x t) i) + ∑ i, (y h t - x t) i * Φ (x t - x s) i) := by
      have n : ∀ i, Φ (x t - x s) i = -Φ (x s - x t) i := fun i => by rw [← neg_sub, odd]; rfl
      simp only [n, dotProduct, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]; ring
    rw [a]; ring
  have same : ∑ s, ∑ t, E t s = ∑ s, ∑ t, E s t := sum_comm
  have e : ∑ s, ∑ t, E s t = ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * ∑ h, v h * β h t := by
    calc _ = ∑ s, ∑ g, v g * (β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * ∑ h, v h * β h t) := by
          refine sum_congr rfl fun s _ => ?_
          simp only [E]; rw [sum_comm]
          refine sum_congr rfl fun g _ => ?_
          simp only [mul_sum]
          rw [sum_comm]
          calc _ = ∑ h, ∑ i, ∑ t, v g * β g s * (v h * β h t) * ((y g s - x s) i * Φ (x s - x t) i) := sum_congr rfl fun h _ => sum_comm
            _ = ∑ i, ∑ h, ∑ t, v g * β g s * (v h * β h t) * ((y g s - x s) i * Φ (x s - x t) i) := sum_comm
            _ = ∑ i, ∑ t, ∑ h, v g * β g s * (v h * β h t) * ((y g s - x s) i * Φ (x s - x t) i) := sum_congr rfl fun i _ => sum_comm
            _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun t _ => sum_congr rfl fun h _ => by ring
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  rw [split, fieldConc_calibrated, same, e]; ring

/-- The rate at which group `g` counts near the blend `w`. -/
noncomputable def concRate (Φ : (Fin d → ℝ) → Fin d → ℝ) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (y : ι → S → Fin d → ℝ) (w : ι → ℝ) (g : ι) : ℝ :=
  2 * ∑ s, β g s * ((∑ t, fieldKer Φ (x s - x t) * ∑ h, w h * β h t) + ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * ∑ h, w h * β h t)

/-- **The concordance near a blend.** -/
lemma conc_near (odd : ∀ z, Φ (-z) = -Φ z) (x : S → Fin d → ℝ) (β : ι → S → ℝ) (y : ι → S → Fin d → ℝ) (v w : ι → ℝ) :
    fieldConc Φ x β y v = ∑ g, v g * concRate Φ x β y w g - fieldSpread Φ x β w +
      ((∑ s, (∑ g, v g * β g s - ∑ g, w g * β g s) * ∑ t, fieldKer Φ (x s - x t) * (∑ g, v g * β g t - ∑ g, w g * β g t)) +
        2 * ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * (∑ h, v h * β h t - ∑ h, w h * β h t)) := by
  rw [conc_errors odd]
  set b : S → ℝ := fun s => ∑ g, v g * β g s with hb
  set M : S → ℝ := fun s => ∑ g, w g * β g s with hM
  have r : ∑ g, v g * concRate Φ x β y w g = 2 * ∑ s, b s * (∑ t, fieldKer Φ (x s - x t) * M t) + 2 * ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * M t := by
    have a : ∑ s, b s * (∑ t, fieldKer Φ (x s - x t) * M t) = ∑ g, v g * ∑ s, β g s * ∑ t, fieldKer Φ (x s - x t) * M t := by
      simp only [hb, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
    rw [a, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    simp only [concRate, mul_add, sum_add_distrib, hM]; ring
  have sp : fieldSpread Φ x β v = 2 * ∑ s, b s * (∑ t, fieldKer Φ (x s - x t) * M t) - fieldSpread Φ x β w + ∑ s, (b s - M s) * ∑ t, fieldKer Φ (x s - x t) * (b t - M t) := by
    have f1 : fieldSpread Φ x β v = ∑ s, ∑ t, b s * b t * fieldKer Φ (x s - x t) := rfl
    have f2 : fieldSpread Φ x β w = ∑ s, ∑ t, M s * M t * fieldKer Φ (x s - x t) := rfl
    have f3 : ∑ s, b s * (∑ t, fieldKer Φ (x s - x t) * M t) = ∑ s, ∑ t, b s * M t * fieldKer Φ (x s - x t) := by
      simp only [mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    have f4 : ∑ s, ∑ t, M s * b t * fieldKer Φ (x s - x t) = ∑ s, ∑ t, b s * M t * fieldKer Φ (x s - x t) := by
      rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [← neg_sub (x t), fieldKer_neg odd]; ring
    have f5 : ∑ s, (b s - M s) * ∑ t, fieldKer Φ (x s - x t) * (b t - M t) = fieldSpread Φ x β v - ∑ s, ∑ t, b s * M t * fieldKer Φ (x s - x t) - ∑ s, ∑ t, M s * b t * fieldKer Φ (x s - x t) + fieldSpread Φ x β w := by
      rw [f1, f2]; simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    rw [f5, f3, f4]; ring
  have er : ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * b t = ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * M t +
      ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * (b t - M t) := by
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun g _ => congrArg _ (sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun t _ => by ring)))
  have k1 : ∀ s, ∑ g, v g * β g s = b s := fun _ => rfl
  have k2 : ∀ s, ∑ g, w g * β g s = M s := fun _ => rfl
  simp only [k1, k2]
  rw [sp, r, er]; ring

/-- The rest is small if the two convolutions are small. -/
lemma conc_rest (x : S → Fin d → ℝ) {β : ι → S → ℝ} (β0 : ∀ g s, 0 ≤ β g s) (mass : ∀ g, ∑ s, β g s = 1) (y : ι → S → Fin d → ℝ) {ε : ℝ} (err : ∀ g, ∑ s, β g s * euclid (y g s - x s) ≤ ε)
    {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w) {η ζ : ℝ} (η0 : 0 ≤ η) (ζ0 : 0 ≤ ζ) (h1 : ∀ s, |∑ t, fieldKer Φ (x s - x t) * (∑ g, v g * β g t - ∑ g, w g * β g t)| ≤ η)
    (h2 : ∀ i s, |∑ t, Φ (x s - x t) i * (∑ g, v g * β g t - ∑ g, w g * β g t)| ≤ ζ) :
    |(∑ s, (∑ g, v g * β g s - ∑ g, w g * β g s) * ∑ t, fieldKer Φ (x s - x t) * (∑ g, v g * β g t - ∑ g, w g * β g t)) +
        2 * ∑ g, v g * ∑ s, β g s * ∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * (∑ h, v h * β h t - ∑ h, w h * β h t)| ≤ 2 * η + 2 * (d * (ε * ζ)) := by
  have one : ∀ u, IsBlend u → ∑ s, ∑ g, u g * β g s = 1 := fun u hu => by rw [sum_comm]; simp only [← mul_sum, mass, mul_one, hu.2]
  have pos : ∀ u, IsBlend u → ∀ s, 0 ≤ ∑ g, u g * β g s := fun u hu s => sum_nonneg fun g _ => mul_nonneg (hu.1 g) (β0 g s)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ s, (∑ g, v g * β g s + ∑ g, w g * β g s) * η := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
          rw [abs_mul]; have a := pos v hv s; have b := pos w hw s
          refine mul_le_mul ?_ (h1 s) (abs_nonneg _) (by linarith)
          rw [abs_le]; constructor <;> linarith)
      _ = _ := by rw [← sum_mul, sum_add_distrib, one v hv, one w hw]; ring
  · rw [abs_mul, abs_two]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have inner : ∀ g s, |∑ i, (y g s - x s) i * ∑ t, Φ (x s - x t) i * (∑ h, v h * β h t - ∑ h, w h * β h t)| ≤ d * (euclid (y g s - x s) * ζ) := fun g s => by
      calc _ ≤ ∑ _i : Fin d, euclid (y g s - x s) * ζ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm (y g s - x s) i).trans (sup_le_euclid _)) (h2 i s) (abs_nonneg _) (euclid_nonneg _))
        _ = _ := by simp
    calc _ ≤ ∑ g, v g * ∑ s, β g s * (d * (euclid (y g s - x s) * ζ)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => by
          rw [abs_mul, abs_of_nonneg (hv.1 g)]; refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)) (hv.1 g)
          rw [abs_mul, abs_of_nonneg (β0 g s)]; exact mul_le_mul_of_nonneg_left (inner g s) (β0 g s))
      _ = ∑ g, v g * (d * ((∑ s, β g s * euclid (y g s - x s)) * ζ)) := by
          refine sum_congr rfl fun g _ => congrArg _ ?_
          rw [sum_mul, mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ ≤ ∑ g, v g * (d * (ε * ζ)) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by have := err g; gcongr) (hv.1 g)
      _ = _ := by rw [← sum_mul, hv.2, one_mul]

end expand

/-- Both convolutions of one forecast, on few rows. -/
lemma both_rows (hd : 1 ≤ d) {a : ℝ} (a0 : 0 < a) (D : ℕ) : ∃ (B : ℕ) (K : ℝ), 0 < K ∧ ∀ (Φ : (Fin d → ℝ) → Fin d → ℝ) (C : ℝ), 0 ≤ C → IsField Φ a D C → ∀ (S : Type) [Fintype S] (x : S → Fin d → ℝ) (M : S → ℝ),
    (∀ s, InCube (x s)) → (∀ s, 0 ≤ M s) → ∑ s, M s ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∃ (J : Type) (_ : Fintype J) (R : J → S → ℝ), Fintype.card J ≤ B * m ∧ ∀ b : S → ℝ, (∀ s, 0 ≤ b s) →
      (∀ j, ∑ s, R j s * b s = ∑ s, R j s * M s) → (∀ X, InCube X → |∑ s, fieldKer Φ (X - x s) * (b s - M s)| ≤ K * C * (m:ℝ) ^ (-(1 + (a + 1) / d))) ∧
      ∀ i X, InCube X → |∑ s, Φ (X - x s) i * (b s - M s)| ≤ K * C * (m:ℝ) ^ (-(1 + a / d)) := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨B₁, K₁, k1, H1⟩ := moment_rows hd (a := a + 1) (by linarith) (D + 1)
  obtain ⟨B₂, K₂, k2, H2⟩ := moment_rows hd a0 D
  refine ⟨B₁ + B₂, K₁ * d + K₂, by positivity, fun Φ C C0 hΦ S _ x M cube M0 M1 m hm => ?_⟩
  obtain ⟨J₁, i1, R₁, n1, r1⟩ := H1 S x M cube M0 M1 m hm
  obtain ⟨J₂, i2, R₂, n2, r2⟩ := H2 S x M cube M0 M1 m hm
  refine ⟨J₁ ⊕ J₂, inferInstance, Sum.elim R₁ R₂, by rw [Fintype.card_sum, add_mul]; omega, fun b b0 rows => ⟨fun X hX => ?_, fun i X hX => ?_⟩⟩
  · have := r1 b b0 (fun j => rows (.inl j)) (fieldKer Φ) (d * C) (by positivity) (ker_cells hd C0 hΦ.cells) X hX
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ K₁ * d * C := by positivity
    have : 0 ≤ K₂ * C := by positivity
    linarith
  · have := r2 b b0 (fun j => rows (.inr j)) (fun z => Φ z i) C C0 ((hΦ.cells i).mono (by omega) le_rfl le_rfl C0) X hX
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ K₁ * d * C := by positivity
    have : 0 ≤ K₂ * C := by positivity
    linarith

/-- **Hidden wins with calibration error, upper bound.** The forecasts `x` and `y` lie in the unit cube, the group laws are `β` and `α`, the mean outcomes are `u` and `o`, and the mean
distance of forecast and outcome is at most `ε` in every group. The constant depends on the field only by its order, its degree and its constant. -/
theorem field_error_upper (hd : 1 ≤ d) {a C : ℝ} (a0 : 0 < a) (C0 : 0 < C) (D : ℕ) : ∃ c, 0 < c ∧ ∀ Φ : (Fin d → ℝ) → Fin d → ℝ, IsField Φ a D C →
    ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (x : S → Fin d → ℝ) (y : T → Fin d → ℝ), (∀ s, InCube (x s)) → (∀ t, InCube (y t)) →
    ∀ (β : ι → S → ℝ) (α : ι → T → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g t, 0 ≤ α g t) → (∀ g, ∑ s, β g s = 1) → (∀ g, ∑ t, α g t = 1) →
    ∀ (u : ι → S → Fin d → ℝ) (o : ι → T → Fin d → ℝ) (ε : ℝ), (∀ g, ∑ s, β g s * euclid (u g s - x s) ≤ ε) → (∀ g, ∑ t, α g t * euclid (o g t - y t) ≤ ε) →
    ∀ (k : ℕ) (E : ℝ), 1 ≤ k → (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β u v - fieldConc Φ y α o v ≤ E) →
    ∀ w, IsBlend w → fieldConc Φ x β u w - fieldConc Φ y α o w ≤ E + c * ((k:ℝ) ^ (-(1 + (a + 1) / d)) + ε * (k:ℝ) ^ (-(1 + a / d))) := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨B, K₀, K0', H⟩ := both_rows hd a0 D
  set K := K₀ * C with hK
  have K0 : 0 < K := by positivity
  set L : ℕ := 2 * B + 1 with hL
  have L0 : (0:ℝ) < L := by positivity
  set P := (1 + (a + 1) / d) with hP
  set Q := (1 + a / d) with hQ
  have P0 : 0 < P := by positivity
  have Q0 : 0 < Q := by positivity
  have QP : Q ≤ P := by rw [hP, hQ]; gcongr; linarith
  set Z := 2 * (d * C) + 2 * C + K with hZ
  have Z0 : 0 < Z := by positivity
  set W := Z * (2 * L) ^ P with hW
  have W0 : 0 < W := by positivity
  refine ⟨4 * W + 4 * d * W, by positivity, fun Φ hΦ ι S T _ _ _ x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hD w hw => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have odd := hΦ.odd
  have ε0 : 0 ≤ ε := by
    obtain ⟨g⟩ : Nonempty ι := by by_contra e; rw [not_nonempty_iff] at e; have := hw.2; simp at this
    exact (sum_nonneg fun s _ => mul_nonneg (β0 g s) (euclid_nonneg _)).trans (eβ g)
  have mb : ∀ v, IsBlend v → (∀ s, 0 ≤ ∑ g, v g * β g s) ∧ ∑ s, ∑ g, v g * β g s = 1 := fun v hv => ⟨fun s => sum_nonneg fun g _ => mul_nonneg (hv.1 g) (β0 g s), by
    rw [sum_comm]; simp only [← mul_sum, mβ, mul_one, hv.2]⟩
  have ma : ∀ v, IsBlend v → (∀ s, 0 ≤ ∑ g, v g * α g s) ∧ ∑ s, ∑ g, v g * α g s = 1 := fun v hv => ⟨fun s => sum_nonneg fun g _ => mul_nonneg (hv.1 g) (α0 g s), by
    rw [sum_comm]; simp only [← mul_sum, mα, mul_one, hv.2]⟩
  -- one sparse blend with small convolutions suffices
  have step : ∀ v, IsBlend v → (supp v).card ≤ k → ∑ g, w g * (concRate Φ x β u w g - concRate Φ y α o w g) ≤ ∑ g, v g * (concRate Φ x β u w g - concRate Φ y α o w g) →
      (∀ s, |∑ t, fieldKer Φ (x s - x t) * (∑ g, v g * β g t - ∑ g, w g * β g t)| ≤ W * (k:ℝ) ^ (-P)) →
      (∀ i s, |∑ t, Φ (x s - x t) i * (∑ g, v g * β g t - ∑ g, w g * β g t)| ≤ W * (k:ℝ) ^ (-Q)) →
      (∀ s, |∑ t, fieldKer Φ (y s - y t) * (∑ g, v g * α g t - ∑ g, w g * α g t)| ≤ W * (k:ℝ) ^ (-P)) →
      (∀ i s, |∑ t, Φ (y s - y t) i * (∑ g, v g * α g t - ∑ g, w g * α g t)| ≤ W * (k:ℝ) ^ (-Q)) →
      fieldConc Φ x β u w - fieldConc Φ y α o w ≤ E + (4 * W + 4 * d * W) * ((k:ℝ) ^ (-P) + ε * (k:ℝ) ^ (-Q)) := fun v hv hc lin a1 a2 a3 a4 => by
    have r1 := (abs_le.1 (conc_rest x β0 mβ u eβ hv hw (by positivity) (by positivity) a1 a2)).1
    have r2 := (abs_le.1 (conc_rest y α0 mα o eα hv hw (by positivity) (by positivity) a3 a4)).2
    have e1 := conc_near odd x β u v w
    have e2 := conc_near odd y α o v w
    have e3 := conc_near odd x β u w w
    have e4 := conc_near odd y α o w w
    simp only [sub_self, mul_zero, sum_const_zero, add_zero] at e3 e4
    simp only [mul_sub, sum_sub_distrib] at lin
    have := hD v hv hc
    have x1 : 0 ≤ (k:ℝ) ^ (-P) := by positivity
    have x2 : 0 ≤ ε * (k:ℝ) ^ (-Q) := by positivity
    have f : (4 * W + 4 * d * W) * ((k:ℝ) ^ (-P) + ε * (k:ℝ) ^ (-Q)) = 2 * (2 * (W * (k:ℝ) ^ (-P)) + 2 * (d * (ε * (W * (k:ℝ) ^ (-Q))))) + (4 * d * W * (k:ℝ) ^ (-P) + 4 * W * (ε * (k:ℝ) ^ (-Q))) := by ring
    have g : 0 ≤ 4 * d * W * (k:ℝ) ^ (-P) + 4 * W * (ε * (k:ℝ) ^ (-Q)) := by positivity
    rw [f]; linarith
  have sparse : ∀ (J : Type) [Fintype J] (R : J → ι → ℝ), ∃ v, IsBlend v ∧ (supp v).card ≤ Fintype.card J + 1 ∧ (∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g) ∧
      ∑ g, w g * (concRate Φ x β u w g - concRate Φ y α o w g) ≤ ∑ g, v g * (concRate Φ x β u w g - concRate Φ y α o w g) := fun J _ R => by
    refine exists_sparse_rows' R (fun v => ∑ g, v g * (concRate Φ x β u w g - concRate Φ y α o w g)) ⟨convex_univ, fun a _ b _ s t _ _ _ => le_of_eq ?_⟩ w hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
  by_cases hkL : L ≤ k
  · set m := k / L with hm
    have Lp : 0 < L := by omega
    have m1 : 1 ≤ m := (Nat.one_le_div_iff Lp).2 hkL
    have mk : L * m ≤ k := Nat.mul_div_le k L
    have km : (k:ℝ) / (2 * L) ≤ m := by
      have : k < L * m + L := by have := Nat.lt_div_mul_add Lp (a := k); rw [← hm] at this; linarith
      have : k ≤ 2 * L * m := by nlinarith
      rw [div_le_iff₀ (by positivity)]; have : (k:ℝ) ≤ 2 * L * m := by exact_mod_cast this
      linarith
    have m0 : (0:ℝ) < m := by exact_mod_cast m1
    have L2 : (1:ℝ) ≤ 2 * L := by have : (1:ℝ) ≤ L := by exact_mod_cast Lp
                                  linarith
    have dec : ∀ p, 0 ≤ p → p ≤ P → K * (m:ℝ) ^ (-p) ≤ W * (k:ℝ) ^ (-p) := fun p p0 pP => by
      calc K * (m:ℝ) ^ (-p) ≤ Z * ((k:ℝ) / (2 * L)) ^ (-p) := by
            refine mul_le_mul (by rw [hZ]; have : 0 < 2 * (d * C) + 2 * C := by positivity
                                  linarith) (Real.rpow_le_rpow_of_nonpos (by positivity) km (by linarith)) (by positivity) Z0.le
        _ = Z * (2 * L) ^ p * (k:ℝ) ^ (-p) := by rw [Real.div_rpow k0.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 * L)]; field_simp
        _ ≤ _ := by rw [hW]; gcongr
    obtain ⟨J₁, i1, R₁, n1, r1⟩ := H Φ C C0.le hΦ S x (fun s => ∑ g, w g * β g s) cx (mb w hw).1 (mb w hw).2.le m m1
    obtain ⟨J₂, i2, R₂, n2, r2⟩ := H Φ C C0.le hΦ T y (fun s => ∑ g, w g * α g s) cy (ma w hw).1 (ma w hw).2.le m m1
    obtain ⟨v, hv, hc, rows, lin⟩ := sparse (J₁ ⊕ J₂) (Sum.elim (fun j g => ∑ s, R₁ j s * β g s) fun j g => ∑ s, R₂ j s * α g s)
    have sw : ∀ {S J : Type} [Fintype S] (R : J → S → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) (j : J), ∑ s, R j s * ∑ g, v g * β g s = ∑ g, v g * ∑ s, R j s * β g s := fun R β v j => by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun s _ => by ring
    obtain ⟨a1, a2⟩ := r1 (fun s => ∑ g, v g * β g s) (mb v hv).1 fun j => by rw [sw, sw]; exact rows (.inl j)
    obtain ⟨a3, a4⟩ := r2 (fun s => ∑ g, v g * α g s) (ma v hv).1 fun j => by rw [sw, sw]; exact rows (.inr j)
    refine step v hv ?_ lin (fun s => (a1 _ (cx s)).trans (dec P P0.le le_rfl)) (fun i s => (a2 i _ (cx s)).trans (dec Q Q0.le QP)) (fun s => (a3 _ (cy s)).trans (dec P P0.le le_rfl))
      (fun i s => (a4 i _ (cy s)).trans (dec Q Q0.le QP))
    rw [Fintype.card_sum] at hc
    have : 2 * B * m + m ≤ k := by rw [hL] at mk; linarith
    nlinarith
  · obtain ⟨v, hv, hc, -, lin⟩ := sparse Empty fun j => j.elim
    have small : ∀ p, 0 ≤ p → p ≤ P → Z ≤ W * (k:ℝ) ^ (-p) := fun p p0 pP => by
      have kL : (k:ℝ) ≤ 2 * L := by have : (k:ℝ) ≤ L := by exact_mod_cast (not_le.1 hkL).le
                                    linarith
      have k1 : (1:ℝ) ≤ 2 * L := le_trans (by exact_mod_cast hk) kL
      calc Z = Z * ((2 * L) ^ p * (2 * L) ^ (-p)) := by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ Z * ((2 * L) ^ P * (k:ℝ) ^ (-p)) := by
            have := Real.rpow_le_rpow_of_nonpos k0 kL (by linarith : -p ≤ 0)
            gcongr
        _ = _ := by rw [hW]; ring
    have far : ∀ {S : Type} (x : S → Fin d → ℝ), (∀ s, InCube (x s)) → ∀ s t, ‖x s - x t‖ ≤ 1 := fun x cx s t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      have a := cx s i; have b := cx t i
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]; constructor <;> linarith
    have triv : ∀ {S : Type} [Fintype S] (f b M : S → ℝ) (A : ℝ), 0 ≤ A → (∀ s, |f s| ≤ A) → (∀ s, 0 ≤ b s) → (∀ s, 0 ≤ M s) → ∑ s, b s = 1 → ∑ s, M s = 1 → |∑ s, f s * (b s - M s)| ≤ 2 * A := fun f b M A A0 hf b0 M0 b1 M1 => by
      calc _ ≤ ∑ s, A * (b s + M s) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
            rw [abs_mul]; have := b0 s; have := M0 s
            refine mul_le_mul (hf s) ?_ (abs_nonneg _) A0
            rw [abs_le]; constructor <;> linarith)
        _ = _ := by rw [← mul_sum, sum_add_distrib, b1, M1]; ring
    have u1 : 2 * (d * C) ≤ Z := by rw [hZ]; linarith
    have u2 : 2 * C ≤ Z := by rw [hZ]; have : 0 < 2 * (d * C) := by positivity
                              linarith
    have g2 : ∀ {S : Type} (x : S → Fin d → ℝ), (∀ s, InCube (x s)) → ∀ i s t, |Φ (x s - x t) i| ≤ C := fun x cx i s t => hΦ.bdd _ (far x cx s t) i
    have g1 : ∀ {S : Type} (x : S → Fin d → ℝ), (∀ s, InCube (x s)) → ∀ s t, |fieldKer Φ (x s - x t)| ≤ d * C := fun x cx s t => by
      calc _ ≤ ∑ _i : Fin d, 1 * C := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm (x s - x t) i).trans (far x cx s t)) (g2 x cx i s t) (abs_nonneg _) zero_le_one)
        _ = _ := by simp
    refine step v hv (hc.trans (by simpa using hk)) lin (fun s => ?_) (fun i s => ?_) (fun s => ?_) fun i s => ?_
    · exact ((triv _ _ _ _ (by positivity) (g1 x cx s) (mb v hv).1 (mb w hw).1 (mb v hv).2 (mb w hw).2).trans u1).trans (small P P0.le le_rfl)
    · exact ((triv _ _ _ _ (by positivity) (g2 x cx i s) (mb v hv).1 (mb w hw).1 (mb v hv).2 (mb w hw).2).trans u2).trans (small Q Q0.le QP)
    · exact ((triv _ _ _ _ (by positivity) (g1 y cy s) (ma v hv).1 (ma w hw).1 (ma v hv).2 (ma w hw).2).trans u1).trans (small P P0.le le_rfl)
    · exact ((triv _ _ _ _ (by positivity) (g2 y cy i s) (ma v hv).1 (ma w hw).1 (ma v hv).2 (ma w hw).2).trans u2).trans (small Q Q0.le QP)

/-! ### Powers of the length -/

variable {q : ℝ}

/-- The field `|z| ^ (q - 2) z`. -/
noncomputable def powerField (q : ℝ) (z : Fin d → ℝ) : Fin d → ℝ := euclid z ^ (q - 2) • z

lemma euclid_neg (z : Fin d → ℝ) : euclid (-z) = euclid z := by
  have := euclid_smul (-1) z; simpa using this

lemma power_ker (h0 : 0 < q) (z : Fin d → ℝ) : fieldKer (powerField q) z = euclid z ^ q := by
  unfold fieldKer powerField
  by_cases h : z = 0
  · have : euclid (0 : Fin d → ℝ) = 0 := euclid_zero_iff.2 rfl
    rw [h, this, Real.zero_rpow h0.ne']; simp
  · have l := euclid_pos h
    have sq : z ⬝ᵥ z = euclid z ^ (2:ℝ) := by rw [Real.rpow_two, euclid_sq]; simp [dotProduct, sq]
    rw [dotProduct_smul, sq, smul_eq_mul, ← Real.rpow_add l]; congr 1; ring

lemma power_field (hd : 1 ≤ d) (h1 : 1 < q) : ∃ (D : ℕ) (C : ℝ), 0 < C ∧ IsField (powerField q : (Fin d → ℝ) → Fin d → ℝ) (q - 1) D C := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have dg : ∀ i : Fin d, q - 2 + (sideDeg (some i) : ℝ) = q - 1 := fun i => by simp [sideDeg]; ring
  have ex : ∀ i : Fin d, ∃ (D : ℕ) (C : ℝ), 0 < C ∧ Cellwise (fun z : Fin d → ℝ => powerField q z i) (q - 1) (2 * d + 1) D C := fun i => by
    obtain ⟨D, C, a, b⟩ := radial_cellwise hd (q - 2) (some i) (by rw [dg]; linarith) (2 * d + 1)
    rw [dg] at b
    exact ⟨D, C, a, b⟩
  choose D C p2 c2 using ex
  have s0 : 0 < ∑ i, C i := sum_pos (fun i _ => p2 i) univ_nonempty
  refine ⟨univ.sup D, ∑ i, C i + (d:ℝ) ^ (q - 1), by positivity, fun z => ?_, fun z hz i => ?_, fun i => ?_⟩
  · simp [powerField, euclid_neg]
  · have := radial_le (p := q - 2) (some i) (by rw [dg]; linarith) z
    rw [dg] at this
    refine le_trans this ?_
    have := Real.rpow_le_rpow (euclid_nonneg z) ((euclid_le_sup hd z).trans (mul_le_of_le_one_right (Nat.cast_nonneg d) hz)) (by linarith : 0 ≤ q - 1)
    linarith
  · refine (c2 i).mono le_rfl (le_sup (mem_univ i)) ?_ (p2 i).le
    have := single_le_sum (f := C) (fun j _ => (p2 j).le) (mem_univ i)
    have : 0 ≤ (d:ℝ) ^ (q - 1) := by positivity
    linarith

lemma vecConc_field {ι S : Type*} [Fintype ι] [Fintype S] (x : S → Fin d → ℝ) (β : ι → S → ℝ) (y : ι → S → Fin d → ℝ) (v : ι → ℝ) : vecConc q x β y v = fieldConc (powerField q) x β y v := rfl

/-- **The dimension law with calibration error, upper bound**, for the kernel `|z| ^ q` with any `1 < q`. -/
theorem dimension_error_upper (hd : 1 ≤ d) (h1 : 1 < q) : ∃ C, 0 < C ∧
    ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (x : S → Fin d → ℝ) (y : T → Fin d → ℝ), (∀ s, InCube (x s)) → (∀ t, InCube (y t)) →
    ∀ (β : ι → S → ℝ) (α : ι → T → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g t, 0 ≤ α g t) → (∀ g, ∑ s, β g s = 1) → (∀ g, ∑ t, α g t = 1) →
    ∀ (u : ι → S → Fin d → ℝ) (o : ι → T → Fin d → ℝ) (ε : ℝ), (∀ g, ∑ s, β g s * euclid (u g s - x s) ≤ ε) → (∀ g, ∑ t, α g t * euclid (o g t - y t) ≤ ε) →
    ∀ (k : ℕ) (D : ℝ), 1 ≤ k → (∀ v, IsBlend v → (supp v).card ≤ k → vecConc q x β u v - vecConc q y α o v ≤ D) →
    ∀ w, IsBlend w → vecConc q x β u w - vecConc q y α o w ≤ D + C * ((k:ℝ) ^ (-(1 + q / d)) + ε * (k:ℝ) ^ (-(1 + (q - 1) / d))) := by
  obtain ⟨D, C, C0, h⟩ := power_field (d := d) hd h1
  obtain ⟨c, c0, H⟩ := field_error_upper hd (by linarith : 0 < q - 1) C0 D
  refine ⟨c, c0, fun ι S T _ _ _ x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hE w hw => ?_⟩
  have := H _ h ι S T x y cx cy β α β0 α0 mβ mα u o ε eβ eα k E hk hE w hw
  rwa [sub_add_cancel] at this

end BlendAudit
