import BlendAudit.ScoresAlike
import BlendAudit.RandomLimit

/-!
# The limits for correlated vectors

In every direction the two vectors of a group have correlation `c`. One rotation, the same for all groups, brings the model to the one with independent vectors and another ratio. So the limits hold with that
ratio.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace BlendAudit

variable {n m : ℕ}

/-- The two vectors of every group, turned by an angle with cosine `C` and sine `S`. -/
def turnPair (C S : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m) :=
  WithLp.toLp 2 fun p => Sum.elim (fun g => C * x (.inr g, p.2) + S * x (.inl g, p.2)) (fun g => -S * x (.inr g, p.2) + C * x (.inl g, p.2)) p.1

/-- The turned vectors have the law of the model. -/
lemma turn_model {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (P : Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m))) : model (Fin n ⊕ Fin n) m {x | turnPair C S x ∈ P} ≤ model (Fin n ⊕ Fin n) m P := by
  let E := EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)
  let Q : E →ₗ[ℝ] E :=
    { toFun := turnPair C S
      map_add' := fun x y => by
        ext ⟨p, l⟩; rcases p with g | g
        · change C * (x (.inr g, l) + y (.inr g, l)) + S * (x (.inl g, l) + y (.inl g, l)) = (C * x (.inr g, l) + S * x (.inl g, l)) + (C * y (.inr g, l) + S * y (.inl g, l)); ring
        · change -S * (x (.inr g, l) + y (.inr g, l)) + C * (x (.inl g, l) + y (.inl g, l)) = (-S * x (.inr g, l) + C * x (.inl g, l)) + (-S * y (.inr g, l) + C * y (.inl g, l)); ring
      map_smul' := fun a x => by
        ext ⟨p, l⟩; rcases p with g | g
        · change C * (a * x (.inr g, l)) + S * (a * x (.inl g, l)) = a * (C * x (.inr g, l) + S * x (.inl g, l)); ring
        · change -S * (a * x (.inr g, l)) + C * (a * x (.inl g, l)) = a * (-S * x (.inr g, l) + C * x (.inl g, l)); ring }
  have iso : ∀ x : E, ‖Q x‖ = ‖x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    simp only [Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    change (C * x (.inr g, l) + S * x (.inl g, l)) ^ 2 + (-S * x (.inr g, l) + C * x (.inl g, l)) ^ 2 = _
    linear_combination (x (.inr g, l) ^ 2 + x (.inl g, l) ^ 2) * h
  let U : E ≃ₗᵢ[ℝ] E := (⟨Q, iso⟩ : E →ₗᵢ[ℝ] E).toLinearIsometryEquiv rfl
  calc _ ≤ (stdGaussian E).map U P := Measure.le_map_apply U.continuous.measurable.aemeasurable P
    _ = _ := by rw [stdGaussian_map]; rfl

/-- The win of a blend when the vectors of a group are `√r (c b + s a)` and `b`, with independent standard normal `a`, `b`: ratio of the variances `r`, correlation `c`, `s ^ 2 = 1 - c ^ 2`. -/
noncomputable def corrWin (r c : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) (v : Fin n → ℝ) : ℝ :=
  (∑ l, (∑ g, v g * (√r * (c * x (.inr g, l) + √(1 - c ^ 2) * x (.inl g, l)))) ^ 2) / m - (∑ l, (∑ g, v g * x (.inr g, l)) ^ 2) / m

/-- The two eigenvalues of the quadratic form of one direction are `gainRoot` and `-lossRoot`: `lossRoot - gainRoot = 1 - r` and `gainRoot * lossRoot = r (1 - c ^ 2)`. -/
noncomputable def gainRoot (r c : ℝ) : ℝ := (√((1 - r) ^ 2 + 4 * r * (1 - c ^ 2)) - (1 - r)) / 2
noncomputable def lossRoot (r c : ℝ) : ℝ := (√((1 - r) ^ 2 + 4 * r * (1 - c ^ 2)) + (1 - r)) / 2

lemma roots {r c : ℝ} (r0 : 0 < r) (hc : c ^ 2 < 1) : 0 < gainRoot r c ∧ 0 < lossRoot r c ∧ lossRoot r c - gainRoot r c = 1 - r ∧ gainRoot r c * lossRoot r c = r * (1 - c ^ 2) := by
  have e : 0 < 4 * r * (1 - c ^ 2) := by have := sub_pos.2 hc; positivity
  have sq := Real.sq_sqrt (show 0 ≤ (1 - r) ^ 2 + 4 * r * (1 - c ^ 2) by positivity)
  have b := abs_lt.1 (Real.lt_sqrt_of_sq_lt (show |1 - r| ^ 2 < (1 - r) ^ 2 + 4 * r * (1 - c ^ 2) by rw [sq_abs]; linarith))
  unfold gainRoot lossRoot
  set R := √((1 - r) ^ 2 + 4 * r * (1 - c ^ 2))
  exact ⟨by linarith [b.2], by linarith [b.1], by ring, by nlinarith⟩

/-- **The win of correlated vectors** is a multiple of the win of independent vectors with the ratio `gainRoot / lossRoot`. -/
theorem corr_win {r c : ℝ} (r0 : 0 < r) (hc : c ^ 2 < 1) : ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ ∀ (n m : ℕ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) (v : Fin n → ℝ),
    corrWin r c x v = lossRoot r c * modelWin (gainRoot r c / lossRoot r c) (turnPair C S x) v := by
  obtain ⟨p0, l0, e1, e2⟩ := roots r0 hc
  have s2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  -- one direction
  obtain ⟨C, S, h, H⟩ := scores_alike (ι := Fin 1) (H := ℝ) r0.le (show c ^ 2 + √(1 - c ^ 2) ^ 2 = 1 by rw [s2]; ring) p0 l0 e1 (by rw [s2]; exact e2)
  refine ⟨C, S, h, fun n m x v => ?_⟩
  have dir : ∀ a b : ℝ, (√r * (c * b + √(1 - c ^ 2) * a)) ^ 2 - b ^ 2 = gainRoot r c * (C * b + S * a) ^ 2 - lossRoot r c * (-S * b + C * a) ^ 2 := fun a b => by
    have := H (fun _ => b) (fun _ => a) fun _ => 1
    simp only [blendVec, univ_unique, sum_singleton, one_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs, one_mul] at this; exact this
  have key : ∀ l : Fin m, (∑ g, v g * (√r * (c * x (.inr g, l) + √(1 - c ^ 2) * x (.inl g, l)))) ^ 2 - (∑ g, v g * x (.inr g, l)) ^ 2 =
      gainRoot r c * (∑ g, v g * turnPair C S x (.inl g, l)) ^ 2 - lossRoot r c * (∑ g, v g * turnPair C S x (.inr g, l)) ^ 2 := fun l => by
    have := dir (∑ g, v g * x (.inl g, l)) (∑ g, v g * x (.inr g, l))
    have t1 : ∑ g, v g * (√r * (c * x (.inr g, l) + √(1 - c ^ 2) * x (.inl g, l))) = √r * (c * ∑ g, v g * x (.inr g, l) + √(1 - c ^ 2) * ∑ g, v g * x (.inl g, l)) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
    have t2 : ∑ g, v g * turnPair C S x (.inl g, l) = C * ∑ g, v g * x (.inr g, l) + S * ∑ g, v g * x (.inl g, l) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by change v g * (C * x (.inr g, l) + S * x (.inl g, l)) = _; ring
    have t3 : ∑ g, v g * turnPair C S x (.inr g, l) = -S * ∑ g, v g * x (.inr g, l) + C * ∑ g, v g * x (.inl g, l) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by change v g * (-S * x (.inr g, l) + C * x (.inl g, l)) = _; ring
    rw [t1, t2, t3]; exact this
  have sum := sum_congr rfl fun l (_ : l ∈ (univ : Finset (Fin m))) => key l
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at sum
  unfold corrWin modelWin
  rw [← sub_div, sum]; field_simp

/-- The best win of the blends of at most `k` groups, of all blends, and the least number of groups for the share `1 - η`. -/
noncomputable def corrFew (r c : ℝ) (k : ℕ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : ℝ := sSup (corrWin r c x '' fewBlends (Fin n) k)
noncomputable def corrAll (r c : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : ℝ := sSup (corrWin r c x '' stdSimplex ℝ (Fin n))
noncomputable def corrFewest (r c η : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)) : ℕ := sInf {k | 1 ≤ k ∧ (1 - η) * corrAll r c x ≤ corrFew r c k x}

lemma sSup_mul_image {α : Type*} {f g : α → ℝ} {t : ℝ} (t0 : 0 ≤ t) (h : ∀ a, f a = t * g a) (s : Set α) : sSup (f '' s) = t * sSup (g '' s) := by
  rw [sSup_image', sSup_image', Real.mul_iSup_of_nonneg t0]; simp only [h]

variable {μ : ℕ → ℕ} {l : ℝ} (l0 : 0 < l) (lim : Tendsto (fun n : ℕ => (μ n : ℝ) / Real.log n) atTop (𝓝 l))
include l0 lim

/-- **The limits for correlated vectors.** The best win of `k` groups, the best win and the least number of groups for a share of the best win have the limits of the model with independent vectors and the ratio
`gainRoot / lossRoot`; the wins are multiplied by `lossRoot`. -/
theorem corr_limits {r c : ℝ} (r0 : 0 < r) (hc : c ^ 2 < 1) :
    (∀ k : ℕ, 0 < k → ∀ ε > 0, Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) {x | ε ≤ |corrFew r c k x - lossRoot r c * limitWin (gainRoot r c / lossRoot r c) l k|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) {x | ε ≤ |corrAll r c x - lossRoot r c * limitAll (gainRoot r c / lossRoot r c) l|}) atTop (𝓝 0)) ∧
    ∀ η, 0 < η → η < 1 → (∀ k, 1 ≤ k → limitWin (gainRoot r c / lossRoot r c) l k ≠ (1 - η) * limitAll (gainRoot r c / lossRoot r c) l) →
      Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) {x | corrFewest r c η x ≠ limitFewest (gainRoot r c / lossRoot r c) l η}) atTop (𝓝 0) := by
  obtain ⟨p0, q0, -, -⟩ := roots r0 hc
  obtain ⟨C, S, h, W⟩ := corr_win r0 hc
  set r' := gainRoot r c / lossRoot r c with hr
  have r1 : 0 < r' := by positivity
  have few : ∀ (n m k : ℕ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)), corrFew r c k x = lossRoot r c * bestFew r' k (turnPair C S x) := fun n m k x => sSup_mul_image q0.le (W n m x) _
  have all : ∀ (n m : ℕ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)), corrAll r c x = lossRoot r c * bestAll r' (turnPair C S x) := fun n m x => sSup_mul_image q0.le (W n m x) _
  have least : ∀ (n m : ℕ) (η : ℝ) (x : EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin m)), corrFewest r c η x = fewest r' η (turnPair C S x) := fun n m η x => by
    unfold corrFewest fewest; congr 1; ext k
    simp only [few, all, Set.mem_ofPred_eq]
    rw [mul_left_comm, mul_le_mul_iff_right₀ q0]
  have scale : ∀ {ε a b : ℝ}, ε ≤ |lossRoot r c * a - lossRoot r c * b| → ε / lossRoot r c ≤ |a - b| := fun {ε a b} H => by
    rw [← mul_sub, abs_mul, abs_of_pos q0] at H; rwa [div_le_iff₀' q0]
  have go : ∀ {P : ∀ n, Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (μ n)))} {Q : ∀ n, Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) × Fin (μ n)))},
      Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) (P n)) atTop (𝓝 0) → (∀ n x, x ∈ Q n → turnPair C S x ∈ P n) → Tendsto (fun n => model (Fin n ⊕ Fin n) (μ n) (Q n)) atTop (𝓝 0) := fun t sub =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun n => (measure_mono fun x hx => sub n x hx).trans (turn_model h _)
  refine ⟨fun k k0 ε ε0 => go (few_limit l0 lim r' k0 (div_pos ε0 q0)) fun n x hx => ?_, fun ε ε0 => go (all_limit l0 lim r1 (div_pos ε0 q0)) fun n x hx => ?_, fun η h0 h1 ne => go (fewest_limit l0 lim r1 h0 h1 ne) fun n x hx => ?_⟩
  · simp only [Set.mem_ofPred_eq, few] at hx ⊢; exact scale hx
  · simp only [Set.mem_ofPred_eq, all] at hx ⊢; exact scale hx
  · simp only [Set.mem_ofPred_eq, least] at hx ⊢; exact hx

end BlendAudit
