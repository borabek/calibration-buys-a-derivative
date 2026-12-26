import BlendAudit.ScoresAlike
import BlendAudit.ManyDirections

/-!
# A rotation keeps the noise

In every direction and every group the two normal variables of the models are turned by one angle. The new variables are again independent and normal. So the theorems on random models hold for
scores that vary alike.
-/

open Finset MeasureTheory ProbabilityTheory

namespace BlendAudit

variable {n m : ℕ}

/-- The two variables of every group and direction, turned by an angle with cosine `C` and sine `S`. -/
def turnNoise (C S : ℝ) (ω : Fin m → Bool × Fin n → ℝ) : Fin m → Bool × Fin n → ℝ := fun i p => bif p.1 then C * ω i (true, p.2) + S * ω i (false, p.2) else -S * ω i (true, p.2) + C * ω i (false, p.2)

/-- One direction: the turned variables have the law of the old ones. -/
lemma turn_one {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) :
    MeasurePreserving (fun x : Bool × Fin n → ℝ => fun p : Bool × Fin n => bif p.1 then C * x (true, p.2) + S * x (false, p.2) else -S * x (true, p.2) + C * x (false, p.2)) (normals (Bool × Fin n)) (normals (Bool × Fin n)) := by
  let E := EuclideanSpace ℝ (Bool × Fin n)
  let L : (Bool × Fin n → ℝ) → (Bool × Fin n → ℝ) := fun x p => bif p.1 then C * x (true, p.2) + S * x (false, p.2) else -S * x (true, p.2) + C * x (false, p.2)
  have mL : Measurable L := measurable_pi_iff.2 fun p => by
    rcases p with ⟨b, g⟩; cases b
    · exact ((measurable_pi_apply _).const_mul _).add ((measurable_pi_apply _).const_mul _)
    · exact ((measurable_pi_apply _).const_mul _).add ((measurable_pi_apply _).const_mul _)
  let Q : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (L (WithLp.ofLp x))
      map_add' := fun x y => by
        ext p; rcases p with ⟨b, g⟩
        cases b
        · change -S * (x.ofLp (true, g) + y.ofLp (true, g)) + C * (x.ofLp (false, g) + y.ofLp (false, g)) = (-S * x.ofLp (true, g) + C * x.ofLp (false, g)) + (-S * y.ofLp (true, g) + C * y.ofLp (false, g)); ring
        · change C * (x.ofLp (true, g) + y.ofLp (true, g)) + S * (x.ofLp (false, g) + y.ofLp (false, g)) = (C * x.ofLp (true, g) + S * x.ofLp (false, g)) + (C * y.ofLp (true, g) + S * y.ofLp (false, g)); ring
      map_smul' := fun a x => by
        ext p; rcases p with ⟨b, g⟩
        cases b
        · change -S * (a * x.ofLp (true, g)) + C * (a * x.ofLp (false, g)) = a * (-S * x.ofLp (true, g) + C * x.ofLp (false, g)); ring
        · change C * (a * x.ofLp (true, g)) + S * (a * x.ofLp (false, g)) = a * (C * x.ofLp (true, g) + S * x.ofLp (false, g)); ring }
  have iso : ∀ x : E, ‖Q x‖ = ‖x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun g _ => ?_
    simp only [Q, L, Fintype.sum_bool, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs, cond_true, cond_false]
    linear_combination (x.ofLp (true, g) ^ 2 + x.ofLp (false, g) ^ 2) * h
  let U : E ≃ₗᵢ[ℝ] E := (⟨Q, iso⟩ : E →ₗᵢ[ℝ] E).toLinearIsometryEquiv rfl
  refine ⟨mL, ?_⟩
  have std : (normals (Bool × Fin n)).map (WithLp.toLp 2) = stdGaussian E := map_pi_eq_stdGaussian
  have mt : Measurable (WithLp.toLp 2 : (Bool × Fin n → ℝ) → E) := WithLp.measurable_toLp 2 _
  have mo : Measurable (WithLp.ofLp : E → (Bool × Fin n → ℝ)) := WithLp.measurable_ofLp 2 _
  have back : (stdGaussian E).map WithLp.ofLp = normals (Bool × Fin n) := by rw [← std, Measure.map_map mo mt]; exact Measure.map_id
  have e : L = WithLp.ofLp ∘ U ∘ WithLp.toLp 2 := rfl
  change (normals (Bool × Fin n)).map L = _
  rw [e, ← Measure.map_map mo (U.continuous.measurable.comp mt), ← Measure.map_map U.continuous.measurable mt, std, stdGaussian_map, back]

/-- **All directions.** The turned noise has the law of the noise: it is again independent and normal. -/
theorem turn_normal {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) : MeasurePreserving (turnNoise (n := n) (m := m) C S) (gaussNoise n m) (gaussNoise n m) :=
  measurePreserving_pi (fun _ : Fin m => normals (Bool × Fin n)) (fun _ => normals (Bool × Fin n)) fun _ => turn_one h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The noise vector of a group. -/
noncomputable def rawNoise (e : Fin m → H) (ω : Fin m → Bool × Fin n → ℝ) (b : Bool) (g : Fin n) : H := ∑ i, (ω i (b, g) / √m) • e i

lemma raw_true (e : Fin m → H) (C S : ℝ) (ω : Fin m → Bool × Fin n → ℝ) : rawNoise e (turnNoise C S ω) true = fun g => C • rawNoise e ω true g + S • rawNoise e ω false g := by
  funext g; simp only [rawNoise, turnNoise, cond_true, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul]
  exact sum_congr rfl fun i _ => by congr 1; ring

lemma raw_false (e : Fin m → H) (C S : ℝ) (ω : Fin m → Bool × Fin n → ℝ) : rawNoise e (turnNoise C S ω) false = fun g => (-S) • rawNoise e ω true g + C • rawNoise e ω false g := by
  funext g; simp only [rawNoise, turnNoise, cond_false, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul]
  exact sum_congr rfl fun i _ => by congr 1; ring

/-- **Scores that vary alike, in law.** Let the coordinates of `a_g` and `b_g` be normal with variances `r / m` and `1 / m` and correlation `c`. The win of every blend is
`p ‖x_v‖² - q ‖y_v‖²`, where the vectors `x_g` and `y_g` come from the turned noise, and that has the law of independent standard normal variables. -/
theorem alike_normal {r c s p q : ℝ} (hr : 0 ≤ r) (hcs : c ^ 2 + s ^ 2 = 1) (hp : 0 < p) (hq : 0 < q) (h1 : q - p = 1 - r) (h2 : p * q = r * s ^ 2) :
    ∃ T : (Fin m → Bool × Fin n → ℝ) → (Fin m → Bool × Fin n → ℝ), MeasurePreserving T (gaussNoise n m) (gaussNoise n m) ∧ ∀ (e : Fin m → H) (ω) (v : Fin n → ℝ),
      ‖blendVec (fun g => √r • (c • rawNoise e ω true g + s • rawNoise e ω false g)) v‖ ^ 2 - ‖blendVec (rawNoise e ω true) v‖ ^ 2 =
        p * ‖blendVec (rawNoise e (T ω) true) v‖ ^ 2 - q * ‖blendVec (rawNoise e (T ω) false) v‖ ^ 2 := by
  obtain ⟨C, S, h, H⟩ := scores_alike (ι := Fin n) (H := H) hr hcs hp hq h1 h2
  exact ⟨turnNoise C S, turn_normal h, fun e ω v => by rw [raw_true, raw_false]; exact H _ _ v⟩

end BlendAudit
