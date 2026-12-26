import BlendAudit.KernelFamily

/-!
# The kernel law, lower bound

For every budget `k` there is a family with equal means where B never wins on blends of at most `k` groups and wins by `c k ^ (-2σ/d)` on some blend.
The constant depends on `d`, `σ`, `c₁` and `c₂` only.
-/

open Finset MeasureTheory
open scoped Real

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ}

/-- The lower bound with the number of points at which the laws sit. -/
theorem kernel_law_atoms (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c1 : 0 < c₁) (c2 : 0 < c₂) : ∃ c, 0 < c ∧ ∀ κ : (Fin d → ℝ) → ℝ, Spectrum σ c₁ c₂ κ → ∀ k : ℕ, 1 ≤ k →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ), Fintype.card S = 2 * ⌈2 * (k:ℝ) ^ ((d:ℝ)⁻¹)⌉₊ ^ d + 3 ∧ (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * x s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → energyOf κ x β v - energyOf κ x α v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * (k:ℝ) ^ (-(2 * σ / d)) ≤ energyOf κ x β w - energyOf κ x α w := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  obtain ⟨G, G0, hG⟩ := kern_corner (c₁ := c₁) hd hσ c1
  obtain ⟨r, r0, r4, hr⟩ := kern_small hd hσ c2 (by positivity : 0 < G / 16)
  set b := (d:ℝ) ^ 2 * c₂ with hb
  have b0 : 0 < b := by positivity
  set e₀ := G / 16 / (16 * b + G / 16) with he
  have e0 : 0 < e₀ := by positivity
  have ee : e₀ * (16 * b + G / 16) = G / 16 := div_mul_cancel₀ _ (by positivity)
  set L := 4 / r with hL
  have L0 : 0 < L := by positivity
  refine ⟨c₁ * (4 * π * L) ^ ((d:ℝ) - 2 * σ) * (e₀ ^ 2 / (4 * 4 ^ d)), by positivity, fun κ h k hk => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set z := (k:ℝ) ^ ((d:ℝ)⁻¹) with hz
  have z1 : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  have z0 : 0 < z := by linarith
  have zd : z ^ d = k := Real.rpow_inv_natCast_pow k0.le (by omega)
  set M := ⌈2 * z⌉₊ with hM
  have M1 : 2 * z ≤ M := Nat.le_ceil _
  have M2 : (M:ℝ) ≤ 4 * z := by have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * z); linarith
  have M0 : (0:ℝ) < M := by linarith
  set P := ⌈(M:ℝ) / (2 * r)⌉₊ with hP
  have P1 : (M:ℝ) / (2 * r) ≤ P := Nat.le_ceil _
  have PM : 2 * (M:ℝ) ≤ M / (2 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have P0 : (0:ℝ) < P := by linarith
  have P2 : (P:ℝ) ≤ L * z := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (M:ℝ) / (2 * r))
    have : (P:ℝ) ≤ 2 * (M / (2 * r)) := by linarith
    calc _ ≤ 2 * (M / (2 * r)) := this
      _ = M / r := by field_simp
      _ ≤ 4 * z / r := by gcongr
      _ = _ := by rw [hL]; ring
  have hM' : 1 ≤ M := by exact_mod_cast (by linarith : (1:ℝ) ≤ M)
  have hMP : M < P := by exact_mod_cast (by linarith : (M:ℝ) < P)
  have hn : 2 * k ≤ M ^ d := by
    have : (2:ℝ) * k ≤ (M:ℝ) ^ d := by
      calc (2:ℝ) * k ≤ 2 ^ d * z ^ d := by rw [zd]; gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (2 * z) ^ d := (mul_pow _ _ _).symm
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have MP : (M:ℝ) / (2 * P) ≤ r := by rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ (by positivity)] at P1; linarith
  obtain ⟨x, β, α, f1, f2, f3, f4, f5, w, hw, f6⟩ := family h c1 c2 hd σ0 G0 (hG κ c₂ h) (hr κ c₁ c1 h) r4 hM' hMP MP hk hn e0
    (by have : 0 ≤ e₀ * (G / 16) := by positivity
        have : e₀ * (16 * b + G / 16) = 2 * e₀ * (8 * d ^ 2 * c₂) + e₀ * (G / 16) := by rw [hb]; ring
        linarith)
    (by have : 0 ≤ e₀ * b := by positivity
        have : e₀ * (16 * b + G / 16) = e₀ * (2 * (2 * d ^ 2 * c₂) + G / 16) + 12 * (e₀ * b) := by rw [hb]; ring
        linarith)
  refine ⟨Fin d → Fin M, Atom (Fin d → Fin M), inferInstance, inferInstance, x, β, α, by simp [Atom, hM, hz]; ring, f1, f2, f3, f4, f5, w, hw, le_trans ?_ f6⟩
  have pi1 := Real.pi_gt_three
  have P3 : 1 ≤ 2 * π * P := by have : (1:ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
                                nlinarith
  have q0 : 0 < 4 * π * P := by positivity
  have A : (4 * π * L) ^ ((d:ℝ) - 2 * σ) * z ^ ((d:ℝ) - 2 * σ) ≤ (1 + 2 * π * P) ^ (-(2 * σ)) * (4 * π * P) ^ d := by
    calc _ = (4 * π * (L * z)) ^ ((d:ℝ) - 2 * σ) := by rw [← Real.mul_rpow (by positivity) z0.le]; congr 1; ring
      _ ≤ (4 * π * P) ^ ((d:ℝ) - 2 * σ) := Real.rpow_le_rpow_of_nonpos q0 (by gcongr) (by linarith)
      _ = (4 * π * P) ^ (-(2 * σ)) * (4 * π * P) ^ d := by rw [← Real.rpow_natCast, ← Real.rpow_add q0]; congr 1; ring
      _ ≤ _ := by gcongr ?_ * _; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have Md : (M:ℝ) ^ d ≤ 4 ^ d * k := by rw [← zd, ← mul_pow]; gcongr
  have B : e₀ ^ 2 / (4 * 4 ^ d) * (k:ℝ)⁻¹ ≤ e₀ ^ 2 / (4 * (M:ℝ) ^ d) := by
    calc _ = e₀ ^ 2 / (4 * (4 ^ d * k)) := by field_simp
      _ ≤ _ := by gcongr
  have E : (k:ℝ) ^ (-(2 * σ / d)) = z ^ ((d:ℝ) - 2 * σ) * (k:ℝ)⁻¹ := by
    rw [hz, ← Real.rpow_mul k0.le, ← div_eq_mul_inv, ← Real.rpow_sub_one k0.ne']; congr 1; field_simp; ring
  calc _ = c₁ * ((4 * π * L) ^ ((d:ℝ) - 2 * σ) * z ^ ((d:ℝ) - 2 * σ)) * (e₀ ^ 2 / (4 * 4 ^ d) * (k:ℝ)⁻¹) := by rw [E]; ring
    _ ≤ c₁ * ((1 + 2 * π * P) ^ (-(2 * σ)) * (4 * π * P) ^ d) * (e₀ ^ 2 / (4 * (M:ℝ) ^ d)) := by gcongr
    _ = _ := by ring

/-- **The kernel law, lower bound.** -/
theorem kernel_law_lower (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c1 : 0 < c₁) (c2 : 0 < c₂) : ∃ c, 0 < c ∧ ∀ κ : (Fin d → ℝ) → ℝ, Spectrum σ c₁ c₂ κ → ∀ k : ℕ, 1 ≤ k →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ), (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * x s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → energyOf κ x β v - energyOf κ x α v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * (k:ℝ) ^ (-(2 * σ / d)) ≤ energyOf κ x β w - energyOf κ x α w := by
  obtain ⟨c, c0, H⟩ := kernel_law_atoms (c₁ := c₁) (c₂ := c₂) hd hσ c1 c2
  exact ⟨c, c0, fun κ h k hk => by
    obtain ⟨ι, S, i1, i2, x, β, α, -, rest⟩ := H κ h k hk
    exact ⟨ι, S, i1, i2, x, β, α, rest⟩⟩

/-- The conditions on the density can be met for every `σ > d / 2`, so the two theorems are not empty. -/
theorem spectrum_model (hσ : (d:ℝ) / 2 < σ) : Spectrum σ 1 (1 + ∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ))) fun ξ : Fin d → ℝ => (1 + ‖ξ‖) ^ (-(2 * σ)) := by
  have σ0 : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  have jap : Integrable (fun η : Fin d → ℝ => (1 + ‖η‖) ^ (-(2 * σ))) := integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  have I0 : 0 ≤ ∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ)) := integral_nonneg fun η => by positivity
  have me : Measurable fun ξ : Fin d → ℝ => (1 + ‖ξ‖) ^ (-(2 * σ)) := (measurable_const.add measurable_norm).pow_const _
  have le : ∀ ξ : Fin d → ℝ, min 1 (‖ξ‖ ^ 2) * (1 + ‖ξ‖) ^ (-(2 * σ)) ≤ (1 + ‖ξ‖) ^ (-(2 * σ)) := fun ξ => mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have int : Integrable fun ξ : Fin d → ℝ => min 1 (‖ξ‖ ^ 2) * (1 + ‖ξ‖) ^ (-(2 * σ)) :=
    jap.mono' ((measurable_const.min (measurable_norm.pow_const 2)).mul me).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact le ξ)
  refine ⟨me, fun ξ => by rw [one_mul], fun ξ hξ => ?_, int, (integral_mono int jap le).trans (by linarith)⟩
  have n0 := norm_pos_iff.2 hξ
  calc (1 + ‖ξ‖) ^ (-(2 * σ)) ≤ ‖ξ‖ ^ (-(2 * σ)) := Real.rpow_le_rpow_of_nonpos n0 (by linarith) (by linarith)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

end BlendAudit
