import BlendAudit.KernelSharpUpper

/-!
# The kernel law, upper bound

If score B beats score A by at most `D` in energy on all blends of at most `k` groups, it beats A by at most `D + C k ^ (-2σ/d)` on every blend.
The constant depends on `d`, `σ` and `c₂` only.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

lemma Spectrum.vec_small (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) {x : Fin d → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) : ‖h.vec c0 hd x‖ ^ 2 ≤ 4 * d ^ 2 * c₂ := by
  have e := h.dist_vec c0 hd x 0
  rw [h.vec_zero, sub_zero, sub_zero] at e
  have n : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by rw [Real.norm_of_nonneg (h0 i)]; exact h1 i
  have := h.kern_le c0 hd le_rfl n
  rw [e]; nlinarith

/-- For every budget `n` a space of dimension `n / 4 - 1` that is close enough. -/
lemma spaces (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c2 : 0 < c₂) : ∃ C, 0 < C ∧ ∀ (κ : (Fin d → ℝ) → ℝ) (c₁ : ℝ) (c0 : 0 < c₁) (h : Spectrum σ c₁ c₂ κ) (n : ℕ), 4 ≤ n →
    ∃ (m : ℕ) (c : Fin m → (Fin d → ℝ) → ℝ) (e : Fin m → Lp ℂ 2 (volume : Measure (Fin d → ℝ))), 4 * (m + 1) ≤ n ∧
      ∀ x : Fin d → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) → ‖h.vec c0 hd x - ∑ j, c j x • e j‖ ^ 2 ≤ C * (n:ℝ) ^ (-((2 * σ - d) / d)) := by
  classical
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have γ0 : 0 < 2 * σ - d := by linarith
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  set γ := 2 * σ - d with hγ
  set s := ⌈σ⌉₊
  have hs : σ ≤ s + 1 := (Nat.le_ceil σ).trans (by linarith)
  set B := Fintype.card (Σ n : Fin (s + 1), Fin n → Fin d) with hB
  have B1 : 1 ≤ B := Fintype.card_pos_iff.2 ⟨⟨0, fun i => absurd i.2 (by simp)⟩⟩
  have B0 : (0:ℝ) < B := by exact_mod_cast B1
  set I0 := ∫ η : Fin d → ℝ, (1 + ‖η‖) ^ (-(2 * σ))
  have I1 : 0 ≤ I0 := integral_nonneg fun η => by positivity
  set F := 4 * c₂ * 2 ^ (2 * σ) * I0 with hF
  have F0 : 0 ≤ F := by positivity
  have p0 : 0 < γ / d := by positivity
  refine ⟨4 * d ^ 2 * c₂ * (16 * B) ^ (γ / d) + F * (2 * d) ^ γ * (8 * B) ^ (γ / d), by positivity, fun κ c₁ c0 h n hn => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases big : 16 * B ≤ n
  · have big' : 16 * (B:ℝ) ≤ n := by exact_mod_cast big
    set z : ℝ := n / (8 * B) with hz
    have z1 : 1 ≤ z := by rw [hz, one_le_div (by positivity)]; linarith
    have z0 : 0 < z := by linarith
    set y := z ^ ((d:ℝ)⁻¹) with hy
    have y1 : 1 ≤ y := Real.one_le_rpow z1 (by positivity)
    have y0 : 0 < y := by linarith
    have yd : y ^ d = z := Real.rpow_inv_natCast_pow z0.le (by omega)
    set M := ⌊y⌋₊ with hM
    have M1 : 1 ≤ M := Nat.one_le_floor_iff y |>.2 y1
    have M0 : (0:ℝ) < M := by exact_mod_cast M1
    have My : (M:ℝ) ≤ y := Nat.floor_le y0.le
    have yM : y ≤ 2 * M := by have := Nat.lt_floor_add_one y; have : (1:ℝ) ≤ M := by exact_mod_cast M1
                              linarith
    let J := (Fin d → Fin M) × (Σ n : Fin (s + 1), Fin n → Fin d)
    have cJ : Fintype.card J = M ^ d * B := by simp [J, hB]
    let q := Fintype.equivFin J
    refine ⟨Fintype.card J, fun j => coeff M M1 s (q.symm j), fun j => (h.plane_mem c0 hd M1 s (q.symm j)).toLp, ?_, fun x h0 h1 => ?_⟩
    · have a : 8 * ((M:ℝ) ^ d * B) ≤ n := by
        have : (M:ℝ) ^ d ≤ z := yd ▸ pow_le_pow_left₀ M0.le My d
        calc 8 * ((M:ℝ) ^ d * B) ≤ 8 * (z * B) := by gcongr
          _ = n := by rw [hz]; field_simp
      have b : 8 * (M ^ d * B) ≤ n := by exact_mod_cast a
      rw [cJ]; omega
    · rw [q.symm.sum_comp fun j => coeff M M1 s j x • (h.plane_mem c0 hd M1 s j).toLp]
      refine (h.approx c0 c2.le hd hσ M1 hs h0 h1).trans ?_
      have yp : y ^ (-γ) = (8 * B) ^ (γ / d) * (n:ℝ) ^ (-(γ / d)) := by
        rw [hy, ← Real.rpow_mul z0.le, hz, Real.div_rpow n0.le (by positivity)]
        have : (d:ℝ)⁻¹ * -γ = -(γ / d) := by ring
        rw [this, Real.rpow_neg (by positivity : (0:ℝ) ≤ 8 * B)]; field_simp
      have a : (d / M : ℝ) ^ γ ≤ (2 * d) ^ γ * y ^ (-γ) := by
        rw [Real.rpow_neg y0.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) y0.le]
        refine Real.rpow_le_rpow (by positivity) ?_ γ0.le
        rw [div_le_div_iff₀ M0 y0]; nlinarith
      calc F * (d / M : ℝ) ^ γ ≤ F * ((2 * d) ^ γ * y ^ (-γ)) := by gcongr
        _ = F * (2 * d) ^ γ * (8 * B) ^ (γ / d) * (n:ℝ) ^ (-(γ / d)) := by rw [yp]; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · refine ⟨0, Fin.elim0, Fin.elim0, by omega, fun x h0 h1 => ?_⟩
    have small : (n:ℝ) ≤ 16 * B := by exact_mod_cast (not_le.1 big).le
    have one : 1 ≤ (16 * (B:ℝ)) ^ (γ / d) * (n:ℝ) ^ (-(γ / d)) := by
      rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, one_le_div (by positivity)]; exact Real.rpow_le_rpow n0.le small p0.le
    rw [Finset.univ_eq_empty, sum_empty, sub_zero]
    calc _ ≤ 4 * d ^ 2 * c₂ * 1 := by rw [mul_one]; exact h.vec_small c0 hd h0 h1
      _ ≤ 4 * d ^ 2 * c₂ * ((16 * (B:ℝ)) ^ (γ / d) * (n:ℝ) ^ (-(γ / d))) := by gcongr
      _ = 4 * d ^ 2 * c₂ * (16 * (B:ℝ)) ^ (γ / d) * (n:ℝ) ^ (-(γ / d)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- The mean of vectors in a ball stays in it. -/
lemma mean_ball {S H : Type*} [Fintype S] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : S → H) (β : S → ℝ) (h0 : ∀ s, 0 ≤ β s) (h1 : ∑ s, β s = 1) {δ : ℝ}
    (hr : ∀ s, ‖r s‖ ^ 2 ≤ δ) : ‖∑ s, β s • r s‖ ^ 2 ≤ δ := by
  obtain ⟨s₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero : ∑ s, β s ≠ 0)
  have δ0 : 0 ≤ δ := (sq_nonneg _).trans (hr s₀)
  have : ‖∑ s, β s • r s‖ ≤ √δ := by
    calc _ ≤ ∑ s, ‖β s • r s‖ := norm_sum_le _ _
      _ ≤ ∑ s, β s * √δ := sum_le_sum fun s _ => by rw [norm_smul, Real.norm_of_nonneg (h0 s)]; exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hr s)) (h0 s)
      _ = _ := by rw [← sum_mul, h1, one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (Real.sq_sqrt δ0)

/-- **The kernel law, upper bound.** -/
theorem kernel_law_upper (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c2 : 0 < c₂) : ∃ C, 0 < C ∧ ∀ (κ : (Fin d → ℝ) → ℝ) (c₁ : ℝ), 0 < c₁ → Spectrum σ c₁ c₂ κ →
    ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (x : S → Fin d → ℝ) (y : T → Fin d → ℝ), (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) →
    ∀ (β : ι → S → ℝ) (α : ι → T → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g, ∑ s, β g s = 1) → (∀ g, ∑ t, α g t = 1) →
    ∀ (k : ℕ) (D : ℝ), 1 ≤ k → (∀ v, IsBlend v → (supp v).card ≤ k → energyOf κ x β v - energyOf κ y α v ≤ D) →
    ∀ w, IsBlend w → energyOf κ x β w - energyOf κ y α w ≤ D + C * (k:ℝ) ^ (-(2 * σ / d)) := by
  classical
  obtain ⟨C, C0, hC⟩ := spaces hd hσ c2
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  refine ⟨2048 * C + 4 * d ^ 2 * c₂ * 4 ^ (2 * σ / d), by positivity, fun κ c₁ c0 h ι S T _ _ _ x y cube β α hβ mβ mα k D hk hD w hw => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let φ := h.vec c0 hd
  let b : ι → Lp ℂ 2 (volume : Measure (Fin d → ℝ)) := fun g => ∑ s, β g s • φ (x s)
  let a : ι → Lp ℂ 2 (volume : Measure (Fin d → ℝ)) := fun g => ∑ t, α g t • φ (y t)
  let l : ι → ℝ := fun g => ∑ s, β g s * ‖φ (x s)‖ ^ 2 - ∑ t, α g t * ‖φ (y t)‖ ^ 2
  let G : (ι → ℝ) → ℝ := fun v => ∑ g, v g * l g + ‖blendVec a v‖ ^ 2
  have hG : ConvexOn ℝ Set.univ G := by
    refine ConvexOn.add ⟨convex_univ, fun v _ z _ p q _ _ _ => le_of_eq ?_⟩ ⟨convex_univ, fun v _ z _ p q hp hq hpq => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    · simp only [blendVec_comb, smul_eq_mul]
      have t := norm_add_le (p • blendVec a v) (q • blendVec a z)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at t
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      obtain rfl : q = 1 - p := by linarith
      nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (‖blendVec a v‖ - ‖blendVec a z‖))]
  have win : ∀ v, IsBlend v → energyOf κ x β v - energyOf κ y α v = G v - ‖blendVec b v‖ ^ 2 := fun v hv => by
    rw [h.energy_eq c0 hd x β mβ hv.2, h.energy_eq c0 hd y α mα hv.2]
    simp only [G, l, mul_sub, sum_sub_distrib]; ring
  rw [win w hw]
  by_cases h4 : 4 ≤ k
  · have near : ∀ n, k ≤ n → ∃ (m : ℕ) (c : Fin m → ι → ℝ) (e : Fin m → Lp ℂ 2 (volume : Measure (Fin d → ℝ))), 4 * (m + 1) ≤ n ∧
        ∀ g, ‖b g - ∑ j, c j g • e j‖ ^ 2 ≤ C * (n:ℝ) ^ (-((2 * σ - d) / d)) := fun n hn => by
      obtain ⟨m, c, e, hm, hc⟩ := hC κ c₁ c0 h n (h4.trans hn)
      refine ⟨m, fun j g => ∑ s, β g s * c j (x s), e, hm, fun g => ?_⟩
      have : b g - ∑ j, (∑ s, β g s * c j (x s)) • e j = ∑ s, β g s • (φ (x s) - ∑ j, c j (x s) • e j) := by
        simp only [b, smul_sub, sum_sub_distrib, smul_sum, sum_smul, smul_smul]; congr 1; exact sum_comm
      rw [this]
      exact mean_ball _ _ (hβ g) (mβ g) fun s => hc (x s) (fun i => (cube s i).1) fun i => (cube s i).2
    have p0 : 0 ≤ (2 * σ - d) / d := div_nonneg (by linarith) d0.le
    obtain ⟨v, hv, v1, v2⟩ := hilbert_rounds G hG b (fun n => C * (n:ℝ) ^ (-((2 * σ - d) / d))) hk
      (fun n hn => mul_pos C0 (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _))
      (fun n hn => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos k0 (by exact_mod_cast hn) (by linarith)) C0.le) near w hw
    have low := hD v hv v1
    rw [win v hv] at low
    have pw : 2048 * (C * (k:ℝ) ^ (-((2 * σ - d) / d))) / k = 2048 * C * (k:ℝ) ^ (-(2 * σ / d)) := by
      have : -(2 * σ / d) = -((2 * σ - d) / d) - 1 := by field_simp; ring
      rw [this, Real.rpow_sub_one k0.ne']; ring
    simp only [pw] at v2
    have : 0 ≤ 4 * d ^ 2 * c₂ * 4 ^ (2 * σ / d) * (k:ℝ) ^ (-(2 * σ / d)) := by positivity
    nlinarith
  · have small : (k:ℝ) ≤ 4 := by exact_mod_cast (not_le.1 h4).le
    have one : 1 ≤ (4:ℝ) ^ (2 * σ / d) * (k:ℝ) ^ (-(2 * σ / d)) := by
      rw [Real.rpow_neg k0.le, ← div_eq_mul_inv, one_le_div (by positivity)]; exact Real.rpow_le_rpow k0.le small (by positivity)
    have single : ∀ g, G (Pi.single g 1) ≤ D + 4 * d ^ 2 * c₂ := fun g => by
      have hs : IsBlend (Pi.single g (1:ℝ)) := ⟨fun i => by by_cases e : i = g <;> simp [e], by simp⟩
      have cs : (supp (Pi.single g (1:ℝ))).card ≤ k := by
        have : supp (Pi.single g (1:ℝ)) ⊆ {g} := fun i hi => by by_contra e; simp [supp, Pi.single_apply] at hi e; exact e hi
        exact (card_le_card this).trans (by simpa using hk)
      have low := hD _ hs cs
      rw [win _ hs] at low
      have e : blendVec b (Pi.single g (1:ℝ)) = b g := by simp [blendVec, Pi.single_apply, ite_smul]
      have : ‖b g‖ ^ 2 ≤ 4 * d ^ 2 * c₂ := mean_ball _ _ (hβ g) (mβ g) fun s => h.vec_small c0 hd (fun i => (cube s i).1) fun i => (cube s i).2
      rw [e] at low; linarith
    have jen := hG.map_sum_le (t := univ) (w := w) (p := fun g => Pi.single g (1:ℝ)) (fun g _ => hw.1 g) hw.2 fun _ _ => Set.mem_univ _
    have sg : ∑ g, w g • (Pi.single g (1:ℝ) : ι → ℝ) = w := by ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [sg] at jen
    have : ∑ g, w g • G (Pi.single g 1) ≤ D + 4 * d ^ 2 * c₂ := by
      calc _ ≤ ∑ g, w g * (D + 4 * d ^ 2 * c₂) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (single g) (hw.1 g)
        _ = _ := by rw [← sum_mul, hw.2, one_mul]
    have c4 : 4 * d ^ 2 * c₂ ≤ 4 * d ^ 2 * c₂ * (4 ^ (2 * σ / d) * (k:ℝ) ^ (-(2 * σ / d))) := le_mul_of_one_le_right (by positivity) one
    have : 0 ≤ 2048 * C * (k:ℝ) ^ (-(2 * σ / d)) := by positivity
    nlinarith [sq_nonneg ‖blendVec b w‖]

end BlendAudit
