import BlendAudit.PowerLaw

/-!
# A certificate that adapts to the data

If the score laws of `B` lie within the distance `d` of an affine space of dimension `r`, in the norm of the kernel, then some blend of at most `r + 2` groups loses at most `d² / (2 p (1 - p))`.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] {γ : ℝ}

/-- The energy of a signed measure without mass is minus a squared length. -/
lemma Score.far_neutral (M : Score ι S) (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ (φ : S → Lp ℂ 2 (volume : Measure (Fin 1 → ℝ))) (c : ℝ), 0 < c ∧ ∀ μ : S → ℝ, ∑ s, μ s = 0 → crossForm (M.far γ) μ μ = -(c * ‖∑ s, μ s • φ s‖ ^ 2) := by
  obtain ⟨c₂, -, h⟩ := power_spectrum h0 h1
  have k0 := power_kern_pos h0 h1
  set K := kern (powerDensity γ) fun _ => 1 with hK
  let φ : S → Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := fun s => h.vec one_pos le_rfl fun _ => M.x s
  refine ⟨φ, 1 / K, by positivity, fun μ hμ => ?_⟩
  have kk : ∀ s t, K * M.far γ s t = (‖φ s‖ ^ 2 + ‖φ t‖ ^ 2) / 2 - inner ℝ (φ s) (φ t) := fun s t => by
    have a := h.dist_vec one_pos le_rfl (fun _ => M.x s) (fun _ => M.x t)
    have b : ‖φ s - φ t‖ ^ 2 = ‖φ s‖ ^ 2 - 2 * inner ℝ (φ s) (φ t) + ‖φ t‖ ^ 2 := norm_sub_sq_real _ _
    have e : (fun _ : Fin 1 => M.x s) - (fun _ => M.x t) = fun _ => M.x s - M.x t := rfl
    rw [e, power_kern h0] at a
    have : ‖φ s - φ t‖ ^ 2 = 2 * (|M.x s - M.x t| ^ (1 + γ) * K) := a
    unfold Score.far; linarith
  have key : K * crossForm (M.far γ) μ μ = -‖∑ s, μ s • φ s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    unfold crossForm
    have p1 : ∑ s, ∑ t, μ s * μ t * ‖φ s‖ ^ 2 = 0 := sum_eq_zero fun s _ => by
      have : ∑ t, μ s * μ t * ‖φ s‖ ^ 2 = μ s * ‖φ s‖ ^ 2 * ∑ t, μ t := by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      rw [this, hμ, mul_zero]
    have p2 : ∑ s, ∑ t, μ s * μ t * ‖φ t‖ ^ 2 = 0 := by rw [sum_comm, ← p1]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    calc _ = ∑ s, ∑ t, (μ s * μ t * ‖φ s‖ ^ 2 / 2 + μ s * μ t * ‖φ t‖ ^ 2 / 2 - μ s * (μ t * inner ℝ (φ s) (φ t))) := by
          rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
          have := kk s t
          calc _ = μ s * μ t * (K * M.far γ s t) := by ring
            _ = _ := by rw [this]; ring
      _ = -∑ s, ∑ t, μ s * (μ t * inner ℝ (φ s) (φ t)) := by simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, p1, p2]; ring
      _ = _ := by congr 1; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have : crossForm (M.far γ) μ μ = 1 / K * (K * crossForm (M.far γ) μ μ) := by field_simp
  rw [this, key]; ring

/-- The core: `r` directions need `r + 1` groups. -/
lemma adaptive_core (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) {r : ℕ} (c : Fin r → ι → ℝ) (b₀ : T → ℝ) (e : Fin r → T → ℝ) {d : ℝ}
    (mz : ∀ g, ∑ t, (B.β g t - b₀ t - ∑ j, c j g * e j t) = 0)
    (near : ∀ g, -crossForm (B.far γ) (fun t => B.β g t - b₀ t - ∑ j, c j g * e j t) (fun t => B.β g t - b₀ t - ∑ j, c j g * e j t) ≤ d ^ 2) {w : ι → ℝ} (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ r + 1 ∧ (∀ j, ∑ g, v g * c j g = ∑ g, w g * c j g) ∧
      crossForm (B.far γ) (mix B.β w) (mix B.β w) - crossForm (A.far γ) (mix A.β w) (mix A.β w) ≤ crossForm (B.far γ) (mix B.β v) (mix B.β v) - crossForm (A.far γ) (mix A.β v) (mix A.β v) + d ^ 2 := by
  obtain ⟨l, Q, cQ, eQ⟩ := A.far_convex h0 h1
  obtain ⟨φ, a, a0, hφ⟩ := B.far_neutral h0 h1
  let δ : ι → T → ℝ := fun g t => B.β g t - b₀ t - ∑ j, c j g * e j t
  let z : T → ℝ := fun t => b₀ t + ∑ j, (∑ g, w g * c j g) * e j t
  let K := B.far γ
  let G : (ι → ℝ) → ℝ := fun v => ∑ g, v g * (2 * crossForm K z (δ g) - l g) + Q v
  have cG : ConvexOn ℝ Set.univ G := by
    have : ConvexOn ℝ Set.univ fun v : ι → ℝ => ∑ g, v g * (2 * crossForm K z (δ g) - l g) := by simpa using lin_convex (fun g => 2 * crossForm K z (δ g) - l g) 1
    exact this.add cQ
  let ℓ : Option (Fin r) → (ι → ℝ) →ₗ[ℝ] ℝ
    | none => total
    | some j => lin (c j)
  have hcv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i); have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ none (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1 (cG.subset (Set.subset_univ _) hcv)
  have hv : IsBlend v := ⟨v1, by have := v2 none; simpa [ℓ, hw.2] using this⟩
  have same : ∀ j, ∑ g, v g * c j g = ∑ g, w g * c j g := fun j => by simpa [ℓ] using v2 (some j)
  have parts : ∀ u, IsBlend u → (∀ j, ∑ g, u g * c j g = ∑ g, w g * c j g) → mix B.β u = fun t => z t + mix δ u t := fun u hu hc => by
    funext t
    have : mix δ u t = mix B.β u t - b₀ t - ∑ j, (∑ g, u g * c j g) * e j t := by
      simp only [mix, δ, mul_sub, sum_sub_distrib, ← sum_mul, hu.2, one_mul]
      congr 1; simp only [mul_sum, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun g _ => by ring
    rw [this]; simp only [z, hc]; ring
  have sym : ∀ s t, K s t = K t s := fun s t => by show |_| ^ _ = |_| ^ _; rw [abs_sub_comm]
  have form : ∀ u, IsBlend u → (∀ j, ∑ g, u g * c j g = ∑ g, w g * c j g) → crossForm K (mix B.β u) (mix B.β u) - crossForm (A.far γ) (mix A.β u) (mix A.β u) = crossForm K z z + G u + crossForm K (mix δ u) (mix δ u) := fun u hu hc => by
    rw [parts u hu hc, eQ u hu.2, crossForm_add_left K z (mix δ u), crossForm_add_right K z z (mix δ u), crossForm_add_right K (mix δ u) z (mix δ u), crossForm_symm K sym (mix δ u) z, crossForm_mix_right K δ u z]
    simp only [G, mul_sub, sum_sub_distrib]
    have : ∑ g, u g * (2 * crossForm K z (δ g)) = 2 * ∑ g, u g * crossForm K z (δ g) := by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    rw [this]; ring
  have mass : ∀ u, ∑ t, mix δ u t = 0 := fun u => by
    have := sum_mix δ (fun _ => 1) u
    simp only [mul_one] at this
    rw [this]; exact sum_eq_zero fun g _ => by rw [mz g, mul_zero]
  have up : crossForm K (mix δ w) (mix δ w) ≤ 0 := by rw [hφ _ (mass w)]; have := sq_nonneg ‖∑ s, mix δ w s • φ s‖; nlinarith
  have lo : -d ^ 2 ≤ crossForm K (mix δ v) (mix δ v) := by
    rw [hφ _ (mass v), neg_le_neg_iff]
    let ψ : ι → Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := fun g => ∑ t, δ g t • φ t
    have each : ∀ g, ‖ψ g‖ ≤ |d| / √a := fun g => by
      have n := near g
      rw [hφ _ (mz g), neg_neg] at n
      rw [le_div_iff₀ (Real.sqrt_pos.2 a0)]
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg d) |>.2
      rw [mul_pow, Real.sq_sqrt a0.le, sq_abs]; linarith
    have s : ∑ t, mix δ v t • φ t = ∑ g, v g • ψ g := by
      simp only [mix, ψ, sum_smul, smul_sum, smul_smul]; exact sum_comm
    have b : ‖∑ g, v g • ψ g‖ ≤ |d| / √a := by
      calc _ ≤ ∑ g, v g * (|d| / √a) := (norm_sum_le _ _).trans (sum_le_sum fun g _ => by rw [norm_smul, Real.norm_of_nonneg (hv.1 g)]; exact mul_le_mul_of_nonneg_left (each g) (hv.1 g))
        _ = _ := by rw [← sum_mul, hv.2, one_mul]
    rw [s]
    calc _ ≤ a * (|d| / √a) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) a0.le
      _ = _ := by rw [div_pow, Real.sq_sqrt a0.le, sq_abs]; field_simp
  refine ⟨v, hv, by simpa using v3, same, ?_⟩
  have fw := form w hw fun _ => rfl
  have fv := form v hv same
  show crossForm K _ _ - _ ≤ crossForm K _ _ - _ + _
  rw [fw, fv]; linarith

/-- The gain of a calibrated score is half of its energy over the share of pairs. -/
lemma Score.gain_calibrated (M : Score ι S) (h0 : 0 ≤ γ) (cal : ∀ g, M.calErr g = 0) {v : ι → ℝ} (hv : IsBlend v) : M.gain γ v = crossForm (M.far γ) (mix M.β v) (mix M.β v) / (2 * (M.prev v * (1 - M.prev v))) := by
  have e : ∀ g s, M.err g s = 0 := fun g s => abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg _).1 (cal g) s (mem_univ s))
  have z : crossForm (M.lead γ) (mix M.err v) (mix M.β v) = 0 := by unfold crossForm mix; simp [e]
  unfold Score.gain
  rw [M.gain_num h0 v hv.1, z, add_zero, div_div]

/-- **The certificate.** With `r` directions, `r + 2` groups are enough. -/
theorem adaptive_certificate (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (cA : ∀ g, A.calErr g = 0) (cB : ∀ g, B.calErr g = 0)
    {r : ℕ} (c : Fin r → ι → ℝ) (b₀ : T → ℝ) (e : Fin r → T → ℝ) {d : ℝ} (mz : ∀ g, ∑ t, (B.β g t - b₀ t - ∑ j, c j g * e j t) = 0)
    (near : ∀ g, -crossForm (B.far γ) (fun t => B.β g t - b₀ t - ∑ j, c j g * e j t) (fun t => B.β g t - b₀ t - ∑ j, c j g * e j t) ≤ d ^ 2)
    {w : ι → ℝ} (hw : IsBlend w) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ r + 2 ∧ B.gain γ w - A.gain γ w ≤ B.gain γ v - A.gain γ v + d ^ 2 / (2 * (B.prev w * (1 - B.prev w))) := by
  have ext : ∀ g t, ∑ j : Fin (r + 1), (Fin.cons (fun g => ∑ s, B.pos g s) c : Fin (r + 1) → ι → ℝ) j g * (Fin.cons (fun _ => 0) e : Fin (r + 1) → T → ℝ) j t = ∑ j, c j g * e j t := fun g t => by
    rw [Fin.sum_univ_succ]; simp
  obtain ⟨v, hv, cv, same, le⟩ := adaptive_core h0 h1 A B (Fin.cons (fun g => ∑ s, B.pos g s) c) b₀ (Fin.cons (fun _ => 0) e) (d := d) (by simpa only [ext] using mz) (by simpa only [ext] using near) hw
  have pv : B.prev v = B.prev w := by simpa [Score.prev] using same 0
  have pAB : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB]
  have P : 0 < 2 * (B.prev w * (1 - B.prev w)) := by have := mul_pos p0 (sub_pos.2 p1); linarith
  refine ⟨v, hv, cv, ?_⟩
  rw [B.gain_calibrated h0 cB hw, A.gain_calibrated h0 cA hw, B.gain_calibrated h0 cB hv, A.gain_calibrated h0 cA hv, pAB, pAB, pv, ← sub_div, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right le P.le

/-- **The certificate for one common outcome rate**, where `r + 1` groups are enough. -/
theorem adaptive_certificate_equal (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) {p : ℝ} (hA : ∀ g, ∑ s, A.pos g s = p) (hB : ∀ g, ∑ s, B.pos g s = p) (p0 : 0 < p) (p1 : p < 1) (cA : ∀ g, A.calErr g = 0) (cB : ∀ g, B.calErr g = 0)
    {r : ℕ} (c : Fin r → ι → ℝ) (b₀ : T → ℝ) (e : Fin r → T → ℝ) {d : ℝ} (mz : ∀ g, ∑ t, (B.β g t - b₀ t - ∑ j, c j g * e j t) = 0)
    (near : ∀ g, -crossForm (B.far γ) (fun t => B.β g t - b₀ t - ∑ j, c j g * e j t) (fun t => B.β g t - b₀ t - ∑ j, c j g * e j t) ≤ d ^ 2) {w : ι → ℝ} (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ r + 1 ∧ B.gain γ w - A.gain γ w ≤ B.gain γ v - A.gain γ v + d ^ 2 / (2 * (p * (1 - p))) := by
  obtain ⟨v, hv, cv, -, le⟩ := adaptive_core h0 h1 A B c b₀ e mz near hw
  have pA : ∀ v, IsBlend v → A.prev v = p := fun v hv => by simp only [Score.prev, hA, ← sum_mul, hv.2, one_mul]
  have pB : ∀ v, IsBlend v → B.prev v = p := fun v hv => by simp only [Score.prev, hB, ← sum_mul, hv.2, one_mul]
  have P : 0 < 2 * (p * (1 - p)) := by have := mul_pos p0 (sub_pos.2 p1); linarith
  refine ⟨v, hv, cv, ?_⟩
  rw [B.gain_calibrated h0 cB hw, A.gain_calibrated h0 cA hw, B.gain_calibrated h0 cB hv, A.gain_calibrated h0 cA hv, pA w hw, pB w hw, pA v hv, pB v hv, ← sub_div, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right le P.le

end BlendAudit
