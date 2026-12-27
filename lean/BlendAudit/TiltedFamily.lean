import BlendAudit.KernelAtoms

/-!
# A balanced family of laws

Every group has the law `(1 - p) (P₁ + P₂) / 2 + p π g + t g (P₁ - P₂)`. The small numbers `t g` are chosen such that the uniform blend is stationary for the quadratic form `K`. If the form is
negative on the changes of the blend, then the uniform blend beats all blends of few groups, and a fixed law between `P₂` and `P₁` lies in between.
-/

open Finset

namespace BlendAudit

variable {S ι : Type*} [Fintype S] [Fintype ι] (K : S → S → ℝ)

/-- The law of group `g`. -/
noncomputable def tiltLaw (P₁ P₂ : S → ℝ) (p : ℝ) (π : ι → S → ℝ) (t : ι → ℝ) (g : ι) (s : S) : ℝ := (1 - p) * ((P₁ s + P₂ s) / 2) + p * π g s + t g * (P₁ s - P₂ s)

lemma crossForm_smul_left (c : ℝ) (μ ν : S → ℝ) : crossForm K (fun s => c * μ s) ν = c * crossForm K μ ν := by
  simp only [crossForm, mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_smul_right (c : ℝ) (μ ν : S → ℝ) : crossForm K μ (fun s => c * ν s) = c * crossForm K μ ν := by
  simp only [crossForm, mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_square (Ks : ∀ s t, K s t = K t s) (μ ν : S → ℝ) : crossForm K (fun s => μ s + ν s) (fun s => μ s + ν s) = crossForm K μ μ + 2 * crossForm K μ ν + crossForm K ν ν := by
  rw [crossForm_add_left, crossForm_add_right, crossForm_add_right, crossForm_symm K Ks ν μ]; ring

set_option maxHeartbeats 1000000 in
/-- **The balanced family.** -/
theorem tilted_reversal (Ks : ∀ s t, K s t = K t s) {L m p G : ℝ} (KL : ∀ s t, |K s t| ≤ L) (m0 : 0 < m) {P₁ P₂ : S → ℝ} (P10 : ∀ s, 0 ≤ P₁ s) (P20 : ∀ s, 0 ≤ P₂ s) (P11 : ∑ s, P₁ s = 1)
    (P21 : ∑ s, P₂ s = 1) (sep : crossForm K P₂ P₂ + 4 * m ≤ crossForm K P₁ P₁)
    {π : ι → S → ℝ} (π0 : ∀ g s, 0 ≤ π g s) (π1 : ∀ g, ∑ s, π g s = 1) (p0 : 0 < p) (p4 : p ≤ 1 / 4) (mL : 2 * m ≤ L) (pL : p * L ≤ m ^ 2 / (16 * L)) (G0 : 0 ≤ G) (Gm : G ≤ m ^ 2 / (4 * L)) {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card ι)
    (neg : ∀ (δ : ι → ℝ) (T : ℝ), ∑ g, δ g = 0 → |T| ≤ ∑ g, |δ g| → crossForm K (fun s => p * ∑ g, δ g * π g s + T * (P₁ s - P₂ s)) (fun s => p * ∑ g, δ g * π g s + T * (P₁ s - P₂ s)) ≤ -(G * ∑ g, δ g ^ 2)) :
    ∃ (t : ι → ℝ) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ (∀ g s, 0 ≤ tiltLaw P₁ P₂ p π t g s) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → crossForm K (fun s => ∑ g, v g * tiltLaw P₁ P₂ p π t g s) (fun s => ∑ g, v g * tiltLaw P₁ P₂ p π t g s) ≤
        crossForm K (fun s => u * P₁ s + (1 - u) * P₂ s) (fun s => u * P₁ s + (1 - u) * P₂ s)) ∧
      ∃ w, IsBlend w ∧ crossForm K (fun s => u * P₁ s + (1 - u) * P₂ s) (fun s => u * P₁ s + (1 - u) * P₂ s) + G / (2 * Fintype.card ι) ≤
        crossForm K (fun s => ∑ g, w g * tiltLaw P₁ P₂ p π t g s) (fun s => ∑ g, w g * tiltLaw P₁ P₂ p π t g s) := by
  classical
  have L0 : 0 < L := by linarith
  have mm : m ^ 2 / L ≤ m / 2 := by rw [div_le_iff₀ L0]; nlinarith
  have mm0 : 0 < m ^ 2 / L := by positivity
  have pL' : p * L ≤ m ^ 2 / L / 16 := pL.trans_eq (by field_simp)
  have Gm' : G ≤ m ^ 2 / L / 4 := Gm.trans_eq (by field_simp)
  replace pL : p * L ≤ m / 8 := by linarith
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hnn
  have n2 : (2:ℝ) * k ≤ n := by rw [hnn]; exact_mod_cast hn
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have n0 : 0 < n := by linarith
  have csum : ∀ a : ℝ, ∑ _g : ι, a = n * a := fun a => by rw [sum_const, card_univ, nsmul_eq_mul]
  have cr : ∀ {μ ν : S → ℝ} {a b : ℝ}, ∑ s, |μ s| ≤ a → ∑ s, |ν s| ≤ b → |crossForm K μ ν| ≤ a * b * L := fun {μ ν a b} ha hb => by
    by_cases hS : Nonempty S
    · obtain ⟨s⟩ := hS
      exact crossForm_abs K KL ((abs_nonneg _).trans (KL s s)) _ _ ha hb
    · rw [not_nonempty_iff] at hS; simp at P11
  have one : ∀ {μ : S → ℝ}, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → ∑ s, |μ s| ≤ 1 := fun h0 h1 => by simp only [abs_of_nonneg (h0 _), h1, le_refl]
  let χ : S → ℝ := fun s => P₁ s - P₂ s
  let om : S → ℝ := fun s => (P₁ s + P₂ s) / 2
  have om0 : ∀ s, 0 ≤ om s := fun s => by have := P10 s; have := P20 s; simp only [om]; linarith
  have om1 : ∑ s, om s = 1 := by simp only [om, ← sum_div, sum_add_distrib, P11, P21]; norm_num
  have χ2 : ∑ s, |χ s| ≤ 2 := by
    calc _ ≤ ∑ s, (P₁ s + P₂ s) := sum_le_sum fun s _ => by have := P10 s; have := P20 s; simp only [χ]; rw [abs_le]; constructor <;> linarith
      _ = 2 := by rw [sum_add_distrib, P11, P21]; norm_num
  let av : S → ℝ := fun s => ∑ g, (1 / n) * π g s
  have av0 : ∀ s, 0 ≤ av s := fun s => sum_nonneg fun g _ => mul_nonneg (by positivity) (π0 g s)
  have av1 : ∑ s, av s = 1 := by
    simp only [av]; rw [sum_comm]; simp only [← mul_sum, π1]; rw [csum]; field_simp
  let M : S → ℝ := fun s => (1 - p) * om s + p * av s
  have cM : ∀ ν, crossForm K M ν = (1 - p) * crossForm K om ν + p * crossForm K av ν := fun ν => by
    simp only [M]; rw [crossForm_add_left, crossForm_smul_left, crossForm_smul_left]
  set I₁ := crossForm K P₁ P₁ with hI1
  set I₂ := crossForm K P₂ P₂ with hI2
  set J := crossForm K P₁ P₂ with hJ
  have J' : crossForm K P₂ P₁ = J := crossForm_symm K Ks _ _
  have half : ∀ ν, crossForm K om ν = (crossForm K P₁ ν + crossForm K P₂ ν) / 2 := fun ν => by
    have : om = fun s => (1 / 2) * (P₁ s + P₂ s) := by ext s; simp only [om]; ring
    rw [this, crossForm_smul_left, crossForm_add_left]; ring
  have sub : ∀ ν, crossForm K ν χ = crossForm K ν P₁ - crossForm K ν P₂ := fun ν => by
    have : χ = fun s => P₁ s + (-1) * P₂ s := by ext s; simp only [χ]; ring
    rw [this, crossForm_add_right, crossForm_smul_right]; ring
  have oχ : crossForm K om χ = (I₁ - I₂) / 2 := by rw [half, sub, sub, J']; ring
  have oo : crossForm K om om = (I₁ + I₂ + 2 * J) / 4 := by
    rw [half, crossForm_symm K Ks P₁ om, crossForm_symm K Ks P₂ om, half, half, J']; ring
  have pL0 : 0 ≤ p * L := by
    have : 0 ≤ 1 * 1 * L := (abs_nonneg _).trans (cr (one P10 P11) (one P10 P11))
    nlinarith
  set b := crossForm K M χ with hb
  have b1 : m ≤ b := by
    have a1 := (abs_le.1 (cr (one av0 av1) χ2)).1
    have : b = (1 - p) * ((I₁ - I₂) / 2) + p * crossForm K av χ := by rw [hb, cM, oχ]
    have h1 : (3 / 4) * (2 * m) ≤ (1 - p) * ((I₁ - I₂) / 2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : p * (-(1 * 2 * L)) ≤ p * crossForm K av χ := mul_le_mul_of_nonneg_left a1 p0.le
    rw [this]; nlinarith
  have b0 : 0 < b := by linarith
  let c : ι → ℝ := fun g => crossForm K M (π g)
  let t : ι → ℝ := fun g => p * ((∑ h, (1 / n) * c h) - c g) / b
  have M0 : ∀ s, 0 ≤ M s := fun s => add_nonneg (mul_nonneg (by linarith) (om0 s)) (mul_nonneg p0.le (av0 s))
  have M1 : ∑ s, M s = 1 := by simp only [M, sum_add_distrib, ← mul_sum, om1, av1]; ring
  have cb : ∀ g, |c g| ≤ L := fun g => by simpa using cr (one M0 M1) (one (π0 g) (π1 g))
  have tb : ∀ g, |t g| ≤ 1 / 4 := fun g => by
    have a1 : |∑ h, (1 / n) * c h| ≤ L := by
      calc _ ≤ ∑ _h : ι, (1 / n) * L := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => by rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (cb h) (by positivity))
        _ = L := by rw [csum]; field_simp
    simp only [t]; rw [abs_div, abs_mul, abs_of_pos p0, abs_of_pos b0, div_le_iff₀ b0]
    calc _ ≤ p * (L + L) := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add a1 (cb g))) p0.le
      _ ≤ _ := by nlinarith
  have ts : ∑ g, (1 / n) * t g = 0 := by
    have : ∀ g, (1 / n) * t g = p / b * ((1 / n) * (∑ h, (1 / n) * c h) - (1 / n) * c g) := fun g => by simp only [t]; ring
    simp only [this]; rw [← mul_sum, sum_sub_distrib, csum]
    have : n * (1 / n * ∑ h, 1 / n * c h) = ∑ h, 1 / n * c h := by field_simp
    rw [this, sub_self, mul_zero]
  let β := tiltLaw P₁ P₂ p π t
  have β0 : ∀ g s, 0 ≤ β g s := fun g s => by
    have a := abs_le.1 (tb g)
    have : β g s = ((1 - p) / 2 + t g) * P₁ s + ((1 - p) / 2 - t g) * P₂ s + p * π g s := by simp only [β, tiltLaw]; ring
    rw [this]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (P10 s)) (mul_nonneg (by linarith) (P20 s))) (mul_nonneg p0.le (π0 g s))
  let w : ι → ℝ := fun _ => 1 / n
  have hw : IsBlend w := ⟨fun _ => by positivity, by simp only [w]; rw [csum]; field_simp⟩
  have mixv : ∀ v : ι → ℝ, ∑ g, v g = 1 → (fun s => ∑ g, v g * β g s) = fun s => M s + (p * ∑ g, (v g - 1 / n) * π g s + (∑ g, (v g - 1 / n) * t g) * (P₁ s - P₂ s)) := fun v hv => by
    ext s
    have h1 : ∑ g, v g * β g s = (∑ g, v g) * ((1 - p) * om s) + p * ∑ g, v g * π g s + (∑ g, v g * t g) * χ s := by
      simp only [β, tiltLaw, mul_add, sum_add_distrib, sum_mul, mul_sum, om, χ]
      congr 1
      · congr 1; exact sum_congr rfl fun g _ => by ring
      · exact sum_congr rfl fun g _ => by ring
    have h2 : ∑ g, (v g - 1 / n) * π g s = ∑ g, v g * π g s - av s := by simp only [sub_mul, sum_sub_distrib, av]
    have h3 : ∑ g, (v g - 1 / n) * t g = ∑ g, v g * t g := by simp only [sub_mul, sum_sub_distrib]; rw [ts, sub_zero]
    rw [h1, h2, h3, hv]; simp only [M, χ]; ring
  have full : ∀ v : ι → ℝ, ∑ g, v g = 1 → crossForm K (fun s => ∑ g, v g * β g s) (fun s => ∑ g, v g * β g s) ≤ crossForm K M M - G * ∑ g, (v g - 1 / n) ^ 2 := fun v hv => by
    have ds : ∑ g, (v g - 1 / n) = 0 := by rw [sum_sub_distrib, hv, csum]; field_simp; ring
    have a := neg (fun g => v g - 1 / n) (∑ g, (v g - 1 / n) * t g) ds (by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((tb g).trans (by norm_num)))
    rw [mixv v hv]
    set ν : S → ℝ := fun s => p * ∑ g, (v g - 1 / n) * π g s + (∑ g, (v g - 1 / n) * t g) * (P₁ s - P₂ s) with hν
    have flat : crossForm K M ν = 0 := by
      have e1 : crossForm K M ν = p * (∑ g, (v g - 1 / n) * c g) + (∑ g, (v g - 1 / n) * t g) * b := by
        simp only [hν]; rw [crossForm_add_right, crossForm_smul_right, crossForm_smul_right, crossForm_sum_right K Ks]
      have e2 : (∑ g, (v g - 1 / n) * t g) * b = p * (∑ h, (1 / n) * c h) * ∑ g, (v g - 1 / n) - p * ∑ g, (v g - 1 / n) * c g := by
        set m₀ := ∑ h, (1 / n) * c h with hm₀
        have : ∀ g, (v g - 1 / n) * t g * b = p * m₀ * (v g - 1 / n) - p * ((v g - 1 / n) * c g) := fun g => by simp only [t]; rw [← hm₀]; field_simp
        rw [sum_mul]; simp only [this]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      rw [e1, e2, ds]; ring
    rw [crossForm_square K Ks M ν, flat]; linarith
  have atw : crossForm K (fun s => ∑ g, w g * β g s) (fun s => ∑ g, w g * β g s) = crossForm K M M := by
    rw [mixv w hw.2]; simp [w]
  -- a law between the two
  set gap := G / (2 * n) with hgap
  have gap0 : 0 ≤ gap := by positivity
  have gapm : gap ≤ m ^ 2 / L / 4 := by
    refine le_trans ?_ Gm'; rw [hgap, div_le_iff₀ (by positivity)]; nlinarith
  have MM : |crossForm K M M - crossForm K om om| ≤ 5 * (m ^ 2 / L / 16) := by
    let η : S → ℝ := fun s => av s - om s
    have η2 : ∑ s, |η s| ≤ 2 := by
      calc _ ≤ ∑ s, (av s + om s) := sum_le_sum fun s _ => by have := av0 s; have := om0 s; simp only [η]; rw [abs_le]; constructor <;> linarith
        _ = 2 := by rw [sum_add_distrib, av1, om1]; norm_num
    have e : M = fun s => om s + p * η s := by ext s; simp only [M, η]; ring
    have x : crossForm K M M - crossForm K om om = 2 * (p * crossForm K om η) + p * (p * crossForm K η η) := by
      rw [e, crossForm_square K Ks om fun s => p * η s, crossForm_smul_left, crossForm_smul_right, crossForm_smul_right]; ring
    have a1 := cr (one om0 om1) η2
    have a2 := cr η2 η2
    rw [x]
    calc _ ≤ 2 * (p * (1 * 2 * L)) + p * (p * (2 * 2 * L)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos p0]; gcongr
      _ = 4 * (p * L) + p * (4 * (p * L)) := by ring
      _ ≤ 4 * (m ^ 2 / L / 16) + 1 / 4 * (4 * (m ^ 2 / L / 16)) := by gcongr
      _ = _ := by ring
  have MM' := abs_le.1 MM
  set s := m / (4 * L) with hs
  have s0 : 0 < s := by positivity
  have s8 : s ≤ 1 / 8 := by rw [hs, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨u, hu', eu⟩ : ∃ u ∈ Set.Icc (1 / 2 - s) (1 / 2 + s), crossForm K (fun s => u * P₁ s + (1 - u) * P₂ s) (fun s => u * P₁ s + (1 - u) * P₂ s) = crossForm K M M - gap := by
    have form : ∀ u : ℝ, crossForm K (fun s => u * P₁ s + (1 - u) * P₂ s) (fun s => u * P₁ s + (1 - u) * P₂ s) = u ^ 2 * I₁ + 2 * u * (1 - u) * J + (1 - u) ^ 2 * I₂ := fun u => by
      simp only [crossForm_add_left, crossForm_add_right, crossForm_smul_left, crossForm_smul_right, J']; ring
    simp only [form]
    have cont : ContinuousOn (fun u : ℝ => u ^ 2 * I₁ + 2 * u * (1 - u) * J + (1 - u) ^ 2 * I₂) (Set.Icc (1 / 2 - s) (1 / 2 + s)) := by fun_prop
    have c1 := abs_le.1 (cr (one P10 P11) (one P10 P11))
    have c2 := abs_le.1 (cr (one P20 P21) (one P20 P21))
    have c3 := abs_le.1 (cr (one P10 P11) (one P20 P21))
    rw [← hI1] at c1; rw [← hI2] at c2; rw [← hJ] at c3
    have sm : s * m = m ^ 2 / L / 4 := by rw [hs]; field_simp
    have sL : s ^ 2 * L = m ^ 2 / L / 16 := by rw [hs]; field_simp; ring
    have up : s * (4 * m) ≤ s * (I₁ - I₂) := mul_le_mul_of_nonneg_left (by linarith) s0.le
    have q1 : s ^ 2 * (I₁ + I₂ - 2 * J) ≤ s ^ 2 * (4 * L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have q2 : s ^ 2 * (-(4 * L)) ≤ s ^ 2 * (I₁ + I₂ - 2 * J) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [oo] at MM'
    refine intermediate_value_Icc (by linarith) cont ⟨?_, ?_⟩
    · have : (1 / 2 - s) ^ 2 * I₁ + 2 * (1 / 2 - s) * (1 - (1 / 2 - s)) * J + (1 - (1 / 2 - s)) ^ 2 * I₂ = (I₁ + I₂ + 2 * J) / 4 - s * (I₁ - I₂) + s ^ 2 * (I₁ + I₂ - 2 * J) := by ring
      rw [this]; linarith
    · have : (1 / 2 + s) ^ 2 * I₁ + 2 * (1 / 2 + s) * (1 - (1 / 2 + s)) * J + (1 - (1 / 2 + s)) ^ 2 * I₂ = (I₁ + I₂ + 2 * J) / 4 + s * (I₁ - I₂) + s ^ 2 * (I₁ + I₂ - 2 * J) := by ring
      rw [this]; linarith
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  refine ⟨t, u, hu.1, hu.2, β0, fun v hv hc => ?_, w, hw, ?_⟩
  · have many : 1 / (2 * n) ≤ ∑ g, (v g - 1 / n) ^ 2 := by
      have sub : ∑ g ∈ (supp v)ᶜ, (v g - 1 / n) ^ 2 ≤ ∑ g, (v g - 1 / n) ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have val : ∑ g ∈ (supp v)ᶜ, (v g - 1 / n) ^ 2 = ((supp v)ᶜ.card : ℝ) * (1 / n) ^ 2 := by
        rw [← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun g hg => ?_
        have : v g = 0 := by by_contra e; exact (mem_compl.1 hg) (by simp [supp, e])
        rw [this]; ring
      have big : n / 2 ≤ ((supp v)ᶜ.card : ℝ) := by
        have c := card_compl_add_card (supp v)
        have : Fintype.card ι ≤ 2 * (supp v)ᶜ.card := by omega
        have : n ≤ 2 * ((supp v)ᶜ.card : ℝ) := by rw [hnn]; exact_mod_cast this
        linarith
      calc _ = n / 2 * (1 / n) ^ 2 := by field_simp
        _ ≤ ((supp v)ᶜ.card : ℝ) * (1 / n) ^ 2 := by gcongr
        _ ≤ _ := by rw [← val]; exact sub
    rw [eu]
    have := full v hv.2
    have : gap ≤ G * ∑ g, (v g - 1 / n) ^ 2 := by rw [hgap, div_eq_mul_one_div]; gcongr
    linarith
  · rw [eu, atw]; linarith

end BlendAudit
