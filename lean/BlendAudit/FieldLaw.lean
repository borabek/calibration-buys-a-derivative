import BlendAudit.FieldFamily
import BlendAudit.KernelLawLower

/-!
# Hidden wins with calibration error, lower bound

Copies of the error pattern sit on a lattice, in mirrored pairs, one pair for each group. If the kernel has a density of order `σ` and the calibration error is at most `ε`, the hidden win can be of order
`k ^ (-(2 σ / d)) + ε k ^ (-((2 σ - 1) / d))`. The kernel `|z| ^ q` has `2 σ = d + q`.
-/

open Finset

namespace BlendAudit

variable {d : ℕ} {Φ : (Fin d → ℝ) → Fin d → ℝ} {σ c₁ c₂ : ℝ} {dens : (Fin d → ℝ) → ℝ}

/-- The matrix of the concordance for errors `ϵ` along one axis. -/
noncomputable def errKer {S : Type*} (Φ : (Fin d → ℝ) → Fin d → ℝ) (i₀ : Fin d) (x : S → Fin d → ℝ) (ϵ : S → ℝ) (s t : S) : ℝ := fieldKer Φ (x s - x t) + (ϵ s - ϵ t) * Φ (x s - x t) i₀

lemma errKer_symm (odd : ∀ z, Φ (-z) = -Φ z) {S : Type*} (i₀ : Fin d) (x : S → Fin d → ℝ) (ϵ : S → ℝ) (s t : S) : errKer Φ i₀ x ϵ s t = errKer Φ i₀ x ϵ t s := by
  unfold errKer; rw [← neg_sub (x t), fieldKer_neg odd, odd, Pi.neg_apply]; ring

/-- The concordance is the form of this matrix. -/
lemma conc_form {S ι : Type*} [Fintype S] [Fintype ι] (i₀ : Fin d) (x : S → Fin d → ℝ) (ϵ : S → ℝ) (β : ι → S → ℝ) (v : ι → ℝ) :
    fieldConc Φ x β (fun _ s => x s + ϵ s • Pi.single i₀ 1) v = crossForm (errKer Φ i₀ x ϵ) (fun s => ∑ g, v g * β g s) (fun s => ∑ g, v g * β g s) := by
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have e : ((x s + ϵ s • Pi.single i₀ 1) - (x t + ϵ t • Pi.single i₀ 1)) ⬝ᵥ Φ (x s - x t) = errKer Φ i₀ x ϵ s t := by
    have b : (x s + ϵ s • Pi.single i₀ 1) - (x t + ϵ t • Pi.single i₀ 1) = (x s - x t) + (ϵ s - ϵ t) • (Pi.single i₀ (1:ℝ) : Fin d → ℝ) := by rw [sub_smul]; abel
    rw [b, add_dotProduct, smul_dotProduct, single_dotProduct]; simp [errKer, fieldKer]
  simp only [e, ← sum_mul, ← mul_sum]

/-- The form of a signed measure without total mass. -/
lemma errKer_square (odd : ∀ z, Φ (-z) = -Φ z) {S : Type*} [Fintype S] (i₀ : Fin d) (x : S → Fin d → ℝ) (ϵ ν : S → ℝ) (neg : crossForm (fun s t => fieldKer Φ (x s - x t)) ν ν ≤ 0) :
    crossForm (errKer Φ i₀ x ϵ) ν ν ≤ 2 * ∑ s, ν s * ϵ s * ∑ t, ν t * Φ (x s - x t) i₀ := by
  have sw : ∑ s, ∑ t, ν s * ν t * (ϵ t * Φ (x s - x t) i₀) = -∑ s, ∑ t, ν s * ν t * (ϵ s * Φ (x s - x t) i₀) := by
    rw [sum_comm]; simp only [← sum_neg_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [← neg_sub (x s), odd, Pi.neg_apply]; ring
  have e : crossForm (errKer Φ i₀ x ϵ) ν ν = crossForm (fun s t => fieldKer Φ (x s - x t)) ν ν + (∑ s, ∑ t, ν s * ν t * (ϵ s * Φ (x s - x t) i₀) - ∑ s, ∑ t, ν s * ν t * (ϵ t * Φ (x s - x t) i₀)) := by
    simp only [crossForm, errKer, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have f : ∑ s, ν s * ϵ s * ∑ t, ν t * Φ (x s - x t) i₀ = ∑ s, ∑ t, ν s * ν t * (ϵ s * Φ (x s - x t) i₀) := by
    simp only [mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  rw [e, sw, f]; linarith

/-- The forms of the corners and of the centre. -/
lemma outer_forms (odd : ∀ z, Φ (-z) = -Φ z) {M : ℕ} {R : Type} [Fintype R] (i₀ : Fin d) (a h τ : ℝ) (z : R → Fin d → ℝ) (f : R → ℝ) :
    let K := errKer Φ i₀ (sitePt (M := M) a h z) (siteErr τ f)
    crossForm K (outerLaw true) (outerLaw true) = fieldKer Φ (fun _ => 1) / 2 ∧ crossForm K (outerLaw false) (outerLaw false) = 0 := by
  intro K
  have val : ∀ b b' : Bool, crossForm K (outerLaw b) (outerLaw b') = ∑ s, outerLaw b s * ∑ t, outerLaw b' t * K s t := fun b b' => by
    simp only [crossForm, mul_sum]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have k : ∀ o o' : Bool × Bool, K (.inl o) (.inl o') = fieldKer Φ (outerPt d o - outerPt d o') := fun o o' => by
    simp only [K, errKer, siteErr, sitePt, Sum.elim_inl, sub_self, zero_mul, add_zero]
  have e1 : outerPt d (true, true) - outerPt d (true, false) = fun _ => 1 := by ext i; simp [outerPt, sgn]; norm_num
  have e2 : outerPt d (true, false) - outerPt d (true, true) = -fun _ => 1 := by rw [← e1, neg_sub]
  have e3 : ∀ σ σ', outerPt d (false, σ) - outerPt d (false, σ') = 0 := fun σ σ' => by ext i; simp [outerPt]
  constructor
  · simp only [val, sum_outer, k, sub_self, fieldKer_zero, e1, e2, fieldKer_neg odd]; ring
  · simp only [val, sum_outer, k, e3, fieldKer_zero]; ring

set_option maxHeartbeats 1000000 in
/-- **A hidden win from calibration error.** -/
theorem error_law_lower (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c1 : 0 < c₁) (spec : Spectrum σ c₁ c₂ dens) {η C : ℝ} {D : ℕ} (hη : η = 2 * σ - d - 1) (η0 : 0 < η) (C0 : 0 < C) (hΦ : IsField Φ η D C)
    (ker : ∀ z, fieldKer Φ z = kern dens z) : ∃ c, 0 < c ∧ ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ) (u : S → Fin d → ℝ), (∀ s, InCube (x s)) ∧ (∀ s, InCube (u s)) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * u s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ g, ∑ s, β g s * euclid (u s - x s) ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β (fun _ => u) v - fieldSpread Φ x α v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * (ε * (k:ℝ) ^ (-(1 + η / d))) ≤ fieldConc Φ x β (fun _ => u) w - fieldSpread Φ x α w := by
  classical
  have odd := hΦ.odd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0:ℝ) < d := by linarith
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨R, iR, z, ρ, f, κ, κ0, ρ0, ρ1, z1, f1, mom, self⟩ := field_acts hd hσ c1 spec odd ker i₀ D
  rw [← hη] at self
  have far := pattern_far C0.le hΦ i₀ ρ0 ρ1 z1 f1 mom
  obtain ⟨C₀, C00, hC₀⟩ := lattice_sum d
  set E := fieldKer Φ (fun _ => 1) with hE
  have E0 : 0 < E := by
    obtain ⟨g, g0, hg⟩ := kern_corner hd hσ c1
    rw [hE, ker]; exact lt_of_lt_of_le g0 (hg dens c₂ spec)
  have kb : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → |fieldKer Φ z| ≤ d * C := fun z hz => by
    calc _ ≤ ∑ _i : Fin d, 1 * C := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm z i).trans hz) (hΦ.bdd z hz i) (abs_nonneg _) zero_le_one)
      _ = _ := by simp
  set m := E / 8 with hm
  have m0 : 0 < m := by positivity
  set L := d * C + C with hL
  have L0 : 0 < L := by positivity
  have mL : 2 * m ≤ L := by
    have := (le_abs_self _).trans (kb (fun _ => 1) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp))
    rw [hm, hL]; linarith
  set p := min (1 / 4) (min (m ^ 2 / (16 * L ^ 2)) (m ^ 2 / (2 * κ * L))) with hp
  have p0 : 0 < p := by positivity
  have p4 : p ≤ 1 / 4 := min_le_left _ _
  have pL : p * L ≤ m ^ 2 / (16 * L) := by
    have : p ≤ m ^ 2 / (16 * L ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc p * L ≤ m ^ 2 / (16 * L ^ 2) * L := by gcongr
      _ = _ := by field_simp
  have pκ : p * κ ≤ m ^ 2 / (2 * L) := by
    have : p ≤ m ^ 2 / (2 * κ * L) := (min_le_right _ _).trans (min_le_right _ _)
    calc p * κ ≤ m ^ 2 / (2 * κ * L) * κ := by gcongr
      _ = _ := by field_simp
  set θ := min (1 / 4) (κ * p / (8 * C * (C₀ + 4))) with hθ
  have θ0 : 0 < θ := by positivity
  have θ4 : θ ≤ 1 / 4 := min_le_left _ _
  have θd : (4 * θ) ^ (2 * d) ≤ 4 * θ := pow_le_of_le_one (by positivity) (by linarith) (by omega)
  have θC : C * (4 * θ) ^ (2 * d) * (C₀ + 4) ≤ κ * p / 2 := by
    have : θ ≤ κ * p / (8 * C * (C₀ + 4)) := min_le_right _ _
    calc _ ≤ C * (4 * θ) * (C₀ + 4) := by gcongr
      _ ≤ C * (4 * (κ * p / (8 * C * (C₀ + 4)))) * (C₀ + 4) := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨p ^ 2 * κ * (θ / 64) ^ η / (4 * 4 ^ d), by positivity, fun k ε hk ε0 ε1 => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  -- the lattice
  set y := (k:ℝ) ^ ((d:ℝ)⁻¹) with hy
  have y1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  have yd : y ^ d = k := Real.rpow_inv_natCast_pow k0.le (by omega)
  set M := ⌈2 * y⌉₊ with hM
  have M1 : 2 * y ≤ M := Nat.le_ceil _
  have M2 : (M:ℝ) ≤ 4 * y := by have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * y); linarith
  have M0 : (0:ℝ) < M := by linarith
  have M3 : (1:ℝ) ≤ M := by linarith
  set a : ℝ := 1 / (16 * M) with ha
  have a0 : 0 < a := by positivity
  have aM : a * M = 1 / 16 := by rw [ha]; field_simp
  have a8 : a ≤ 1 / 16 := by nlinarith
  set h := θ * a with hh
  have h00 : 0 < h := by positivity
  have h32 : h ≤ 1 / 32 := by rw [hh]; nlinarith
  let ι := Fin d → Fin M
  have cι : Fintype.card ι = M ^ d := by simp [ι]
  have hn : 2 * k ≤ Fintype.card ι := by
    have : (2:ℝ) * k ≤ (M:ℝ) ^ d := by
      calc (2:ℝ) * k ≤ 2 ^ d * y ^ d := by rw [yd]; gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (2 * y) ^ d := (mul_pow _ _ _).symm
        _ ≤ _ := by gcongr
    rw [cι]; exact_mod_cast this
  let x : Site d M R → Fin d → ℝ := sitePt a h z
  let ϵ : Site d M R → ℝ := siteErr ε f
  let K := errKer Φ i₀ x ϵ
  -- places
  have sz : ∀ (b : Bool) r i, |sgn b * h * z r i| ≤ 1 / 32 := fun b r i => by
    rw [abs_mul, abs_mul, sgn_abs, one_mul, abs_of_pos h00]
    exact (mul_le_of_le_one_right h00.le ((norm_le_pi_norm (z r) i).trans (z1 r))).trans h32
  have ns : ∀ (j : ι × Bool) i, 1 / 4 ≤ |nodePt a j i - 1 / 2| ∧ |nodePt a j i - 1 / 2| ≤ 5 / 16 := fun j i => by
    have g : (((j.1 i : ℕ) : ℝ) + 1) ≤ M := by exact_mod_cast (j.1 i).2
    have e : nodePt a j i - 1 / 2 = sgn j.2 * (a * (4 * M + ((j.1 i : ℕ) : ℝ) + 1)) := by
      simp only [nodePt, node, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sgn]; push_cast; split_ifs <;> push_cast <;> ring
    have a1 : a * (4 * M) = 1 / 4 := by linarith
    have a2 : a * (((j.1 i : ℕ) : ℝ) + 1) ≤ 1 / 16 := by rw [← aM]; gcongr
    have a3 : 0 ≤ a * (((j.1 i : ℕ) : ℝ) + 1) := by positivity
    have a4 : a * (4 * M + ((j.1 i : ℕ) : ℝ) + 1) = a * (4 * M) + a * (((j.1 i : ℕ) : ℝ) + 1) := by ring
    rw [e, abs_mul, sgn_abs, one_mul, abs_of_nonneg (by positivity), a4]; constructor <;> linarith
  have cc : ∀ j : ι × Bool, InCube (nodePt a j) := fun j i => by have := abs_le.1 (ns j i).2; constructor <;> linarith
  have cy : ∀ (j : ι × Bool) r, InCube (nodePt a j + (sgn j.2 * h) • z r) := fun j r i => by
    have a1 := abs_le.1 (ns j i).2; have a2 := abs_le.1 (sz j.2 r i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor <;> linarith
  have oe : ∀ (o : Bool × Bool) i, |outerPt d o i - 1 / 2| = if o.1 then 1 / 2 else 0 := fun o i => by
    have : outerPt d o i - 1 / 2 = sgn o.2 * (if o.1 then 1 / 2 else 0) := by simp only [outerPt]; ring
    rw [this, abs_mul, sgn_abs, one_mul]; split_ifs <;> norm_num [abs_of_pos]
  have cX : ∀ o, InCube (outerPt d o) := fun o i => by
    have a1 : |outerPt d o i - 1 / 2| ≤ 1 / 2 := by rw [oe]; split_ifs <;> norm_num
    have := abs_le.1 a1; constructor <;> linarith
  have away : ∀ o (j : ι × Bool), 1 / 8 ≤ ‖outerPt d o - nodePt a j‖ := fun o j => by
    refine le_trans ?_ (norm_le_pi_norm _ i₀)
    have a1 := oe o i₀; have a2 := ns j i₀
    have b1 := abs_add_le (outerPt d o i₀ - nodePt a j i₀) (nodePt a j i₀ - 1 / 2); rw [sub_add_sub_cancel] at b1
    have b2 := abs_add_le (nodePt a j i₀ - outerPt d o i₀) (outerPt d o i₀ - 1 / 2); rw [sub_add_sub_cancel, abs_sub_comm (nodePt a j i₀) (outerPt d o i₀)] at b2
    rw [Pi.sub_apply, Real.norm_eq_abs]
    split_ifs at a1 <;> linarith
  have cx : ∀ s, InCube (x s) := fun s => by
    rcases s with o | ⟨j, r⟩
    · exact cX o
    · exact cy j r
  have ϵb : ∀ s, |ϵ s| ≤ 1 / 8 := fun s => by
    rcases s with o | ⟨j, r⟩
    · simp [ϵ, siteErr]
    · simp only [ϵ, siteErr, Sum.elim_inr]; rw [abs_mul, abs_mul, sgn_abs, one_mul, abs_of_nonneg ε0]
      calc ε * |f r| ≤ 1 * (1 / 8) := by have := f1 r; gcongr
        _ = _ := one_mul _
  have ϵe : ∀ s, |ϵ s| ≤ ε := fun s => by
    rcases s with o | ⟨j, r⟩
    · simpa [ϵ, siteErr] using ε0
    · simp only [ϵ, siteErr, Sum.elim_inr]; rw [abs_mul, abs_mul, sgn_abs, one_mul, abs_of_nonneg ε0]
      exact mul_le_of_le_one_right ε0 ((f1 r).trans (by norm_num))
  -- bounds of the matrix
  have dist : ∀ s t, ‖x s - x t‖ ≤ 1 := fun s t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    have a := cx s i; have b := cx t i
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]; constructor <;> linarith
  have KL : ∀ s t, |K s t| ≤ L := fun s t => by
    have a3 : |ϵ s - ϵ t| ≤ 1 := (abs_sub _ _).trans (by have := ϵb s; have := ϵb t; linarith)
    simp only [K, errKer]
    refine (abs_add_le _ _).trans (add_le_add (kb _ (dist s t)) ?_)
    rw [abs_mul]; exact (mul_le_mul a3 (hΦ.bdd _ (dist s t) i₀) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨F1, F2⟩ := outer_forms (M := M) odd i₀ a h ε z f
  -- laws
  have P0 : ∀ b s, 0 ≤ (outerLaw b : Site d M R → ℝ) s := fun b s => by rcases s with o | s <;> simp only [outerLaw, Sum.elim_inl, Sum.elim_inr] <;> [split_ifs <;> norm_num; exact le_rfl]
  have P1 : ∀ b, ∑ s, (outerLaw b : Site d M R → ℝ) s = 1 := fun b => by have := sum_outer (M := M) (R := R) (d := d) b fun _ => 1; simp only [mul_one] at this; rw [this]; norm_num
  have π0 : ∀ g s, 0 ≤ (innerLaw ρ g : Site d M R → ℝ) s := fun g s => by
    rcases s with o | s <;> simp only [innerLaw, Sum.elim_inl, Sum.elim_inr]
    · exact le_rfl
    · split_ifs; exacts [by have := ρ0 s.2; positivity, le_rfl]
  have π1 : ∀ g, ∑ s, (innerLaw ρ g : Site d M R → ℝ) s = 1 := fun g => by have := sum_inner (d := d) ρ g fun _ => 1; simp only [mul_one] at this; rw [this]; norm_num; exact ρ1
  -- the change of the form
  set G := ε * (p ^ 2 * κ / 2) * h ^ η with hG
  have hq1 : h ^ η ≤ 1 := Real.rpow_le_one h00.le (by linarith) (by linarith)
  have hq0 : 0 < h ^ η := by positivity
  have G0 : 0 ≤ G := by positivity
  have Gm : G ≤ m ^ 2 / (4 * L) := by
    calc G ≤ 1 * (p ^ 2 * κ / 2) * 1 := by rw [hG]; gcongr
      _ = p * (p * κ) / 2 := by ring
      _ ≤ 1 * (m ^ 2 / (2 * L)) / 2 := by gcongr; linarith
      _ = _ := by field_simp; ring
  have neg : ∀ (δ : ι → ℝ) (T : ℝ), ∑ g, δ g = 0 → |T| ≤ ∑ g, |δ g| →
      crossForm K (fun s => p * ∑ g, δ g * innerLaw ρ g s + T * (outerLaw true s - outerLaw false s)) (fun s => p * ∑ g, δ g * innerLaw ρ g s + T * (outerLaw true s - outerLaw false s)) ≤ -(G * ∑ g, δ g ^ 2) := fun δ T δs hT => by
    set ν : Site d M R → ℝ := fun s => p * ∑ g, δ g * innerLaw ρ g s + T * (outerLaw true s - outerLaw false s) with hν
    have ν0 : ∑ s, ν s = 0 := by
      have a1 : ∑ s : Site d M R, ∑ g, δ g * innerLaw ρ g s = 0 := by rw [sum_comm]; simp only [← mul_sum, π1, mul_one, δs]
      simp only [hν, sum_add_distrib, ← mul_sum, sum_sub_distrib, P1, a1]; ring
    let δ' : ι × Bool → ℝ := fun j => p * δ j.1 / 2
    let ω : Bool × Bool → ℝ := fun o => if o.1 then T / 2 else -(T / 2)
    have νi : ∀ (j : ι × Bool) r, ν (.inr (j, r)) = δ' j * ρ r := fun j r => by
      simp only [hν, innerLaw, outerLaw, Sum.elim_inr, sub_self, mul_zero, add_zero, mul_ite, sum_ite_eq, mem_univ, ite_true, δ']; ring
    have νo : ∀ o, ν (.inl o) = ω o := fun o => by
      obtain ⟨b, σ⟩ := o
      cases b <;> simp [hν, innerLaw, outerLaw, ω] <;> ring
    have way : ∑ s, ν s * ϵ s * ∑ t, ν t * Φ (x s - x t) i₀ =
        ε * ∑ j, δ' j * sgn j.2 * ∑ r, ρ r * f r * (∑ j', δ' j' * ∑ r', ρ r' * Φ (nodePt a j + (sgn j.2 * h) • z r - (nodePt a j' + (sgn j'.2 * h) • z r')) i₀ + ∑ s, ω s * Φ (nodePt a j + (sgn j.2 * h) • z r - outerPt d s) i₀) := by
      have inner : ∀ X, ∑ t, ν t * Φ (X - x t) i₀ = ∑ j', δ' j' * ∑ r', ρ r' * Φ (X - (nodePt a j' + (sgn j'.2 * h) • z r')) i₀ + ∑ s, ω s * Φ (X - outerPt d s) i₀ := fun X => by
        rw [Fintype.sum_sum_type, add_comm, Fintype.sum_prod_type]
        congr 1
        · refine sum_congr rfl fun j' _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun r' _ => by rw [νi]; simp only [x, sitePt, Sum.elim_inr]; ring
        · exact sum_congr rfl fun o _ => by rw [νo]; rfl
      simp only [inner]
      rw [Fintype.sum_sum_type]
      have zero : ∀ o : Bool × Bool, ϵ (.inl o) = 0 := fun o => rfl
      simp only [zero, mul_zero, zero_mul, sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun r _ => ?_
      rw [νi]; simp only [ϵ, siteErr, x, sitePt, Sum.elim_inr]; ring
    have act := pattern_interaction hd odd C0 ρ0 ρ1 z1 far hC₀ a0 θ0 θ4 hh (by linarith) (self h h00 (by linarith)) (fun _ => 1 / 2) (node_inj hd) (sg := fun j : ι × Bool => sgn j.2) (fun j => by cases j.2 <;> simp [sgn])
      (c := nodePt a) (fun j => rfl) cc cy cX away δ' ω
    have b1 : ∑ j, δ' j ^ 2 = p ^ 2 / 2 * ∑ g, δ g ^ 2 := by
      rw [Fintype.sum_prod_type, mul_sum]; exact sum_congr rfl fun g _ => by simp only [δ', Fintype.sum_bool]; ring
    have b2 : ∑ j, |δ' j| = p * ∑ g, |δ g| := by
      rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun g _ => ?_
      simp only [δ', Fintype.sum_bool]; rw [abs_div, abs_mul, abs_of_pos p0, abs_two]; ring
    have b3 : ∑ o, |ω o| = 2 * |T| := by
      simp only [ω, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; rw [abs_neg, abs_div, abs_two]; ring
    rw [b1, b2, b3] at act
    set D := ∑ g, δ g ^ 2 with hD
    have D0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
    set A := ∑ g, |δ g| with hA
    have A0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
    have cs : A ^ 2 ≤ (M:ℝ) ^ d * D := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun g => |δ g|)
      simp only [sq_abs, card_univ, cι] at this; push_cast at this; exact this
    have small : (8 * h) ^ (2 * d) * (M:ℝ) ^ d ≤ (4 * θ) ^ (2 * d) := by
      have e : (8 * h) ^ (2 * d) = (4 * θ) ^ (2 * d) * (2 * a) ^ (2 * d) := by rw [hh, ← mul_pow]; congr 1; ring
      have aMM : (2 * a) ^ (2 * d) * (M:ℝ) ^ d ≤ 1 := by
        rw [pow_mul, ← mul_pow]; refine pow_le_one₀ (by positivity) ?_
        nlinarith
      rw [e, mul_assoc]; exact mul_le_of_le_one_right (by positivity) aMM
    have last : C * (8 * h) ^ (2 * d) * (2 * |T|) * (p * A) ≤ 2 * p * C * (4 * θ) ^ (2 * d) * D := by
      calc _ ≤ C * (8 * h) ^ (2 * d) * (2 * A) * (p * A) := by gcongr
        _ = 2 * p * C * (8 * h) ^ (2 * d) * A ^ 2 := by ring
        _ ≤ 2 * p * C * (8 * h) ^ (2 * d) * ((M:ℝ) ^ d * D) := by gcongr
        _ = 2 * p * C * ((8 * h) ^ (2 * d) * (M:ℝ) ^ d) * D := by ring
        _ ≤ _ := by gcongr
    have tot : -κ * (p ^ 2 / 2 * D) + C * (4 * θ) ^ (2 * d) * C₀ * (p ^ 2 / 2 * D) + C * (8 * h) ^ (2 * d) * (2 * |T|) * (p * A) ≤ -(κ * p ^ 2 / 4 * D) := by
      have u0 : 0 ≤ C * (4 * θ) ^ (2 * d) := by positivity
      have u1 : C * (4 * θ) ^ (2 * d) * C₀ * (p ^ 2 / 2 * D) ≤ C * (4 * θ) ^ (2 * d) * C₀ * (p / 2 * D) := by
        have : p ^ 2 ≤ p := by nlinarith
        gcongr
      have u2 := mul_le_mul_of_nonneg_right θC (by positivity : 0 ≤ p / 2 * D)
      nlinarith
    have s1 := errKer_square odd i₀ x ϵ ν (by simp only [ker]; exact kern_negative hd c1 spec x ν ν0)
    rw [way] at s1
    have s2 := act.trans (mul_le_mul_of_nonneg_left tot hq0.le)
    have s3 := mul_le_mul_of_nonneg_left s2 ε0
    refine s1.trans ?_
    have e : -(G * D) = 2 * (ε * (h ^ η * -(κ * p ^ 2 / 4 * D))) := by rw [hG]; ring
    rw [e]; linarith
  obtain ⟨t, u, u0, u1, β0, low, w, hw, win⟩ := tilted_reversal K (errKer_symm odd i₀ x ϵ) KL m0 (P0 true) (P0 false) (P1 true) (P1 false) (by rw [F1, F2, hm]; linarith)
    π0 π1 p0 p4 mL pL G0 Gm hk hn neg
  let β : ι → Site d M R → ℝ := tiltLaw (outerLaw true) (outerLaw false) p (innerLaw ρ) t
  let α : ι → Site d M R → ℝ := fun _ s => u * outerLaw true s + (1 - u) * outerLaw false s
  have lin : ∀ (F : Site d M R → ℝ) g, ∑ s, β g s * F s = (1 - p) * ((∑ s, outerLaw true s * F s + ∑ s, outerLaw false s * F s) / 2) + p * ∑ s, innerLaw ρ g s * F s + t g * (∑ s, outerLaw true s * F s - ∑ s, outerLaw false s * F s) := fun F g => by
    simp only [β, tiltLaw, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]; exact sum_congr rfl fun s _ => by ring
  have linA : ∀ (F : Site d M R → ℝ) g, ∑ s, α g s * F s = u * ∑ s, outerLaw true s * F s + (1 - u) * ∑ s, outerLaw false s * F s := fun F g => by
    simp only [α, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  have mβ : ∀ g, ∑ s, β g s = 1 := fun g => by have := lin (fun _ => 1) g; simp only [mul_one, P1, π1] at this; rw [this]; ring
  have mα : ∀ g, ∑ s, α g s = 1 := fun g => by have := linA (fun _ => 1) g; simp only [mul_one, P1] at this; rw [this]; ring
  let o : Site d M R → Fin d → ℝ := fun s => x s + ϵ s • Pi.single i₀ 1
  have midO : ∀ b i, ∑ s, outerLaw b s * x s i = 1 / 2 := fun b i => by rw [sum_outer]; simp only [x, sitePt, Sum.elim_inl, outerPt, sgn]; cases b <;> norm_num
  have midO' : ∀ b i, ∑ s, outerLaw b s * o s i = 1 / 2 := fun b i => by rw [← midO b i, sum_outer, sum_outer]; simp [o, ϵ, siteErr]
  have midI : ∀ g i, ∑ s, innerLaw ρ g s * o s i = 1 / 2 := fun g i => by
    rw [sum_inner]
    have : ∀ r, (o (.inr ((g, true), r)) i + o (.inr ((g, false), r)) i) / 2 = 1 / 2 := fun r => by
      simp only [o, x, ϵ, sitePt, siteErr, Sum.elim_inr, nodePt, node, sgn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]; push_cast; ring
    simp only [this]; rw [← sum_mul, ρ1, one_mul]
  have eA : ∀ v : ι → ℝ, IsBlend v → fieldSpread Φ x α v = crossForm K (fun s => u * outerLaw true s + (1 - u) * outerLaw false s) (fun s => u * outerLaw true s + (1 - u) * outerLaw false s) := fun v hv => by
    simp only [fieldSpread, crossForm, α, ← sum_mul, hv.2, one_mul]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rcases s with s | s
    · rcases t with t | t
      · simp [K, errKer, ϵ, siteErr]
      · simp [outerLaw]
    · simp [outerLaw]
  have eB : ∀ v : ι → ℝ, fieldConc Φ x β (fun _ => o) v = crossForm K (fun s => ∑ g, v g * β g s) (fun s => ∑ g, v g * β g s) := fun v => conc_form i₀ x ϵ β v
  refine ⟨ι, Site d M R, inferInstance, inferInstance, x, β, α, o, cx, fun s i => ?_, fun g s => ⟨β0 g s, ?_⟩, fun g => ⟨mβ g, mα g⟩, fun g i => ⟨?_, ?_⟩, fun g => ?_, fun v hv hc => ?_, w, hw, ?_⟩
  · rcases s with s | ⟨j, r⟩
    · have := cX s i; simpa [o, x, ϵ, siteErr, sitePt] using this
    · have a1 := abs_le.1 (ns j i).2; have a2 := abs_le.1 (sz j.2 r i); have a3 := abs_le.1 (ϵb (.inr (j, r)))
      have e : o (.inr (j, r)) i = nodePt a j i + sgn j.2 * h * z r i + ϵ (.inr (j, r)) * (Pi.single i₀ (1:ℝ) : Fin d → ℝ) i := by simp only [o, x, sitePt, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [e, Pi.single_apply]; split_ifs <;> constructor <;> linarith
  · exact add_nonneg (mul_nonneg u0 (P0 _ s)) (mul_nonneg (by linarith) (P0 _ s))
  · rw [lin, midO', midO', midI]; ring
  · rw [linA (fun s => x s i) g, midO, midO]; ring
  · have e1 : ∀ s, euclid (o s - x s) = |ϵ s| := fun s => by
      have : euclid (Pi.single i₀ (1:ℝ) : Fin d → ℝ) = 1 := by
        have := euclid_sq (Pi.single i₀ (1:ℝ) : Fin d → ℝ); simp [Pi.single_apply] at this
        rcases this with h | h
        · exact h
        · have := euclid_nonneg (Pi.single i₀ (1:ℝ) : Fin d → ℝ); linarith
      simp only [o]; rw [add_sub_cancel_left, euclid_smul, this, mul_one]
    calc _ ≤ ∑ s, β g s * ε := sum_le_sum fun s _ => by rw [e1]; exact mul_le_mul_of_nonneg_left (ϵe s) (β0 g s)
      _ = ε := by rw [← sum_mul, mβ, one_mul]
  · rw [eA v hv, eB]; exact sub_nonpos.2 (low v hv hc)
  · rw [eA w hw, eB]
    refine le_trans ?_ (le_sub_iff_add_le'.2 win)
    have n4 : (Fintype.card ι : ℝ) ≤ 4 ^ d * k := by rw [cι]; push_cast; rw [← yd, ← mul_pow]; gcongr
    have n0 : (0:ℝ) < Fintype.card ι := by have : (2:ℝ) * k ≤ Fintype.card ι := by exact_mod_cast hn
                                           linarith
    have hl : θ / 64 / y ≤ h := by
      rw [hh, ha, div_div, ← mul_one_div θ, ]; refine mul_le_mul_of_nonneg_left ?_ θ0.le
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hl' : (θ / 64) ^ η * y ^ (-η) ≤ h ^ η := by
      calc _ = (θ / 64 / y) ^ η := by rw [Real.div_rpow (by positivity : 0 ≤ θ / 64) (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hl (by linarith)
    have ky : (k:ℝ) ^ (-(1 + η / d)) = y ^ (-η) * (k:ℝ)⁻¹ := by
      rw [hy, ← Real.rpow_mul k0.le, ← div_eq_mul_inv, ← Real.rpow_sub_one k0.ne']; congr 1; field_simp; ring
    calc _ = ε * (p ^ 2 * κ / 2) * ((θ / 64) ^ η * y ^ (-η)) / (2 * (4 ^ d * k)) := by rw [ky]; field_simp; ring
      _ ≤ ε * (p ^ 2 * κ / 2) * h ^ η / (2 * Fintype.card ι) := by gcongr

/-- **The kernel law with calibration error, lower bound.** The kernel `⟨z, Φ z⟩` has a density of order `σ`. Both forecasts are for the same mean outcomes, `A` is calibrated, and `B` has calibration error at
most `ε` in every group. -/
theorem kernel_error_lower (hd : 1 ≤ d) (hσ : (d:ℝ) + 1 < 2 * σ) (c1 : 0 < c₁) (c2 : 0 < c₂) (spec : Spectrum σ c₁ c₂ dens) {C : ℝ} {D : ℕ} (C0 : 0 < C) (hΦ : IsField Φ (2 * σ - d - 1) D C)
    (ker : ∀ z, fieldKer Φ z = kern dens z) : ∃ c, 0 < c ∧ ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ) (u : S → Fin d → ℝ), (∀ s, InCube (x s)) ∧ (∀ s, InCube (u s)) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * u s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ g, ∑ s, β g s * euclid (u s - x s) ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → fieldConc Φ x β (fun _ => u) v - fieldConc Φ x α (fun _ => x) v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * ((k:ℝ) ^ (-(2 * σ / d)) + ε * (k:ℝ) ^ (-((2 * σ - 1) / d))) ≤ fieldConc Φ x β (fun _ => u) w - fieldConc Φ x α (fun _ => x) w := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have hσ' : (d:ℝ) / 2 < σ := by linarith
  obtain ⟨c₃, p1, H1⟩ := kernel_law_lower hd hσ' c1 c2
  obtain ⟨c₄, p2, H2⟩ := error_law_lower hd hσ' c1 spec rfl (by linarith) C0 hΦ ker
  have ex : 1 + (2 * σ - d - 1) / d = (2 * σ - 1) / d := by field_simp; ring
  rw [ex] at H2
  have en : ∀ {ι S : Type} [Fintype ι] [Fintype S] (x : S → Fin d → ℝ) (β : ι → S → ℝ) (v : ι → ℝ), fieldSpread Φ x β v = energyOf dens x β v := fun x β v => by simp only [fieldSpread, energyOf, ker]
  refine ⟨min c₃ c₄ / 2, by positivity, fun k ε hk ε0 ε1 => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have x1 : 0 < (k:ℝ) ^ (-(2 * σ / d)) := by positivity
  have x2 : 0 ≤ ε * (k:ℝ) ^ (-((2 * σ - 1) / d)) := by positivity
  have m1 := min_le_left c₃ c₄
  have m2 := min_le_right c₃ c₄
  have mp : 0 < min c₃ c₄ := lt_min p1 p2
  simp only [fieldConc_calibrated]
  rcases le_total (ε * (k:ℝ) ^ (-((2 * σ - 1) / d))) ((k:ℝ) ^ (-(2 * σ / d))) with le | le
  · obtain ⟨ι, S, i1, i2, x, β, α, cube, nn, mass, mean, low, w, hw, win⟩ := H1 dens spec k hk
    refine ⟨ι, S, i1, i2, x, β, α, x, cube, cube, nn, mass, mean, fun g => ?_, fun v hv hc => ?_, w, hw, ?_⟩
    · have : euclid (0 : Fin d → ℝ) = 0 := euclid_zero_iff.2 rfl
      simpa [this] using ε0
    · rw [fieldConc_calibrated, en, en]; exact low v hv hc
    · rw [fieldConc_calibrated, en, en]; refine le_trans ?_ win; nlinarith
  · obtain ⟨ι, S, i1, i2, x, β, α, u, a1, a2, a3, a4, a5, a6, low, w, hw, win⟩ := H2 k ε hk ε0 ε1
    exact ⟨ι, S, i1, i2, x, β, α, u, a1, a2, a3, a4, a5, a6, low, w, hw, le_trans (by nlinarith) win⟩

/-- A multiple of a density. -/
lemma Spectrum.scale (h : Spectrum σ c₁ c₂ dens) {t : ℝ} (t0 : 0 < t) : Spectrum σ (t * c₁) (t * c₂) (fun ξ => t * dens ξ) where
  meas := measurable_const.mul h.meas
  low := fun ξ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.low ξ) t0.le
  high := fun ξ hξ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.high ξ hξ) t0.le
  int := by have := h.int.const_mul t; exact this.congr (Filter.Eventually.of_forall fun ξ => by simp only; ring)
  int_le := by
    have : ∀ ξ : Fin d → ℝ, min 1 (‖ξ‖ ^ 2) * (t * dens ξ) = t * (min 1 (‖ξ‖ ^ 2) * dens ξ) := fun ξ => by ring
    simp only [this]; rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left h.int_le t0.le

/-- **The dimension law with calibration error, lower bound**, for the kernel `|z| ^ q` with `1 < q < 2`. -/
theorem dimension_error_lower {q : ℝ} (hd : 1 ≤ d) (h1 : 1 < q) (h2 : q < 2) : ∃ c, 0 < c ∧ ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 ≤ ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (x : S → Fin d → ℝ) (β α : ι → S → ℝ) (u : S → Fin d → ℝ), (∀ s, InCube (x s)) ∧ (∀ s, InCube (u s)) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * u s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ g, ∑ s, β g s * euclid (u s - x s) ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → vecConc q x β (fun _ => u) v - vecConc q x α (fun _ => x) v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c * ((k:ℝ) ^ (-(1 + q / d)) + ε * (k:ℝ) ^ (-(1 + (q - 1) / d))) ≤ vecConc q x β (fun _ => u) w - vecConc q x α (fun _ => x) w := by
  have q0 : 0 < q := by linarith
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨c₁, c₂, p1, p2, h⟩ := round_spectrum hd q0 h2
  obtain ⟨c, c0, hc⟩ := round_kern hd q0 h2
  obtain ⟨D, C, C0, hΦ⟩ := power_field (d := d) hd h1
  have e : 2 * (((d:ℝ) + q) / 2) - d - 1 = q - 1 := by ring
  rw [← e] at hΦ
  obtain ⟨c₃, p3, H⟩ := kernel_error_lower hd (by linarith) (by positivity) (by positivity) (h.scale (inv_pos.2 c0)) C0 hΦ fun z => by
    have : ∀ ξ : Fin d → ℝ, (1 - Real.cos (ξ ⬝ᵥ z)) * (c⁻¹ * roundDensity d q ξ) = c⁻¹ * ((1 - Real.cos (ξ ⬝ᵥ z)) * roundDensity d q ξ) := fun ξ => by ring
    rw [power_ker q0]; simp only [kern, this]; rw [MeasureTheory.integral_const_mul]
    have a := hc z; simp only [kern] at a; rw [a]; field_simp
  have e1 : 2 * (((d:ℝ) + q) / 2) / d = 1 + q / d := by field_simp
  have e2 : (2 * (((d:ℝ) + q) / 2) - 1) / d = 1 + (q - 1) / d := by field_simp; ring
  rw [e1, e2] at H
  exact ⟨c₃, p3, H⟩

end BlendAudit
