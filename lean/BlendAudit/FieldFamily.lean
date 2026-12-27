import BlendAudit.ErrorPattern
import BlendAudit.TiltedFamily

/-!
# Copies of the error pattern

Copies of the error pattern sit on a lattice, in mirrored pairs, one pair for each group. Each copy acts on itself, and hardly on the others. So the errors add to the hidden win.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace BlendAudit

variable {d : ℕ} {Φ : (Fin d → ℝ) → Fin d → ℝ}

/-- A kernel with a density is of negative type. -/
lemma kern_negative {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ} (hd : 1 ≤ d) (c1 : 0 < c₁) (h : Spectrum σ c₁ c₂ κ) {S : Type*} [Fintype S] (x : S → Fin d → ℝ) (ν : S → ℝ) (hν : ∑ s, ν s = 0) :
    crossForm (fun s t => kern κ (x s - x t)) ν ν ≤ 0 := by
  let φ := fun s => h.vec c1 hd (x s)
  have pt : ∀ s t, kern κ (x s - x t) = (‖φ s‖ ^ 2 + ‖φ t‖ ^ 2) / 2 - (inner ℂ (φ s) (φ t)).re := fun s t => by
    have a := h.dist_vec c1 hd (x s) (x t)
    have b := @norm_sub_sq ℂ _ _ _ _ (φ s) (φ t)
    simp only [φ] at b ⊢; rw [a] at b; simp only [RCLike.re_eq_complex_re] at b; linarith
  have sq : 0 ≤ ∑ s, ∑ t, ν s * ν t * (inner ℂ (φ s) (φ t)).re := by
    have a : ‖∑ s, (ν s : ℂ) • φ s‖ ^ 2 = ∑ s, ∑ t, ν s * ν t * (inner ℂ (φ s) (φ t)).re := by
      rw [← @inner_self_eq_norm_sq ℂ, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, map_sum, RCLike.re_eq_complex_re]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
    rw [← a]; positivity
  have total : crossForm (fun s t => kern κ (x s - x t)) ν ν = -∑ s, ∑ t, ν s * ν t * (inner ℂ (φ s) (φ t)).re := by
    have a : crossForm (fun s t => kern κ (x s - x t)) ν ν = ∑ s, ∑ t, (ν s * ‖φ s‖ ^ 2 / 2 * ν t + ν s * (ν t * ‖φ t‖ ^ 2 / 2) - ν s * ν t * (inner ℂ (φ s) (φ t)).re) := by
      simp only [crossForm]; refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [pt]; ring
    rw [a]; simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hν]; ring
  rw [total]; linarith

section interaction
variable {J R O : Type*} [Fintype J] [Fintype R] [Fintype O]

set_option maxHeartbeats 1000000 in
/-- **Copies of the pattern hardly act on each other.** -/
lemma pattern_interaction [DecidableEq J] (hd : 1 ≤ d) (odd : ∀ z, Φ (-z) = -Φ z) {i₀ : Fin d} {z : R → Fin d → ℝ} {ρ f : R → ℝ} {κ C C₀ η : ℝ} (C0 : 0 < C) (ρ0 : ∀ r, 0 < ρ r) (ρ1 : ∑ r, ρ r = 1) (z1 : ∀ r, ‖z r‖ ≤ 1)
    (far : ∀ (X c : Fin d → ℝ) (s : ℝ), InCube X → InCube c → s ≠ 0 → |s| ≤ 1 → (∀ r, InCube (c + s • z r)) → |∑ r, ρ r * f r * Φ (c + s • z r - X) i₀| ≤ C * |s| ^ η / (1 + ‖X - c‖ / |s|) ^ (2 * d))
    (hC₀ : ∀ (F : Finset (Fin d → ℤ)) (X : Fin d → ℝ), ∑ z ∈ F, 1 / (1 + ‖X - fun i => (z i : ℝ)‖) ^ (2 * d) ≤ C₀)
    {a θ h : ℝ} (a0 : 0 < a) (θ0 : 0 < θ) (θ4 : θ ≤ 1 / 4) (hh : h = θ * a) (hh1 : h ≤ 1) (self : ∑ r, ρ r * f r * ∑ r', Φ (h • (z r - z r')) i₀ * ρ r' ≤ -κ * h ^ η) (o : Fin d → ℝ) {Z : J → Fin d → ℤ} (inj : Function.Injective Z) {sg : J → ℝ} (sg1 : ∀ j, sg j = 1 ∨ sg j = -1)
    {c : J → Fin d → ℝ} (hc : ∀ j, c j = o + a • fun i => (Z j i : ℝ)) (cc : ∀ j, InCube (c j)) (cy : ∀ j r, InCube (c j + (sg j * h) • z r))
    {X : O → Fin d → ℝ} (cX : ∀ s, InCube (X s)) (away : ∀ s j, 1 / 8 ≤ ‖X s - c j‖) (δ : J → ℝ) (ω : O → ℝ) :
    ∑ j, δ j * sg j * ∑ r, ρ r * f r * (∑ j', δ j' * ∑ r', ρ r' * Φ (c j + (sg j * h) • z r - (c j' + (sg j' * h) • z r')) i₀ + ∑ s, ω s * Φ (c j + (sg j * h) • z r - X s) i₀) ≤
      h ^ η * (-κ * ∑ j, δ j ^ 2 + C * (4 * θ) ^ (2 * d) * C₀ * ∑ j, δ j ^ 2 + C * (8 * h) ^ (2 * d) * (∑ s, |ω s|) * ∑ j, |δ j|) := by
  have hp : 0 < h := by rw [hh]; positivity
  have sa : ∀ j, |sg j| = 1 := fun j => by rcases sg1 j with e | e <;> simp [e]
  have ss : ∀ j, sg j * sg j = 1 := fun j => by rcases sg1 j with e | e <;> simp [e]
  have sh : ∀ j, |sg j * h| = h := fun j => by rw [abs_mul, sa, one_mul, abs_of_pos hp]
  have sn : ∀ j, sg j * h ≠ 0 := fun j => by intro e; have := sh j; rw [e, abs_zero] at this; linarith
  let Ψ : J → (Fin d → ℝ) → ℝ := fun j Y => ∑ r, ρ r * f r * Φ (c j + (sg j * h) • z r - Y) i₀
  have hΨ : ∀ j Y, InCube Y → |Ψ j Y| ≤ C * h ^ η / (1 + ‖Y - c j‖ / h) ^ (2 * d) := fun j Y hY => by
    have := far Y (c j) (sg j * h) hY (cc j) (sn j) (by rw [sh]; exact hh1) (cy j)
    rwa [sh] at this
  have Hq : 0 < h ^ η := by positivity
  let g : J → J → ℝ := fun j j' => ∑ r', ρ r' * Ψ j (c j' + (sg j' * h) • z r')
  -- the sum by pairs of copies
  have re : ∑ j, δ j * sg j * ∑ r, ρ r * f r * (∑ j', δ j' * ∑ r', ρ r' * Φ (c j + (sg j * h) • z r - (c j' + (sg j' * h) • z r')) i₀ + ∑ s, ω s * Φ (c j + (sg j * h) • z r - X s) i₀) =
      ∑ j, ∑ j', δ j * δ j' * (sg j * g j j') + ∑ j, ∑ s, δ j * ω s * (sg j * Ψ j (X s)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have a1 : ∑ r, ρ r * f r * ∑ j', δ j' * ∑ r', ρ r' * Φ (c j + (sg j * h) • z r - (c j' + (sg j' * h) • z r')) i₀ = ∑ j', δ j' * g j j' := by
      simp only [g, Ψ, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun j' _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun r' _ => sum_congr rfl fun r _ => by ring
    have a2 : ∑ r, ρ r * f r * ∑ s, ω s * Φ (c j + (sg j * h) • z r - X s) i₀ = ∑ s, ω s * Ψ j (X s) := by
      simp only [Ψ, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring
    have a3 : ∑ r, ρ r * f r * (∑ j', δ j' * ∑ r', ρ r' * Φ (c j + (sg j * h) • z r - (c j' + (sg j' * h) • z r')) i₀ + ∑ s, ω s * Φ (c j + (sg j * h) • z r - X s) i₀) = ∑ j', δ j' * g j j' + ∑ s, ω s * Ψ j (X s) := by
      rw [← a1, ← a2, ← sum_add_distrib]; exact sum_congr rfl fun r _ => mul_add _ _ _
    rw [a3, mul_add, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have diag : ∀ j, sg j * g j j ≤ -κ * h ^ η := fun j => by
    have turn : ∀ r r', sg j * Φ (c j + (sg j * h) • z r - (c j + (sg j * h) • z r')) i₀ = Φ (h • (z r - z r')) i₀ := fun r r' => by
      have e : c j + (sg j * h) • z r - (c j + (sg j * h) • z r') = sg j • (h • (z r - z r')) := by rw [smul_smul, smul_sub]; abel
      rw [e]
      rcases sg1 j with u | u
      · rw [u]; simp
      · rw [u, neg_one_smul, odd, Pi.neg_apply]; ring
    have : sg j * g j j = ∑ r, ρ r * f r * ∑ r', Φ (h • (z r - z r')) i₀ * ρ r' := by
      simp only [g, Ψ, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      have := turn r r'
      calc _ = ρ r' * (ρ r * f r) * (sg j * Φ (c j + (sg j * h) • z r - (c j + (sg j * h) • z r')) i₀) := by ring
        _ = _ := by rw [this]; ring
    rw [this]; exact self
  let w : J → J → ℝ := fun j j' => 1 / (1 + ‖(fun i => (Z j i : ℝ)) - fun i => (Z j' i : ℝ)‖) ^ (2 * d)
  have w0 : ∀ j j', 0 ≤ w j j' := fun j j' => by positivity
  have ws : ∀ j j', w j j' = w j' j := fun j j' => by simp only [w]; rw [norm_sub_rev]
  have wsum : ∀ j, ∑ j', w j j' ≤ C₀ := fun j => by
    have := hC₀ (univ.image Z) fun i => (Z j i : ℝ)
    rwa [sum_image fun a _ b _ e => inj e] at this
  have off : ∀ j j', j' ≠ j → |g j j'| ≤ C * h ^ η * (4 * θ) ^ (2 * d) * w j j' := fun j j' hj => by
    set n := ‖(fun i => (Z j i : ℝ)) - fun i => (Z j' i : ℝ)‖ with hn
    have n1 : 1 ≤ n := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e => hj (inj e)
      refine le_trans ?_ (norm_le_pi_norm ((fun i => (Z j i : ℝ)) - fun i => (Z j' i : ℝ)) i)
      rw [Pi.sub_apply, Real.norm_eq_abs, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm hi))
    have pt : ∀ r', |Ψ j (c j' + (sg j' * h) • z r')| ≤ C * h ^ η * (4 * θ) ^ (2 * d) * w j j' := fun r' => by
      refine (hΨ j _ (cy j' r')).trans ?_
      have dist : a * n / 2 ≤ ‖c j' + (sg j' * h) • z r' - c j‖ := by
        have e : a * n = ‖c j' - c j‖ := by
          have : c j' - c j = -(a • ((fun i => (Z j i : ℝ)) - fun i => (Z j' i : ℝ))) := by rw [hc, hc, smul_sub]; abel
          rw [this, norm_neg, norm_smul, Real.norm_of_nonneg a0.le]
        have t : ‖(sg j' * h) • z r'‖ ≤ h := by rw [norm_smul, Real.norm_eq_abs, sh]; exact mul_le_of_le_one_right hp.le (z1 r')
        have u : ‖c j' - c j‖ ≤ ‖c j' + (sg j' * h) • z r' - c j‖ + ‖(sg j' * h) • z r'‖ := by
          calc _ = ‖(c j' + (sg j' * h) • z r' - c j) - (sg j' * h) • z r'‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        have : h ≤ a * n / 2 := by rw [hh]; nlinarith
        linarith
      have base : (1 + n) / (4 * θ) ≤ 1 + ‖c j' + (sg j' * h) • z r' - c j‖ / h := by
        have : a * n / 2 / h ≤ ‖c j' + (sg j' * h) • z r' - c j‖ / h := by gcongr
        have e : a * n / 2 / h = 2 * n / (4 * θ) := by rw [hh]; field_simp; ring
        have : (1 + n) / (4 * θ) ≤ 2 * n / (4 * θ) := by gcongr; linarith
        linarith
      calc _ ≤ C * h ^ η / ((1 + n) / (4 * θ)) ^ (2 * d) := by gcongr
        _ = _ := by simp only [w]; rw [← hn, div_pow]; field_simp
    calc _ ≤ ∑ r', ρ r' * (C * h ^ η * (4 * θ) ^ (2 * d) * w j j') := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r' _ => by
          rw [abs_mul, abs_of_pos (ρ0 r')]; exact mul_le_mul_of_nonneg_left (pt r') (ρ0 r').le)
      _ = _ := by rw [← sum_mul, ρ1, one_mul]
  have out : ∀ j s, |Ψ j (X s)| ≤ C * h ^ η * (8 * h) ^ (2 * d) := fun j s => by
    refine (hΨ j _ (cX s)).trans ?_
    have base : 1 / (8 * h) ≤ 1 + ‖X s - c j‖ / h := by
      have : 1 / 8 / h ≤ ‖X s - c j‖ / h := by have := away s j; gcongr
      have e : 1 / (8 * h) = 1 / 8 / h := by field_simp
      linarith
    calc _ ≤ C * h ^ η / (1 / (8 * h)) ^ (2 * d) := by gcongr
      _ = _ := by rw [one_div, inv_pow, div_inv_eq_mul]
  set E := C * h ^ η * (4 * θ) ^ (2 * d) with hE
  have E0 : 0 ≤ E := by positivity
  have pairs : ∑ j, ∑ j', δ j * δ j' * (sg j * g j j') ≤ -κ * h ^ η * ∑ j, δ j ^ 2 + E * C₀ * ∑ j, δ j ^ 2 := by
    have one : ∀ j j', δ j * δ j' * (sg j * g j j') ≤ (if j' = j then δ j ^ 2 * (-κ * h ^ η) else 0) + E * ((δ j ^ 2 + δ j' ^ 2) / 2 * w j j') := fun j j' => by
      by_cases e : j' = j
      · subst e; rw [ite_eq_left rfl]
        have dg := mul_le_mul_of_nonneg_left (diag j') (sq_nonneg (δ j'))
        have : 0 ≤ E * ((δ j' ^ 2 + δ j' ^ 2) / 2 * w j' j') := by have := w0 j' j'; positivity
        nlinarith
      · rw [ite_eq_right e, zero_add]
        calc _ ≤ |δ j * δ j' * (sg j * g j j')| := le_abs_self _
          _ = |δ j| * |δ j'| * |g j j'| := by rw [abs_mul, abs_mul, abs_mul, sa, one_mul]
          _ ≤ (δ j ^ 2 + δ j' ^ 2) / 2 * (E * w j j') := by
              refine mul_le_mul ?_ (off j j' e) (abs_nonneg _) (by positivity)
              rw [← sq_abs (δ j), ← sq_abs (δ j')]; nlinarith [sq_nonneg (|δ j| - |δ j'|)]
          _ = _ := by ring
    refine (sum_le_sum fun j _ => sum_le_sum fun j' _ => one j j').trans ?_
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← sum_mul]
    have two : ∑ j, ∑ j', (δ j ^ 2 + δ j' ^ 2) / 2 * w j j' = ∑ j, δ j ^ 2 * ∑ j', w j j' := by
      have s1 : ∑ j, ∑ j', δ j' ^ 2 / 2 * w j j' = ∑ j, ∑ j', δ j ^ 2 / 2 * w j j' := by rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by rw [ws]
      calc _ = ∑ j, ∑ j', δ j ^ 2 / 2 * w j j' + ∑ j, ∑ j', δ j' ^ 2 / 2 * w j j' := by
            simp only [← sum_add_distrib]; exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
        _ = _ := by rw [s1, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; rw [← mul_sum]; ring
    have three : ∑ j, ∑ j', (δ j ^ 2 + δ j' ^ 2) / 2 * w j j' ≤ C₀ * ∑ j, δ j ^ 2 := by
      rw [two, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm C₀]; exact mul_le_mul_of_nonneg_left (wsum j) (sq_nonneg _)
    have := mul_le_mul_of_nonneg_left three E0
    linarith
  have outer : ∑ j, ∑ s, δ j * ω s * (sg j * Ψ j (X s)) ≤ C * h ^ η * (8 * h) ^ (2 * d) * (∑ s, |ω s|) * ∑ j, |δ j| := by
    calc _ ≤ ∑ j, ∑ s, |δ j| * |ω s| * (C * h ^ η * (8 * h) ^ (2 * d)) := sum_le_sum fun j _ => sum_le_sum fun s _ => (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, abs_mul, sa, one_mul]; exact mul_le_mul_of_nonneg_left (out j s) (by positivity))
      _ = _ := by simp only [← sum_mul, ← mul_sum]; ring
  rw [re]
  refine (add_le_add pairs outer).trans_eq ?_
  rw [hE]; ring

end interaction

/-! ### The atoms -/

/-- A sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- A pair of opposite corners, the centre twice, and for each group two mirrored copies of the pattern. -/
abbrev Site (d M : ℕ) (R : Type) := (Bool × Bool) ⊕ (((Fin d → Fin M) × Bool) × R)

/-- The lattice point of a copy. -/
def node {M : ℕ} (j : (Fin d → Fin M) × Bool) (i : Fin d) : ℤ := (if j.2 then 1 else -1) * (4 * M + (j.1 i : ℕ) + 1)

/-- The centre of a copy. -/
noncomputable def nodePt {M : ℕ} (a : ℝ) (j : (Fin d → Fin M) × Bool) : Fin d → ℝ := (fun _ => 1 / 2) + a • fun i => (node j i : ℝ)

/-- The corners and the centre. -/
noncomputable def outerPt (d : ℕ) (o : Bool × Bool) : Fin d → ℝ := fun _ => 1 / 2 + sgn o.2 * (if o.1 then 1 / 2 else 0)

/-- Places of all atoms. -/
noncomputable def sitePt {M : ℕ} {R : Type} (a h : ℝ) (z : R → Fin d → ℝ) : Site d M R → Fin d → ℝ :=
  Sum.elim (outerPt d) fun s => nodePt a s.1 + (sgn s.1.2 * h) • z s.2

/-- Errors of all atoms, along one axis. -/
noncomputable def siteErr {M : ℕ} {R : Type} (τ : ℝ) (f : R → ℝ) : Site d M R → ℝ := Sum.elim (fun _ => 0) fun s => τ * (sgn s.1.2 * f s.2)

/-- Half on each corner, or all on the centre. -/
noncomputable def outerLaw {M : ℕ} {R : Type} (b : Bool) : Site d M R → ℝ := Sum.elim (fun o => if o.1 = b then 1 / 2 else 0) fun _ => 0

/-- The two copies of a group. -/
noncomputable def innerLaw {M : ℕ} {R : Type} (ρ : R → ℝ) (g : Fin d → Fin M) : Site d M R → ℝ := Sum.elim (fun _ => 0) fun s => if s.1.1 = g then ρ s.2 / 2 else 0

section atoms
variable {M : ℕ} {R : Type} [Fintype R]

lemma sum_outer (b : Bool) (F : Site d M R → ℝ) : ∑ s, outerLaw b s * F s = (F (.inl (b, true)) + F (.inl (b, false))) / 2 := by
  rw [Fintype.sum_sum_type]
  simp only [outerLaw, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp <;> ring

lemma sum_inner (ρ : R → ℝ) (g : Fin d → Fin M) (F : Site d M R → ℝ) : ∑ s, innerLaw ρ g s * F s = ∑ r, ρ r * ((F (.inr ((g, true), r)) + F (.inr ((g, false), r))) / 2) := by
  rw [Fintype.sum_sum_type]
  simp only [innerLaw, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single g]
  · simp only [Fintype.sum_bool, ite_true]; rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  · intro g' _ hg; simp [hg]
  · simp

lemma node_inj (hd : 1 ≤ d) : Function.Injective (node : (Fin d → Fin M) × Bool → Fin d → ℤ) := by
  rintro ⟨g, b⟩ ⟨g', b'⟩ e
  have e0 := congrFun e ⟨0, hd⟩
  have bb : b = b' := by cases b <;> cases b' <;> simp only [node] at e0 <;> first | rfl | (simp at e0; omega)
  subst bb
  congr 1; ext i
  have := congrFun e i
  cases b <;> simp only [node] at this <;> simp at this <;> omega

lemma sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

end atoms

end BlendAudit
