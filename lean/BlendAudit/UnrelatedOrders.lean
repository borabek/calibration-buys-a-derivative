import BlendAudit.DescentRound
import BlendAudit.VisitsDraw

/-!
# Many unrelated orders

The interval is cut into zones. In zone `z` the distribution functions of the groups increase along a list of their own and differ by at most `p z`. The lists need not be related. Then `k` groups come within `7 ∑ p² / k²` of every blend.
If the mass is spread over many zones, this is less than `1 / (12 k²)`: many unrelated orders make the audit easier.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The linear functional with the coefficients `θ`. -/
noncomputable def linearSum (θ : G → ℝ) : (G → ℝ) →ₗ[ℝ] ℝ := ∑ g, θ g • LinearMap.proj g

omit [DecidableEq G] in
lemma linearSum_apply (θ u : G → ℝ) : linearSum θ u = ∑ g, θ g * u g := by simp [linearSum]

section zones
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ} {r : Z → G ≃ Fin n} {zone : ℝ → Z} {F : G → ℝ → ℝ} {p : Z → ℝ}

/-- **One phase.** At least half of the numbers strictly between 0 and 1 are settled. -/
lemma phase (mz : ∀ z, MeasurableSet {t | zone t = z}) (nF : ∀ g, Nice (F g)) (p0 : ∀ z, 0 < p z)
    (mono : ∀ t g h, r (zone t) g ≤ r (zone t) h → F g t ≤ F h t) (osc : ∀ t g h, F g t - F h t ≤ p (zone t))
    {m : ℝ → ℝ} (nm : Nice m) {y : G → ℝ} (b : ∀ g, 0 ≤ y g ∧ y g ≤ 1) (N5 : 5 ≤ (alive y).card) {M : ℕ} (hM : (alive y).card ≤ 2 * M + 2) :
    ∃ x : G → ℝ, (∀ g, 0 ≤ x g ∧ x g ≤ 1) ∧ (∀ g ∉ alive y, x g = y g) ∧ ∑ g, x g = ∑ g, y g ∧ (alive x).card ≤ M ∧
      itg (fun t => (∑ g, x g * F g t - m t) ^ 2) ≤ itg (fun t => (∑ g, y g * F g t - m t) ^ 2) + 21 / 10 * (∑ z, p z ^ 2) * ((∑ g, y g * (1 - y g)) / ((alive y).card - 4)) := by
  set h : G → ℝ := fun g => y g * (1 - y g) with hh
  set A : ℝ := ((alive y).card : ℝ) with hA
  have A5 : (5:ℝ) ≤ A := by rw [hA]; exact_mod_cast N5
  have h0 : ∀ g, 0 ≤ h g := fun g => mul_nonneg (b g).1 (by linarith [(b g).2])
  have hal : ∀ g, h g ≠ 0 ↔ g ∈ alive y := fun g => by
    rw [mem_alive, hh]; simp only [ne_eq, mul_eq_zero, not_or, sub_eq_zero]; exact and_congr_right fun _ => not_congr eq_comm
  obtain ⟨g₁, hg₁⟩ := card_pos.1 (by omega : 0 < (alive y).card)
  have H0 : 0 < ∑ g, h g := sum_pos' (fun g _ => h0 g) ⟨g₁, mem_univ _, lt_of_le_of_ne (h0 g₁) (Ne.symm ((hal g₁).2 hg₁))⟩
  set H := ∑ g, h g with hH
  set Q := ∑ z, p z ^ 2 with hQ
  have Q0 : 0 < Q := sum_pos (fun z _ => pow_pos (p0 z) 2) ⟨zone 0, mem_univ _⟩
  set ρ : ℝ := (A / 4 - 1) / Q with hρ
  have ρ0 : 0 < ρ := div_pos (by linarith) Q0
  let N : Z → ℕ := fun z => ⌊p z ^ 2 * ρ⌋₊
  choose θ lo hi one close using fun z => list_cells (r z) h0 H0 (N z)
  let κ : Option (Σ z, Fin (N z)) → (G → ℝ) →ₗ[ℝ] ℝ := fun o => match o with
    | none => linearSum fun _ => 1
    | some a => linearSum (θ a.1 a.2.castSucc)
  have count : 2 * Fintype.card (Option (Σ z, Fin (N z))) ≤ M + 1 := by
    have a : ((Fintype.card (Option (Σ z, Fin (N z))) : ℕ) : ℝ) ≤ A / 4 := by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
      have : ∑ z, (N z : ℝ) ≤ Q * ρ := by rw [hQ, sum_mul]; exact sum_le_sum fun z _ => Nat.floor_le (by have := p0 z; positivity)
      have e : Q * ρ = A / 4 - 1 := by rw [hρ]; field_simp
      linarith
    have c : A ≤ 2 * M + 2 := by rw [hA]; exact_mod_cast hM
    have : ((2 * Fintype.card (Option (Σ z, Fin (N z))) : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast at a ⊢; linarith
    exact_mod_cast this
  let B : (z : Z) → Fin (N z + 1) → ℝ → ℝ := fun z i t => (F (lo z i) t + F (hi z i) t) / 2
  let c : G → ℝ → ℝ := fun g t => F g t - ∑ i, θ (zone t) i g * B (zone t) i t
  have nB : ∀ z i, Nice (B z i) := fun z i => by
    have := (Nice.const (1 / 2)).mul ((nF (lo z i)).add (nF (hi z i)))
    convert this using 2; simp only [B]; ring
  have nc : ∀ g, Nice (c g) := fun g => by
    have e : c g = fun t => F g t - ∑ z, if zone t = z then ∑ i, θ z i g * B z i t else 0 := by
      ext t; simp only [c, sum_ite_eq, mem_univ, if_true]
    rw [e]
    exact (nF g).sub (Nice.sum _ fun z _ => Nice.ite (mz z) (Nice.sum _ fun i _ => (Nice.const _).mul (nB z i)) (Nice.const 0))
  set δ : ℝ := Q / (20 * (A - 4)) with hδ
  have δ0 : 0 < δ := div_pos Q0 (by linarith)
  let d : G → ℝ := fun g => itg (fun t => c g t ^ 2) + δ
  have i0 : ∀ g, 0 ≤ itg fun t => c g t ^ 2 := fun g => intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have cost : ∑ g, d g * h g ≤ 21 / 20 * Q * (H / (A - 4)) := by
    have e : ∑ g, d g * h g = itg (fun t => ∑ g, h g * c g t ^ 2) + δ * H := by
      rw [itg_sum _ fun g _ => (Nice.const (h g)).mul (nc g).sq, hH, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => by rw [itg_const_mul]; simp only [d]; ring
    have pt : ∀ t, ∑ g, h g * c g t ^ 2 ≤ H * Q / (A - 4) := fun t => by
      refine (close (zone t) (fun g => F g t) (p (zone t)) (mono t) (osc t)).trans ?_
      have f : p (zone t) ^ 2 * ρ < N (zone t) + 1 := Nat.lt_floor_add_one _
      have A4 : 0 < A - 4 := by linarith
      rw [div_le_div_iff₀ (by positivity) A4]
      have : p (zone t) ^ 2 * (A - 4) ≤ Q * (4 * (N (zone t) + 1)) := by
        have e : p (zone t) ^ 2 * (A - 4) = 4 * Q * (p (zone t) ^ 2 * ρ) := by rw [hρ]; field_simp
        rw [e]; nlinarith
      nlinarith
    have q : itg (fun t => ∑ g, h g * c g t ^ 2) ≤ H * Q / (A - 4) :=
      (itg_mono (Nice.sum _ fun g _ => (Nice.const (h g)).mul (nc g).sq) (Nice.const _) pt).trans (le_of_eq (by simp [itg]))
    rw [e]
    have A4 : A - 4 ≠ 0 := by linarith
    calc _ ≤ H * Q / (A - 4) + δ * H := by linarith
      _ = _ := by rw [hδ]; field_simp; ring
  obtain ⟨x, x1, x2, x3, x4, x5⟩ := descent κ count nF nc nm (d := d) (fun g => by have := i0 g; simp only [d]; linarith) (fun g => by simp only [d]; linarith) b fun u uz uk t => by
    have cell : ∀ i : Fin (N (zone t) + 1), ∑ g, θ (zone t) i g * u g = 0 := by
      have front : ∀ i : Fin (N (zone t)), ∑ g, θ (zone t) i.castSucc g * u g = 0 := fun i => by
        have := uk (some ⟨zone t, i⟩); rwa [show κ (some ⟨zone t, i⟩) = linearSum (θ (zone t) i.castSucc) from rfl, linearSum_apply] at this
      have total : ∑ g, u g = 0 := by
        have := uk none; rw [show κ none = linearSum fun _ => 1 from rfl, linearSum_apply] at this; simpa using this
      have all : ∑ i, ∑ g, θ (zone t) i g * u g = 0 := by
        rw [sum_comm, ← total]; refine sum_congr rfl fun g _ => ?_
        rw [← sum_mul]
        by_cases hg : g ∈ alive y
        · rw [one _ g ((hal g).2 hg), one_mul]
        · rw [uz g hg, mul_zero]
      intro i
      refine Fin.lastCases ?_ front i
      rw [Fin.sum_univ_castSucc, sum_eq_zero fun i _ => front i, zero_add] at all; exact all
    have : ∑ g, u g * ∑ i, θ (zone t) i g * B (zone t) i t = 0 := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      calc _ = (∑ g, θ (zone t) i g * u g) * B (zone t) i t := by rw [sum_mul]; exact sum_congr rfl fun g _ => by ring
        _ = 0 := by rw [cell, zero_mul]
    simp only [c, mul_sub, sum_sub_distrib, this, sub_zero]
  refine ⟨x, x1, x2, ?_, x4, ?_⟩
  · have := x3 none; rw [show κ none = linearSum fun _ => 1 from rfl, linearSum_apply, linearSum_apply] at this; simpa using this
  · have pos : 0 ≤ ∑ g, d g * (x g * (1 - x g)) := sum_nonneg fun g _ => mul_nonneg (by have := i0 g; simp only [d]; linarith) (mul_nonneg (x1 g).1 (by linarith [(x1 g).2]))
    have : ∑ g, d g * (y g * (1 - y g)) = ∑ g, d g * h g := rfl
    rw [this] at x5; linarith

/-- The cost of the phase that starts with more than `2 ^ i E` numbers. -/
noncomputable def phaseCost (E : ℕ) (K : ℝ) (i : ℕ) : ℝ := if i < 5 then 1 / 4 + 1 / ((2:ℝ) ^ i * E - 3) else K / ((2:ℝ) ^ i * E - 3)

lemma phaseCost_sum {E : ℕ} (hE : 6 ≤ E) {K : ℝ} (K0 : 0 ≤ K) (hK : K ≤ 5 * (E - 3 / 32)) (j : ℕ) : ∑ i ∈ range (5 + j), phaseCost E K i ≤ 1776 / 1000 + 5 / 16 * (1 - 1 / 2 ^ j) := by
  have E6 : (6:ℝ) ≤ E := by exact_mod_cast hE
  induction j with
  | zero =>
    have t : ∀ c : ℝ, 1 ≤ c → 1 / (c * E - 3) ≤ 1 / (c * 6 - 3) := fun c hc => one_div_le_one_div_of_le (by linarith) (by nlinarith)
    simp only [add_zero, sum_range_succ, range_zero, sum_empty, phaseCost]
    have a := t 1 le_rfl; have b := t 2 (by norm_num); have c := t 4 (by norm_num); have d := t 8 (by norm_num); have e := t 16 (by norm_num)
    norm_num at a b c d e ⊢; linarith
  | succ j ih =>
    rw [← add_assoc, sum_range_succ]
    have s : phaseCost E K (5 + j) ≤ 5 / 16 * (1 / 2 ^ (j + 1)) := by
      rw [phaseCost, if_neg (by omega)]
      have p1 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have q : (2:ℝ) ^ (5 + j) = 32 * 2 ^ j := by rw [pow_add]; norm_num
      have den : 32 * 2 ^ j * ((E:ℝ) - 3 / 32) ≤ (2:ℝ) ^ (5 + j) * E - 3 := by rw [q]; nlinarith
      have e0 : (0:ℝ) < E - 3 / 32 := by linarith
      have dp : 0 < 32 * 2 ^ j * ((E:ℝ) - 3 / 32) := by positivity
      calc _ ≤ K / (32 * 2 ^ j * ((E:ℝ) - 3 / 32)) := div_le_div_of_nonneg_left K0 dp den
        _ ≤ 5 * (E - 3 / 32) / (32 * 2 ^ j * ((E:ℝ) - 3 / 32)) := div_le_div_of_nonneg_right hK dp.le
        _ = _ := by rw [pow_succ]; generalize (E:ℝ) - 3 / 32 = z at e0; field_simp; norm_num
    have e : (1:ℝ) / 2 ^ j = 2 * (1 / 2 ^ (j + 1)) := by rw [pow_succ]; field_simp
    rw [e] at ih; linarith

/-- **All phases.** At most `E` numbers stay strictly between 0 and 1. -/
lemma phases (mz : ∀ z, MeasurableSet {t | zone t = z}) (nF : ∀ g, Nice (F g)) (p0 : ∀ z, 0 < p z)
    (mono : ∀ t g h, r (zone t) g ≤ r (zone t) h → F g t ≤ F h t) (osc : ∀ t g h, F g t - F h t ≤ p (zone t))
    {m : ℝ → ℝ} (nm : Nice m) {E : ℕ} (hE : 6 ≤ E) {K : ℝ} (i : ℕ) :
    ∀ y : G → ℝ, (∀ g, 0 ≤ y g ∧ y g ≤ 1) → ∑ g, y g ≤ K → (alive y).card ≤ 2 ^ i * E →
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g ∧ x g ≤ 1) ∧ (∀ g, y g = 0 → x g = 0) ∧ ∑ g, x g = ∑ g, y g ∧ (alive x).card ≤ E ∧
        itg (fun t => (∑ g, x g * F g t - m t) ^ 2) ≤ itg (fun t => (∑ g, y g * F g t - m t) ^ 2) + 21 / 10 * (∑ z, p z ^ 2) * ∑ l ∈ range i, phaseCost E K l := by
  have E6 : (6:ℝ) ≤ E := by exact_mod_cast hE
  have Q0 : 0 ≤ ∑ z, p z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
  induction i with
  | zero => exact fun y b _ c => ⟨y, b, fun _ h => h, rfl, by simpa using c, by simp⟩
  | succ i ih =>
    intro y b s c
    have K0 : 0 ≤ K := (sum_nonneg fun g _ => (b g).1).trans s
    have p1 : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have big : 3 ≤ (2:ℝ) ^ i * E - 3 := by nlinarith
    have cost0 : 0 ≤ phaseCost E K i := by
      rw [phaseCost]; split_ifs <;> positivity
    rw [sum_range_succ]
    by_cases small : (alive y).card ≤ 2 ^ i * E
    · obtain ⟨x, x1, x2, x3, x4, x5⟩ := ih y b s small
      exact ⟨x, x1, x2, x3, x4, by have := mul_nonneg Q0 cost0; nlinarith⟩
    push Not at small
    have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have six : 6 ≤ 2 ^ i * E := by nlinarith
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := phase mz nF p0 mono osc nm b (by omega) (M := 2 ^ i * E) (by rw [pow_succ] at c; nlinarith)
    obtain ⟨z, z1, z2, z3, z4, z5⟩ := ih x x1 (by rw [x3]; exact s) x4
    refine ⟨z, z1, fun g hg => z2 g (by rw [x2 g (fun h => (mem_alive.1 h).1 hg), hg]), z3.trans x3, z4, ?_⟩
    have A : (2:ℝ) ^ i * E - 3 ≤ (alive y).card - 4 := by
      have : ((2 ^ i * E + 1 : ℕ) : ℝ) ≤ (alive y).card := by exact_mod_cast small
      push_cast at this; linarith
    have A4 : (0:ℝ) < (alive y).card - 4 := by linarith
    have key : (∑ g, y g * (1 - y g)) / ((alive y).card - 4) ≤ phaseCost E K i := by
      rw [phaseCost]
      split_ifs with hi
      · have h4 : ∑ g, y g * (1 - y g) ≤ (alive y).card / 4 := by
          calc _ ≤ ∑ g, if g ∈ alive y then (1:ℝ) / 4 else 0 := sum_le_sum fun g _ => by
                split_ifs with hg
                · nlinarith [sq_nonneg (y g - 1 / 2)]
                · rw [mem_alive, not_and_or, not_not, not_not] at hg; rcases hg with h | h <;> simp [h]
            _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]; ring
        calc _ ≤ ((alive y).card / 4 : ℝ) / ((alive y).card - 4) := div_le_div_of_nonneg_right h4 A4.le
          _ = 1 / 4 + 1 / ((alive y).card - 4) := by have := A4.ne'; field_simp; ring
          _ ≤ _ := by have := one_div_le_one_div_of_le (by linarith) A; linarith
      · have hK : ∑ g, y g * (1 - y g) ≤ K := (sum_le_sum fun g _ => by nlinarith [sq_nonneg (y g)]).trans s
        exact (div_le_div_of_nonneg_right hK A4.le).trans (div_le_div_of_nonneg_left K0 (by linarith) A)
    have := mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ 21 / 10 * ∑ z, p z ^ 2)
    rw [mul_add]; linarith

omit [DecidableEq G] in
/-- A row of numbers within `q` of each other has variance at most `q² / 4`. -/
lemma variance_quarter [Nonempty G] {w : G → ℝ} (hw : IsBlend w) {f : G → ℝ} {q : ℝ} (osc : ∀ g h, f g - f h ≤ q) : ∑ g, w g * (f g - ∑ h, w h * f h) ^ 2 ≤ q ^ 2 / 4 := by
  obtain ⟨a, -, ha⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨b, -, hb⟩ := exists_max_image univ f univ_nonempty
  set m := (f a + f b) / 2 with hm
  set M := ∑ h, w h * f h with hM
  have e : ∑ g, w g * (f g - M) ^ 2 = ∑ g, w g * (f g - m) ^ 2 - (M - m) ^ 2 := by
    have : ∀ g, w g * (f g - M) ^ 2 = w g * (f g - m) ^ 2 + (M ^ 2 - m ^ 2) * w g - 2 * (M - m) * (w g * f g) := fun g => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, hw.2, ← hM]; ring
  have p : ∀ g, w g * (f g - m) ^ 2 ≤ w g * (q ^ 2 / 4) := fun g => mul_le_mul_of_nonneg_left (by
    have x := ha g (mem_univ g); have y := hb g (mem_univ g); have z := osc b a
    have l : -(q / 2) ≤ f g - m := by rw [hm]; linarith
    have u : f g - m ≤ q / 2 := by rw [hm]; linarith
    nlinarith) (hw.1 g)
  rw [e]
  have := sum_le_sum fun g (_ : g ∈ univ) => p g
  rw [← sum_mul, hw.2, one_mul] at this
  nlinarith [sq_nonneg (M - m)]

/-- **Independent draws.** -/
lemma drawn_groups (nF : ∀ g, Nice (F g)) {q : ℝ} (osc : ∀ t g h, F g t - F h t ≤ p (zone t)) (hq : ∀ z, 0 ≤ p z ∧ p z ^ 2 ≤ q) {w : G → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (∀ g, w g = 0 → v g = 0) ∧ (supp v).card ≤ k ∧ itg (fun t => (∑ g, v g * F g t - ∑ g, w g * F g t) ^ 2) ≤ q / 4 / k := by
  let U := {g // w g ≠ 0}
  have onU : ∀ φ : G → ℝ, (∀ g, w g = 0 → φ g = 0) → ∑ g : U, φ g = ∑ g, φ g := fun φ h => by
    rw [← sum_subtype (univ.filter fun g => w g ≠ 0) (by simp) φ, sum_filter]
    exact sum_congr rfl fun g _ => by split_ifs with a <;> [rfl; exact (h g (not_not.1 a)).symm]
  let w' : U → ℝ := fun g => w g
  have hw' : IsBlend w' := ⟨fun g => hw.1 g, (onU w fun _ h => h).trans hw.2⟩
  have : Nonempty U := by
    by_contra h; rw [not_nonempty_iff] at h; have := hw'.2; simp at this
  let W : ℝ → ℝ := fun t => ∑ g : U, w' g * F g t
  have eW : ∀ t, W t = ∑ g, w g * F g t := fun t => onU (fun g => w g * F g t) fun g h => by simp [h]
  have nW : Nice W := Nice.sum _ fun g _ => (Nice.const _).mul (nF g)
  let Φ : (U → ℝ) → ℝ := fun x => -itg fun t => (∑ g : U, x g * F g t - W t) ^ 2
  have nl : ∀ x : U → ℝ, Nice fun t => ∑ g : U, x g * F g t := fun x => Nice.sum _ fun g _ => (Nice.const _).mul (nF g)
  obtain ⟨v, v1, v2, v3⟩ := draw_blend hw' Φ (V := q / 4) (fun x τ => by
    have pt : ∀ t, ∑ g : U, w' g * (∑ h : U, nudge w' x τ g h * F h t - W t) ^ 2 ≤ (∑ g : U, x g * F g t - W t) ^ 2 + τ ^ 2 * (q / 4) := fun t => by
      have a := variance_quarter hw' (f := fun g : U => F g t) (fun g h => osc t g h)
      have z : ∑ g : U, w' g * (F g t - W t) = 0 := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw'.2]; simp [W]
      have e : ∀ g : U, w' g * (∑ h : U, nudge w' x τ g h * F h t - W t) ^ 2 = (∑ g : U, x g * F g t - W t) ^ 2 * w' g + 2 * τ * (∑ g : U, x g * F g t - W t) * (w' g * (F g t - W t)) + τ ^ 2 * (w' g * (F g t - W t) ^ 2) := fun g => by
        rw [nudge_lin w' x τ g fun h => F h t]; simp only [W]; ring
      simp only [e, sum_add_distrib, ← mul_sum, hw'.2, z]
      have := mul_le_mul_of_nonneg_left (a.trans (div_le_div_of_nonneg_right (hq (zone t)).2 (by norm_num : (0:ℝ) ≤ 4))) (sq_nonneg τ)
      simp only [W] at this ⊢; linarith
    have ni : ∀ g : U, Nice fun t => w' g * (∑ h : U, nudge w' x τ g h * F h t - W t) ^ 2 := fun g => (Nice.const _).mul ((nl _).sub nW).sq
    have b := itg_mono (Nice.sum _ fun g _ => ni g) (((nl x).sub nW).sq.add (Nice.const _)) pt
    rw [itg_sum _ fun g _ => ni g, itg_add ((nl x).sub nW).sq (Nice.const _)] at b
    simp only [itg_const_mul] at b
    have c : itg (fun _ => q / 4) = q / 4 := by simp [itg]
    rw [c] at b
    simp only [Φ, mul_neg, sum_neg_distrib]; linarith) hk
  let v' : G → ℝ := fun g => if h : w g ≠ 0 then v ⟨g, h⟩ else 0
  have z' : ∀ g, w g = 0 → v' g = 0 := fun g h => by simp [v', h]
  have v'U : ∀ g : U, v' g = v g := fun g => dif_pos g.2
  refine ⟨v', ⟨fun g => ?_, ?_⟩, z', ?_, ?_⟩
  · simp only [v']; split_ifs; exacts [v1.1 _, le_rfl]
  · rw [← onU v' z', ← v1.2]; exact sum_congr rfl fun g _ => v'U g
  · refine le_trans ?_ v2
    have : supp v' ⊆ (supp v).image Subtype.val := fun g hg => by
      have h : v' g ≠ 0 := by simpa [supp] using hg
      have wg : w g ≠ 0 := fun a => h (z' g a)
      exact mem_image.2 ⟨⟨g, wg⟩, by simpa [supp] using (v'U ⟨g, wg⟩) ▸ h, rfl⟩
    exact (card_le_card this).trans card_image_le
  · have e : ∀ t, ∑ g, v' g * F g t = ∑ g : U, v g * F g t := fun t => by
      rw [← onU (fun g => v' g * F g t) fun g h => by simp [z' g h]]; exact sum_congr rfl fun g _ => by rw [v'U]
    have w0 : Φ w' = 0 := by simp [Φ, W, itg]
    rw [w0] at v3
    simp only [e, ← eW]; simp only [Φ] at v3; linarith

/-- **Many unrelated orders.** In zone `z` the distribution functions increase along the list `r z` and differ by at most `p z`. Every blend `w` has a blend of at most `k` of its groups within `7 ∑ p² / k²`. -/
theorem unrelated_orders (mz : ∀ z, MeasurableSet {t | zone t = z}) (nF : ∀ g, Nice (F g)) (p0 : ∀ z, 0 < p z)
    (mono : ∀ t g h, r (zone t) g ≤ r (zone t) h → F g t ≤ F h t) (osc : ∀ t g h, F g t - F h t ≤ p (zone t)) {w : G → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (∀ g, w g = 0 → v g = 0) ∧ (supp v).card ≤ k ∧ ∫ t in (0:ℝ)..1, (∑ g, v g * F g t - ∑ g, w g * F g t) ^ 2 ≤ 7 * (∑ z, p z ^ 2) / (k:ℝ) ^ 2 := by
  set Q := ∑ z, p z ^ 2 with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun z _ => sq_nonneg _
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  by_cases k28 : k ≤ 28
  · obtain ⟨v, a, b, c, d⟩ := drawn_groups (zone := zone) nF (q := Q) osc (fun z => ⟨(p0 z).le, single_le_sum (f := fun z => p z ^ 2) (fun z _ => sq_nonneg _) (mem_univ z)⟩) hw hk
    refine ⟨v, a, b, c, d.trans ?_⟩
    have : (k:ℝ) ≤ 28 := by exact_mod_cast k28
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg Q0 kr.le, mul_nonneg (mul_nonneg Q0 kr.le) (sub_nonneg.2 this)]
  push Not at k28
  obtain ⟨E, hE⟩ : ∃ E, E = k / 6 + 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = k + 1 - E := ⟨_, rfl⟩
  have E6 : 6 ≤ E := by omega
  have KE : K + E = k + 1 := by omega
  have K1 : 1 ≤ K := by omega
  have Kr : (0:ℝ) < K := by exact_mod_cast K1
  have KEr : (K:ℝ) + E = k + 1 := by exact_mod_cast KE
  have Elow : (k:ℝ) + 7 ≤ 6 * E := by exact_mod_cast (by omega : k + 7 ≤ 6 * E)
  have Ehigh : 6 * (E:ℝ) ≤ k + 12 := by exact_mod_cast (by omega : 6 * E ≤ k + 12)
  let a : G → ℕ := fun g => ⌊K * w g⌋₊
  let y : G → ℝ := fun g => K * w g - a g
  have Kw : ∀ g, 0 ≤ K * w g := fun g => mul_nonneg Kr.le (hw.1 g)
  have yb : ∀ g, 0 ≤ y g ∧ y g ≤ 1 := fun g => ⟨sub_nonneg.2 (Nat.floor_le (Kw g)), by have := Nat.lt_floor_add_one (K * w g); simp only [y, a]; linarith⟩
  have ys : ∑ g, y g = K - ∑ g, (a g : ℝ) := by simp only [y, sum_sub_distrib, ← mul_sum, hw.2, mul_one]
  have yK : ∑ g, y g ≤ K := by rw [ys]; linarith [sum_nonneg fun g (_ : g ∈ univ) => Nat.cast_nonneg (α := ℝ) (a g)]
  have nm : Nice fun t => ∑ g, y g * F g t := Nice.sum _ fun g _ => (Nice.const _).mul (nF g)
  obtain ⟨x, x1, x2, x3, x4, x5⟩ := phases mz nF p0 mono osc nm E6 (K := K) (5 + Fintype.card G) y yb yK (by
    have h1 : (alive y).card ≤ Fintype.card G := card_le_univ _
    have h2 : Fintype.card G < 2 ^ (5 + Fintype.card G) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith)
  have cost := phaseCost_sum E6 (K := K) Kr.le (by linarith) (Fintype.card G)
  have zero : itg (fun t => (∑ g, y g * F g t - ∑ g, y g * F g t) ^ 2) = 0 := by simp [itg]
  rw [zero, zero_add, ← hQ] at x5
  have half : (0:ℝ) ≤ 1 / 2 ^ Fintype.card G := by positivity
  have x6 : itg (fun t => (∑ g, x g * F g t - ∑ g, y g * F g t) ^ 2) ≤ 21 / 10 * Q * (20885 / 10000) :=
    x5.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  let v : G → ℝ := fun g => (a g + x g) / K
  refine ⟨v, ⟨fun g => div_nonneg (add_nonneg (Nat.cast_nonneg _) (x1 g).1) Kr.le, ?_⟩, fun g h => ?_, ?_, ?_⟩
  · simp only [v]; rw [← sum_div, sum_add_distrib, x3, ys, div_eq_one_iff_eq Kr.ne']; ring
  · have a0 : a g = 0 := by simp [a, h]
    simp [v, a0, x2 g (by simp [y, a0, h])]
  · let I : G → ℕ := fun g => a g + if x g = 1 then 1 else 0
    have cover : supp v ⊆ (univ.filter fun g => I g ≠ 0) ∪ alive x := fun g hg => by
      have h : v g ≠ 0 := by simpa [supp] using hg
      by_contra q
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, mem_alive, not_and_or, I, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false] at q
      obtain ⟨⟨q1, q2⟩, q3⟩ := q
      exact h (by simp [v, q1, q3.resolve_right q2])
    have cI : (univ.filter fun g => I g ≠ 0).card ≤ ∑ g, I g := by
      rw [card_eq_sum_ones, sum_filter]; exact sum_le_sum fun g _ => by split_ifs with h <;> omega
    have tot : ((∑ g, I g : ℕ) : ℝ) + ∑ g ∈ alive x, x g = K := by
      have e : ∑ g ∈ alive x, x g = ∑ g, (x g - if x g = 1 then 1 else 0) := by
        rw [← sum_subset (subset_univ (alive x)) fun g _ hg => ?_]
        · exact sum_congr rfl fun g hg => by rw [if_neg (mem_alive.1 hg).2, sub_zero]
        · rw [mem_alive, not_and_or, not_not, not_not] at hg; rcases hg with h | h <;> simp [h]
      rw [e, sum_sub_distrib, x3, ys]
      simp only [I, Nat.cast_sum, Nat.cast_add, sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring
    refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
    rcases (alive x).eq_empty_or_nonempty with em | ne
    · rw [em, sum_empty, add_zero] at tot
      have : ∑ g, I g = K := by exact_mod_cast tot
      rw [em, card_empty]; omega
    · have pos : 0 < ∑ g ∈ alive x, x g := sum_pos (fun g hg => lt_of_le_of_ne (x1 g).1 (Ne.symm (mem_alive.1 hg).1)) ne
      have : ((∑ g, I g : ℕ) : ℝ) < K := by linarith
      have : ∑ g, I g < K := by exact_mod_cast this
      omega
  · have e : ∀ t, (∑ g, v g * F g t - ∑ g, w g * F g t) ^ 2 = 1 / (K:ℝ) ^ 2 * (∑ g, x g * F g t - ∑ g, y g * F g t) ^ 2 := fun t => by
      have : ∑ g, v g * F g t - ∑ g, w g * F g t = 1 / K * (∑ g, x g * F g t - ∑ g, y g * F g t) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun g _ => by simp only [v, y]; field_simp; ring
      rw [this]; ring
    change itg _ ≤ _
    simp only [e, itg_const_mul]
    have k29 : (29:ℝ) ≤ k := by exact_mod_cast k28
    calc _ ≤ 1 / (K:ℝ) ^ 2 * (21 / 10 * Q * (20885 / 10000)) := mul_le_mul_of_nonneg_left x6 (by positivity)
      _ ≤ _ := by
        rw [one_div, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have Kl : 5 * (k:ℝ) - 6 ≤ 6 * K := by linarith
        have kk : (k:ℝ) ≤ 1263 / 1000 * K := by linarith
        have : (k:ℝ) ^ 2 ≤ (1263 / 1000 * K) ^ 2 := pow_le_pow_left₀ kr.le kk 2
        nlinarith [mul_le_mul_of_nonneg_left this Q0, mul_nonneg Q0 (sq_nonneg (K:ℝ))]

/-- If the mass is spread, `∑ p² ≤ 1 / 84`, the conjectured bound holds for every `k`. For equal masses this means at least 84 zones. -/
theorem unrelated_orders_conjecture (mz : ∀ z, MeasurableSet {t | zone t = z}) (nF : ∀ g, Nice (F g)) (p0 : ∀ z, 0 < p z)
    (mono : ∀ t g h, r (zone t) g ≤ r (zone t) h → F g t ≤ F h t) (osc : ∀ t g h, F g t - F h t ≤ p (zone t)) (spread : ∑ z, p z ^ 2 ≤ 1 / 84) {w : G → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IsBlend v ∧ (∀ g, w g = 0 → v g = 0) ∧ (supp v).card ≤ k ∧ ∫ t in (0:ℝ)..1, (∑ g, v g * F g t - ∑ g, w g * F g t) ^ 2 ≤ 1 / (12 * (k:ℝ) ^ 2) := by
  obtain ⟨v, a, b, c, d⟩ := unrelated_orders mz nF p0 mono osc hw hk
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨v, a, b, c, d.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right spread (sq_nonneg (k:ℝ))]

end zones

section win
variable {ι S T Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype T] [Fintype Z] [DecidableEq Z]

/-- **What the audit misses.** If `B` wins by at most `D ≥ 0` on every blend of at most `k` groups, it wins by at most `D + 14 ∑ p² / k²` on the best blend, if that one has outcome rate `1 / 2`. -/
theorem unrelated_orders_win (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {n : ℕ} (r : Z → ι ≃ Fin n) {zone : ℝ → Z} (mz : ∀ z, MeasurableSet {t | zone t = z}) {p : Z → ℝ} (p0 : ∀ z, 0 < p z)
    (mono : ∀ t g h, r (zone t) g ≤ r (zone t) h → upto B.x (B.toScore.β g) t ≤ upto B.x (B.toScore.β h) t) (osc : ∀ t g h, upto B.x (B.toScore.β g) t - upto B.x (B.toScore.β h) t ≤ p (zone t))
    {w : ι → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2) (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D) (Hk : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) :
    B.auroc w - A.auroc w ≤ D + 14 * (∑ z, p z ^ 2) / (k:ℝ) ^ 2 := by
  obtain ⟨v, hv, vz, card, hE⟩ := unrelated_orders (F := fun g => upto B.x (B.toScore.β g)) mz (fun g => nice_upto _ _) p0 mono osc hw hk
  have E : ∫ t in (0:ℝ)..1, (upto B.x (mix B.toScore.β v) t - upto B.x (mix B.toScore.β w) t - 0) ^ 2 ≤ 7 * (∑ z, p z ^ 2) / (k:ℝ) ^ 2 := by
    simp only [sub_zero, upto_mix]; exact hE
  refine (win_le_near A B hAB hw half H hv vz hD (Hk _ hv card) E).trans (le_of_eq ?_)
  ring
end win

end BlendAudit
