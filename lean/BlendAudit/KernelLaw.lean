import BlendAudit.FewDirections
import BlendAudit.SharpUpper

/-!
# An upper bound for all kernels

A kernel is given by a curve `φ` in a Hilbert space: `K(x, y) = ⟪φ x, φ y⟫`. The win is `‖a_v‖² - ‖b_v‖²`, where `b_g` is the mean of `φ` under the law of `B` in group `g`.
If `φ` lies within `δ` of a space of dimension `n` at the values of `B`, blends of `n + 1` groups hide at most `4 δ²`.
For a curve with speed at most `L` this gives `L² / k²` for blends of `k` groups, for every kernel of this kind.
-/

open Finset
open scoped InnerProductSpace

namespace BlendAudit

variable {ι S H : Type*} [Fintype ι] [Fintype S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mean of the curve under a law. -/
noncomputable def meanVec (φ : S → H) (β : ι → S → ℝ) (g : ι) : H := ∑ s, β g s • φ s

lemma blend_mean (φ : S → H) (β : ι → S → ℝ) (v : ι → ℝ) : blendVec (meanVec φ β) v = ∑ s, (∑ g, v g * β g s) • φ s := by
  simp only [blendVec, meanVec, smul_sum, sum_smul, smul_smul]; exact sum_comm

/-- The curve may be changed by any function of the matched rows. -/
lemma matched_gap (φ ψ : S → H) (β : ι → S → ℝ) (hβ : ∀ g s, 0 ≤ β g s) (mass : ∀ g, ∑ s, β g s = 1) {δ : ℝ} (hδ : ∀ s, ‖φ s - ψ s‖ ≤ δ) {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w)
    (h : blendVec (meanVec ψ β) v = blendVec (meanVec ψ β) w) : ‖blendVec (meanVec φ β) v - blendVec (meanVec φ β) w‖ ≤ 2 * δ := by
  have near : ∀ u, IsBlend u → ‖blendVec (meanVec φ β) u - blendVec (meanVec ψ β) u‖ ≤ δ := fun u hu => by
    rw [blend_mean, blend_mean, ← sum_sub_distrib]
    have one : ∑ s, ∑ g, u g * β g s = 1 := by
      rw [sum_comm, ← hu.2]; exact sum_congr rfl fun g _ => by rw [← mul_sum, mass, mul_one]
    calc _ ≤ ∑ s, ‖(∑ g, u g * β g s) • φ s - (∑ g, u g * β g s) • ψ s‖ := norm_sum_le _ _
      _ ≤ ∑ s, (∑ g, u g * β g s) * δ := sum_le_sum fun s _ => by
          have p : 0 ≤ ∑ g, u g * β g s := sum_nonneg fun g _ => mul_nonneg (hu.1 g) (hβ g s)
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg p]; exact mul_le_mul_of_nonneg_left (hδ s) p
      _ = δ := by rw [← sum_mul, one, one_mul]
  have a := near v hv
  have b := near w hw
  rw [h] at a
  calc _ = ‖(blendVec (meanVec φ β) v - blendVec (meanVec ψ β) w) - (blendVec (meanVec φ β) w - blendVec (meanVec ψ β) w)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * δ := by linarith

/-- **Upper bound by approximation.** Let `J` index functions `c j` of the score, one of them constant, whose span comes within `δ` of the curve. -/
theorem kernel_upper {J : Type*} [Fintype J] (φ : S → H) (β : ι → S → ℝ) (hβ : ∀ g s, 0 ≤ β g s) (mass : ∀ g, ∑ s, β g s = 1) (a : ι → H)
    (c : J → S → ℝ) (e : J → H) (one : ∃ l : J → ℝ, ∀ s, ∑ j, l j * c j s = 1) {δ : ℝ} (hδ : ∀ s, ‖φ s - ∑ j, c j s • e j‖ ≤ δ) {D : ℝ}
    (H : ∀ v, IsBlend v → (supp v).card ≤ Fintype.card J → ‖blendVec a v‖ ^ 2 - ‖blendVec (meanVec φ β) v‖ ^ 2 ≤ D) (w : ι → ℝ) (hw : IsBlend w) :
    ‖blendVec a w‖ ^ 2 - ‖blendVec (meanVec φ β) w‖ ^ 2 ≤ D + 4 * δ ^ 2 := by
  classical
  let b := meanVec φ β
  let b₀ := blendVec b w
  let R : J → ι → ℝ := fun j g => ∑ s, β g s * c j s
  obtain ⟨l, hl⟩ := one
  have tot : ∀ g, ∑ j, l j * R j g = 1 := fun g => by
    simp only [R, mul_sum]; rw [sum_comm, ← mass g]
    exact sum_congr rfl fun s _ => by
      have : ∑ j, l j * (β g s * c j s) = β g s * ∑ j, l j * c j s := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this, hl s, mul_one]
  let G : (ι → ℝ) → ℝ := fun v => ‖blendVec a v‖ ^ 2 - 2 * ⟪blendVec b v, b₀⟫_ℝ + ‖b₀‖ ^ 2
  have hG : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
    simp only [G, blendVec_comb, inner_add_left, real_inner_smul_left, smul_eq_mul]
    have n : ‖p • blendVec a x + q • blendVec a y‖ ^ 2 ≤ p * ‖blendVec a x‖ ^ 2 + q * ‖blendVec a y‖ ^ 2 := by
      have t := norm_add_le (p • blendVec a x) (q • blendVec a y)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at t
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      obtain rfl : q = 1 - p := by linarith
      nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (‖blendVec a x‖ - ‖blendVec a y‖))]
    obtain rfl : q = 1 - p := by linarith
    nlinarith
  have total1 : ∀ u : ι → ℝ, ∑ j, l j * lin (R j) u = ∑ g, u g := fun u => by
    simp only [lin_apply, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun g _ => by
      have : ∑ j, l j * (u g * R j g) = u g * ∑ j, l j * R j g := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this, tot, mul_one]
  obtain ⟨v, v0, vrow, vc, vle⟩ := sparse_of_convexOn' (fun j => lin (R j)) (fun d hd h => by
    have z : ∑ g, d g = 0 := by rw [← total1]; exact sum_eq_zero fun j _ => by rw [h j, mul_zero]
    funext g; exact (sum_eq_zero_iff_of_nonneg fun g _ => hd g).1 z g (mem_univ g)) G w hw.1 (hG.subset (Set.subset_univ _) (by
      intro x hx y hy p q hp hq hpq
      refine ⟨fun i => add_nonneg (mul_nonneg hp (hx.1 i)) (mul_nonneg hq (hy.1 i)), fun j => ?_⟩
      rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hpq, one_smul]))
  have hv : IsBlend v := ⟨v0, by rw [← total1, ← hw.2, ← total1 w]; exact sum_congr rfl fun j _ => by rw [vrow j]⟩
  have rows : ∀ u, blendVec (meanVec (fun s => ∑ j, c j s • e j) β) u = ∑ j, (∑ g, u g * R j g) • e j := fun u => by
    rw [blend_mean]
    simp only [smul_sum, smul_smul]; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_smul]; congr 1
    simp only [R, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun s _ => by ring
  have match' : blendVec (meanVec (fun s => ∑ j, c j s • e j) β) v = blendVec (meanVec (fun s => ∑ j, c j s • e j) β) w := by
    rw [rows, rows]; exact sum_congr rfl fun j _ => by have := vrow j; simp only [lin_apply] at this; rw [this]
  have gap := matched_gap φ _ β hβ mass hδ hv hw match'
  have gap2 := pow_le_pow_left₀ (norm_nonneg _) gap 2
  have low := H v hv vc
  have ex : ‖b₀‖ ^ 2 = ⟪blendVec b w, b₀⟫_ℝ := (real_inner_self_eq_norm_sq b₀).symm
  have sq : ‖blendVec b v - b₀‖ ^ 2 = ‖blendVec b v‖ ^ 2 - 2 * ⟪blendVec b v, b₀⟫_ℝ + ‖b₀‖ ^ 2 := norm_sub_sq_real _ _
  change ‖blendVec b v - b₀‖ ^ 2 ≤ _ at gap2
  change ‖blendVec a v‖ ^ 2 - ‖blendVec b v‖ ^ 2 ≤ D at low
  change ‖blendVec a w‖ ^ 2 - ‖b₀‖ ^ 2 ≤ _
  simp only [G] at vle
  nlinarith

/-- **Curves of bounded speed.** If `‖Φ x - Φ y‖ ≤ L |x - y|`, blends of `k` groups hide at most `L² / k²`. No calibration is used. -/
theorem kernel_speed (Φ : ℝ → H) {L : ℝ} (hΦ : ∀ x y, ‖Φ x - Φ y‖ ≤ L * |x - y|) (x : S → ℝ) (x0 : ∀ s, 0 ≤ x s) (x1 : ∀ s, x s ≤ 1)
    (β : ι → S → ℝ) (hβ : ∀ g s, 0 ≤ β g s) (mass : ∀ g, ∑ s, β g s = 1) (a : ι → H) {k : ℕ} (hk : 1 ≤ k) {D : ℝ}
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → ‖blendVec a v‖ ^ 2 - ‖blendVec (meanVec (fun s => Φ (x s)) β) v‖ ^ 2 ≤ D) (w : ι → ℝ) (hw : IsBlend w) :
    ‖blendVec a w‖ ^ 2 - ‖blendVec (meanVec (fun s => Φ (x s)) β) w‖ ^ 2 ≤ D + L ^ 2 / (k:ℝ) ^ 2 := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have L0 : 0 ≤ L := by have := (norm_nonneg _).trans (hΦ 1 0); simpa using this
  let q : S → Fin k := fun s => ⟨min ⌊x s * k⌋₊ (k - 1), by omega⟩
  have near : ∀ s, |x s - ((q s : ℕ) + 1 / 2) / k| ≤ 1 / (2 * k) := fun s => by
    have fl := Nat.floor_le (mul_nonneg (x0 s) k0.le)
    have lt := Nat.lt_floor_add_one (x s * k)
    have key : |x s * k - ((q s : ℕ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases h : ⌊x s * k⌋₊ ≤ k - 1
      · have e : (q s : ℕ) = ⌊x s * k⌋₊ := min_eq_left h
        rw [e, abs_le]; constructor <;> linarith
      · have e : (q s : ℕ) = k - 1 := min_eq_right (not_le.1 h).le
        have e' : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hk]; ring
        have top : x s * k ≤ k := by nlinarith [x1 s]
        have low : (k:ℝ) ≤ x s * k := le_trans (by exact_mod_cast (by omega : k ≤ ⌊x s * k⌋₊)) fl
        rw [e, e', abs_le]; constructor <;> linarith
    have e : x s - ((q s : ℕ) + 1 / 2) / k = (x s * k - ((q s : ℕ) + 1 / 2)) / k := by field_simp
    rw [e, abs_div, abs_of_pos k0, div_le_iff₀ k0]
    calc _ ≤ 1 / 2 := key
      _ = 1 / (2 * k) * (k:ℝ) := by field_simp
  have main := kernel_upper (J := Fin k) (fun s => Φ (x s)) β hβ mass a (fun j s => if q s = j then 1 else 0) (fun j => Φ (((j : ℕ) + 1 / 2) / k)) ⟨fun _ => 1, fun s => by simp⟩
    (δ := L * (1 / (2 * k))) (fun s => by
      have : ∑ j, (if q s = j then (1:ℝ) else 0) • Φ (((j : ℕ) + 1 / 2) / k) = Φ (((q s : ℕ) + 1 / 2) / k) := by simp
      rw [this]; exact (hΦ _ _).trans (mul_le_mul_of_nonneg_left (near s) L0)) (by simpa using H) w hw
  have f : 4 * (L * (1 / (2 * (k:ℝ)))) ^ 2 = L ^ 2 / (k:ℝ) ^ 2 := by field_simp; ring
  rwa [f] at main

end BlendAudit
