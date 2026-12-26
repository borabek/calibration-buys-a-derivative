import BlendAudit.PowerError

/-!
# The term with the calibration error: the family

Group `i` has two pairs of values around `c i`, one value `1 - c i`, and two values near `1 / 2` that all groups share. Score `A` has the same law, with the two shared values joined at `1 / 2`, and is calibrated.
-/

open Finset

namespace BlendAudit

variable {γ : ℝ}

/-! ### The shared values -/

section shared
variable {Y : Type*} [Fintype Y]

/-- `±1`. -/
def way (b : Bool) : ℝ := if b then 1 else -1

/-- Values with a gap `ζ` at the shared places. -/
noncomputable def gapX (y : Y → ℝ) (ζ : ℝ) : Y ⊕ Bool → ℝ := Sum.elim y fun b => 1 / 2 + way b * ζ

/-- Second difference of `|t| ^ (1 + γ)`. -/
lemma second_diff (h0 : 0 ≤ γ) (h1 : γ < 1) {d ζ : ℝ} (hζ : 0 ≤ ζ) (ζ1 : ζ ≤ 1 / 32) (hd : 3 / 32 ≤ |d|) :
    0 ≤ |d + ζ| ^ (1 + γ) + |d - ζ| ^ (1 + γ) - 2 * |d| ^ (1 + γ) ∧ |d + ζ| ^ (1 + γ) + |d - ζ| ^ (1 + γ) - 2 * |d| ^ (1 + γ) ≤ 64 * ζ ^ 2 := by
  wlog d0 : 0 ≤ d generalizing d
  · have := this (d := -d) (by rwa [abs_neg]) (by linarith)
    rw [show -d + ζ = -(d - ζ) by ring, show -d - ζ = -(d + ζ) by ring, abs_neg, abs_neg, abs_neg] at this
    constructor <;> linarith [this.1, this.2]
  rw [abs_of_nonneg d0] at hd ⊢
  have a1 : 0 < d - ζ := by linarith
  have a2 : 0 < d + ζ := by linarith
  have a0 : 0 < d := by linarith
  rw [abs_of_pos a1, abs_of_pos a2]
  -- tangents of a convex power
  have tan : ∀ {x y : ℝ}, 0 < x → 0 < y → x ^ (1 + γ) + (1 + γ) * x ^ γ * (y - x) ≤ y ^ (1 + γ) := fun {x y} hx hy => by
    have q : -1 ≤ y / x - 1 := by
      have : 0 < y / x := by positivity
      linarith
    have b := one_add_mul_self_le_rpow_one_add q (p := 1 + γ) (by linarith)
    rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy.le hx.le, le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at b
    have e : x ^ (1 + γ) = x * x ^ γ := by rw [Real.rpow_add hx, Real.rpow_one]
    refine le_trans (le_of_eq ?_) b
    rw [e]; field_simp
  constructor
  · have t1 := tan a0 a2
    have t2 := tan a0 a1
    linarith
  · have t1 := tan a2 a0
    have t2 := tan a1 a0
    have s := (power_slope h0 h1 a1 (show d - ζ ≤ d + ζ by linarith)).2
    have b : (d - ζ) ^ (γ - 1) ≤ 16 := by
      calc (d - ζ) ^ (γ - 1) ≤ (1 / 16 : ℝ) ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
        _ ≤ (1 / 16 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 16 := by rw [Real.rpow_neg_one]; norm_num
    have b0 : 0 ≤ (d - ζ) ^ (γ - 1) := (Real.rpow_pos_of_pos a1 _).le
    have c : (d + ζ) ^ γ - (d - ζ) ^ γ ≤ 32 * ζ := by
      have : γ * (d - ζ) ^ (γ - 1) ≤ 16 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ d + ζ - (d - ζ))
      linarith
    have g0 : 0 ≤ (d + ζ) ^ γ - (d - ζ) ^ γ := sub_nonneg.2 (Real.rpow_le_rpow a1.le (by linarith) h0)
    have : (1 + γ) * ζ * ((d + ζ) ^ γ - (d - ζ) ^ γ) ≤ 2 * ζ * (32 * ζ) := mul_le_mul (by nlinarith) c g0 (by linarith)
    nlinarith

/-- The gain of `B` from the shared values. -/
lemma gapX_gain (h0 : 0 ≤ γ) (h1 : γ < 1) {ζ : ℝ} (hζ : 0 ≤ ζ) (ζ1 : ζ ≤ 1 / 32) (y : Y → ℝ) (hy : ∀ s, 3 / 32 ≤ |1 / 2 - y s|) (f : Y → ℝ) (f0 : ∀ s, 0 ≤ f s) (f1 : ∑ s, f s = 1 / 2) :
    let m : Y ⊕ Bool → ℝ := Sum.elim f fun _ => 1 / 4
    let D := crossForm (fun s t => |gapX y ζ s - gapX y ζ t| ^ (1 + γ)) m m / 2 - crossForm (fun s t => |gapX y 0 s - gapX y 0 t| ^ (1 + γ)) m m / 2
    1 / 16 * (2 * ζ) ^ (1 + γ) ≤ D ∧ D ≤ 1 / 16 * (2 * ζ) ^ (1 + γ) + 8 * ζ ^ 2 := by
  intro m D
  have g0 : (1:ℝ) + γ ≠ 0 := by linarith
  have form : ∀ ζ : ℝ, 0 ≤ ζ → crossForm (fun s t => |gapX y ζ s - gapX y ζ t| ^ (1 + γ)) m m =
      ∑ s, ∑ t, f s * f t * |y s - y t| ^ (1 + γ) + 1 / 2 * ∑ s, f s * (|1 / 2 - y s + ζ| ^ (1 + γ) + |1 / 2 - y s - ζ| ^ (1 + γ)) + 1 / 8 * (2 * ζ) ^ (1 + γ) := fun ζ hζ => by
    unfold crossForm
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, gapX, Sum.elim_inl, Sum.elim_inr, m, way, if_true, if_false, Bool.false_eq_true]
    have e1 : |(1:ℝ) / 2 + 1 * ζ - (1 / 2 + 1 * ζ)| ^ (1 + γ) = 0 := by rw [sub_self, abs_zero, Real.zero_rpow g0]
    have e2 : |(1:ℝ) / 2 + -1 * ζ - (1 / 2 + -1 * ζ)| ^ (1 + γ) = 0 := by rw [sub_self, abs_zero, Real.zero_rpow g0]
    have e3 : |(1:ℝ) / 2 + 1 * ζ - (1 / 2 + -1 * ζ)| ^ (1 + γ) = (2 * ζ) ^ (1 + γ) := by rw [show (1:ℝ) / 2 + 1 * ζ - (1 / 2 + -1 * ζ) = 2 * ζ by ring, abs_of_nonneg (by linarith)]
    have e4 : |(1:ℝ) / 2 + -1 * ζ - (1 / 2 + 1 * ζ)| ^ (1 + γ) = (2 * ζ) ^ (1 + γ) := by rw [show (1:ℝ) / 2 + -1 * ζ - (1 / 2 + 1 * ζ) = -(2 * ζ) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [e1, e2, e3, e4]
    have c1 : ∀ s, |(1:ℝ) / 2 + 1 * ζ - y s| = |1 / 2 - y s + ζ| := fun s => by congr 1; ring
    have c2 : ∀ s, |(1:ℝ) / 2 + -1 * ζ - y s| = |1 / 2 - y s - ζ| := fun s => by congr 1; ring
    have c3 : ∀ s, |y s - ((1:ℝ) / 2 + 1 * ζ)| = |1 / 2 - y s + ζ| := fun s => by rw [abs_sub_comm]; congr 1; ring
    have c4 : ∀ s, |y s - ((1:ℝ) / 2 + -1 * ζ)| = |1 / 2 - y s - ζ| := fun s => by rw [abs_sub_comm]; congr 1; ring
    simp only [c1, c2, c3, c4, sum_add_distrib, mul_add, mul_sum]
    have r : ∀ g : Y → ℝ, ∑ s, f s * (1 / 4) * g s = 1 / 4 * ∑ s, f s * g s := fun g => by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
    have r' : ∀ g : Y → ℝ, ∑ s, 1 / 4 * f s * g s = 1 / 4 * ∑ s, f s * g s := fun g => by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
    have r'' : ∀ g : Y → ℝ, ∑ s, 1 / 2 * (f s * g s) = 1 / 2 * ∑ s, f s * g s := fun g => by rw [mul_sum]
    simp only [r, r', r'']
    ring
  have all : D = 1 / 16 * (2 * ζ) ^ (1 + γ) + 1 / 4 * ∑ s, f s * (|1 / 2 - y s + ζ| ^ (1 + γ) + |1 / 2 - y s - ζ| ^ (1 + γ) - 2 * |1 / 2 - y s| ^ (1 + γ)) := by
    simp only [D]
    rw [form ζ hζ, form 0 le_rfl, mul_zero, Real.zero_rpow g0]
    simp only [add_zero, sub_zero, mul_sub, sum_sub_distrib]
    have : ∑ s, f s * (|1 / 2 - y s| ^ (1 + γ) + |1 / 2 - y s| ^ (1 + γ)) = ∑ s, f s * (2 * |1 / 2 - y s| ^ (1 + γ)) := sum_congr rfl fun s _ => by ring
    rw [this]; ring
  have lo : 0 ≤ ∑ s, f s * (|1 / 2 - y s + ζ| ^ (1 + γ) + |1 / 2 - y s - ζ| ^ (1 + γ) - 2 * |1 / 2 - y s| ^ (1 + γ)) := sum_nonneg fun s _ => mul_nonneg (f0 s) (second_diff h0 h1 hζ ζ1 (hy s)).1
  have up : ∑ s, f s * (|1 / 2 - y s + ζ| ^ (1 + γ) + |1 / 2 - y s - ζ| ^ (1 + γ) - 2 * |1 / 2 - y s| ^ (1 + γ)) ≤ 1 / 2 * (64 * ζ ^ 2) := by
    refine (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (second_diff h0 h1 hζ ζ1 (hy s)).2 (f0 s)).trans (le_of_eq ?_)
    rw [← sum_mul, f1]
  rw [all]; constructor <;> linarith

end shared

end BlendAudit
