import BlendAudit.TiedPrecision
import BlendAudit.DrawsCertificate

/-!
# Average precision under a quadratic form

On a blend, average precision is a sum of ratios of linear functions of the weights, so it is not a quadratic form. But a ratio
`P U / N` is close to its first-order part near a reference point, and the error is a product of two
deviations divided by `N`. That product is at most a square, and `N` is at least a fixed share of the total. So the difference
between two scores has a quadratic form above it, which is exact at the reference point.
-/

open Finset

namespace BlendAudit

/-! ### One ratio -/

lemma ratio_above {P U N e ρ σ c f : ℝ} (e0 : 0 < e) (c0 : 0 < c) (f0 : 0 < f) (hN : f * e ≤ N) :
    e * (P * (U / N)) ≤ e * (ρ * P + σ * U - ρ * σ * N) + ((P - σ * N) + c * (U - ρ * N)) ^ 2 / (4 * c * f) := by
  have N0 : 0 < N := (mul_pos f0 e0).trans_le hN
  have h1 : e * (P * (U / N)) = e * (ρ * P + σ * U - ρ * σ * N) + e / N * ((P - σ * N) * (U - ρ * N)) := by
    field_simp; ring
  have h2 : (P - σ * N) * (U - ρ * N) ≤ ((P - σ * N) + c * (U - ρ * N)) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have := sq_nonneg ((P - σ * N) - c * (U - ρ * N))
    linarith
  have h3 : e / N ≤ 1 / f := by rw [div_le_div_iff₀ N0 f0]; linarith
  have q0 : 0 ≤ ((P - σ * N) + c * (U - ρ * N)) ^ 2 / (4 * c) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 (div_pos e0 N0).le
  have h5 := mul_le_mul_of_nonneg_right h3 q0
  have h6 : 1 / f * (((P - σ * N) + c * (U - ρ * N)) ^ 2 / (4 * c)) =
      ((P - σ * N) + c * (U - ρ * N)) ^ 2 / (4 * c * f) := by field_simp
  rw [h1]; linarith

lemma ratio_below {P U N e ρ σ c f : ℝ} (e0 : 0 < e) (c0 : 0 < c) (f0 : 0 < f) (hN : f * e ≤ N) :
    -(e * (P * (U / N))) ≤ -(e * (ρ * P + σ * U - ρ * σ * N)) + ((P - σ * N) - c * (U - ρ * N)) ^ 2 / (4 * c * f) := by
  have N0 : 0 < N := (mul_pos f0 e0).trans_le hN
  have h1 : -(e * (P * (U / N))) = -(e * (ρ * P + σ * U - ρ * σ * N)) + e / N * -((P - σ * N) * (U - ρ * N)) := by
    field_simp; ring
  have h2 : -((P - σ * N) * (U - ρ * N)) ≤ ((P - σ * N) - c * (U - ρ * N)) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have := sq_nonneg ((P - σ * N) + c * (U - ρ * N))
    linarith
  have h3 : e / N ≤ 1 / f := by rw [div_le_div_iff₀ N0 f0]; linarith
  have q0 : 0 ≤ ((P - σ * N) - c * (U - ρ * N)) ^ 2 / (4 * c) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 (div_pos e0 N0).le
  have h5 := mul_le_mul_of_nonneg_right h3 q0
  have h6 : 1 / f * (((P - σ * N) - c * (U - ρ * N)) ^ 2 / (4 * c)) =
      ((P - σ * N) - c * (U - ρ * N)) ^ 2 / (4 * c * f) := by field_simp
  rw [h1]; linarith

/-! ### Average precision of a population of kinds -/

section kinds
variable {R n : ℕ}

/-- Mass with outcome `o` at value `s` of the score `a`. Values are listed from the highest to the lowest. -/
noncomputable def atValue (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) (o : Bool) (s : Fin n) : ℝ :=
  ∑ z, if a z = s then μ (z, o) else 0

/-- Mass of the positives. -/
noncomputable def positives (μ : Fin R × Bool → ℝ) : ℝ := ∑ z, μ (z, true)

/-- Average precision of the score `a`, tied people flagged together. -/
noncomputable def avgPrecision (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) : ℝ :=
  tiedNum (atValue a μ true) (atValue a μ false) / positives μ

/-- Integral of a function of the kind. -/
noncomputable def against (μ : Fin R × Bool → ℝ) (h : Fin R × Bool → ℝ) : ℝ := ∑ v, μ v * h v

/-- Indicators: positive at `s`; positive at `s` or higher; anyone at `s` or higher. -/
def hit {F : Type*} [Field F] (a : Fin R → Fin n) (s : Fin n) (v : Fin R × Bool) : F := if a v.1 = s ∧ v.2 = true then 1 else 0
def found {F : Type*} [Field F] (a : Fin R → Fin n) (s : Fin n) (v : Fin R × Bool) : F := if a v.1 ≤ s ∧ v.2 = true then 1 else 0
def flagged {F : Type*} [Field F] (a : Fin R → Fin n) (s : Fin n) (v : Fin R × Bool) : F := if a v.1 ≤ s then 1 else 0

lemma against_hit (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) (s : Fin n) : against μ (hit a s) = atValue a μ true s := by
  rw [against, Fintype.sum_prod_type, atValue]
  exact sum_congr rfl fun z _ => by simp [hit]

lemma cum_atValue (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) (o : Bool) (s : Fin n) :
    cum (atValue a μ o) (s + 1) = ∑ z, if a z ≤ s then μ (z, o) else 0 := by
  have : ∀ t : Fin n, (if t.val < s.val + 1 then atValue a μ o t else 0) =
      ∑ z, if a z = t then (if t ≤ s then μ (z, o) else 0) else 0 := fun t => by
    have e : t.val < s.val + 1 ↔ t ≤ s := by rw [Nat.lt_succ_iff]; rfl
    simp only [e, atValue]
    split_ifs with h
    · rfl
    · simp
  rw [cum]
  simp only [this]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by simp

lemma against_found (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) (s : Fin n) :
    against μ (found a s) = cum (atValue a μ true) (s + 1) := by
  rw [cum_atValue, against, Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ => by simp [found]

lemma against_flagged (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) (s : Fin n) :
    against μ (flagged a s) = cum (atValue a μ true) (s + 1) + cum (atValue a μ false) (s + 1) := by
  rw [cum_atValue, cum_atValue, against, Fintype.sum_prod_type, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by simp only [flagged, Fintype.sum_bool]; split_ifs <;> simp

/-- Constants of the form for one score: reference precision `ρ`, reference share `σ` of the people at `s` who are positive, `c`, and a lower
bound `f` for the flagged share. -/
structure Slope (n : ℕ) where
  ρ : Fin n → ℚ
  σ : Fin n → ℚ
  c : Fin n → ℚ
  f : Fin n → ℚ

variable {F : Type*} [Field F] [CharZero F]

/-- First-order part. -/
def Slope.line (x : Slope n) (a : Fin R → Fin n) (v : Fin R × Bool) : F :=
  ∑ s, ((x.ρ s : F) * hit a s v + (x.σ s : F) * found a s v - (x.ρ s : F) * (x.σ s : F) * flagged a s v)

/-- Deviation. The sign is that of the score in the comparison. -/
def Slope.dev (x : Slope n) (g : F) (a : Fin R → Fin n) (s : Fin n) (v : Fin R × Bool) : F :=
  (hit a s v - (x.σ s : F) * flagged a s v) + g * ((x.c s : F) * (found a s v - (x.ρ s : F) * flagged a s v))

/-- The part of the pair function that belongs to one score. -/
def Slope.piece (x : Slope n) (g : F) (a : Fin R → Fin n) (u v : Fin R × Bool) : F :=
  g * (x.line a u + x.line a v) / 2 + ∑ s, x.dev g a s u * x.dev g a s v / (4 * (x.c s : F) * (x.f s : F))

/-- The pair function for average precision: `B` minus `A`, against the bound `t`. -/
def precKernel (x y : Slope n) (a b : Fin R → Fin n) (t : F) (u v : Fin R × Bool) : F :=
  y.piece 1 b u v + x.piece (-1) a u v - t * ((if u.2 then 1 else 0) + if v.2 then 1 else 0) / 2

end kinds

section form
variable {R n : ℕ} {μ : Fin R × Bool → ℝ}

lemma against_add (g h : Fin R × Bool → ℝ) : against μ (fun v => g v + h v) = against μ g + against μ h := by
  simp only [against, mul_add, sum_add_distrib]

lemma against_mul (c : ℝ) (h : Fin R × Bool → ℝ) : against μ (fun v => c * h v) = c * against μ h := by
  simp only [against, mul_sum]; exact sum_congr rfl fun v _ => by ring

lemma against_sum {J : Type*} (s : Finset J) (h : J → Fin R × Bool → ℝ) :
    against μ (fun v => ∑ j ∈ s, h j v) = ∑ j ∈ s, against μ (h j) := by
  simp only [against, mul_sum]; exact sum_comm

lemma pairing_mul (g h : Fin R × Bool → ℝ) : kernelSum (fun u v => g u * h v) μ μ = against μ g * against μ h := by
  rw [kernelSum, against, against, sum_mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma pairing_add (k l : Fin R × Bool → Fin R × Bool → ℝ) :
    kernelSum (fun u v => k u v + l u v) μ μ = kernelSum k μ μ + kernelSum l μ μ := by
  simp only [kernelSum, mul_add, sum_add_distrib]

lemma pairing_scale (c : ℝ) (k : Fin R × Bool → Fin R × Bool → ℝ) :
    kernelSum (fun u v => c * k u v) μ μ = c * kernelSum k μ μ := by
  simp only [kernelSum, mul_sum]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma pairing_sum {J : Type*} (s : Finset J) (k : J → Fin R × Bool → Fin R × Bool → ℝ) :
    kernelSum (fun u v => ∑ j ∈ s, k j u v) μ μ = ∑ j ∈ s, kernelSum (k j) μ μ := by
  simp only [kernelSum, mul_sum]
  symm; rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]

/-- One score: the form of its part. -/
lemma piece_form (x : Slope n) (g : ℝ) (a : Fin R → Fin n) : kernelSum (x.piece g a) μ μ =
    g * (against μ (fun _ => 1) * against μ (x.line a)) +
      ∑ s, against μ (x.dev g a s) ^ 2 / (4 * (x.c s : ℝ) * (x.f s : ℝ)) := by
  have e : x.piece g a = fun u v => (g / 2 * (x.line a u * 1) + g / 2 * (1 * x.line a v)) +
      ∑ s, 1 / (4 * (x.c s : ℝ) * (x.f s : ℝ)) * (x.dev g a s u * x.dev g a s v) := by
    funext u v
    rw [Slope.piece]
    congr 1
    · ring
    · exact sum_congr rfl fun s _ => by ring
  rw [e, pairing_add, pairing_add, pairing_scale, pairing_scale, pairing_sum,
    pairing_mul (x.line a) fun _ => 1, pairing_mul (fun _ => 1) (x.line a)]
  congr 1
  · ring
  · refine sum_congr rfl fun s _ => ?_
    rw [pairing_scale, pairing_mul]; ring

lemma line_against (x : Slope n) (a : Fin R → Fin n) : against μ (x.line a) =
    ∑ s, ((x.ρ s : ℝ) * against μ (hit a s) + (x.σ s : ℝ) * against μ (found a s) -
      (x.ρ s : ℝ) * (x.σ s : ℝ) * against μ (flagged a s)) := by
  have : (x.line a : Fin R × Bool → ℝ) = fun v => ∑ s, (((x.ρ s : ℝ) * hit a s v + (x.σ s : ℝ) * found a s v) +
      -((x.ρ s : ℝ) * (x.σ s : ℝ)) * flagged a s v) := by
    funext v; rw [Slope.line]; exact sum_congr rfl fun s _ => by ring
  rw [this, against_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [against_add, against_add, against_mul, against_mul, against_mul]; ring

lemma dev_against (x : Slope n) (g : ℝ) (a : Fin R → Fin n) (s : Fin n) : against μ (x.dev g a s) =
    (against μ (hit a s) - x.σ s * against μ (flagged a s)) +
      g * (x.c s * (against μ (found a s) - x.ρ s * against μ (flagged a s))) := by
  have : (x.dev g a s : Fin R × Bool → ℝ) = fun v => ((hit a s v + -(x.σ s : ℝ) * flagged a s v) +
      (g * x.c s) * found a s v) + -(g * x.c s * x.ρ s) * flagged a s v := by
    funext v; rw [Slope.dev]; ring
  rw [this, against_add, against_add, against_add, against_mul, against_mul, against_mul]; ring

/-- The constants are usable. -/
def Slope.Good (x : Slope n) : Prop := ∀ s, 0 < x.c s ∧ 0 < x.f s

lemma tied_above (y : Slope n) (hy : y.Good) (b : Fin R → Fin n) (e0 : 0 < against μ fun _ => 1)
    (hf : ∀ s, (y.f s : ℝ) * (against μ fun _ => 1) ≤ against μ (flagged b s)) :
    (against μ fun _ => 1) * tiedNum (atValue b μ true) (atValue b μ false) ≤ kernelSum (y.piece 1 b) μ μ := by
  rw [piece_form, line_against, tiedNum, mul_sum, mul_sum, one_mul, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [dev_against, one_mul, endPrec, ← against_hit, ← against_flagged, ← against_found]
  exact ratio_above e0 (by exact_mod_cast (hy s).1) (by exact_mod_cast (hy s).2) (hf s)

lemma tied_below (x : Slope n) (hx : x.Good) (a : Fin R → Fin n) (e0 : 0 < against μ fun _ => 1)
    (hf : ∀ s, (x.f s : ℝ) * (against μ fun _ => 1) ≤ against μ (flagged a s)) :
    -((against μ fun _ => 1) * tiedNum (atValue a μ true) (atValue a μ false)) ≤ kernelSum (x.piece (-1) a) μ μ := by
  rw [piece_form, line_against, tiedNum, mul_sum, mul_sum, neg_one_mul, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [dev_against, endPrec, ← against_hit, ← against_flagged, ← against_found]
  have := ratio_below (P := against μ (hit a s)) (U := against μ (found a s)) (ρ := x.ρ s) (σ := x.σ s) e0
    (by exact_mod_cast (hx s).1 : (0:ℝ) < x.c s) (by exact_mod_cast (hx s).2 : (0:ℝ) < x.f s) (hf s)
  refine this.trans (le_of_eq ?_)
  ring

/-- **Average precision under a quadratic form.** If the flagged shares are at least `f` and the form of `precKernel` at `t` is not positive,
the average precision of `B` is at most `t` above that of `A`. -/
theorem precision_of_form {x y : Slope n} (hx : x.Good) (hy : y.Good) {a b : Fin R → Fin n} {t : ℝ}
    (e0 : 0 < against μ fun _ => 1) (p0 : 0 < positives μ)
    (fa : ∀ s, (x.f s : ℝ) * (against μ fun _ => 1) ≤ against μ (flagged a s))
    (fb : ∀ s, (y.f s : ℝ) * (against μ fun _ => 1) ≤ against μ (flagged b s))
    (h : kernelSum (precKernel x y a b t) μ μ ≤ 0) : avgPrecision b μ - avgPrecision a μ ≤ t := by
  have hp : against μ (fun v => if v.2 then 1 else 0) = positives μ := by
    rw [against, Fintype.sum_prod_type, positives]
    exact sum_congr rfl fun z _ => by simp
  have e : precKernel x y a b t = fun u v => (y.piece 1 b u v + x.piece (-1) a u v) +
      ((-(t / 2)) * ((if u.2 then 1 else 0) * 1) + (-(t / 2)) * (1 * if v.2 then 1 else 0)) := by
    funext u v; rw [precKernel]; ring
  rw [e, pairing_add, pairing_add, pairing_add, pairing_scale, pairing_scale,
    pairing_mul (fun u : Fin R × Bool => if u.2 then (1:ℝ) else 0) fun _ => 1,
    pairing_mul (fun _ => 1) (fun u : Fin R × Bool => if u.2 then (1:ℝ) else 0), hp] at h
  have h1 := tied_above y hy b e0 fb
  have h2 := tied_below x hx a e0 fa
  rw [avgPrecision, avgPrecision, ← sub_div, div_le_iff₀ p0]
  have : (against μ fun _ => 1) * (tiedNum (atValue b μ true) (atValue b μ false) -
      tiedNum (atValue a μ true) (atValue a μ false) - t * positives μ) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right this e0
  linarith

/-- The form is exact at the reference point. -/
theorem precision_tight {x y : Slope n} {a b : Fin R → Fin n} {t : ℝ}
    (fa : ∀ s, 0 < against μ (flagged a s)) (fb : ∀ s, 0 < against μ (flagged b s))
    (xρ : ∀ s, x.ρ s * against μ (flagged a s) = against μ (found a s))
    (xσ : ∀ s, x.σ s * against μ (flagged a s) = against μ (hit a s))
    (yρ : ∀ s, y.ρ s * against μ (flagged b s) = against μ (found b s))
    (yσ : ∀ s, y.σ s * against μ (flagged b s) = against μ (hit b s)) :
    kernelSum (precKernel x y a b t) μ μ = (against μ fun _ => 1) *
      (tiedNum (atValue b μ true) (atValue b μ false) - tiedNum (atValue a μ true) (atValue a μ false) - t * positives μ) := by
  have hp : against μ (fun v => if v.2 then 1 else 0) = positives μ := by
    rw [against, Fintype.sum_prod_type, positives]
    exact sum_congr rfl fun z _ => by simp
  have e : precKernel x y a b t = fun u v => (y.piece 1 b u v + x.piece (-1) a u v) +
      ((-(t / 2)) * ((if u.2 then 1 else 0) * 1) + (-(t / 2)) * (1 * if v.2 then 1 else 0)) := by
    funext u v; rw [precKernel]; ring
  have one : ∀ (x : Slope n) (g : ℝ) (a : Fin R → Fin n), (∀ s, 0 < against μ (flagged a s)) →
      (∀ s, x.ρ s * against μ (flagged a s) = against μ (found a s)) →
      (∀ s, x.σ s * against μ (flagged a s) = against μ (hit a s)) →
      kernelSum (x.piece g a) μ μ = g * ((against μ fun _ => 1) * tiedNum (atValue a μ true) (atValue a μ false)) := by
    intro x g a f0 h1 h2
    rw [piece_form, line_against]
    have : ∑ s, against μ (x.dev g a s) ^ 2 / (4 * (x.c s : ℝ) * (x.f s : ℝ)) = 0 :=
      sum_eq_zero fun s _ => by rw [dev_against, h1, h2]; simp
    rw [this, add_zero, tiedNum]
    congr 2
    refine sum_congr rfl fun s _ => ?_
    rw [endPrec, ← against_hit, ← against_flagged, ← against_found, ← h1, ← h2]
    have := (f0 s).ne'
    field_simp; ring
  rw [e, pairing_add, pairing_add, pairing_add, pairing_scale, pairing_scale,
    pairing_mul (fun u : Fin R × Bool => if u.2 then (1:ℝ) else 0) fun _ => 1,
    pairing_mul (fun _ => 1) (fun u : Fin R × Bool => if u.2 then (1:ℝ) else 0), hp, one y 1 b fb yρ yσ, one x (-1) a fa xρ xσ]
  ring

end form
end BlendAudit
