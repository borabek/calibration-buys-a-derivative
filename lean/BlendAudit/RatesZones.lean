import BlendAudit.Visits
import BlendAudit.LowerCalibrated

/-!
# Scores in zones

Every group has half of its mass in a common zone near zero and the other half around a centre of its own.
Around the centre score `A` has two values at distance `H`, and score `B` has two values that are closer by `y`.
If the zones of different centres do not meet, the difference of the pairs won is a quadratic form in the blend: a square from the common zone minus the form of the kernel `min y y'`.
-/

open Finset

namespace BlendAudit

variable {G K : Type*} [Fintype G] [Fintype K] [DecidableEq G]

/-- A calibrated score where every group has values of its own. -/
noncomputable def ownValues (x : G → K → ℝ) (x0 : ∀ g k, 0 ≤ x g k) (x1 : ∀ g k, x g k ≤ 1) (b : G → K → ℝ) (b0 : ∀ g k, 0 ≤ b g k) (b1 : ∀ g, ∑ k, b g k = 1) : Model G (G × K) :=
  Model.ofMass (fun s => x s.1 s.2) (fun s => x0 s.1 s.2) (fun s => x1 s.1 s.2) (fun g s => if s.1 = g then b g s.2 else 0)
    (fun g s => by split_ifs; exacts [b0 _ _, le_rfl]) (fun g => by rw [Fintype.sum_prod_type]; simp [b1])

section own
variable {x : G → K → ℝ} {x0 : ∀ g k, 0 ≤ x g k} {x1 : ∀ g k, x g k ≤ 1} {b : G → K → ℝ} {b0 : ∀ g k, 0 ≤ b g k} {b1 : ∀ g, ∑ k, b g k = 1}

lemma ownValues_rate (g : G) : ∑ s, (ownValues x x0 x1 b b0 b1).pos g s = ∑ k, x g k * b g k := by
  show ∑ s : G × K, x s.1 s.2 * (if s.1 = g then b g s.2 else 0) = _
  rw [Fintype.sum_prod_type, sum_eq_single g (fun h _ hh => sum_eq_zero fun k _ => by simp [hh]) (by simp)]; simp

lemma ownValues_mix (v : G → ℝ) (s : G × K) : mix (ownValues x x0 x1 b b0 b1).toScore.β v s = v s.1 * b s.1 s.2 := by
  have e : ∀ g, (ownValues x x0 x1 b b0 b1).toScore.β g s = if s.1 = g then b g s.2 else 0 := fun g => by
    show x s.1 s.2 * (if s.1 = g then b g s.2 else 0) + (1 - x s.1 s.2) * (if s.1 = g then b g s.2 else 0) = _; ring
  simp only [mix, e, mul_ite, mul_zero]; simp

/-- The energy is the mean distance of two people. -/
lemma ownValues_energy {v : G → ℝ} (hv : IsBlend v) :
    2 * energy (ownValues x x0 x1 b b0 b1).toScore.x (mix (ownValues x x0 x1 b b0 b1).toScore.β v) = ∑ g, ∑ h, v g * v h * ∑ k, ∑ l, b g k * b h l * |x g k - x h l| := by
  have := double_integral (x := (ownValues x x0 x1 b b0 b1).toScore.x) (b := mix (ownValues x x0 x1 b b0 b1).toScore.β v) (fun s => x0 s.1 s.2) (fun s => x1 s.1 s.2) (Score.sum_β _ hv)
  rw [energy, ← this]
  simp only [ownValues_mix, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  show |x g k - x h l| * _ * _ = _
  ring
end own

/-! ### One zone for all groups and one zone around a centre -/

/-- Values: three in the common zone `[l, 2 l]` and two around the centre. -/
noncomputable def zoneAt (l c h : ℝ) : Fin 3 ⊕ Bool → ℝ
  | .inl i => l + i.val * (l / 2)
  | .inr true => c + h
  | .inr false => c - h

/-- Masses, with level `a` in the common zone. -/
noncomputable def zoneMass (a : ℝ) : Fin 3 ⊕ Bool → ℝ
  | .inl i => if i.val = 1 then a else (1 / 2 - a) / 2
  | .inr _ => 1 / 4

lemma zoneMass_sum (a : ℝ) : ∑ k, zoneMass a k = 1 := by
  simp [zoneMass, Fin.sum_univ_three]; ring

lemma zone_mean (l c h a : ℝ) : ∑ k, zoneAt l c h k * zoneMass a k = 3 / 4 * l + c / 2 := by
  simp [zoneAt, zoneMass, Fin.sum_univ_three]; ring

/-- The mean distance of two groups around their centres. -/
noncomputable def around (c h c' h' : ℝ) : ℝ := (|c + h - (c' + h')| + |c + h - (c' - h')| + (|c - h - (c' + h')| + |c - h - (c' - h')|)) / 4

lemma around_same {c h h' : ℝ} (a : 0 ≤ h) (b : 0 ≤ h') : around c h c h' = max h h' := by
  have e1 : c + h - (c + h') = h - h' := by ring
  have e2 : c + h - (c - h') = h + h' := by ring
  have e3 : c - h - (c + h') = -(h + h') := by ring
  have e4 : c - h - (c - h') = -(h - h') := by ring
  rw [around, e1, e2, e3, e4, abs_neg, abs_neg, abs_of_nonneg (add_nonneg a b)]
  rcases le_total h h' with q | q
  · rw [max_eq_right q, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left q, abs_of_nonneg (by linarith)]; ring

lemma around_apart {c h c' h' : ℝ} (a : 0 ≤ h) (b : 0 ≤ h') (d : h + h' ≤ |c - c'|) : around c h c' h' = |c - c'| := by
  rcases le_total c c' with q | q
  · rw [abs_of_nonpos (by linarith)] at d ⊢
    rw [around, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)] at d ⊢
    rw [around, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-- The mean distance of two groups with both zones. -/
lemma zone_pair {l c h a c' h' a' : ℝ} (l0 : 0 ≤ l) (h0 : 0 ≤ h) (h0' : 0 ≤ h') (s : c + h ≤ l ∨ 2 * l ≤ c - h) (s' : c' + h' ≤ l ∨ 2 * l ≤ c' - h') :
    ∑ k, ∑ j, zoneMass a k * zoneMass a' j * |zoneAt l c h k - zoneAt l c' h' j| = l * (1 / 2 - 2 * (a * a')) / 4 + |c - 3 / 2 * l| / 4 + |c' - 3 / 2 * l| / 4 + around c h c' h' / 4 := by
  have side : ∀ {c h : ℝ}, 0 ≤ h → (c + h ≤ l ∨ 2 * l ≤ c - h) → ∀ i : Fin 3, |l + i.val * (l / 2) - (c + h)| + |l + i.val * (l / 2) - (c - h)| = 2 * (if c + h ≤ l then l + i.val * (l / 2) - c else c - (l + i.val * (l / 2))) := by
    intro c h h0 s i
    have i0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    have i2 : (i.val:ℝ) ≤ 2 := by exact_mod_cast (by omega : i.val ≤ 2)
    have p0 : 0 ≤ i.val * (l / 2) := by positivity
    have p2 : i.val * (l / 2) ≤ l := by nlinarith
    by_cases q : c + h ≤ l
    · rw [if_pos q, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · have := s.resolve_left q
      rw [if_neg q, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  have far : ∀ {c h : ℝ}, 0 ≤ h → (c + h ≤ l ∨ 2 * l ≤ c - h) → |c - 3 / 2 * l| = if c + h ≤ l then 3 / 2 * l - c else c - 3 / 2 * l := by
    intro c h h0 s
    by_cases q : c + h ≤ l
    · rw [if_pos q, abs_of_nonpos (by linarith)]; ring
    · have := s.resolve_left q
      rw [if_neg q, abs_of_nonneg (by linarith)]
  have t := side h0' s'
  have t' := side h0 s
  have r := fun i : Fin 3 => abs_sub_comm (l + i.val * (l / 2)) (c + h)
  have r' := fun i : Fin 3 => abs_sub_comm (l + i.val * (l / 2)) (c - h)
  have u0 := t 0; have u1 := t 1; have u2 := t 2
  have w0 := t' 0; have w1 := t' 1; have w2 := t' 2
  rw [r, r'] at w0 w1 w2
  rw [far h0 s, far h0' s', around]
  have m1 : |l + 0 * (l / 2) - (l + 1 * (l / 2))| = l / 2 := by rw [abs_of_nonpos (by linarith)]; ring
  have m2 : |l + 0 * (l / 2) - (l + 2 * (l / 2))| = l := by rw [abs_of_nonpos (by linarith)]; ring
  have m3 : |l + 1 * (l / 2) - (l + 0 * (l / 2))| = l / 2 := by rw [abs_of_nonneg (by linarith)]; ring
  have m4 : |l + 1 * (l / 2) - (l + 2 * (l / 2))| = l / 2 := by rw [abs_of_nonpos (by linarith)]; ring
  have m5 : |l + 2 * (l / 2) - (l + 0 * (l / 2))| = l := by rw [abs_of_nonneg (by linarith)]; ring
  have m6 : |l + 2 * (l / 2) - (l + 1 * (l / 2))| = l / 2 := by rw [abs_of_nonneg (by linarith)]; ring
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_bool, zoneAt, zoneMass]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_self, abs_zero, m1, m2, m3, m4, m5, m6] at u0 u1 u2 w0 w1 w2 ⊢
  norm_num at u0 u1 u2 w0 w1 w2 ⊢
  split_ifs at u0 u1 u2 w0 w1 w2 ⊢ <;>
  linear_combination ((1 / 2 - a) / 8) * u0 + (a / 4) * u1 + ((1 / 2 - a) / 8) * u2 + ((1 / 2 - a') / 8) * w0 + (a' / 4) * w1 + ((1 / 2 - a') / 8) * w2

/-- Where the groups are at one visit. -/
structure Layout (G : Type*) (l : ℝ) where
  c : G → ℝ
  H : G → ℝ
  y : G → ℝ
  y0 : ∀ g, 0 ≤ y g
  yH : ∀ g, y g ≤ H g
  low : ∀ g, 0 ≤ c g - H g
  high : ∀ g, c g + H g ≤ 1
  side : ∀ g, c g + H g ≤ l ∨ 2 * l ≤ c g - H g
  same : ∀ g h, c g = c h → H g = H h
  apart : ∀ g h, c g ≠ c h → H g + H h ≤ |c g - c h|

namespace Layout
variable {l : ℝ} (L : Layout G l)

/-- The kernel of the losing form. -/
noncomputable def kernel (g h : G) : ℝ := if L.c g = L.c h then min (L.y g) (L.y h) else 0

/-- The score with half-widths `h` and levels `a`. -/
noncomputable def model (l0 : 0 ≤ l) (l1 : 2 * l ≤ 1) (a : G → ℝ) (a0 : ∀ g, 0 ≤ a g) (a1 : ∀ g, a g ≤ 1 / 2) (h : G → ℝ) (h0 : ∀ g, 0 ≤ h g) (hH : ∀ g, h g ≤ L.H g) : Model G (G × (Fin 3 ⊕ Bool)) :=
  ownValues (fun g => zoneAt l (L.c g) (h g))
    (fun g k => by
      have := L.low g; have := hH g; have := h0 g
      rcases k with i | b
      · simp only [zoneAt]; positivity
      · cases b <;> simp only [zoneAt] <;> linarith)
    (fun g k => by
      have := L.high g; have := hH g; have := h0 g
      rcases k with i | b
      · have i2 : (i.val:ℝ) ≤ 2 := by exact_mod_cast (by omega : i.val ≤ 2)
        simp only [zoneAt]; nlinarith
      · cases b <;> simp only [zoneAt] <;> linarith)
    (fun g => zoneMass (a g))
    (fun g k => by
      have := a0 g; have := a1 g
      rcases k with i | b
      · simp only [zoneMass]; split_ifs <;> linarith
      · simp only [zoneMass]; norm_num)
    (fun g => zoneMass_sum _)

variable {l0 : 0 ≤ l} {l1 : 2 * l ≤ 1}

lemma model_rate (a : G → ℝ) (a0 : ∀ g, 0 ≤ a g) (a1 : ∀ g, a g ≤ 1 / 2) (h : G → ℝ) (h0 : ∀ g, 0 ≤ h g) (hH : ∀ g, h g ≤ L.H g) (g : G) :
    ∑ s, (L.model l0 l1 a a0 a1 h h0 hH).pos g s = 3 / 4 * l + L.c g / 2 := by
  rw [model, ownValues_rate, zone_mean]

/-- **The form.** Sixteen times the difference of the pairs won. -/
lemma won_form (a : G → ℝ) (a0 : ∀ g, 0 ≤ a g) (a1 : ∀ g, a g ≤ 1 / 2) (e : ℝ) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2) {v : G → ℝ} (hv : IsBlend v) :
    16 * ((L.model l0 l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => L.H g - L.y g) (fun g => sub_nonneg.2 (L.yH g)) (fun g => sub_le_self _ (L.y0 g))).won v -
      (L.model l0 l1 a a0 a1 L.H (fun g => (L.y0 g).trans (L.yH g)) (fun _ => le_rfl)).won v) =
      2 * l * ((∑ g, v g * a g) ^ 2 - e ^ 2) - ∑ g, ∑ h, v g * v h * L.kernel g h := by
  have E := won_energy (L.model l0 l1 a a0 a1 L.H (fun g => (L.y0 g).trans (L.yH g)) (fun _ => le_rfl))
    (L.model l0 l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => L.H g - L.y g) (fun g => sub_nonneg.2 (L.yH g)) (fun g => sub_le_self _ (L.y0 g)))
    (fun g => by rw [model_rate, model_rate]) hv
  have EA := ownValues_energy (x := fun g => zoneAt l (L.c g) (L.H g)) (b := fun g => zoneMass (a g)) (x0 := (L.model l0 l1 a a0 a1 L.H (fun g => (L.y0 g).trans (L.yH g)) (fun _ => le_rfl)).x_nonneg |> fun f g k => f (g, k))
    (x1 := (L.model l0 l1 a a0 a1 L.H (fun g => (L.y0 g).trans (L.yH g)) (fun _ => le_rfl)).x_le_one |> fun f g k => f (g, k))
    (b0 := fun g k => by
      have := a0 g; have := a1 g
      rcases k with i | b
      · simp only [zoneMass]; split_ifs <;> linarith
      · simp only [zoneMass]; norm_num) (b1 := fun g => zoneMass_sum _) hv
  have EB := ownValues_energy (x := fun g => zoneAt l (L.c g) (L.H g - L.y g)) (b := fun _ => zoneMass e) (x0 := (L.model l0 l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => L.H g - L.y g) (fun g => sub_nonneg.2 (L.yH g)) (fun g => sub_le_self _ (L.y0 g))).x_nonneg |> fun f g k => f (g, k))
    (x1 := (L.model l0 l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => L.H g - L.y g) (fun g => sub_nonneg.2 (L.yH g)) (fun g => sub_le_self _ (L.y0 g))).x_le_one |> fun f g k => f (g, k))
    (b0 := fun g k => by
      rcases k with i | b
      · simp only [zoneMass]; split_ifs <;> linarith
      · simp only [zoneMass]; norm_num) (b1 := fun g => zoneMass_sum _) hv
  have pt : ∀ g h, (∑ k, ∑ j, zoneMass e k * zoneMass e j * |zoneAt l (L.c g) (L.H g - L.y g) k - zoneAt l (L.c h) (L.H h - L.y h) j|) -
      (∑ k, ∑ j, zoneMass (a g) k * zoneMass (a h) j * |zoneAt l (L.c g) (L.H g) k - zoneAt l (L.c h) (L.H h) j|) = (2 * l * (a g * a h - e ^ 2) - L.kernel g h) / 4 := by
    intro g h
    have H0 : ∀ g, 0 ≤ L.H g := fun g => (L.y0 g).trans (L.yH g)
    have n0 : ∀ g, 0 ≤ L.H g - L.y g := fun g => sub_nonneg.2 (L.yH g)
    have s1 : ∀ g, L.c g + (L.H g - L.y g) ≤ l ∨ 2 * l ≤ L.c g - (L.H g - L.y g) := fun g => by
      have := L.y0 g
      rcases L.side g with q | q
      · left; linarith
      · right; linarith
    rw [zone_pair l0 (n0 g) (n0 h) (s1 g) (s1 h), zone_pair l0 (H0 g) (H0 h) (L.side g) (L.side h), kernel]
    split_ifs with q
    · rw [q, around_same (n0 g) (n0 h), around_same (H0 g) (H0 h), L.same g h q, max_self, max_sub_sub_left]; ring
    · have := L.apart g h q
      rw [around_apart (n0 g) (n0 h) (by linarith [L.y0 g, L.y0 h]), around_apart (H0 g) (H0 h) this]; ring
  have sq : ∑ g, ∑ h, v g * v h * (a g * a h) = (∑ g, v g * a g) ^ 2 := by
    rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  have one : ∑ g, ∑ h, v g * v h = 1 := by rw [← sum_mul_sum, hv.2, one_mul]
  have D : 2 * (energy (L.model l0 l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => L.H g - L.y g) (fun g => sub_nonneg.2 (L.yH g)) (fun g => sub_le_self _ (L.y0 g))).toScore.x (mix (L.model l0 l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => L.H g - L.y g) (fun g => sub_nonneg.2 (L.yH g)) (fun g => sub_le_self _ (L.y0 g))).toScore.β v)) -
      2 * (energy (L.model l0 l1 a a0 a1 L.H (fun g => (L.y0 g).trans (L.yH g)) (fun _ => le_rfl)).toScore.x (mix (L.model l0 l1 a a0 a1 L.H (fun g => (L.y0 g).trans (L.yH g)) (fun _ => le_rfl)).toScore.β v)) =
      (2 * l * ((∑ g, v g * a g) ^ 2 - e ^ 2) - ∑ g, ∑ h, v g * v h * L.kernel g h) / 4 := by
    refine (congrArg₂ (· - ·) EB EA).trans ?_
    rw [← sum_sub_distrib]
    have : ∀ g ∈ univ, (∑ h, v g * v h * ∑ k, ∑ j, zoneMass e k * zoneMass e j * |zoneAt l (L.c g) (L.H g - L.y g) k - zoneAt l (L.c h) (L.H h - L.y h) j|) -
        (∑ h, v g * v h * ∑ k, ∑ j, zoneMass (a g) k * zoneMass (a h) j * |zoneAt l (L.c g) (L.H g) k - zoneAt l (L.c h) (L.H h) j|) =
        2 * l / 4 * (∑ h, v g * v h * (a g * a h)) - 2 * l * e ^ 2 / 4 * (∑ h, v g * v h) - (∑ h, v g * v h * L.kernel g h) / 4 := fun g _ => by
      rw [← sum_sub_distrib, mul_sum, mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun h _ => ?_
      rw [← mul_sub, pt]; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sq, one, ← sum_div]; ring
  linarith

end Layout
end BlendAudit
