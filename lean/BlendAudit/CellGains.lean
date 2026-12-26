import BlendAudit.CellFrame

/-!
# The gains add up

Moving single levels pays unless the jumps balance at every level. If they balance, neighbouring jumps alternate, and then three cells with two levels at half integers pay.
All sums run over the whole line of cells, so differences of neighbouring masses cancel exactly.
-/

open Finset MeasureTheory

namespace BlendAudit
namespace Frame
variable {A : Type} [Fintype A] (F : Frame A)

/-- Cutting twice at the same levels costs as much as cutting once. -/
lemma two_cuts {B : Type} [Fintype B] (ρ : B → ℝ) (h : B → ℝ → ℝ) (hρ : ∑ b, ρ b = 1) (nh : ∀ b, Nice (h b)) (mean : ∀ t, ∑ b, ρ b * h b t = F.y t) :
    ∑ b, ρ b * (itg fun t => (h b t - F.y t) ^ 2) + ∑ b, ρ b * (itg fun t => h b t * (1 - h b t)) = F.cost := by
  have n1 : ∀ b, Nice fun t => (h b t - F.y t) ^ 2 := fun b => by simpa only [sq] using ((nh b).sub F.y_nice).mul ((nh b).sub F.y_nice)
  have n2 : ∀ b, Nice fun t => h b t * (1 - h b t) := fun b => (nh b).mul ((Nice.const 1).sub (nh b))
  rw [← sum_add_distrib, cost]
  have e : ∀ t, F.y t * (1 - F.y t) = ∑ b, ρ b * ((h b t - F.y t) ^ 2 + h b t * (1 - h b t)) := fun t => by
    have : ∀ b, ρ b * ((h b t - F.y t) ^ 2 + h b t * (1 - h b t)) = (1 - 2 * F.y t) * (ρ b * h b t) + ρ b * F.y t ^ 2 := fun b => by ring
    rw [sum_congr rfl fun b _ => this b, sum_add_distrib, ← mul_sum, ← sum_mul, mean, hρ]; ring
  rw [itg_congr e, itg_sum _ fun b _ => (Nice.const _).mul ((n1 b).add (n2 b))]
  exact sum_congr rfl fun b _ => by rw [itg_mul, itg_add (n1 b) (n2 b)]; ring

/-- The mixture of one function with the mean. -/
noncomputable def soft (a : A) (t : ℝ) : ℝ := 3 / 4 * F.f a t + 1 / 4 * F.y t
lemma soft_nice (a : A) : Nice (F.soft a) := ((Nice.const _).mul (F.nice a)).add ((Nice.const _).mul F.y_nice)

/-- **Single levels.** -/
theorem gain_levels {T δ : ℝ} (hδ : 0 < δ) (Z : A → ℝ) (hZ : ∑ a, F.π a * Z a ≤ ∑ a, F.π a * itg fun t => (F.soft a t - F.y t) ^ 2)
    (H : ∀ a, ∀ σ : ℤ → ℝ, (∀ j, σ j = 0 ∨ σ j = 1 ∨ σ j = -1) → (∀ j, σ j ≠ 0 → σ (j + 1) = 0) →
      T ≤ Z a + itg fun t => F.soft a t * (1 - F.soft a t) + (δ * (σ (F.c t + 1) * F.soft a t - σ (F.c t) * (1 - F.soft a t)) + 2 * δ * nearEnd (4 * δ) (F.y t))) :
    δ * F.bias ≤ 4 * (F.cost - T) + 8 * δ * itg fun t => nearEnd (4 * δ) (F.y t) := by
  set E := itg fun t => nearEnd (4 * δ) (F.y t) with hE
  have ns := F.soft_nice
  have nE := edge_nice F.y_nice (4 * δ)
  have one : ∀ a, ∀ e : ℤ, T ≤ Z a + (itg fun t => F.soft a t * (1 - F.soft a t)) - δ * (∑ j ∈ F.cells, if j % 2 = e then |F.off (F.soft a) j| else 0) + 2 * δ * E := fun a e => by
    let σ : ℤ → ℝ := fun j => if j % 2 = e then (if 0 ≤ F.off (F.soft a) j then -1 else 1) else 0
    have := H a σ (fun j => by simp only [σ]; split_ifs <;> simp) (fun j hj => by
      have h1 : j % 2 = e := by by_contra h; exact hj (by simp [σ, h])
      have h2 : ¬ (j + 1) % 2 = e := by omega
      simp [σ, h2])
    have n1 : Nice fun t => σ (F.c t + 1) * F.soft a t := (F.cell_nice fun j => σ (j + 1)).mul (ns a)
    have n2 : Nice fun t => σ (F.c t) * (1 - F.soft a t) := (F.cell_nice σ).mul ((Nice.const 1).sub (ns a))
    rw [itg_add ((ns a).mul ((Nice.const 1).sub (ns a))) (((Nice.const δ).mul (n1.sub n2)).add ((Nice.const _).mul nE)), itg_add ((Nice.const δ).mul (n1.sub n2)) ((Nice.const _).mul nE),
      itg_mul, itg_mul, itg_sub n1 n2, F.sum_cells (fun j => σ (j + 1)) (ns a), F.sum_cells σ ((Nice.const 1).sub (ns a))] at this
    have sh := F.sum_shift1 (g := fun j => σ j * F.on (j - 1) (F.soft a)) fun j hj => by
      have := abs_sub_abs_le_abs_sub j (j - 1)
      rw [show j - (j - 1) = 1 by ring, abs_one] at this
      show _ * _ = _
      rw [F.on_zero (by omega), mul_zero]
    simp only [add_sub_cancel_right] at sh
    rw [sh, ← sum_sub_distrib] at this
    have tot : ∑ j ∈ F.cells, (σ j * F.on (j - 1) (F.soft a) - σ j * F.on j fun t => 1 - F.soft a t) = -∑ j ∈ F.cells, if j % 2 = e then |F.off (F.soft a) j| else 0 := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sub]; change σ j * F.off (F.soft a) j = _
      simp only [σ]
      split_ifs with h1 h2
      · rw [abs_of_nonneg h2]; ring
      · rw [abs_of_neg (not_le.1 h2)]; ring
      · ring
    rw [tot] at this; linarith
  have two : ∀ a, δ * ∑ j ∈ F.cells, |F.off (F.soft a) j| ≤ 2 * (Z a + (itg fun t => F.soft a t * (1 - F.soft a t)) - T) + 4 * δ * E := fun a => by
    have e : ∑ j ∈ F.cells, |F.off (F.soft a) j| = (∑ j ∈ F.cells, if j % 2 = 0 then |F.off (F.soft a) j| else 0) + ∑ j ∈ F.cells, if j % 2 = 1 then |F.off (F.soft a) j| else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases Int.emod_two_eq_zero_or_one j with h | h <;> simp [h]
    rw [e, mul_add]; linarith [one a 0, one a 1]
  have all : δ * ∑ a, F.π a * ∑ j ∈ F.cells, |F.off (F.soft a) j| ≤ 2 * (F.cost - T) + 4 * δ * E := by
    have cut := F.two_cuts F.π F.soft F.π_sum ns fun t => by
      have : ∀ a, F.π a * F.soft a t = 3 / 4 * (F.π a * F.f a t) + F.π a * (1 / 4 * F.y t) := fun a => by rw [soft]; ring
      rw [sum_congr rfl fun a _ => this a, sum_add_distrib, ← mul_sum, ← sum_mul, F.π_sum]; change 3 / 4 * F.y t + _ = _; ring
    have : δ * ∑ a, F.π a * ∑ j ∈ F.cells, |F.off (F.soft a) j| ≤ ∑ a, F.π a * (2 * (Z a + (itg fun t => F.soft a t * (1 - F.soft a t)) - T) + 4 * δ * E) := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => by have := mul_le_mul_of_nonneg_left (two a) (F.π_nonneg a); linarith
    refine this.trans ?_
    have e : ∀ a, F.π a * (2 * (Z a + (itg fun t => F.soft a t * (1 - F.soft a t)) - T) + 4 * δ * E) =
        2 * (F.π a * Z a) + 2 * (F.π a * itg fun t => F.soft a t * (1 - F.soft a t)) + F.π a * (4 * δ * E - 2 * T) := fun a => by ring
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, F.π_sum]; linarith
  have half : F.bias ≤ 2 * ∑ a, F.π a * ∑ j ∈ F.cells, |F.off (F.soft a) j| := by
    let o : ℤ → ℝ := fun j => ∑ a, F.π a * |F.off (F.f a) j|
    have sw : ∀ g : A → ℤ → ℝ, ∑ a, F.π a * ∑ j ∈ F.cells, g a j = ∑ j ∈ F.cells, ∑ a, F.π a * g a j := fun g => by
      simp only [mul_sum]; exact sum_comm
    rw [bias, sw, sw, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have y1 : |F.off F.y j| ≤ o j := by
      rw [off_y]; refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_)); rw [abs_mul, abs_of_nonneg (F.π_nonneg a)]
    have a1 : ∀ a, F.π a * (3 / 4 * |F.off (F.f a) j| - 1 / 4 * o j) ≤ F.π a * |F.off (F.soft a) j| := fun a => by
      refine mul_le_mul_of_nonneg_left ?_ (F.π_nonneg a)
      have e : F.off (F.soft a) j = 3 / 4 * F.off (F.f a) j + 1 / 4 * F.off F.y j := F.off_comb (F.nice a) F.y_nice (by norm_num) j
      have t := abs_sub_abs_le_abs_sub (3 / 4 * F.off (F.f a) j) (-(1 / 4 * F.off F.y j))
      rw [abs_neg, abs_mul, abs_mul, sub_neg_eq_add, ← e, abs_of_pos (by norm_num : (0:ℝ) < 3 / 4), abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)] at t
      linarith
    have a2 := sum_le_sum fun a (_ : a ∈ univ) => a1 a
    have e : ∑ a, F.π a * (3 / 4 * |F.off (F.f a) j| - 1 / 4 * o j) = 3 / 4 * o j - 1 / 4 * o j := by
      have : ∀ a, F.π a * (3 / 4 * |F.off (F.f a) j| - 1 / 4 * o j) = 3 / 4 * (F.π a * |F.off (F.f a) j|) - F.π a * (1 / 4 * o j) := fun a => by ring
      rw [sum_congr rfl fun a _ => this a, sum_sub_distrib, ← mul_sum, ← sum_mul, F.π_sum, one_mul]
    rw [e] at a2
    change o j ≤ _
    linarith
  nlinarith [mul_le_mul_of_nonneg_left half hδ.le]

lemma pair_sum (p q u v : A → ℝ) {η : ℝ} (w : ℝ) (hp : ∑ a, p a = η) (hq : ∑ a, q a = η) :
    ∑ a, ∑ b, p a * q b * (u a + v b + w) = η * ∑ a, p a * u a + η * ∑ b, q b * v b + η ^ 2 * w := by
  have : ∀ a, ∑ b, p a * q b * (u a + v b + w) = p a * u a * η + p a * ∑ b, q b * v b + p a * (η * w) := fun a => by
    rw [← hq, mul_sum, mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl fun a _ => this a, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hp]; ring

/-- The three parts of the gain on three neighbouring cells, as integrands. -/
noncomputable def part1 (a b : A) (t : ℝ) : ℝ := 1 / 4 - ((1 - F.f a t) + F.f b t)
noncomputable def part2 (a b : A) (t : ℝ) : ℝ := 1 / 4 - (F.f a t + (1 - F.f b t))
noncomputable def part3 (a b : A) (t : ℝ) : ℝ := -(1 / 4) - ((1 - F.f a t) + F.f b t)
noncomputable def mid (a b : A) (t : ℝ) : ℝ := (F.f a t + F.f b t) / 2

/-- **Three cells at once.** -/
theorem gain_triples {T η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (Z : A → A → ℝ)
    (hZ : ∑ a, ∑ b, F.π a * F.π b * Z a b ≤ ∑ a, ∑ b, F.π a * F.π b * itg fun t => (F.mid a b t - F.y t) ^ 2)
    (H : ∀ a b, ∀ χ : ℤ → ℝ, (∀ j, χ j = 0 ∨ χ j = 1) → (∀ j, χ j ≠ 0 → χ (j + 1) = 0 ∧ χ (j + 2) = 0) →
      T ≤ Z a b + itg fun t => F.mid a b t * (1 - F.mid a b t) - (χ (F.c t) * F.part1 a b t + χ (F.c t - 1) * F.part2 a b t + χ (F.c t - 2) * F.part3 a b t)) :
    η ^ 2 / 4 ≤ 3 * (F.cost - T) + 3 * η ^ 2 * (itg fun t => nearEnd η (F.y t)) + 6 * η * F.blur + 6 * η * F.bias := by
  have nm : ∀ a b, Nice (F.mid a b) := fun a b => by
    have := (Nice.const (1 / 2)).mul ((F.nice a).add (F.nice b))
    have e : F.mid a b = fun t => 1 / 2 * (F.f a t + F.f b t) := by funext t; rw [mid]; ring
    rw [e]; exact this
  have co := fun a => (Nice.const 1).sub (F.nice a)
  have n1 : ∀ a b, Nice (F.part1 a b) := fun a b => (Nice.const _).sub ((co a).add (F.nice b))
  have n2 : ∀ a b, Nice (F.part2 a b) := fun a b => (Nice.const _).sub ((F.nice a).add (co b))
  have n3 : ∀ a b, Nice (F.part3 a b) := fun a b => (Nice.const _).sub ((co a).add (F.nice b))
  let g : A → A → ℤ → ℝ := fun a b j => F.on j (F.part1 a b) + F.on (j + 1) (F.part2 a b) + F.on (j + 2) (F.part3 a b)
  have one : ∀ a b, ∀ r : ℤ, 0 ≤ r → r < 3 → (∑ j ∈ F.cells, if j % 3 = r then max 0 (g a b j) else 0) ≤ Z a b + (itg fun t => F.mid a b t * (1 - F.mid a b t)) - T := fun a b r r0 r3 => by
    let χ : ℤ → ℝ := fun j => if j % 3 = r ∧ 0 < g a b j then 1 else 0
    have := H a b χ (fun j => by simp only [χ]; split_ifs <;> simp) (fun j hj => by
      have h1 : j % 3 = r := by by_contra h; exact hj (by simp [χ, h])
      have h2 : ¬ (j + 1) % 3 = r := by omega
      have h3 : ¬ (j + 2) % 3 = r := by omega
      simp [χ, h2, h3])
    have m1 : Nice fun t => χ (F.c t) * F.part1 a b t := (F.cell_nice χ).mul (n1 a b)
    have m2 : Nice fun t => χ (F.c t - 1) * F.part2 a b t := (F.cell_nice fun j => χ (j - 1)).mul (n2 a b)
    have m3 : Nice fun t => χ (F.c t - 2) * F.part3 a b t := (F.cell_nice fun j => χ (j - 2)).mul (n3 a b)
    rw [itg_sub ((nm a b).mul ((Nice.const 1).sub (nm a b))) ((m1.add m2).add m3), itg_add (m1.add m2) m3, itg_add m1 m2, F.sum_cells χ (n1 a b),
      F.sum_cells (fun j => χ (j - 1)) (n2 a b), F.sum_cells (fun j => χ (j - 2)) (n3 a b)] at this
    have s2 := F.sum_shift1 (g := fun j => χ (j - 1) * F.on j (F.part2 a b)) fun j hj => by
      show _ * _ = _; rw [F.on_zero (by omega), mul_zero]
    have s3 := F.sum_shift2 (g := fun j => χ (j - 2) * F.on j (F.part3 a b)) fun j hj => by
      show _ * _ = _; rw [F.on_zero (by omega), mul_zero]
    simp only [add_sub_cancel_right] at s2 s3
    rw [← s2, ← s3, ← sum_add_distrib, ← sum_add_distrib] at this
    have e : ∑ j ∈ F.cells, (χ j * F.on j (F.part1 a b) + χ j * F.on (j + 1) (F.part2 a b) + χ j * F.on (j + 2) (F.part3 a b)) = ∑ j ∈ F.cells, if j % 3 = r then max 0 (g a b j) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_add, ← mul_add]; change χ j * g a b j = _
      by_cases h : j % 3 = r
      · by_cases k : 0 < g a b j
        · simp [χ, h, k, max_eq_right k.le]
        · simp [χ, h, k, max_eq_left (not_lt.1 k)]
      · simp [χ, h]
    rw [e] at this; linarith
  have three : ∀ a b, ∑ j ∈ F.cells, max 0 (g a b j) ≤ 3 * (Z a b + (itg fun t => F.mid a b t * (1 - F.mid a b t)) - T) := fun a b => by
    have e : ∑ j ∈ F.cells, max 0 (g a b j) = (∑ j ∈ F.cells, if j % 3 = 0 then max 0 (g a b j) else 0) + (∑ j ∈ F.cells, if j % 3 = 1 then max 0 (g a b j) else 0) +
        ∑ j ∈ F.cells, if j % 3 = 2 then max 0 (g a b j) else 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    rw [e]; linarith [one a b 0 le_rfl (by norm_num), one a b 1 (by norm_num) (by norm_num), one a b 2 (by norm_num) (by norm_num)]
  have ππ : ∀ a b, 0 ≤ F.π a * F.π b := fun a b => mul_nonneg (F.π_nonneg a) (F.π_nonneg b)
  -- the mean gain is at most what is left
  have upper : ∑ j ∈ F.cells, ∑ a, ∑ b, F.π a * F.π b * max 0 (g a b j) ≤ 3 * (F.cost - T) := by
    have cut := F.two_cuts (B := A × A) (fun p => F.π p.1 * F.π p.2) (fun p => F.mid p.1 p.2) (by rw [Fintype.sum_prod_type]; simp only [← mul_sum, F.π_sum, mul_one])
      (fun p => nm p.1 p.2) fun t => by
        rw [Fintype.sum_prod_type]
        have := pair_sum F.π F.π (fun a => F.f a t / 2) (fun a => F.f a t / 2) 0 F.π_sum F.π_sum
        have e1 : ∑ a, F.π a * (F.f a t / 2) = F.y t / 2 := by rw [y, sum_div]; exact sum_congr rfl fun a _ => by ring
        rw [e1] at this
        calc _ = ∑ a, ∑ b, F.π a * F.π b * (F.f a t / 2 + F.f b t / 2 + 0) := sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mid]; ring
          _ = _ := by rw [this]; ring
    simp only [Fintype.sum_prod_type] at cut
    have sw : ∑ j ∈ F.cells, ∑ a, ∑ b, F.π a * F.π b * max 0 (g a b j) = ∑ a, ∑ b, F.π a * F.π b * ∑ j ∈ F.cells, max 0 (g a b j) := by
      rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
    rw [sw]
    have : ∑ a, ∑ b, F.π a * F.π b * ∑ j ∈ F.cells, max 0 (g a b j) ≤ ∑ a, ∑ b, F.π a * F.π b * (3 * (Z a b + (itg fun t => F.mid a b t * (1 - F.mid a b t)) - T)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (three a b) (ππ a b)
    refine this.trans ?_
    have e : ∑ a, ∑ b, F.π a * F.π b * (3 * (Z a b + (itg fun t => F.mid a b t * (1 - F.mid a b t)) - T)) =
        3 * ∑ a, ∑ b, F.π a * F.π b * Z a b + 3 * ∑ a, ∑ b, F.π a * F.π b * (itg fun t => F.mid a b t * (1 - F.mid a b t)) - 3 * T := by
      have t1 : 3 * T = ∑ a, ∑ b, F.π a * F.π b * (3 * T) := by simp only [← sum_mul, ← mul_sum, F.π_sum, mul_one, one_mul]
      rw [t1]; simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [e]; linarith
  -- and at least the gain on early and late jumps
  let Λ : ℤ → ℝ := fun j => F.on j fun _ => 1
  let o : ℤ → ℝ := fun j => ∑ a, F.π a * |F.off (F.f a) j|
  let n : ℤ → ℝ := fun j => F.on j fun t => nearEnd η (F.y t)
  let p : ℤ → ℝ := fun j => ∑ a, F.π a * F.on j fun t => F.f a t * (1 - F.f a t)
  have lower : ∀ j, η ^ 2 * (1 / 4 * (Λ j + Λ (j + 1) - Λ (j + 2)) - 2 * (Λ (j + 1) - Λ j) - (Λ (j + 2) - Λ (j + 1))) - 3 * η ^ 2 * n j - 6 * η * p j - η * (4 * o (j + 1) + 2 * o (j + 2)) ≤
      ∑ a, ∑ b, F.π a * F.π b * max 0 (g a b j) := fun j => by
    obtain ⟨ω, w0, w1, w2, w3⟩ := F.early h0 h1 j
    obtain ⟨ω', w0', w1', w2', w3'⟩ := F.late h0 h1 j
    let u : A → ℝ := fun a => -3 * F.on j (fun t => 1 - F.f a t) - 2 * F.off (F.f a) (j + 1) + F.off (F.f a) (j + 2)
    let v : A → ℝ := fun b => -3 * F.on j (F.f b) + 2 * F.off (F.f b) (j + 1) - F.off (F.f b) (j + 2)
    let w := 1 / 4 * (Λ j + Λ (j + 1) - Λ (j + 2)) - 2 * (Λ (j + 1) - Λ j) - (Λ (j + 2) - Λ (j + 1))
    have ge : ∀ a b, g a b j = u a + v b + w := fun a b => by
      have q : ∀ i, F.on i (F.part1 a b) = 1 / 4 * Λ i - (Λ i - F.on i (F.f a) + F.on i (F.f b)) := fun i => by
        rw [show F.part1 a b = fun t => 1 / 4 - ((1 - F.f a t) + F.f b t) from rfl, F.on_sub i (Nice.const _) ((co a).add (F.nice b)), F.on_add i (co a) (F.nice b), F.on_co i (F.nice a)]
        have := F.on_mul i (1 / 4) fun _ => 1
        simp only [mul_one] at this ⊢; rw [this]
      have q2 : ∀ i, F.on i (F.part2 a b) = 1 / 4 * Λ i - (F.on i (F.f a) + (Λ i - F.on i (F.f b))) := fun i => by
        rw [show F.part2 a b = fun t => 1 / 4 - (F.f a t + (1 - F.f b t)) from rfl, F.on_sub i (Nice.const _) ((F.nice a).add (co b)), F.on_add i (F.nice a) (co b), F.on_co i (F.nice b)]
        have := F.on_mul i (1 / 4) fun _ => 1
        simp only [mul_one] at this ⊢; rw [this]
      have q3 : ∀ i, F.on i (F.part3 a b) = -(1 / 4) * Λ i - (Λ i - F.on i (F.f a) + F.on i (F.f b)) := fun i => by
        rw [show F.part3 a b = fun t => -(1 / 4) - ((1 - F.f a t) + F.f b t) from rfl, F.on_sub i (Nice.const _) ((co a).add (F.nice b)), F.on_add i (co a) (F.nice b), F.on_co i (F.nice a)]
        have := F.on_mul i (-(1 / 4)) fun _ => 1
        simp only [mul_one] at this ⊢; rw [this]
      simp only [g, u, v, w, q, q2, q3, off, F.on_co _ (F.nice _), show j + 1 - 1 = j by ring, show j + 2 - 1 = j + 1 by ring]
      change _ = -3 * (Λ j - _) - 2 * (_ - (Λ (j + 1) - _)) + (_ - (Λ (j + 2) - _)) + (_ + 2 * (_ - (Λ (j + 1) - _)) - (_ - (Λ (j + 2) - _))) + _
      ring
    have low : ∑ a, ∑ b, F.π a * ω a * (F.π b * ω' b) * (u a + v b + w) ≤ ∑ a, ∑ b, F.π a * F.π b * max 0 (g a b j) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [← ge, show F.π a * ω a * (F.π b * ω' b) * g a b j = F.π a * F.π b * (ω a * ω' b * g a b j) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (ππ a b)
      have k0 := mul_nonneg (w0 a) (w0' b)
      have k1 : ω a * ω' b ≤ 1 := mul_le_one₀ (w1 a) (w0' b) (w1' b)
      calc ω a * ω' b * g a b j ≤ ω a * ω' b * max 0 (g a b j) := mul_le_mul_of_nonneg_left (le_max_right _ _) k0
        _ ≤ 1 * max 0 (g a b j) := mul_le_mul_of_nonneg_right k1 (le_max_left _ _)
        _ = _ := one_mul _
    rw [pair_sum _ _ u v w w2 w2'] at low
    have offs : ∀ (ω : A → ℝ), (∀ a, 0 ≤ ω a) → (∀ a, ω a ≤ 1) → ∀ i, |∑ a, F.π a * ω a * F.off (F.f a) i| ≤ o i := fun ω w0 w1 i => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (F.π_nonneg a) (w0 a))]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (F.π_nonneg a) (w1 a)) (abs_nonneg _)
    have eu : ∑ a, F.π a * ω a * u a = -3 * ∑ a, F.π a * ω a * F.on j (fun t => 1 - F.f a t) - 2 * ∑ a, F.π a * ω a * F.off (F.f a) (j + 1) + ∑ a, F.π a * ω a * F.off (F.f a) (j + 2) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, u]; exact sum_congr rfl fun a _ => by ring
    have ev : ∑ a, F.π a * ω' a * v a = -3 * ∑ a, F.π a * ω' a * F.on j (F.f a) + 2 * ∑ a, F.π a * ω' a * F.off (F.f a) (j + 1) - ∑ a, F.π a * ω' a * F.off (F.f a) (j + 2) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, v]; exact sum_congr rfl fun a _ => by ring
    have en : n j = F.on j (fun t => if F.y t < η then 1 else 0) + F.on j fun t => if 1 - η < F.y t then 1 else 0 := F.on_add j (low_nice F.y_nice η) (high_nice F.y_nice η)
    have b1 := abs_le.1 (offs ω w0 w1 (j + 1)); have b2 := abs_le.1 (offs ω w0 w1 (j + 2))
    have b3 := abs_le.1 (offs ω' w0' w1' (j + 1)); have b4 := abs_le.1 (offs ω' w0' w1' (j + 2))
    have total : -3 * (η * n j + 2 * p j) - (4 * o (j + 1) + 2 * o (j + 2)) ≤ ∑ a, F.π a * ω a * u a + ∑ a, F.π a * ω' a * v a := by
      rw [eu, ev, en]; change ∑ a, F.π a * ω a * F.on j (fun t => 1 - F.f a t) ≤ _ + p j at w3; change ∑ a, F.π a * ω' a * F.on j (F.f a) ≤ _ + p j at w3'
      linarith [b1.2, b2.1, b3.1, b4.2]
    have := mul_le_mul_of_nonneg_left total h0.le
    change _ ≤ _ at low
    calc _ = η * (-3 * (η * n j + 2 * p j) - (4 * o (j + 1) + 2 * o (j + 2))) + η ^ 2 * w := by simp only [w]; ring
      _ ≤ _ := by linarith
  have sum := (sum_le_sum fun j (_ : j ∈ F.cells) => lower j).trans upper
  have z0 : ∀ j, F.N ≤ |j| + 2 → Λ j = 0 := fun j hj => F.on_zero (by omega) _
  have z1 : ∀ j, F.N ≤ |j| + 2 → o j = 0 := fun j hj => sum_eq_zero fun a _ => by rw [F.off_zero _ hj, abs_zero, mul_zero]
  have L0 : ∑ j ∈ F.cells, Λ j = 1 := by rw [F.sum_on (Nice.const 1), itg_const]
  have L1 : ∑ j ∈ F.cells, Λ (j + 1) = 1 := by rw [F.sum_shift1 z0, L0]
  have L2 : ∑ j ∈ F.cells, Λ (j + 2) = 1 := by rw [F.sum_shift2 z0, L0]
  have sb : ∑ j ∈ F.cells, o j = F.bias := by
    simp only [o, bias, mul_sum]; exact sum_comm
  have o1 : ∑ j ∈ F.cells, o (j + 1) = F.bias := by rw [F.sum_shift1 z1, sb]
  have o2 : ∑ j ∈ F.cells, o (j + 2) = F.bias := by rw [F.sum_shift2 z1, sb]
  have sn : ∑ j ∈ F.cells, n j = itg fun t => nearEnd η (F.y t) := F.sum_on (edge_nice F.y_nice η)
  have sp : ∑ j ∈ F.cells, p j = F.blur := by
    simp only [p]; rw [sum_comm]; exact sum_congr rfl fun a _ => by rw [← mul_sum, F.sum_on ((F.nice a).mul (co a))]
  have e : ∑ j ∈ F.cells, (η ^ 2 * (1 / 4 * (Λ j + Λ (j + 1) - Λ (j + 2)) - 2 * (Λ (j + 1) - Λ j) - (Λ (j + 2) - Λ (j + 1))) - 3 * η ^ 2 * n j - 6 * η * p j - η * (4 * o (j + 1) + 2 * o (j + 2))) =
      η ^ 2 * (1 / 4 * (1 + 1 - 1) - 2 * (1 - 1) - (1 - 1)) - 3 * η ^ 2 * (itg fun t => nearEnd η (F.y t)) - 6 * η * F.blur - η * (4 * F.bias + 2 * F.bias) := by
    simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, L0, L1, L2, o1, o2, sn, sp]
  rw [e] at sum; linarith

/-- **One inequality from the three ways.** -/
theorem gain_all {T δ η : ℝ} (hδ : 0 < δ) (h0 : 0 < η) (h1 : η ≤ 1) (pure : F.blur ≤ F.cost - T)
    (levels : δ * F.bias ≤ 4 * (F.cost - T) + 8 * δ * itg fun t => nearEnd (4 * δ) (F.y t))
    (triples : η ^ 2 / 4 ≤ 3 * (F.cost - T) + 3 * η ^ 2 * (itg fun t => nearEnd η (F.y t)) + 6 * η * F.blur + 6 * η * F.bias) :
    η ^ 2 / 4 ≤ (3 + 6 * η + 24 * η / δ) * (F.cost - T) + 48 * η * (itg fun t => nearEnd (4 * δ) (F.y t)) + 3 * η ^ 2 * itg fun t => nearEnd η (F.y t) := by
  have b : F.bias ≤ 4 * (F.cost - T) / δ + 8 * itg fun t => nearEnd (4 * δ) (F.y t) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hδ]; linarith
  have := mul_le_mul_of_nonneg_left b h0.le
  have := mul_le_mul_of_nonneg_left pure h0.le
  have e : 24 * η / δ * (F.cost - T) = 6 * (η * (4 * (F.cost - T) / δ)) := by ring
  rw [add_mul, add_mul, e]; linarith

end Frame
end BlendAudit
