import BlendAudit.FreeLaw

/-!
# Cells, jumps and three ways to gain

A random function with values in `[0,1]` on every cell of a line, with mean `y`. The cells are numbered by integers.
Three bounds go in: what is lost without a second cut, what is lost when single levels move, and what is lost when three neighbouring cells get two levels at half integers.
One inequality comes out. It contains only `y (1 - y)` and the length of the places where `y` is close to an end of its cell.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Integrals over `[0,1]` -/

/-- The integral over `[0,1]`. -/
noncomputable def itg (f : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, f t

lemma itg_add {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : itg (fun t => f t + g t) = itg f + itg g :=
  intervalIntegral.integral_add hf.integrable hg.integrable
lemma itg_sub {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : itg (fun t => f t - g t) = itg f - itg g :=
  intervalIntegral.integral_sub hf.integrable hg.integrable
lemma itg_mul (c : ℝ) (f : ℝ → ℝ) : itg (fun t => c * f t) = c * itg f := intervalIntegral.integral_const_mul _ _
lemma itg_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} (hf : ∀ i ∈ s, Nice (f i)) : itg (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, itg (f i) :=
  intervalIntegral.integral_finsetSum fun i hi => (hf i hi).integrable
lemma itg_mono {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (h : ∀ t, f t ≤ g t) : itg f ≤ itg g :=
  intervalIntegral.integral_mono_on zero_le_one hf.integrable hg.integrable fun t _ => h t
lemma itg_nonneg {f : ℝ → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ itg f := intervalIntegral.integral_nonneg zero_le_one fun t _ => h t
lemma itg_congr {f g : ℝ → ℝ} (h : ∀ t, f t = g t) : itg f = itg g := by rw [funext h]
lemma itg_const (c : ℝ) : itg (fun _ => c) = c := by simp [itg]

lemma Nice.ite {p : ℝ → Prop} [DecidablePred p] (hp : MeasurableSet {t | p t}) {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : Nice fun t => if p t then f t else g t := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨Measurable.ite hp hf hg, max C D, fun t => ?_⟩
  show |if p t then f t else g t| ≤ _
  split_ifs
  · exact (hC t).trans (le_max_left _ _)
  · exact (hD t).trans (le_max_right _ _)

/-- How close `y` is to an end of the cell: one for each end within `e`. -/
noncomputable def nearEnd (e y : ℝ) : ℝ := (if y < e then 1 else 0) + if 1 - e < y then 1 else 0

lemma low_nice {y : ℝ → ℝ} (hy : Nice y) (e : ℝ) : Nice fun t => if y t < e then (1:ℝ) else 0 :=
  Nice.ite (measurableSet_lt hy.1 measurable_const) (Nice.const 1) (Nice.const 0)
lemma high_nice {y : ℝ → ℝ} (hy : Nice y) (e : ℝ) : Nice fun t => if 1 - e < y t then (1:ℝ) else 0 :=
  Nice.ite (measurableSet_lt measurable_const hy.1) (Nice.const 1) (Nice.const 0)
lemma edge_nice {y : ℝ → ℝ} (hy : Nice y) (e : ℝ) : Nice fun t => nearEnd e (y t) := (low_nice hy e).add (high_nice hy e)

/-! ### Sums over the integers of functions with small support -/

lemma sum_shift {N : ℤ} (g : ℤ → ℝ) (hg : ∀ j, N ≤ |j| → g j = 0) : ∑ j ∈ Icc (-N) N, g (j + 1) = ∑ j ∈ Icc (-N) N, g j := by
  have e : ∑ j ∈ Icc (-N) N, g (j + 1) = ∑ j ∈ Icc (-N + 1) (N + 1), g j := by
    refine sum_nbij' (fun j => j + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;> simp only [mem_Icc] at * <;> omega
  rw [e]
  have a : ∑ j ∈ Icc (-N + 1) (N + 1), g j = ∑ j ∈ Icc (-N) (N + 1), g j :=
    sum_subset (fun j hj => by simp only [mem_Icc] at *; omega) fun j h1 h2 => hg j (by simp only [mem_Icc] at *; rw [le_abs]; omega)
  have b : ∑ j ∈ Icc (-N) N, g j = ∑ j ∈ Icc (-N) (N + 1), g j :=
    sum_subset (fun j hj => by simp only [mem_Icc] at *; omega) fun j h1 h2 => hg j (by simp only [mem_Icc] at *; rw [le_abs]; omega)
  rw [a, b]

/-! ### The frame -/

/-- Finitely many functions with weights, each with values in `[0,1]`, and the number of the cell of every place.
The last two conditions hold for increasing functions that are constant between finitely many places. -/
structure Frame (A : Type) [Fintype A] where
  π : A → ℝ
  f : A → ℝ → ℝ
  c : ℝ → ℤ
  N : ℤ
  π_nonneg : ∀ a, 0 ≤ π a
  π_sum : ∑ a, π a = 1
  nice : ∀ a, Nice (f a)
  nonneg : ∀ a t, 0 ≤ f a t
  le_one : ∀ a t, f a t ≤ 1
  cell : Measurable c
  small : ∀ t, |c t| + 3 < N
  first : ∀ P : Set ℝ, P.Nonempty → ∃ s ∈ P, ∀ r ∈ P, c r = c s → ∀ a, f a s ≤ f a r
  last : ∀ P : Set ℝ, P.Nonempty → ∃ s ∈ P, ∀ r ∈ P, c r = c s → ∀ a, f a r ≤ f a s

namespace Frame
variable {A : Type} [Fintype A] (F : Frame A)

/-- The mean function. -/
noncomputable def y (t : ℝ) : ℝ := ∑ a, F.π a * F.f a t
/-- One on the cell `j`. -/
noncomputable def ind (j : ℤ) (t : ℝ) : ℝ := if F.c t = j then 1 else 0
/-- Integral over the cell `j`. -/
noncomputable def on (j : ℤ) (h : ℝ → ℝ) : ℝ := itg fun t => F.ind j t * h t
/-- All cells that can occur. -/
def cells : Finset ℤ := Icc (-F.N) F.N
/-- What the jump at the level between the cells `j - 1` and `j` lacks from balance. -/
noncomputable def off (h : ℝ → ℝ) (j : ℤ) : ℝ := F.on (j - 1) h - F.on j fun t => 1 - h t

lemma y_nice : Nice F.y := Nice.sum _ fun a _ => (Nice.const _).mul (F.nice a)
lemma y_nonneg (t : ℝ) : 0 ≤ F.y t := sum_nonneg fun a _ => mul_nonneg (F.π_nonneg a) (F.nonneg a t)
lemma y_le (t : ℝ) : F.y t ≤ 1 := by
  rw [← F.π_sum]; exact sum_le_sum fun a _ => mul_le_of_le_one_right (F.π_nonneg a) (F.le_one a t)

lemma ind_nice (j : ℤ) : Nice (F.ind j) := by
  classical
  exact Nice.ite (F.cell (measurableSet_singleton j)) (Nice.const 1) (Nice.const 0)
lemma ind_nonneg (j : ℤ) (t : ℝ) : 0 ≤ F.ind j t := by unfold ind; split_ifs <;> norm_num
lemma mem_cells (t : ℝ) : F.c t ∈ F.cells := by
  have := F.small t
  have := neg_abs_le (F.c t); have := le_abs_self (F.c t)
  simp only [cells, mem_Icc]; omega

lemma on_nice (j : ℤ) {h : ℝ → ℝ} (hh : Nice h) : Nice fun t => F.ind j t * h t := (F.ind_nice j).mul hh
lemma on_zero {j : ℤ} (hj : F.N ≤ |j| + 3) (h : ℝ → ℝ) : F.on j h = 0 := by
  have : ∀ t, F.ind j t * h t = 0 := fun t => by
    have := F.small t
    rw [ind, ite_eq_right (fun e => by rw [e] at this; omega), zero_mul]
  rw [on, itg_congr this, itg_const]
lemma on_nonneg (j : ℤ) {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) : 0 ≤ F.on j h := itg_nonneg fun t => mul_nonneg (F.ind_nonneg j t) (h0 t)
lemma on_add (j : ℤ) {h g : ℝ → ℝ} (hh : Nice h) (hg : Nice g) : F.on j (fun t => h t + g t) = F.on j h + F.on j g := by
  rw [on, on, on, ← itg_add (F.on_nice j hh) (F.on_nice j hg)]; exact itg_congr fun t => by ring
lemma on_sub (j : ℤ) {h g : ℝ → ℝ} (hh : Nice h) (hg : Nice g) : F.on j (fun t => h t - g t) = F.on j h - F.on j g := by
  rw [on, on, on, ← itg_sub (F.on_nice j hh) (F.on_nice j hg)]; exact itg_congr fun t => by ring
lemma on_mul (j : ℤ) (c : ℝ) (h : ℝ → ℝ) : F.on j (fun t => c * h t) = c * F.on j h := by
  rw [on, on, ← itg_mul]; exact itg_congr fun t => by ring

/-- A factor that depends on the cell only comes out of the integral. -/
lemma sum_cells (s : ℤ → ℝ) {h : ℝ → ℝ} (hh : Nice h) : (itg fun t => s (F.c t) * h t) = ∑ j ∈ F.cells, s j * F.on j h := by
  have e : ∀ t, s (F.c t) * h t = ∑ j ∈ F.cells, s j * (F.ind j t * h t) := fun t => by
    rw [sum_eq_single (F.c t) (fun j _ hj => by simp [ind, Ne.symm hj]) fun h => absurd (F.mem_cells t) h]
    simp [ind]
  rw [itg_congr e, itg_sum _ fun j _ => (Nice.const _).mul (F.on_nice j hh)]
  exact sum_congr rfl fun j _ => itg_mul _ _

lemma cell_nice (s : ℤ → ℝ) : Nice fun t => s (F.c t) := by
  have e : (fun t => s (F.c t)) = fun t => ∑ j ∈ F.cells, s j * F.ind j t := by
    funext t
    rw [sum_eq_single (F.c t) (fun j _ hj => by simp [ind, Ne.symm hj]) fun h => absurd (F.mem_cells t) h]
    simp [ind]
  rw [e]; exact Nice.sum _ fun j _ => (Nice.const _).mul (F.ind_nice j)

lemma sum_on {h : ℝ → ℝ} (hh : Nice h) : ∑ j ∈ F.cells, F.on j h = itg h := by
  have := F.sum_cells (fun _ => 1) hh
  simp only [one_mul] at this; exact this.symm

lemma sum_shift1 {g : ℤ → ℝ} (hg : ∀ j, F.N ≤ |j| + 2 → g j = 0) : ∑ j ∈ F.cells, g (j + 1) = ∑ j ∈ F.cells, g j :=
  sum_shift g fun j hj => hg j (by omega)
lemma sum_shift2 {g : ℤ → ℝ} (hg : ∀ j, F.N ≤ |j| + 2 → g j = 0) : ∑ j ∈ F.cells, g (j + 2) = ∑ j ∈ F.cells, g j := by
  rw [← F.sum_shift1 hg]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_shift (N := F.N) (fun j => g (j + 1)) fun j hj => hg _ (by
    have := abs_sub_abs_le_abs_sub j (j + 1)
    rw [show j - (j + 1) = -1 by ring, abs_neg, abs_one] at this; omega))
  rw [show j + 2 = j + 1 + 1 by ring]

lemma off_zero (h : ℝ → ℝ) {j : ℤ} (hj : F.N ≤ |j| + 2) : F.off h j = 0 := by
  have := abs_sub_abs_le_abs_sub j (j - 1)
  rw [show j - (j - 1) = 1 by ring, abs_one] at this
  rw [off, F.on_zero (by omega), F.on_zero (by omega), sub_zero]

lemma off_comb {h g : ℝ → ℝ} (hh : Nice h) (hg : Nice g) {p q : ℝ} (hpq : p + q = 1) (j : ℤ) :
    F.off (fun t => p * h t + q * g t) j = p * F.off h j + q * F.off g j := by
  have e : (fun t => 1 - (p * h t + q * g t)) = fun t => p * (1 - h t) + q * (1 - g t) := by funext t; linear_combination -hpq
  rw [off, off, off, e, F.on_add _ ((Nice.const p).mul hh) ((Nice.const q).mul hg),
    F.on_add _ ((Nice.const p).mul ((Nice.const 1).sub hh)) ((Nice.const q).mul ((Nice.const 1).sub hg)), on_mul, on_mul, on_mul, on_mul]; ring

lemma on_y (j : ℤ) : F.on j F.y = ∑ a, F.π a * F.on j (F.f a) := by
  have e : ∀ t, F.ind j t * F.y t = ∑ a, F.π a * (F.ind j t * F.f a t) := fun t => by rw [y, mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [on, itg_congr e, itg_sum _ fun a _ => (Nice.const _).mul (F.on_nice j (F.nice a))]
  exact sum_congr rfl fun a _ => itg_mul _ _

lemma on_co (j : ℤ) {h : ℝ → ℝ} (hh : Nice h) : F.on j (fun t => 1 - h t) = F.on j (fun _ => 1) - F.on j h := F.on_sub j (Nice.const 1) hh

lemma off_y (j : ℤ) : F.off F.y j = ∑ a, F.π a * F.off (F.f a) j := by
  simp only [off, F.on_co _ F.y_nice, F.on_co _ (F.nice _), on_y, mul_sub, sum_sub_distrib, ← sum_mul, F.π_sum, one_mul]

/-- Pure functions cost nothing: the weighted integral of `f (1 - f)`. -/
noncomputable def blur : ℝ := ∑ a, F.π a * itg fun t => F.f a t * (1 - F.f a t)
/-- Total lack of balance. -/
noncomputable def bias : ℝ := ∑ a, F.π a * ∑ j ∈ F.cells, |F.off (F.f a) j|
/-- What one cut costs. -/
noncomputable def cost : ℝ := itg fun t => F.y t * (1 - F.y t)

/-! ### Early and late jumps -/

/-- The functions that jump early in the cell `j`, with total weight `η`. -/
lemma early {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (j : ℤ) : ∃ ω : A → ℝ, (∀ a, 0 ≤ ω a) ∧ (∀ a, ω a ≤ 1) ∧ ∑ a, F.π a * ω a = η ∧
    ∑ a, F.π a * ω a * F.on j (fun t => 1 - F.f a t) ≤ η * F.on j (fun t => if F.y t < η then 1 else 0) + ∑ a, F.π a * F.on j fun t => F.f a t * (1 - F.f a t) := by
  have nl := low_nice F.y_nice η
  have key : ∀ ω : A → ℝ, (∀ t, F.c t = j → ∑ a, F.π a * ω a * (1 - F.f a t) ≤ η * (if F.y t < η then 1 else 0) + ∑ a, F.π a * (F.f a t * (1 - F.f a t))) →
      ∑ a, F.π a * ω a * F.on j (fun t => 1 - F.f a t) ≤ η * F.on j (fun t => if F.y t < η then 1 else 0) + ∑ a, F.π a * F.on j fun t => F.f a t * (1 - F.f a t) := fun ω h => by
    have n1 := fun a => F.on_nice j ((Nice.const 1).sub (F.nice a))
    have n2 := fun a => F.on_nice j ((F.nice a).mul ((Nice.const 1).sub (F.nice a)))
    have e1 : ∑ a, F.π a * ω a * F.on j (fun t => 1 - F.f a t) = itg fun t => ∑ a, F.π a * ω a * (F.ind j t * (1 - F.f a t)) := by
      rw [itg_sum _ fun a _ => (Nice.const _).mul (n1 a)]; exact sum_congr rfl fun a _ => (itg_mul _ _).symm
    have e2 : η * F.on j (fun t => if F.y t < η then 1 else 0) + ∑ a, F.π a * F.on j (fun t => F.f a t * (1 - F.f a t)) =
        itg fun t => η * (F.ind j t * (if F.y t < η then 1 else 0)) + ∑ a, F.π a * (F.ind j t * (F.f a t * (1 - F.f a t))) := by
      rw [itg_add ((Nice.const _).mul (F.on_nice j nl)) (Nice.sum _ fun a _ => (Nice.const _).mul (n2 a)), itg_sum _ fun a _ => (Nice.const _).mul (n2 a), itg_mul]
      congr 1; exact sum_congr rfl fun a _ => (itg_mul _ _).symm
    rw [e1, e2]
    refine itg_mono (Nice.sum _ fun a _ => (Nice.const _).mul (n1 a)) (((Nice.const _).mul (F.on_nice j nl)).add (Nice.sum _ fun a _ => (Nice.const _).mul (n2 a))) fun t => ?_
    by_cases ht : F.c t = j
    · simpa [ind, ht] using h t ht
    · simp [ind, ht]
  have co : ∀ a t, 0 ≤ 1 - F.f a t := fun a t => sub_nonneg.2 (F.le_one a t)
  have pure : ∀ t, 0 ≤ ∑ a, F.π a * (F.f a t * (1 - F.f a t)) := fun t => sum_nonneg fun a _ => mul_nonneg (F.π_nonneg a) (mul_nonneg (F.nonneg a t) (co a t))
  by_cases hP : ({t | F.c t = j ∧ η ≤ F.y t} : Set ℝ).Nonempty
  · obtain ⟨s, ⟨sj, sη⟩, hs⟩ := F.first _ hP
    have ys : 0 < F.y s := h0.trans_le sη
    have tot : ∑ a, F.π a * (η * F.f a s / F.y s) = η := by
      have : ∀ a, F.π a * (η * F.f a s / F.y s) = η / F.y s * (F.π a * F.f a s) := fun a => by ring
      rw [sum_congr rfl fun a _ => this a, ← mul_sum]; change η / F.y s * F.y s = η; field_simp
    have w0 : ∀ a, 0 ≤ η * F.f a s / F.y s := fun a => div_nonneg (mul_nonneg h0.le (F.nonneg a s)) ys.le
    refine ⟨fun a => η * F.f a s / F.y s, w0, fun a => ?_, tot, key _ fun t ht => ?_⟩
    · rw [div_le_one ys]; exact (mul_le_of_le_one_right h0.le (F.le_one a s)).trans sη
    · by_cases hy : F.y t < η
      · rw [ite_eq_left hy, mul_one]
        have : ∑ a, F.π a * (η * F.f a s / F.y s) * (1 - F.f a t) ≤ ∑ a, F.π a * (η * F.f a s / F.y s) :=
          sum_le_sum fun a _ => mul_le_of_le_one_right (mul_nonneg (F.π_nonneg a) (w0 a)) (by linarith [F.nonneg a t])
        rw [tot] at this; linarith [pure t]
      · rw [ite_eq_right hy, mul_zero, zero_add]
        refine sum_le_sum fun a _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (co a t)) (F.π_nonneg a)
        have k := hs t ⟨ht, not_lt.1 hy⟩ (by rw [ht, sj]) a
        rw [div_le_iff₀ ys]
        nlinarith [mul_le_mul k sη h0.le (F.nonneg a t)]
  · refine ⟨fun _ => η, fun _ => h0.le, fun _ => h1, by rw [← sum_mul, F.π_sum, one_mul], key _ fun t ht => ?_⟩
    have hy : F.y t < η := by
      by_contra h; exact hP ⟨t, ht, not_lt.1 h⟩
    rw [ite_eq_left hy, mul_one]
    have : ∑ a, F.π a * η * (1 - F.f a t) ≤ ∑ a, F.π a * η :=
      sum_le_sum fun a _ => mul_le_of_le_one_right (mul_nonneg (F.π_nonneg a) h0.le) (by linarith [F.nonneg a t])
    rw [← sum_mul, F.π_sum, one_mul] at this; linarith [pure t]

/-- Upside down. -/
def flip : Frame A where
  π := F.π
  f a t := 1 - F.f a t
  c := F.c
  N := F.N
  π_nonneg := F.π_nonneg
  π_sum := F.π_sum
  nice a := (Nice.const 1).sub (F.nice a)
  nonneg a t := sub_nonneg.2 (F.le_one a t)
  le_one a t := by linarith [F.nonneg a t]
  cell := F.cell
  small := F.small
  first P hP := by
    obtain ⟨s, h1, h2⟩ := F.last P hP
    exact ⟨s, h1, fun r hr hc a => by linarith [h2 r hr hc a]⟩
  last P hP := by
    obtain ⟨s, h1, h2⟩ := F.first P hP
    exact ⟨s, h1, fun r hr hc a => by linarith [h2 r hr hc a]⟩

lemma flip_y (t : ℝ) : F.flip.y t = 1 - F.y t := by
  show ∑ a, F.π a * (1 - F.f a t) = _
  simp only [mul_sub, mul_one, sum_sub_distrib, F.π_sum]; rfl

lemma late {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (j : ℤ) : ∃ ω : A → ℝ, (∀ a, 0 ≤ ω a) ∧ (∀ a, ω a ≤ 1) ∧ ∑ a, F.π a * ω a = η ∧
    ∑ a, F.π a * ω a * F.on j (F.f a) ≤ η * F.on j (fun t => if 1 - η < F.y t then 1 else 0) + ∑ a, F.π a * F.on j fun t => F.f a t * (1 - F.f a t) := by
  obtain ⟨ω, w0, w1, w2, w3⟩ := F.flip.early h0 h1 j
  refine ⟨ω, w0, w1, w2, ?_⟩
  have e1 : ∀ a, F.flip.on j (fun t => 1 - F.flip.f a t) = F.on j (F.f a) := fun a => itg_congr fun t => by
    show F.ind j t * (1 - (1 - F.f a t)) = _; ring
  have e2 : F.flip.on j (fun t => if F.flip.y t < η then 1 else 0) = F.on j (fun t => if 1 - η < F.y t then 1 else 0) := itg_congr fun t => by
    show F.ind j t * _ = _
    congr 1; show (if F.flip.y t < η then (1:ℝ) else 0) = _; rw [flip_y]; exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
  have e3 : ∀ a, F.flip.on j (fun t => F.flip.f a t * (1 - F.flip.f a t)) = F.on j (fun t => F.f a t * (1 - F.f a t)) := fun a => itg_congr fun t => by
    show F.ind j t * ((1 - F.f a t) * (1 - (1 - F.f a t))) = F.ind j t * (F.f a t * (1 - F.f a t)); ring
  simp only [e1, e2, e3] at w3
  exact w3

end Frame
end BlendAudit
