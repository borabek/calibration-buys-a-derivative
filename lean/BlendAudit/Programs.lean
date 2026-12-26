import BlendAudit.MonotoneNet

/-!
# The largest win by concave programs

The win of `B` on a blend is at least `t` exactly when a difference of two squares is nonnegative. The square with the wrong sign belongs to the distribution function of `A`. It is replaced by
its tangent at a function of the net. Every program is then a concave quadratic function of the weights, and the number of programs does not depend on the number of groups.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The outcome rates enter with the sign of `t`. For `t ≥ 0` the square is replaced by its tangent at `x`. -/
noncomputable def rateTerm (t x p : ℝ) : ℝ := if 0 ≤ t then 2 * t * (2 * x * p - x ^ 2) else 2 * t * p ^ 2

/-- The program with threshold `t`, function `f` and number `x`. -/
noncomputable def program (A : Model ι S) (B : Model ι T) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) (w : ι → ℝ) : ℝ :=
  (∫ u in (0:ℝ)..1, (B.cdf w u - B.cdf w u * B.cdf w u)) - (∫ u in (0:ℝ)..1, (A.cdf w u - 2 * (A.cdf w u * f u) + f u * f u)) - 2 * t * B.prev w + rateTerm t x (B.prev w)

lemma cdf_combo (M : Model ι S) (v w : ι → ℝ) (a b u : ℝ) : M.cdf (fun g => a * v g + b * w g) u = a * M.cdf v u + b * M.cdf w u := by
  simp only [Model.cdf, mul_sum (s := (univ : Finset ι)), ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by ring

lemma prev_combo (M : Model ι S) (v w : ι → ℝ) (a b : ℝ) : M.prev (fun g => a * v g + b * w g) = a * M.prev v + b * M.prev w := by
  simp only [Model.prev, mul_sum (s := (univ : Finset ι)), ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by ring

lemma int_nonneg {f : ℝ → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ ∫ u in (0:ℝ)..1, f u := intervalIntegral.integral_nonneg zero_le_one fun u _ => h u

/-- Every program is concave in the weights. -/
theorem program_concave (A : Model ι S) (B : Model ι T) (t : ℝ) {f : ℝ → ℝ} (hf : Nice f) (x : ℝ) {v w : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * program A B t f x v + b * program A B t f x w ≤ program A B t f x fun g => a * v g + b * w g := by
  have rate : a * rateTerm t x (B.prev v) + b * rateTerm t x (B.prev w) ≤ rateTerm t x (a * B.prev v + b * B.prev w) := by
    unfold rateTerm; split_ifs with h
    · refine le_of_eq ?_; linear_combination (-(2 * t * x ^ 2)) * hab
    · have : 0 ≤ (-t) * (a * b * (B.prev v - B.prev w) ^ 2) := mul_nonneg (by linarith) (by positivity)
      obtain rfl : b = 1 - a := by linarith
      nlinarith
  have nB := fun w => B.nice_cdf w
  have nA := fun w => A.nice_cdf w
  have qB := fun w => (nB w).sub ((nB w).mul (nB w))
  have qA := fun w => ((nA w).sub ((Nice.const 2).mul ((nA w).mul hf))).add (hf.mul hf)
  have E1 : a * (∫ u in (0:ℝ)..1, (B.cdf v u - B.cdf v u * B.cdf v u)) + b * (∫ u in (0:ℝ)..1, (B.cdf w u - B.cdf w u * B.cdf w u)) ≤
      ∫ u in (0:ℝ)..1, ((a * B.cdf v u + b * B.cdf w u) - (a * B.cdf v u + b * B.cdf w u) * (a * B.cdf v u + b * B.cdf w u)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((Nice.const a).mul (qB v)).integrable ((Nice.const b).mul (qB w)).integrable]
    have n := ((Nice.const a).mul (nB v)).add ((Nice.const b).mul (nB w))
    refine intervalIntegral.integral_mono_on zero_le_one (((Nice.const a).mul (qB v)).add ((Nice.const b).mul (qB w))).integrable (n.sub (n.mul n)).integrable fun u _ => ?_
    have : 0 ≤ a * b * (B.cdf v u - B.cdf w u) ^ 2 := by positivity
    obtain rfl : b = 1 - a := by linarith
    nlinarith
  have E2 : a * (∫ u in (0:ℝ)..1, (A.cdf v u - 2 * (A.cdf v u * f u) + f u * f u)) + b * (∫ u in (0:ℝ)..1, (A.cdf w u - 2 * (A.cdf w u * f u) + f u * f u)) =
      ∫ u in (0:ℝ)..1, ((a * A.cdf v u + b * A.cdf w u) - 2 * ((a * A.cdf v u + b * A.cdf w u) * f u) + f u * f u) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((Nice.const a).mul (qA v)).integrable ((Nice.const b).mul (qA w)).integrable]
    refine intervalIntegral.integral_congr fun u _ => ?_
    beta_reduce; linear_combination (f u * f u) * hab
  simp only [program, cdf_combo, prev_combo]
  linarith

section
variable (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
include hAB

/-- The program and the win differ by two squares. -/
lemma program_eq (t : ℝ) {f : ℝ → ℝ} (hf : Nice f) (x : ℝ) {w : ι → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) :
    program A B t f x w = 2 * (B.prev w * (1 - B.prev w)) * ((B.auroc w - A.auroc w) - t) - (∫ u in (0:ℝ)..1, (A.cdf w u - f u) ^ 2) - if 0 ≤ t then 2 * t * (B.prev w - x) ^ 2 else 0 := by
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (sub_pos.2 h1)
  have e : A.prev w = B.prev w := sum_congr rfl fun g _ => by rw [hAB g]
  have aB := B.auroc_eq hw h0 h1
  have aA := A.auroc_eq hw (e ▸ h0) (e ▸ h1)
  rw [e] at aA
  have nA := A.nice_cdf w
  have split : ∫ u in (0:ℝ)..1, (A.cdf w u - 2 * (A.cdf w u * f u) + f u * f u) = (∫ u in (0:ℝ)..1, (A.cdf w u - A.cdf w u * A.cdf w u)) + ∫ u in (0:ℝ)..1, (A.cdf w u - f u) ^ 2 := by
    have n2 : Nice fun u => (A.cdf w u - f u) ^ 2 := by simpa only [sq] using (nA.sub hf).mul (nA.sub hf)
    rw [← intervalIntegral.integral_add (nA.sub (nA.mul nA)).integrable n2.integrable]
    exact intervalIntegral.integral_congr fun u _ => by beta_reduce; ring
  unfold program rateTerm
  rw [split, aB, aA]
  set P := B.prev w * (1 - B.prev w) with hPd
  have hp2 : B.prev w ^ 2 = B.prev w - P := by rw [hPd]; ring
  split_ifs
  · field_simp; rw [hPd]; ring
  · field_simp; rw [hPd]; ring

/-- A program with a value of at least zero certifies the win. -/
theorem program_sound (t : ℝ) {f : ℝ → ℝ} (hf : Nice f) (x : ℝ) {w : ι → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (h : 0 ≤ program A B t f x w) :
    t ≤ B.auroc w - A.auroc w := by
  rw [program_eq A B hAB t hf x hw h0 h1] at h
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (sub_pos.2 h1)
  have i := int_nonneg fun u => sq_nonneg (A.cdf w u - f u)
  have j : 0 ≤ if 0 ≤ t then 2 * t * (B.prev w - x) ^ 2 else 0 := by split_ifs <;> positivity
  by_contra hc
  have := mul_pos hP (sub_pos.2 (not_le.1 hc))
  nlinarith

end

/-- **The largest win by concave programs.** For every `m` there are at most `(3 m² + 1) (m + 1) 3 ^ (12 m)` triples of a threshold, a function and a number, chosen before the data. Take two calibrated
scores with the same outcome rates, all in `[ρ, 1 - ρ]`. If a program is nonnegative at some blend, then `B` wins there by at least the threshold. And if `ρ m² ≥ 27`, for every blend `w` some program with a
threshold above the win on `w` less `28 / (ρ m²)` is nonnegative. So the largest accepted threshold is the largest win up to `28 / (ρ m²)`. -/
theorem win_by_programs (m : ℕ) (hm : 1 ≤ m) : ∃ N : Finset (ℝ × (ℝ → ℝ) × ℝ), N.card ≤ (3 * m ^ 2 + 1) * ((m + 1) * 3 ^ (12 * m)) ∧
    ∀ (ι S T : Type) [Fintype ι] [Fintype S] [Fintype T] (A : Model ι S) (B : Model ι T), (∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → (∀ w, IsBlend w → ρ ≤ B.prev w ∧ B.prev w ≤ 1 - ρ) →
      (∀ c ∈ N, ∀ v w : ι → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a * program A B c.1 c.2.1 c.2.2 v + b * program A B c.1 c.2.1 c.2.2 w ≤ program A B c.1 c.2.1 c.2.2 fun g => a * v g + b * w g) ∧
      (∀ c ∈ N, ∀ w, IsBlend w → 0 ≤ program A B c.1 c.2.1 c.2.2 w → c.1 ≤ B.auroc w - A.auroc w) ∧
      (27 ≤ ρ * (m:ℝ) ^ 2 → ∀ w, IsBlend w → ∃ c ∈ N, 0 ≤ program A B c.1 c.2.1 c.2.2 w ∧ B.auroc w - A.auroc w ≤ c.1 + 28 / (ρ * (m:ℝ) ^ 2)) := by
  classical
  obtain ⟨N, cN, nN, net⟩ := monotone_net m hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  have mm : (0:ℝ) < (m:ℝ) ^ 2 := by positivity
  let G : Finset ℝ := (range (3 * m ^ 2 + 1)).image fun j : ℕ => (j:ℝ) / m ^ 2 - 2
  let X : Finset ℝ := (range (m + 1)).image fun j : ℕ => (j:ℝ) / m
  refine ⟨G ×ˢ N ×ˢ X, ?_, fun ι S T _ _ _ A B hAB ρ r0 r1 hρ => ⟨fun c hc v w a b ha hb hab => ?_, fun c hc w hw h => ?_, fun large w hw => ?_⟩⟩
  · rw [card_product, card_product]
    have g : G.card ≤ 3 * m ^ 2 + 1 := card_image_le.trans (card_range _).le
    have x : X.card ≤ m + 1 := card_image_le.trans (card_range _).le
    exact Nat.mul_le_mul g ((Nat.mul_le_mul cN x).trans (le_of_eq (mul_comm _ _)))
  · exact program_concave A B _ (nN _ (mem_product.1 (mem_product.1 hc).2).1) _ ha hb hab
  · obtain ⟨p0, p1⟩ := hρ w hw
    exact program_sound A B hAB _ (nN _ (mem_product.1 (mem_product.1 hc).2).1) _ hw (by linarith) (by linarith) h
  · obtain ⟨p0, p1⟩ := hρ w hw
    set p := B.prev w with hp
    set D := B.auroc w - A.auroc w with hD
    have P0 : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
    have P1 : ρ / 2 ≤ p * (1 - p) := by nlinarith [mul_nonneg (sub_nonneg.2 p0) (by linarith : 0 ≤ 1 - ρ - p)]
    have e : A.prev w = B.prev w := sum_congr rfl fun g _ => by rw [hAB g]
    -- the win is a number between -1 and 1
    have range1 : ∀ (S : Type) [Fintype S] (M : Model ι S), M.prev w = p → 0 ≤ M.auroc w ∧ M.auroc w ≤ 1 := fun S _ M hM => by
      have cr : ∀ a b : ℝ, 0 ≤ credit a b ∧ credit a b ≤ 1 := fun a b => by unfold credit; split_ifs <;> norm_num
      have pp : ∀ s, 0 ≤ ∑ g, w g * M.pos g s := fun s => sum_nonneg fun g _ => mul_nonneg (hw.1 g) (M.pos_nonneg g s)
      have pn : ∀ s, 0 ≤ ∑ g, w g * M.neg g s := fun s => sum_nonneg fun g _ => mul_nonneg (hw.1 g) (M.neg_nonneg g s)
      have sp : ∑ s, ∑ g, w g * M.pos g s = p := by rw [sum_comm, ← hM]; simp only [Model.prev, mul_sum]
      have sn : ∑ s, ∑ g, w g * M.neg g s = 1 - p := by
        have : ∑ s, ∑ g, w g * M.neg g s = ∑ g, w g * (1 - ∑ s, M.pos g s) := by
          rw [sum_comm]; refine sum_congr rfl fun g _ => ?_
          rw [← mul_sum]; congr 1; have := M.mass g; rw [sum_add_distrib] at this; linarith
        rw [this]; simp only [mul_sub, mul_one, sum_sub_distrib, hw.2]; rw [← hM, Model.prev]
      unfold Model.auroc; rw [hM]
      refine ⟨div_nonneg (sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (pp s) (pn t)) (cr _ _).1) P0.le, (div_le_one P0).2 ?_⟩
      calc ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t) ≤ ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) :=
            sum_le_sum fun s _ => sum_le_sum fun t _ => mul_le_of_le_one_right (mul_nonneg (pp s) (pn t)) (cr _ _).2
        _ = _ := by rw [← sum_mul_sum, sp, sn]
    obtain ⟨A0, A1⟩ := range1 S A e
    obtain ⟨B0, B1⟩ := range1 T B rfl
    have D1 : D ≤ 1 := by rw [hD]; linarith
    have D0 : -1 ≤ D := by rw [hD]; linarith
    obtain ⟨f, hf, close⟩ := net (A.cdf w) (fun _ _ h => A.cdf_mono hw.1 h) fun t => ⟨A.cdf_nonneg hw.1 t, A.cdf_le_one hw t⟩
    have fl := Nat.floor_le (mul_nonneg m0.le (by linarith : (0:ℝ) ≤ p))
    have fu := Nat.lt_floor_add_one ((m:ℝ) * p)
    set n := ⌊(m:ℝ) * p⌋₊ with hn
    have nm : n ≤ m := by
      have : (n:ℝ) ≤ m := fl.trans (by nlinarith)
      exact_mod_cast this
    have xmem : (n:ℝ) / m ∈ X := mem_image.2 ⟨n, mem_range.2 (by omega), rfl⟩
    have xc : (p - (n:ℝ) / m) ^ 2 ≤ 1 / m ^ 2 := by
      have a : (n:ℝ) / m ≤ p := by rw [div_le_iff₀ m0]; linarith
      have b : p - 1 / m ≤ (n:ℝ) / m := by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ m0]; linarith
      have := pow_le_pow_left₀ (sub_nonneg.2 a) (by linarith : p - (n:ℝ) / m ≤ 1 / m) 2
      rwa [div_pow, one_pow] at this
    have loss : ∀ t, t ≤ 1 → t ≤ D - 27 / (ρ * (m:ℝ) ^ 2) → 0 ≤ program A B t f ((n:ℝ) / m) w := fun t t1 ht => by
      rw [program_eq A B hAB t (nN f hf) _ hw (by linarith) (by linarith)]
      have r : (if 0 ≤ t then 2 * t * (p - (n:ℝ) / m) ^ 2 else 0) ≤ 2 / (m:ℝ) ^ 2 := by
        split_ifs with h
        · have : 2 * t * (p - (n:ℝ) / m) ^ 2 ≤ 2 * 1 * (1 / m ^ 2) := mul_le_mul (by linarith) xc (sq_nonneg _) (by norm_num)
          refine this.trans (le_of_eq (by ring))
        · positivity
      have g : 27 / (m:ℝ) ^ 2 ≤ 2 * (p * (1 - p)) * (D - t) := by
        have a : 27 / (ρ * (m:ℝ) ^ 2) ≤ D - t := by linarith
        have b : ρ * (27 / (ρ * (m:ℝ) ^ 2)) = 27 / (m:ℝ) ^ 2 := by field_simp
        rw [← b]; exact mul_le_mul (by linarith) a (by positivity) (by linarith)
      have s : 25 / (m:ℝ) ^ 2 + 2 / (m:ℝ) ^ 2 = 27 / (m:ℝ) ^ 2 := by ring
      linarith
    have K : 27 / (ρ * (m:ℝ) ^ 2) + 1 / m ^ 2 ≤ 28 / (ρ * (m:ℝ) ^ 2) := by
      have : 1 / (m:ℝ) ^ 2 ≤ 1 / (ρ * (m:ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left mm.le (by linarith))
      have : 28 / (ρ * (m:ℝ) ^ 2) = 27 / (ρ * (m:ℝ) ^ 2) + 1 / (ρ * (m:ℝ) ^ 2) := by ring
      linarith
    have q1 : 27 / (ρ * (m:ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).2 large
    have y0 : 0 ≤ (m:ℝ) ^ 2 * (D - 27 / (ρ * (m:ℝ) ^ 2) + 2) := mul_nonneg mm.le (by linarith)
    have jl := Nat.floor_le y0
    have ju := Nat.lt_floor_add_one ((m:ℝ) ^ 2 * (D - 27 / (ρ * (m:ℝ) ^ 2) + 2))
    set j := ⌊(m:ℝ) ^ 2 * (D - 27 / (ρ * (m:ℝ) ^ 2) + 2)⌋₊ with hj
    have q0 : 0 < 27 / (ρ * (m:ℝ) ^ 2) := by positivity
    have jm : j < 3 * m ^ 2 + 1 := by
      have : (j:ℝ) ≤ 3 * m ^ 2 := jl.trans (by nlinarith)
      have : j ≤ 3 * m ^ 2 := by exact_mod_cast this
      omega
    have t1 : (j:ℝ) / m ^ 2 - 2 ≤ D - 27 / (ρ * (m:ℝ) ^ 2) := by rw [sub_le_iff_le_add, div_le_iff₀ mm]; linarith
    have t2 : D - 27 / (ρ * (m:ℝ) ^ 2) ≤ (j:ℝ) / m ^ 2 - 2 + 1 / m ^ 2 := by
      have : D - 27 / (ρ * (m:ℝ) ^ 2) + 2 ≤ ((j:ℝ) + 1) / m ^ 2 := by rw [le_div_iff₀ mm]; linarith
      rw [add_div] at this; linarith
    exact ⟨((j:ℝ) / m ^ 2 - 2, f, (n:ℝ) / m), mem_product.2 ⟨mem_image.2 ⟨j, mem_range.2 jm, rfl⟩, mem_product.2 ⟨hf, xmem⟩⟩, loss _ (by linarith) t1, by linarith⟩

end BlendAudit
