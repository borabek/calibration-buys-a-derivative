import Mathlib

/-!
# Sums over random places

`b` is a nonnegative function on a finite set, and at least one eighth of its values, and `t` more, are zero. Permute the set at random and add up `b` over `t` fixed places. With probability at least `1 / 300` the sum is farther than `√(t / 2048)` from any fixed number `u ≥ t / 2`.
The proof exchanges every one of the `t` places with a partner or not. No limit theorem is needed.
-/

open Finset

namespace BlendAudit

section signs
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- `1` for `false`, `-1` for `true`. -/
def sig (b : Bool) : ℝ := if b then -1 else 1

lemma sig_not (b : Bool) : sig (!b) = -sig b := by cases b <;> simp [sig]
lemma sig_sq (b : Bool) : sig b ^ 2 = 1 := by cases b <;> simp [sig]

/-- Change one sign. -/
def turnOne (a : T) (ε : T → Bool) : T → Bool := Function.update ε a (!ε a)

lemma turnOne_inv (a : T) : Function.Involutive (turnOne a) := fun ε => by
  funext x; by_cases h : x = a
  · subst h; simp [turnOne]
  · simp [turnOne, h]

lemma sum_turnOne (a : T) (f : (T → Bool) → ℝ) : ∑ ε, f (turnOne a ε) = ∑ ε, f ε := Equiv.sum_comp (turnOne_inv a).toPerm f

lemma signed_insert (d : T → ℝ) (s : Finset T) {a : T} (ha : a ∉ s) (F : ℝ → ℝ) :
    ∑ ε : T → Bool, F (∑ x ∈ insert a s, sig (ε x) * d x) = ∑ ε : T → Bool, (F (∑ x ∈ s, sig (ε x) * d x + d a) + F (∑ x ∈ s, sig (ε x) * d x - d a)) / 2 := by
  have h1 := sum_turnOne a fun ε => F (∑ x ∈ insert a s, sig (ε x) * d x)
  have h2 : ∑ ε : T → Bool, F (∑ x ∈ insert a s, sig (ε x) * d x) = ∑ ε : T → Bool, (F (∑ x ∈ insert a s, sig (ε x) * d x) + F (∑ x ∈ insert a s, sig (turnOne a ε x) * d x)) / 2 := by
    rw [← sum_div, sum_add_distrib, h1]; ring
  rw [h2]; refine sum_congr rfl fun ε _ => ?_
  have e : ∑ x ∈ s, sig (turnOne a ε x) * d x = ∑ x ∈ s, sig (ε x) * d x := sum_congr rfl fun x hx => by
    have : x ≠ a := fun h => ha (h ▸ hx)
    simp [turnOne, this]
  rw [sum_insert ha, sum_insert ha, e, show turnOne a ε a = !ε a by simp [turnOne], sig_not]
  set w := ∑ x ∈ s, sig (ε x) * d x
  cases ε a
  · rw [show sig false * d a + w = w + d a by simp [sig]; ring, show -sig false * d a + w = w - d a by simp [sig]; ring]
  · rw [show sig true * d a + w = w - d a by simp [sig]; ring, show -sig true * d a + w = w + d a by simp [sig]; ring, add_comm]

/-- Second and fourth moment of a sum with random signs. -/
lemma signed_moments (d : T → ℝ) (s : Finset T) :
    ∑ ε : T → Bool, (∑ x ∈ s, sig (ε x) * d x) ^ 2 = (Fintype.card (T → Bool) : ℝ) * ∑ x ∈ s, d x ^ 2 ∧
    ∑ ε : T → Bool, (∑ x ∈ s, sig (ε x) * d x) ^ 4 ≤ 3 * (Fintype.card (T → Bool) : ℝ) * (∑ x ∈ s, d x ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    set A := ∑ x ∈ s, d x ^ 2 with hA
    set N : ℝ := (Fintype.card (T → Bool) : ℝ)
    have N0 : 0 ≤ N := by positivity
    rw [signed_insert d s ha (fun y => y ^ 2), signed_insert d s ha (fun y => y ^ 4), sum_insert ha, ← hA]
    have e2 : ∀ y : ℝ, ((y + d a) ^ 2 + (y - d a) ^ 2) / 2 = y ^ 2 + d a ^ 2 := fun y => by ring
    have e4 : ∀ y : ℝ, ((y + d a) ^ 4 + (y - d a) ^ 4) / 2 = y ^ 4 + 6 * d a ^ 2 * y ^ 2 + d a ^ 4 := fun y => by ring
    have c : ∀ r : ℝ, ∑ _ε : T → Bool, r = N * r := fun r => by rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [e2, e4, sum_add_distrib, c, ← mul_sum, ih.1]
    refine ⟨by ring, ?_⟩
    have := mul_nonneg N0 (sq_nonneg (d a ^ 2))
    nlinarith [ih.2]

/-- **With probability one ninth a sum with random signs has at least half of its variance.** -/
lemma signed_large (d : T → ℝ) : (Fintype.card (T → Bool) : ℝ) / 9 ≤ ∑ ε : T → Bool, if (∑ x, d x ^ 2) / 2 ≤ (∑ x, sig (ε x) * d x) ^ 2 then (1:ℝ) else 0 := by
  obtain ⟨m2, m4⟩ := signed_moments d univ
  set A := ∑ x, d x ^ 2 with hA
  set N : ℝ := (Fintype.card (T → Bool) : ℝ)
  have N0 : 0 ≤ N := by positivity
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  rcases A0.eq_or_lt with z | p
  · have : ∀ ε : T → Bool, (if A / 2 ≤ (∑ x, sig (ε x) * d x) ^ 2 then (1:ℝ) else 0) = 1 := fun ε => if_pos (by rw [← z]; simpa using sq_nonneg _)
    simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one]; linarith
  · have pt : ∀ y : ℝ, 40 / 81 * (y ^ 2 / A) - 4 / 81 * (y ^ 2 / A) ^ 2 - 19 / 81 ≤ if A / 2 ≤ y ^ 2 then (1:ℝ) else 0 := fun y => by
      set u := y ^ 2 / A with hu
      split_ifs with h
      · nlinarith [sq_nonneg (2 / 9 * (u - 1 / 2) - 1)]
      · have : u < 1 / 2 := by rw [hu, div_lt_iff₀ p]; linarith
        nlinarith [sq_nonneg (u - 1 / 2)]
    refine le_trans ?_ (sum_le_sum fun ε _ => pt (∑ x, sig (ε x) * d x))
    have e : ∀ y : ℝ, 40 / 81 * (y ^ 2 / A) - 4 / 81 * (y ^ 2 / A) ^ 2 - 19 / 81 = 40 / 81 / A * y ^ 2 - 4 / 81 / A ^ 2 * y ^ 4 - 19 / 81 := fun y => by field_simp
    have c : ∀ r : ℝ, ∑ _ε : T → Bool, r = N * r := fun r => by rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [e, sum_sub_distrib, c, ← mul_sum, m2]
    have a1 : 40 / 81 / A * (N * A) = 40 / 81 * N := by field_simp
    have a2 : 4 / 81 / A ^ 2 * (3 * N * A ^ 2) = 12 / 81 * N := by field_simp; ring
    have a3 := mul_le_mul_of_nonneg_left m4 (by positivity : 0 ≤ 4 / 81 / A ^ 2)
    rw [a1]; rw [a2] at a3; linarith

end signs

section swaps
variable {t : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

/-- `t` places, their partners, and the rest. -/
abbrev Spots (t : ℕ) (R : Type*) := (Fin t × Bool) ⊕ R

/-- Exchange the places with `ε i = true` with their partners. -/
def swapAll (ε : Fin t → Bool) : Spots t R → Spots t R
  | .inl (i, c) => .inl (i, xor c (ε i))
  | .inr y => .inr y

lemma swapAll_inv (ε : Fin t → Bool) : Function.Involutive (swapAll (R := R) ε) := fun y => by
  rcases y with ⟨i, c⟩ | y
  · simp [swapAll]
  · rfl

/-- The sum over the first `t` places. -/
def drawn (b : Spots t R → ℝ) (π : Equiv.Perm (Spots t R)) : ℝ := ∑ i, b (π (.inl (i, false)))

lemma drawn_swap (b : Spots t R → ℝ) (π : Equiv.Perm (Spots t R)) (ε : Fin t → Bool) :
    drawn b (π * (swapAll_inv ε).toPerm) = (∑ i, (b (π (.inl (i, false))) + b (π (.inl (i, true))))) / 2 + ∑ i, sig (ε i) * ((b (π (.inl (i, false))) - b (π (.inl (i, true)))) / 2) := by
  rw [sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  show b (π (.inl (i, xor false (ε i)))) = _
  cases ε i <;> simp [sig] <;> ring

/-- **A sum over random places is spread out.** -/
theorem drawn_spread (b : Spots t R → ℝ) (b0 : ∀ y, 0 ≤ b y) {u₀ : ℝ} (hu₀ : (t:ℝ) / 2 ≤ u₀) (zeros : (t:ℝ) + Fintype.card (Spots t R) / 8 ≤ (univ.filter fun y => b y = 0).card) :
    (Fintype.card (Equiv.Perm (Spots t R)) : ℝ) / 300 ≤ ∑ π : Equiv.Perm (Spots t R), if (t:ℝ) / 2048 ≤ (drawn b π - u₀) ^ 2 then (1:ℝ) else 0 := by
  classical
  rcases Nat.eq_zero_or_pos t with t0 | t0
  · subst t0
    have : ∀ π : Equiv.Perm (Spots 0 R), (if ((0:ℕ):ℝ) / 2048 ≤ (drawn b π - u₀) ^ 2 then (1:ℝ) else 0) = 1 := fun π => if_pos (by simpa using sq_nonneg _)
    simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (0:ℝ) ≤ Fintype.card (Equiv.Perm (Spots 0 R)) := by positivity
    linarith
  have tp : (0:ℝ) < t := by exact_mod_cast t0
  set W := Fintype.card (Spots t R) with hW
  let x := fun π : Equiv.Perm (Spots t R) => drawn b π
  let s2 := fun π : Equiv.Perm (Spots t R) => ∑ i, b (π (.inl (i, false))) ^ 2
  let q := fun π : Equiv.Perm (Spots t R) => ∑ i, b (π (.inl (i, false))) ^ 2 * (if b (π (.inl (i, true))) = 0 then (1:ℝ) else 0)
  have s2x : ∀ π, x π ^ 2 / t ≤ s2 π := fun π => by
    rw [div_le_iff₀ tp]
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin t))) (f := fun i => b (π (.inl (i, false))))
    rw [card_univ, Fintype.card_fin] at this; show (∑ i, b (π (.inl (i, false)))) ^ 2 ≤ _; linarith
  let big := fun π => (t:ℝ) / 4 ≤ x π
  have s2big : ∀ π, big π → (t:ℝ) / 16 ≤ s2 π := fun π h => by
    refine le_trans ?_ (s2x π)
    rw [le_div_iff₀ tp]; have : (t:ℝ) / 4 ≤ x π := h; nlinarith
  have q0 : ∀ π, 0 ≤ q π := fun π => sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
  have qs : ∀ π, q π ≤ s2 π := fun π => sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (by split_ifs <;> norm_num)
  -- the partners are random
  let g := fun π => if big π then 1 / s2 π else 0
  have g0 : ∀ π, 0 ≤ g π := fun π => by simp only [g]; split_ifs <;> [exact one_div_nonneg.2 (sum_nonneg fun _ _ => sq_nonneg _); exact le_rfl]
  let O : Finset (Spots t R) := univ.image fun i : Fin t => .inl (i, false)
  have Oc : O.card = t := by rw [card_image_of_injective _ fun a b h => by simpa using h, card_univ, Fintype.card_fin]
  have part : ∀ i : Fin t, 1 / 8 * ∑ π, g π * b (π (.inl (i, false))) ^ 2 ≤ ∑ π, g π * (b (π (.inl (i, false))) ^ 2 * if b (π (.inl (i, true))) = 0 then (1:ℝ) else 0) := fun i => by
    have move : ∀ y ∈ Oᶜ, ∑ π, g π * (b (π (.inl (i, false))) ^ 2 * if b (π (.inl (i, true))) = 0 then (1:ℝ) else 0) = ∑ π, g π * (b (π (.inl (i, false))) ^ 2 * if b (π y) = 0 then (1:ℝ) else 0) := fun y hy => by
      rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (.inl (i, true)) y))]
      refine sum_congr rfl fun π _ => ?_
      have fix : ∀ j : Fin t, (π * Equiv.swap (.inl (i, true)) y) (.inl (j, false)) = π (.inl (j, false)) := fun j => by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)]
        rintro rfl; exact (mem_compl.1 hy) (mem_image.2 ⟨j, mem_univ _, rfl⟩)
      have xe : x (π * Equiv.swap (.inl (i, true)) y) = x π := sum_congr rfl fun j _ => by rw [fix]
      have se : s2 (π * Equiv.swap (.inl (i, true)) y) = s2 π := sum_congr rfl fun j _ => by rw [fix]
      show g (π * Equiv.swap (.inl (i, true)) y) * (b ((π * Equiv.swap (.inl (i, true)) y) (.inl (i, false))) ^ 2 * if b ((π * Equiv.swap (.inl (i, true)) y) (.inl (i, true))) = 0 then (1:ℝ) else 0) = _
      rw [fix, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      simp only [g, big, xe, se]
    have cO : (Oᶜ.card : ℝ) ≤ W := by exact_mod_cast card_le_univ _
    have tot := sum_congr rfl move
    rw [sum_const, nsmul_eq_mul, sum_comm] at tot
    have low : (W:ℝ) / 8 * ∑ π, g π * b (π (.inl (i, false))) ^ 2 ≤ ∑ π, ∑ y ∈ Oᶜ, g π * (b (π (.inl (i, false))) ^ 2 * if b (π y) = 0 then (1:ℝ) else 0) := by
      rw [mul_sum]; refine sum_le_sum fun π _ => ?_
      have e : ∑ y ∈ Oᶜ, g π * (b (π (.inl (i, false))) ^ 2 * if b (π y) = 0 then (1:ℝ) else 0) = g π * b (π (.inl (i, false))) ^ 2 * ∑ y ∈ Oᶜ, if b (π y) = 0 then (1:ℝ) else 0 := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      have c1 : ∑ y : Spots t R, (if b (π y) = 0 then (1:ℝ) else 0) = (univ.filter fun y => b y = 0).card := by
        rw [Equiv.sum_comp π fun y => if b y = 0 then (1:ℝ) else 0, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have c2 : ∑ y ∈ O, (if b (π y) = 0 then (1:ℝ) else 0) ≤ t := by
        calc _ ≤ ∑ _y ∈ O, (1:ℝ) := sum_le_sum fun y _ => by split_ifs <;> norm_num
          _ = _ := by rw [sum_const, Oc, nsmul_eq_mul, mul_one]
      have c3 := sum_add_sum_compl O fun y => if b (π y) = 0 then (1:ℝ) else 0
      rw [e, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (g0 π) (sq_nonneg _))
    rw [← tot] at low
    have X0 : 0 ≤ ∑ π, g π * (b (π (.inl (i, false))) ^ 2 * if b (π (.inl (i, true))) = 0 then (1:ℝ) else 0) := sum_nonneg fun π _ => mul_nonneg (g0 π) (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))
    have W0 : (0:ℝ) < W := by
      have : Nonempty (Spots t R) := ⟨.inl (i, true)⟩
      exact_mod_cast Fintype.card_pos
    have := low.trans (mul_le_mul_of_nonneg_right cO X0)
    refine le_of_mul_le_mul_left ?_ W0
    linarith
  -- counting
  let Nb : ℝ := ∑ π, if big π then (1:ℝ) else 0
  have r1 : 1 / 8 * Nb ≤ ∑ π, g π * q π := by
    have a := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin t))) => part i
    have a1 : ∑ i, ∑ π, g π * b (π (.inl (i, false))) ^ 2 = ∑ π, g π * s2 π := by rw [sum_comm]; exact sum_congr rfl fun π _ => (mul_sum _ _ _).symm
    have a2 : ∑ i, ∑ π, g π * (b (π (.inl (i, false))) ^ 2 * if b (π (.inl (i, true))) = 0 then (1:ℝ) else 0) = ∑ π, g π * q π := by rw [sum_comm]; exact sum_congr rfl fun π _ => (mul_sum _ _ _).symm
    rw [← mul_sum, a1, a2] at a
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => ?_) (by norm_num)) a
    show (if big π then (1:ℝ) else 0) ≤ g π * s2 π
    simp only [g]; split_ifs with h
    · have : 0 < s2 π := lt_of_lt_of_le (by positivity) (s2big π h)
      rw [one_div_mul_cancel this.ne']
    · simp
  let good := fun π => big π ∧ (t:ℝ) / 256 ≤ q π
  let Ng : ℝ := ∑ π, if good π then (1:ℝ) else 0
  have r2 : 1 / 16 * Nb ≤ Ng := by
    have : ∑ π, g π * q π ≤ ∑ π, ((if good π then (1:ℝ) else 0) + 1 / 16 * if big π then (1:ℝ) else 0) := sum_le_sum fun π _ => by
      simp only [g, good]
      by_cases h : big π
      · have s0 := s2big π h
        have sp : 0 < s2 π := lt_of_lt_of_le (by positivity) s0
        by_cases h' : (t:ℝ) / 256 ≤ q π
        · simp only [h, h', and_self, if_true]
          rw [one_div, inv_mul_eq_div]
          have := (div_le_one sp).2 (qs π); linarith
        · simp only [h, h', and_false, if_true, if_false]
          rw [one_div, inv_mul_eq_div, zero_add, div_le_iff₀ sp]; push Not at h'; linarith
      · simp [h]
    rw [sum_add_distrib, ← mul_sum] at this
    show 1 / 16 * Nb ≤ Ng
    have : ∑ π, g π * q π ≤ Ng + 1 / 16 * Nb := this
    linarith
  -- exchange with the partners
  let far := fun y : ℝ => if (t:ℝ) / 2048 ≤ (y - u₀) ^ 2 then (1:ℝ) else 0
  have far0 : ∀ y, 0 ≤ far y := fun y => by simp only [far]; split_ifs <;> norm_num
  let P : ℝ := ∑ π, far (x π)
  set M : ℝ := (Fintype.card (Fin t → Bool) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have each : ∀ π, good π → M / 18 ≤ ∑ ε : Fin t → Bool, far (x (π * (swapAll_inv ε).toPerm)) := fun π h => by
    let d : Fin t → ℝ := fun i => (b (π (.inl (i, false))) - b (π (.inl (i, true)))) / 2
    set u := (∑ i, (b (π (.inl (i, false))) + b (π (.inl (i, true))))) / 2 with hu
    have dq : (t:ℝ) / 1024 ≤ ∑ i, d i ^ 2 := by
      have : q π / 4 ≤ ∑ i, d i ^ 2 := by
        rw [sum_div]; refine sum_le_sum fun i _ => ?_
        simp only [d]; split_ifs with z
        · rw [z]; exact le_of_eq (by ring)
        · have := sq_nonneg ((b (π (.inl (i, false))) - b (π (.inl (i, true)))) / 2); linarith
      linarith [h.2]
    have L := signed_large d
    let w := fun ε : Fin t → Bool => ∑ i, sig (ε i) * d i
    have e1 : ∀ ε, x (π * (swapAll_inv ε).toPerm) = u + w ε := fun ε => drawn_swap b π ε
    let neg : (Fin t → Bool) → (Fin t → Bool) := fun ε i => !ε i
    have ni : Function.Involutive neg := fun ε => by funext i; simp [neg]
    have wn : ∀ ε, w (neg ε) = -w ε := fun ε => by simp only [w, neg, sig_not, neg_mul, sum_neg_distrib]
    have sym : ∑ ε, far (u + w ε) = ∑ ε, (far (u + w ε) + far (u - w ε)) / 2 := by
      have : ∑ ε, far (u - w ε) = ∑ ε, far (u + w ε) := by
        rw [← Equiv.sum_comp ni.toPerm fun ε => far (u + w ε)]
        exact sum_congr rfl fun ε _ => by show far (u - w ε) = far (u + w (neg ε)); rw [wn, sub_eq_add_neg]
      rw [← sum_div, sum_add_distrib, this]; ring
    simp only [e1]; rw [sym]
    have : ∑ ε, (if (∑ i, d i ^ 2) / 2 ≤ w ε ^ 2 then (1:ℝ) else 0) / 2 ≤ ∑ ε, (far (u + w ε) + far (u - w ε)) / 2 := sum_le_sum fun ε _ => by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      split_ifs with z
      · have w2 : (t:ℝ) / 2048 ≤ w ε ^ 2 := by linarith
        rcases le_total 0 ((u - u₀) * w ε) with c | c
        · have : far (u + w ε) = 1 := if_pos (by nlinarith [sq_nonneg (u - u₀)])
          linarith [far0 (u - w ε)]
        · have : far (u - w ε) = 1 := if_pos (by nlinarith [sq_nonneg (u - u₀)])
          linarith [far0 (u + w ε)]
      · linarith [far0 (u + w ε), far0 (u - w ε)]
    rw [← sum_div] at this
    linarith
  have r3 : 1 / 18 * Ng ≤ P := by
    have a : ∑ ε : Fin t → Bool, ∑ π, far (x (π * (swapAll_inv ε).toPerm)) = M * P := by
      have : ∀ ε : Fin t → Bool, ∑ π, far (x (π * (swapAll_inv ε).toPerm)) = P := fun ε => Equiv.sum_comp (Equiv.mulRight (swapAll_inv ε).toPerm) fun π => far (x π)
      simp only [this, sum_const, card_univ, nsmul_eq_mul]; rfl
    rw [sum_comm] at a
    have b1 : ∑ π, M / 18 * (if good π then (1:ℝ) else 0) ≤ M * P := by
      rw [← a]; refine sum_le_sum fun π _ => ?_
      split_ifs with h
      · rw [mul_one]; exact each π h
      · rw [mul_zero]; exact sum_nonneg fun ε _ => far0 _
    rw [← mul_sum] at b1
    have b2 : M / 18 * Ng ≤ M * P := b1
    exact le_of_mul_le_mul_left (by linarith) M0
  have r4 : (Fintype.card (Equiv.Perm (Spots t R)) : ℝ) - Nb ≤ P := by
    have : (Fintype.card (Equiv.Perm (Spots t R)) : ℝ) = ∑ _π : Equiv.Perm (Spots t R), (1:ℝ) := by simp
    rw [this, ← sum_sub_distrib]
    refine sum_le_sum fun π _ => ?_
    split_ifs with h
    · rw [sub_self]; exact far0 _
    · have t1 : (1:ℝ) ≤ t := by exact_mod_cast t0
      have h' : x π < t / 4 := not_le.1 h
      have : far (x π) = 1 := if_pos (by nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ) ≤ t / 4) (by linarith : (t:ℝ) / 4 ≤ u₀ - x π)])
      rw [this, sub_zero]
  have P0 : 0 ≤ P := sum_nonneg fun π _ => far0 _
  show _ ≤ P
  linarith

end swaps
/-- The same for any `t` places. -/
theorem drawn_spread_on {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ} (T : Finset P) (hT : T.card = t) (h2 : 2 * t ≤ Fintype.card P) (b : P → ℝ) (b0 : ∀ y, 0 ≤ b y) {u₀ : ℝ} (hu₀ : (t:ℝ) / 2 ≤ u₀)
    (zeros : (t:ℝ) + Fintype.card P / 8 ≤ (univ.filter fun y => b y = 0).card) :
    (Fintype.card (Equiv.Perm P) : ℝ) / 300 ≤ ∑ π : Equiv.Perm P, if (t:ℝ) / 2048 ≤ (∑ p ∈ T, b (π p) - u₀) ^ 2 then (1:ℝ) else 0 := by
  classical
  let e1 : Fin t ≃ {p // p ∈ T} := (T.equivFinOfCardEq hT).symm
  have c2 : Fintype.card {p // p ∉ T} = Fintype.card (Fin t ⊕ Fin (Fintype.card P - 2 * t)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hT]; omega
  let e2 : Fin t ⊕ Fin (Fintype.card P - 2 * t) ≃ {p // p ∉ T} := (Fintype.equivOfCardEq c2).symm
  let e : Spots t (Fin (Fintype.card P - 2 * t)) ≃ P :=
    (((Equiv.prodComm (Fin t) Bool).trans (Equiv.boolProdEquivSum (Fin t))).sumCongr (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans ((e1.sumCongr e2).trans (Equiv.sumCompl fun p => p ∈ T)))
  have ee : ∀ i, e (.inl (i, false)) = (e1 i).1 := fun i => rfl
  have key := drawn_spread (b ∘ e) (fun y => b0 _) hu₀ (by
    rw [Fintype.card_congr e]
    refine zeros.trans (le_of_eq ?_)
    congr 1
    refine (card_bij (fun y _ => e y) (fun y hy => by simpa using hy) (fun _ _ _ _ h => e.injective h) fun p hp => ⟨e.symm p, by simpa using hp, by simp⟩).symm)
  rw [Fintype.card_congr (Equiv.permCongr e)] at key
  refine key.trans (le_of_eq ?_)
  rw [← Equiv.sum_comp (Equiv.permCongr e)]
  refine sum_congr rfl fun π _ => ?_
  have : drawn (b ∘ e) π = ∑ p ∈ T, b ((Equiv.permCongr e) π p) := by
    rw [← sum_coe_sort T, ← Equiv.sum_comp e1]
    refine sum_congr rfl fun i _ => ?_
    rw [Equiv.permCongr_apply, ← ee, Equiv.symm_apply_apply]; rfl
  rw [this]

end BlendAudit
