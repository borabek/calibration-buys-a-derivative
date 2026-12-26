import BlendAudit.SwapSums

/-!
# Orders chosen one block after another

A visit puts the groups in an order. Cut the first quarter of the places into blocks and look at the sums over windows, minus what the later places give on average.
On a random block these sums are of their typical size with fixed probability, and for vectors of signs they are not larger, also in exponential mean.
So the blocks can be chosen one after another such that a weighted sum of exponentials over many vectors never grows. That gives both statements for all these vectors at once.
-/

open Finset

namespace BlendAudit

variable {n : ℕ}

/-! ### Permuting the later places -/

/-- Permute the places from `s` on. -/
def later (s : ℕ) (π : Equiv.Perm {p : Fin n // s ≤ p.val}) : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype π

lemma later_before {s : ℕ} (π : Equiv.Perm {p : Fin n // s ≤ p.val}) {p : Fin n} (h : p.val < s) : later s π p = p :=
  Equiv.Perm.ofSubtype_apply_of_not_mem π (by omega)

lemma later_after {s : ℕ} (π : Equiv.Perm {p : Fin n // s ≤ p.val}) (p : {p : Fin n // s ≤ p.val}) : later s π p.1 = (π p).1 := Equiv.Perm.ofSubtype_apply_coe π p

/-- A permutation of still later places is one of the later places. -/
lemma later_later {s a : ℕ} (h : s ≤ a) (π : Equiv.Perm {p : Fin n // a ≤ p.val}) : ∃ τ : Equiv.Perm {p : Fin n // s ≤ p.val}, later a π = later s τ := by
  have stay : ∀ p : Fin n, s ≤ p.val ↔ s ≤ (later a π p).val := fun p => by
    by_cases c : a ≤ p.val
    · rw [later_after π ⟨p, c⟩]; have := (π ⟨p, c⟩).2; constructor <;> intro <;> omega
    · rw [later_before π (by omega)]
  refine ⟨(later a π).subtypePerm fun p => (stay p).symm, ?_⟩
  refine (Equiv.Perm.ofSubtype_subtypePerm (fun p => (stay p).symm) fun p hp => ?_).symm
  by_contra c; exact hp (later_before π (by omega))

/-- What holds on average over the permutations from `a` on holds on average over those from `s ≤ a` on. -/
lemma mean_later {s a : ℕ} (h : s ≤ a) (F : Equiv.Perm (Fin n) → ℝ) {c : ℝ}
    (H : ∀ σ, ∑ π : Equiv.Perm {p : Fin n // a ≤ p.val}, F (σ * later a π) ≤ Fintype.card (Equiv.Perm {p : Fin n // a ≤ p.val}) * c) (σ : Equiv.Perm (Fin n)) :
    ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, F (σ * later s π) ≤ Fintype.card (Equiv.Perm {p : Fin n // s ≤ p.val}) * c := by
  have A0 : (0:ℝ) < Fintype.card (Equiv.Perm {p : Fin n // a ≤ p.val}) := by exact_mod_cast Fintype.card_pos
  have e : ∀ π' : Equiv.Perm {p : Fin n // a ≤ p.val}, ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, F (σ * later s π * later a π') = ∑ π : Equiv.Perm {p : Fin n // s ≤ p.val}, F (σ * later s π) := fun π' => by
    obtain ⟨τ, hτ⟩ := later_later h π'
    rw [← Equiv.sum_comp (Equiv.mulRight τ) fun π => F (σ * later s π)]
    refine sum_congr rfl fun π _ => ?_
    have : later s (π * τ) = later s π * later s τ := map_mul _ _ _
    show _ = F (σ * later s (π * τ))
    rw [this, hτ, mul_assoc]
  have t := sum_le_sum fun π (_ : π ∈ (univ : Finset (Equiv.Perm {p : Fin n // s ≤ p.val}))) => H (σ * later s π)
  rw [sum_comm, sum_congr rfl fun π' _ => e π', sum_const, card_univ, nsmul_eq_mul, sum_const, card_univ, nsmul_eq_mul] at t
  refine le_of_mul_le_mul_left (t.trans (le_of_eq ?_)) A0
  ring

lemma card_later {s : ℕ} (hs : s ≤ n) : Fintype.card {p : Fin n // s ≤ p.val} = n - s := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun p : Fin n => s ≤ p.val) = (univ.filter fun p : Fin n => p.val < s)ᶜ := by ext p; simp
  rw [this, card_compl, Fintype.card_fin, Fin.card_filter_val_lt]; omega

/-! ### The choice -/

/-- **Choice of one order.** The terms `f z l` depend on the places before `s (l + 1)` only, and their exponentials have mean at most one over the places from `s l` on. -/
lemma order_choice {Z : Type*} [Fintype Z] (f : Z → ℕ → Equiv.Perm (Fin n) → ℝ) (s : ℕ → ℕ) (mono : Monotone s)
    (past : ∀ z l σ τ, (∀ p : Fin n, p.val < s (l + 1) → σ p = τ p) → f z l σ = f z l τ) (q : ℕ)
    (mean : ∀ z, ∀ l < q, ∀ σ, ∑ π : Equiv.Perm {p : Fin n // s l ≤ p.val}, Real.exp (f z l (σ * later (s l) π)) ≤ Fintype.card (Equiv.Perm {p : Fin n // s l ≤ p.val}))
    (w : Z → ℝ) (w0 : ∀ z, 0 ≤ w z) : ∃ σ, ∑ z, w z * Real.exp (∑ l ∈ range q, f z l σ) ≤ ∑ z, w z := by
  induction q with
  | zero => exact ⟨1, by simp⟩
  | succ q ih =>
    obtain ⟨σ, hσ⟩ := ih fun z l hl => mean z l (by omega)
    let P := Equiv.Perm {p : Fin n // s q ≤ p.val}
    have old : ∀ z (π : P), ∑ l ∈ range q, f z l (σ * later (s q) π) = ∑ l ∈ range q, f z l σ := fun z π => sum_congr rfl fun l hl => past z l _ _ fun p hp => by
      have := mono (show l + 1 ≤ q by have := mem_range.1 hl; omega)
      rw [Equiv.Perm.mul_apply, later_before π (by omega)]
    have tot : ∑ π : P, ∑ z, w z * Real.exp (∑ l ∈ range (q + 1), f z l (σ * later (s q) π)) ≤ ∑ _π : P, ∑ z, w z := by
      rw [sum_comm, sum_const, card_univ, nsmul_eq_mul]
      calc _ = ∑ z, w z * Real.exp (∑ l ∈ range q, f z l σ) * ∑ π : P, Real.exp (f z q (σ * later (s q) π)) := sum_congr rfl fun z _ => by
            rw [mul_sum]; exact sum_congr rfl fun π _ => by rw [sum_range_succ, old, Real.exp_add, mul_assoc]
        _ ≤ ∑ z, w z * Real.exp (∑ l ∈ range q, f z l σ) * Fintype.card P := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mean z q (by omega) σ) (mul_nonneg (w0 z) (Real.exp_pos _).le)
        _ ≤ _ := by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _)
    obtain ⟨π, -, hπ⟩ := exists_le_of_sum_le (univ_nonempty (α := P)) tot
    exact ⟨_, hπ⟩

/-- **Choice of all orders.** -/
theorem orders_choice {Z J : Type*} [Fintype Z] [Fintype J] [DecidableEq J] (f : J → Z → ℕ → Equiv.Perm (Fin n) → ℝ) (s : J → ℕ → ℕ) (mono : ∀ j, Monotone (s j))
    (past : ∀ j z l σ τ, (∀ p : Fin n, p.val < s j (l + 1) → σ p = τ p) → f j z l σ = f j z l τ) (q : J → ℕ)
    (mean : ∀ j z, ∀ l < q j, ∀ σ, ∑ π : Equiv.Perm {p : Fin n // s j l ≤ p.val}, Real.exp (f j z l (σ * later (s j l) π)) ≤ Fintype.card (Equiv.Perm {p : Fin n // s j l ≤ p.val}))
    (w : Z → ℝ) (w0 : ∀ z, 0 ≤ w z) : ∃ σ : J → Equiv.Perm (Fin n), ∑ z, w z * Real.exp (∑ j, ∑ l ∈ range (q j), f j z l (σ j)) ≤ ∑ z, w z := by
  suffices S : ∀ t : Finset J, ∃ σ : J → Equiv.Perm (Fin n), ∑ z, w z * Real.exp (∑ j ∈ t, ∑ l ∈ range (q j), f j z l (σ j)) ≤ ∑ z, w z from S univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | insert a t ha ih =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨τ, hτ⟩ := order_choice (f a) (s a) (mono a) (past a) (q a) (mean a) (fun z => w z * Real.exp (∑ j ∈ t, ∑ l ∈ range (q j), f j z l (σ j))) fun z => mul_nonneg (w0 z) (Real.exp_pos _).le
    refine ⟨Function.update σ a τ, le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (hτ.trans hσ)⟩
    rw [sum_insert ha, Function.update_self, add_comm, Real.exp_add, mul_assoc]
    congr 3
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; exact ha hj)]

/-! ### Products over random places -/

/-- **Drawing without replacement makes products smaller.** -/
lemma product_mean {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] (y : P → ℝ) (y0 : ∀ p, 0 ≤ y p) (T : Finset P) :
    ∑ π : Equiv.Perm P, ∏ p ∈ T, y (π p) ≤ Fintype.card (Equiv.Perm P) * ((∑ p, y p) / Fintype.card P) ^ T.card := by
  have N0 : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have Y0 : 0 ≤ ∑ p, y p := sum_nonneg fun p _ => y0 p
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    set X := ∑ π : Equiv.Perm P, ∏ p ∈ insert a T, y (π p) with hX
    set Z := ∑ π : Equiv.Perm P, ∏ p ∈ T, y (π p) with hZ
    -- another place in the role of `a`
    have move : ∀ b, b ∉ T → ∑ π : Equiv.Perm P, (∏ p ∈ T, y (π p)) * y (π b) = X := fun b hb => by
      rw [hX, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b))]
      refine sum_congr rfl fun π _ => ?_
      have fix : ∏ p ∈ T, y ((π * Equiv.swap a b) p) = ∏ p ∈ T, y (π p) := prod_congr rfl fun p hp => by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ha hp) (by rintro rfl; exact hb hp)]
      show (∏ p ∈ T, y ((π * Equiv.swap a b) p)) * y ((π * Equiv.swap a b) b) = _
      rw [fix, Equiv.Perm.mul_apply, Equiv.swap_apply_right, prod_insert ha, mul_comm]
    have inside : ∀ b ∈ T, X ≤ ∑ π : Equiv.Perm P, (∏ p ∈ T, y (π p)) * y (π b) := fun b hb => by
      let g := fun π : Equiv.Perm P => ∏ p ∈ T.erase b, y (π p)
      have g0 : ∀ π, 0 ≤ g π := fun π => prod_nonneg fun p _ => y0 _
      have e1 : ∀ π : Equiv.Perm P, (∏ p ∈ T, y (π p)) * y (π b) = g π * y (π b) ^ 2 := fun π => by
        rw [← mul_prod_erase T _ hb]; ring
      have e2 : ∀ π : Equiv.Perm P, ∏ p ∈ insert a T, y (π p) = g π * (y (π b) * y (π a)) := fun π => by
        rw [prod_insert ha, ← mul_prod_erase T _ hb]; ring
      have sw : ∑ π, g π * y (π a) ^ 2 = ∑ π, g π * y (π b) ^ 2 := by
        rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b))]
        refine sum_congr rfl fun π _ => ?_
        have : g (π * Equiv.swap a b) = g π := prod_congr rfl fun p hp => by
          have h1 := (mem_erase.1 hp).1
          have h2 : p ≠ a := fun h => ha (h ▸ (mem_erase.1 hp).2)
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h1]
        show g (π * Equiv.swap a b) * y ((π * Equiv.swap a b) a) ^ 2 = _
        rw [this, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have sq : 0 ≤ ∑ π, g π * (y (π a) - y (π b)) ^ 2 := sum_nonneg fun π _ => mul_nonneg (g0 π) (sq_nonneg _)
      have ex : ∑ π, g π * (y (π a) - y (π b)) ^ 2 = ∑ π, g π * y (π a) ^ 2 + ∑ π, g π * y (π b) ^ 2 - 2 * ∑ π, g π * (y (π b) * y (π a)) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun π _ => by ring
      rw [hX]; simp only [e1, e2]; linarith
    have all : ∑ b, ∑ π : Equiv.Perm P, (∏ p ∈ T, y (π p)) * y (π b) = Z * ∑ p, y p := by
      rw [sum_comm, hZ, sum_mul]
      refine sum_congr rfl fun π _ => ?_
      rw [← mul_sum, Equiv.sum_comp π y]
    have low : (Fintype.card P : ℝ) * X ≤ Z * ∑ p, y p := by
      rw [← all, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_le_sum fun b _ => ?_
      by_cases h : b ∈ T
      · exact inside b h
      · exact (move b h).ge
    have : X ≤ Z * ((∑ p, y p) / Fintype.card P) := by rw [← mul_div_assoc, le_div_iff₀ N0]; linarith
    refine this.trans ?_
    rw [card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

/-- **Sums over random places have the exponential moments of independent draws.** -/
lemma exp_mean {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] (x : P → ℝ) (hx : ∑ p, x p = 0) {c : ℝ} (hc : ∀ p, |x p| ≤ c) (T : Finset P) (μ : ℝ) :
    ∑ π : Equiv.Perm P, Real.exp (μ * ∑ p ∈ T, x (π p)) ≤ Fintype.card (Equiv.Perm P) * Real.exp (T.card * (μ ^ 2 * c ^ 2)) := by
  have N0 : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have one : ∀ u : ℝ, Real.exp u ≤ u + Real.exp (u ^ 2) := fun u => by
    have a := Real.add_one_le_exp (u ^ 2)
    rcases le_total u (-1) with h | h
    · have : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    rcases le_total u 1 with h' | h'
    · have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h, h'⟩))).2
      linarith
    · have : Real.exp u ≤ Real.exp (u ^ 2) := Real.exp_le_exp.2 (by nlinarith)
      linarith
  have m : (∑ p, Real.exp (μ * x p)) / Fintype.card P ≤ Real.exp (μ ^ 2 * c ^ 2) := by
    rw [div_le_iff₀ N0]
    calc _ ≤ ∑ p, (μ * x p + Real.exp (μ ^ 2 * c ^ 2)) := sum_le_sum fun p _ => (one _).trans (add_le_add_right (Real.exp_le_exp.2 (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_le.1 (hc p)]) (abs_le.1 (hc p)).2) (sq_nonneg _))) _)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hx, sum_const, card_univ, nsmul_eq_mul]; ring
  have := product_mean (fun p => Real.exp (μ * x p)) (fun p => (Real.exp_pos _).le) T
  calc _ = ∑ π : Equiv.Perm P, ∏ p ∈ T, Real.exp (μ * x (π p)) := sum_congr rfl fun π _ => by rw [mul_sum, Real.exp_sum]
    _ ≤ _ := this
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) N0.le) m _) (Nat.cast_nonneg _)

end BlendAudit
