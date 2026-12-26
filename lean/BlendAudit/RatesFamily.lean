import BlendAudit.RatesOrders

/-!
# Sets of groups at different scales

There are `a` sizes. The groups of size `i` are `u i` sets of `q i` groups. At every visit one set of each size is in the zone of its size, in one of its orders, and all other groups wait at one point.
The form of the visits is a sum over the sizes, and each size bounds the weights of its own groups.
-/

open Finset

namespace BlendAudit

/-- The data of the family: sizes `q`, numbers of sets `u`, numbers of turns `T`, seats `f` and half-widths `W` of the zones. -/
structure Scheme (a : ℕ) (l : ℝ) where
  q : Fin a → ℕ
  u : Fin a → ℕ
  T : Fin a → ℕ
  f : ∀ i, ℕ → Fin (q i) → ℕ
  W : Fin a → ℝ
  q0 : ∀ i, 0 < q i
  u0 : ∀ i, 0 < u i
  T0 : ∀ i, 0 < T i
  hf : ∀ i c x, f i c x < q i
  l0 : 0 < l
  lW : ∀ i, l ≤ W i
  W1 : ∀ i, 4 * W i ≤ 1
  half : ∀ i j, i < j → 2 * W j ≤ W i

namespace Scheme
variable {a : ℕ} {l : ℝ} (D : Scheme a l)

/-- The groups: a size, a set of this size, and a place in the set. -/
abbrev G : Type := Σ i : Fin a, Fin (D.u i) × Fin (D.q i)

/-- Is the set of this group on turn at visit `j`? -/
def act (j : ℕ) (g : D.G) : Prop := j % D.u g.1 = g.2.1.val

instance (j : ℕ) (g : D.G) : Decidable (D.act j g) := inferInstanceAs (Decidable (_ = _))

/-- The seat of a group at visit `j`. -/
def seat (j : ℕ) (g : D.G) : ℕ := D.f g.1 (j / D.u g.1 % D.T g.1) g.2.2

lemma W0 (i : Fin a) : 0 < D.W i := D.l0.trans_le (D.lW i)

lemma W_inj {i j : Fin a} (h : D.W i = D.W j) : i = j := by
  have := D.W0 i; have := D.W0 j
  rcases lt_trichotomy i j with c | c | c
  · have := D.half i j c; linarith
  · exact c
  · have := D.half j i c; linarith

/-- The layout at visit `j`. -/
noncomputable def layout (j : ℕ) : Layout D.G l where
  c g := if D.act j g then 3 * D.W g.1 else l
  H g := if D.act j g then D.W g.1 else 0
  y g := if D.act j g then D.W g.1 / D.q g.1 * (D.seat j g + 1) else 0
  y0 g := by have := D.W0 g.1; split_ifs <;> positivity
  yH g := by
    split_ifs
    · have q : (0:ℝ) < D.q g.1 := by exact_mod_cast D.q0 g.1
      have s : (D.seat j g : ℝ) + 1 ≤ D.q g.1 := by exact_mod_cast D.hf g.1 _ g.2.2
      rw [div_mul_eq_mul_div, div_le_iff₀ q]
      exact mul_le_mul_of_nonneg_left s (D.W0 g.1).le
    · exact le_rfl
  low g := by have := D.W0 g.1; have := D.l0; split_ifs <;> linarith
  high g := by have := D.W1 g.1; have := D.lW g.1; have := D.W0 g.1; split_ifs <;> linarith
  side g := by
    have := D.lW g.1
    split_ifs
    · right; linarith
    · left; linarith
  same g h := by
    have := D.lW g.1; have := D.lW h.1; have := D.l0
    split_ifs <;> intro e <;> linarith
  apart g h := by
    have a1 := D.lW g.1; have a2 := D.lW h.1; have a3 := D.l0
    split_ifs with c d d
    · intro ne
      have ne : g.1 ≠ h.1 := fun e => ne (by rw [e])
      rcases lt_or_gt_of_ne ne with c | c
      · have := D.half _ _ c; have := D.W0 h.1
        exact le_trans (by linarith) (le_abs_self _)
      · have := D.half _ _ c; have := D.W0 g.1
        exact le_trans (by linarith) (neg_le_abs _)
    · intro _; exact le_trans (by linarith) (le_abs_self _)
    · intro _; exact le_trans (by linarith) (neg_le_abs _)
    · intro ne; exact absurd rfl ne

/-- Is the group in the zone of size `i`, at seat `r` or later? -/
noncomputable def late (j : ℕ) (i : Fin a) (r : ℕ) (g : D.G) : ℝ := if g.1 = i ∧ D.act j g ∧ r ≤ D.seat j g then 1 else 0

lemma kernel_eq (j : ℕ) (g h : D.G) : (D.layout j).kernel g h = ∑ i, ∑ r ∈ range (D.q i), D.W i / D.q i * (D.late j i r g * D.late j i r h) := by
  have a1 := D.lW g.1; have a2 := D.lW h.1; have a3 := D.l0
  have y0 := fun g => (D.layout j).y0 g
  have zero : ∀ g h : D.G, ¬ D.act j g → ∑ i, ∑ r ∈ range (D.q i), D.W i / D.q i * (D.late j i r g * D.late j i r h) = 0 := fun g h n =>
    sum_eq_zero fun i _ => sum_eq_zero fun r _ => by simp [late, n]
  unfold Layout.kernel
  by_cases c : D.act j g
  · by_cases d : D.act j h
    · by_cases e : g.1 = h.1
      · have cc : (D.layout j).c g = (D.layout j).c h := by simp only [layout, c, d, if_true, e]
        rw [if_pos cc, sum_eq_single g.1 (fun i _ hi => sum_eq_zero fun r _ => by simp [late, hi.symm]) (by simp)]
        have t : ∀ r, D.W g.1 / D.q g.1 * (D.late j g.1 r g * D.late j g.1 r h) = D.W g.1 / D.q g.1 * ((if r ≤ D.seat j g then (1:ℝ) else 0) * (if r ≤ D.seat j h then 1 else 0)) := fun r => by
          simp only [late, c, d, e, true_and]
        rw [sum_congr rfl fun r _ => t r, ← mul_sum, seats_min (show D.seat j g < D.q g.1 from D.hf g.1 _ g.2.2) (D.seat j h)]
        have p : 0 ≤ D.W g.1 / D.q g.1 := div_nonneg (D.W0 g.1).le (Nat.cast_nonneg _)
        rw [mul_min_of_nonneg _ _ p]
        simp only [layout, c, d, if_true, e]
      · have cc : (D.layout j).c g ≠ (D.layout j).c h := by
          simp only [layout, c, d, if_true]; exact fun q => e (D.W_inj (by linarith))
        rw [if_neg cc]
        refine (sum_eq_zero fun i _ => sum_eq_zero fun r _ => ?_).symm
        by_cases x : g.1 = i
        · have : h.1 ≠ i := fun y => e (x.trans y.symm)
          simp [late, this]
        · simp [late, x]
    · have cc : (D.layout j).c g ≠ (D.layout j).c h := by
        simp only [layout, c, d, if_true, if_false]; intro q; linarith
      rw [if_neg cc, sum_congr rfl fun i _ => sum_congr rfl fun r _ => by rw [mul_comm (D.late j i r g)], zero h g d]
  · rw [zero g h c]
    have : (D.layout j).y g = 0 := by simp only [layout, c, if_false]
    split_ifs
    · rw [this, min_eq_left (y0 h)]
    · rfl

/-- The form is a sum of squares. -/
lemma form_eq (j : ℕ) (z : D.G → ℝ) : formOf (D.layout j).kernel z z = ∑ i, D.W i / D.q i * ∑ r ∈ range (D.q i), (∑ g, z g * D.late j i r g) ^ 2 := by
  have e : ∀ i r, (∑ g, z g * D.late j i r g) ^ 2 = ∑ g, ∑ h, z g * z h * (D.late j i r g * D.late j i r h) := fun i r => by
    rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  simp only [formOf, kernel_eq, e, mul_sum]
  rw [sum_congr rfl fun g _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun g _ => sum_comm, sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring

/-- The weights of set `s` of size `i`. -/
noncomputable def part (z : D.G → ℝ) (i : Fin a) (s : ℕ) (x : Fin (D.q i)) : ℝ := if h : s < D.u i then z ⟨i, ⟨s, h⟩, x⟩ else 0

lemma late_sum (j : ℕ) (z : D.G → ℝ) (i : Fin a) (r : ℕ) :
    ∑ g, z g * D.late j i r g = ∑ x, if r ≤ D.f i (j / D.u i % D.T i) x then D.part z i (j % D.u i) x else 0 := by
  have hs := Nat.mod_lt j (D.u0 i)
  rw [Fintype.sum_sigma, sum_eq_single i (fun i' _ hi => sum_eq_zero fun p _ => by simp [late, hi]) (by simp), Fintype.sum_prod_type,
    sum_eq_single ⟨j % D.u i, hs⟩ (fun s _ hs' => sum_eq_zero fun x _ => by
      have : ¬ j % D.u i = s.val := fun e => hs' (Fin.ext e.symm)
      simp [late, act, this]) (by simp)]
  refine sum_congr rfl fun x _ => ?_
  simp [late, act, seat, part, hs]

lemma part_sum (z : D.G → ℝ) : ∑ g, z g ^ 2 = ∑ i, ∑ s ∈ range (D.u i), ∑ x, D.part z i s x ^ 2 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun s => ∑ x, D.part z i s x ^ 2) (D.u i)]
  exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [part, s.2]

/-- **All sizes count.** If the turns of each size leave no weights balanced, the forms of all visits together bound all weights. -/
lemma form_low {J : ℕ} {β : Fin a → ℝ} (turns : ∀ i, ∀ z : Fin (D.q i) → ℝ, β i * ∑ x, z x ^ 2 ≤ ∑ c ∈ range (D.T i), ∑ r ∈ range (D.q i), (∑ x, if r ≤ D.f i c x then z x else 0) ^ 2)
    (hJ : ∀ i, D.u i * D.T i ≤ J) {κ : ℝ} (hκ : ∀ i, κ ≤ D.W i / D.q i * (1 / (2 * (D.u i * D.T i : ℕ)) * β i)) (z : D.G → ℝ) :
    κ * J * ∑ g, z g ^ 2 ≤ ∑ j : Fin J, formOf (D.layout j).kernel z z := by
  simp only [form_eq, late_sum]
  rw [sum_comm, part_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  have w0 : 0 ≤ D.W i / D.q i := div_nonneg (D.W0 i).le (Nat.cast_nonneg _)
  have dl := deal (J := J) (D.u0 i) (D.T0 i) (hJ i) (fun s c => ∑ r ∈ range (D.q i), (∑ x, if r ≤ D.f i c x then D.part z i s x else 0) ^ 2) fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have lo : β i * ∑ s ∈ range (D.u i), ∑ x, D.part z i s x ^ 2 ≤ ∑ s ∈ range (D.u i), ∑ c ∈ range (D.T i), ∑ r ∈ range (D.q i), (∑ x, if r ≤ D.f i c x then D.part z i s x else 0) ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun s _ => turns i _
  have S0 : 0 ≤ ∑ s ∈ range (D.u i), ∑ x, D.part z i s x ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left dl w0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo (by positivity)) w0)
  have := mul_le_mul_of_nonneg_right (hκ i) (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) S0)
  calc _ = κ * (J * ∑ s ∈ range (D.u i), ∑ x, D.part z i s x ^ 2) := by ring
    _ ≤ _ := this
    _ = _ := by ring

lemma psd (j : ℕ) (z : D.G → ℝ) : 0 ≤ formOf (D.layout j).kernel z z := by
  rw [form_eq]
  exact sum_nonneg fun i _ => mul_nonneg (div_nonneg (D.W0 i).le (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)

/-- At a visit `q i` groups of size `i` are in a zone. -/
lemma act_sum (j : ℕ) (i : Fin a) (t : ℝ) : ∑ g : D.G, (if g.1 = i ∧ D.act j g then t else 0) = D.q i * t := by
  have hs := Nat.mod_lt j (D.u0 i)
  rw [Fintype.sum_sigma, sum_eq_single i (fun i' _ hi => sum_eq_zero fun p _ => by simp [hi]) (by simp), Fintype.sum_prod_type,
    sum_eq_single ⟨j % D.u i, hs⟩ (fun s _ hs' => sum_eq_zero fun x _ => by
      have : ¬ j % D.u i = s.val := fun e => hs' (Fin.ext e.symm)
      simp [act, this]) (by simp)]
  simp [act]

lemma row_sum (j : ℕ) (g : D.G) : ∑ h, (D.layout j).kernel g h ≤ D.q g.1 * D.W g.1 := by
  rw [← D.act_sum j g.1]
  refine sum_le_sum fun h _ => ?_
  have y0 := fun g => (D.layout j).y0 g
  have p : 0 ≤ if h.1 = g.1 ∧ D.act j h then D.W g.1 else 0 := by split_ifs; exacts [(D.W0 _).le, le_rfl]
  unfold Layout.kernel
  split_ifs with e f
  · obtain ⟨f1, f2⟩ := f
    refine (min_le_right _ _).trans (((D.layout j).yH h).trans ?_)
    simp only [layout, f2, if_true, f1]; exact le_rfl
  · by_cases c : D.act j g
    · by_cases d : D.act j h
      · exfalso
        simp only [layout, c, d, if_true] at e
        exact f ⟨(D.W_inj (by linarith)).symm, d⟩
      · refine (min_le_right _ _).trans (le_of_eq ?_); simp only [layout, d, if_false]
    · refine (min_le_left _ _).trans (le_of_eq ?_); simp only [layout, c, if_false]
  · exact (D.W0 _).le
  · exact le_rfl

lemma centre_sum (j : ℕ) : ∑ g, (D.layout j).c g ≤ Fintype.card D.G * l + ∑ i, D.q i * (3 * D.W i) := by
  have : ∀ g : D.G, (D.layout j).c g ≤ l + ∑ i, if g.1 = i ∧ D.act j g then 3 * D.W i else 0 := fun g => by
    have := D.l0; have := D.W0 g.1
    by_cases c : D.act j g
    · simp [layout, c]; linarith
    · simp [layout, c]
  refine (sum_le_sum fun g _ => this g).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm, sum_congr rfl fun i _ => D.act_sum j i _]

lemma centre_mem (j : ℕ) (g : D.G) : l ≤ (D.layout j).c g ∧ (D.layout j).c g ≤ 3 / 4 := by
  have := D.lW g.1; have := D.W1 g.1; have := D.l0
  simp only [layout]; split_ifs <;> constructor <;> linarith

end Scheme
end BlendAudit
