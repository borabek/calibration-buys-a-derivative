import BlendAudit.Quantisation

/-!
# Balanced signs

An even number `N` of laws on the line. There are signs with sum zero such that the signed sum of the distribution functions has squared `L²` norm at most `64 log₂ N`.
The signs are found in rounds. A round with `m` free coordinates cuts the line where the mass of the free laws passes the multiples of `4`, and moves inside the space where the
signed sum vanishes at the cuts. Every step of a round goes in a direction that does not increase the scalar product with the start of the round. So the rounds add up like orthogonal vectors.
-/

open Finset MeasureTheory

namespace BlendAudit

section rounds
variable {ι : Type*} [Fintype ι]

/-- Coordinates that are not yet signs. -/
noncomputable def free (x : ι → ℝ) : Finset ι := univ.filter fun i => x i ≠ 1 ∧ x i ≠ -1

/-- One step: move inside the cube along `d` until a free coordinate becomes a sign. -/
lemma free_step (x d : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hd : ∀ i, i ∉ free x → d i = 0) (h0 : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, |x i + t * d i| ≤ 1) ∧ free (fun i => x i + t * d i) ⊂ free x := by
  classical
  have fr : ∀ i, d i ≠ 0 → x i ≠ 1 ∧ x i ≠ -1 := fun i hi => by
    by_contra h; exact hi (hd i (by simpa [free] using h))
  obtain ⟨t, t0, ht, i, hi, hz⟩ := exists_step (ι := ι ⊕ ι) (Sum.elim (fun i => 1 - x i) fun i => 1 + x i) (Sum.elim (fun i => -d i) d)
    (by rintro (i | i) <;> have := abs_le.1 (hx i) <;> simp <;> linarith)
    (by
      rintro (i | i) h <;> simp at h ⊢ <;> by_contra hne
      · exact (fr i hne).1 (by linarith)
      · exact (fr i hne).2 (by linarith))
    (by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      rcases lt_or_gt_of_ne hi with h | h
      · exact ⟨Sum.inr i, by simpa using h⟩
      · exact ⟨Sum.inl i, by simpa using h⟩)
  have sub : free (fun i => x i + t * d i) ⊆ free x := fun j hj => by
    by_contra h
    have := hd j h
    simp only [free, mem_filter, mem_univ, true_and, this, mul_zero, add_zero] at hj h
    exact h hj
  refine ⟨t, t0, fun j => ?_, (ssubset_iff_of_subset sub).2 ?_⟩
  · have a := ht (Sum.inl j); have b := ht (Sum.inr j); simp at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rcases i with i | i <;> simp at hi hz
    · have dn : d i ≠ 0 := fun h => hi (by rw [h] at hz; linarith)
      exact ⟨i, by simpa [free] using fr i dn, by simp only [free, mem_filter, mem_univ, true_and, not_and_or, not_not]; left; linarith⟩
    · have dn : d i ≠ 0 := fun h => hi (by rw [h] at hz; linarith)
      exact ⟨i, by simpa [free] using fr i dn, by simp only [free, mem_filter, mem_univ, true_and, not_and_or, not_not]; right; linarith⟩

/-- One round: `ℓ` are the equations, `b` is a linear functional that must not grow. -/
lemma free_round {J : Type*} [Fintype J] (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ) (b : (ι → ℝ) →ₗ[ℝ] ℝ) (x₀ : ι → ℝ) :
    ∀ (m : ℕ) (x : ι → ℝ), (free x).card = m → (∀ i, |x i| ≤ 1) → (∀ i, i ∉ free x₀ → x i = x₀ i) → free x ⊆ free x₀ → (∀ j, ℓ j (x - x₀) = 0) → b (x - x₀) ≤ 0 →
      ∃ x' : ι → ℝ, (free x').card ≤ Fintype.card J ∧ (∀ i, |x' i| ≤ 1) ∧ (∀ i, i ∉ free x₀ → x' i = x₀ i) ∧ (∀ j, ℓ j (x' - x₀) = 0) ∧ b (x' - x₀) ≤ 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm hx hs hf hl hb
    by_cases hc : (free x).card ≤ Fintype.card J
    · exact ⟨x, hc, hx, hs, hl, hb⟩
    push Not at hc
    have sup : supp (fun i => if i ∈ free x then (1:ℝ) else 0) = free x := by ext i; simp [supp]
    obtain ⟨d, d0, ds, dl⟩ := exists_direction ℓ (fun i => if i ∈ free x then (1:ℝ) else 0) (by rwa [sup])
    have ds' : ∀ i, i ∉ free x → d i = 0 := fun i hi => ds i (by simp [hi])
    obtain ⟨e, e0, es, el, eb⟩ : ∃ e : ι → ℝ, e ≠ 0 ∧ (∀ i, i ∉ free x → e i = 0) ∧ (∀ j, ℓ j e = 0) ∧ b e ≤ 0 := by
      rcases le_total (b d) 0 with h | h
      · exact ⟨d, d0, ds', dl, h⟩
      · exact ⟨-d, neg_ne_zero.2 d0, fun i hi => by simp [ds' i hi], fun j => by simp [dl j], by simpa using h⟩
    obtain ⟨t, t0, tx, tf⟩ := free_step x e hx es e0
    have ev : (fun i => x i + t * e i) - x₀ = (x - x₀) + t • e := by funext i; simp; ring
    refine ih _ (hm ▸ card_lt_card tf) _ rfl tx (fun i hi => ?_) (tf.subset.trans hf) (fun j => ?_) ?_
    · rw [es i fun h => hi (hf h), mul_zero, add_zero, hs i hi]
    · rw [ev, map_add, map_smul, hl j, el j]; simp
    · rw [ev, map_add, map_smul, smul_eq_mul]; nlinarith

/-- At the end a last free coordinate is impossible, by parity. -/
lemma free_end (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hN : Even (Fintype.card ι)) (h0 : ∑ i, x i = 0) (h1 : (free x).card ≤ 1) : ∀ i, x i = 1 ∨ x i = -1 := by
  classical
  by_contra hne; push Not at hne
  obtain ⟨i, hi⟩ := hne
  have mem : i ∈ free x := by simpa [free] using hi
  have oth : ∀ j, j ≠ i → x j = 1 ∨ x j = -1 := fun j hj => by
    by_contra h; push Not at h
    exact hj (card_le_one.1 h1 j (by simpa [free] using h) i mem)
  let z : ι → ℤ := fun j => if x j = 1 then 1 else -1
  have zx : ∀ j ∈ univ.erase i, x j = z j := fun j hj => by
    rcases oth j (ne_of_mem_erase hj) with h | h
    · simp [z, h]
    · have : ¬ x j = 1 := by rw [h]; norm_num
      simp [z, h]
  have sum : x i = ((-∑ j ∈ univ.erase i, z j : ℤ) : ℝ) := by
    have := add_sum_erase univ x (mem_univ i); rw [h0, sum_congr rfl zx] at this
    push_cast; linarith
  have odd : Odd (∑ j ∈ univ.erase i, z j) := by
    have hz : ∀ j ∈ univ.erase i, Odd (z j) := fun j _ => by by_cases h : x j = 1 <;> simp [z, h]
    have par : ∀ s : Finset ι, (∀ j ∈ s, Odd (z j)) → (∑ j ∈ s, z j) % 2 = (s.card : ℤ) % 2 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro h
        have h1 := ih fun j hj => h j (mem_insert_of_mem hj)
        obtain ⟨c, hc⟩ := h a (mem_insert_self a s)
        rw [sum_insert ha, card_insert_of_notMem ha]; push_cast; omega
    have h2 := par _ hz
    rw [card_erase_of_mem (mem_univ i), card_univ] at h2
    have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    obtain ⟨c, hc⟩ := hN
    exact Int.odd_iff.2 (by omega)
  have b := abs_le.1 (hx i)
  have lo : (-1:ℤ) ≤ -∑ j ∈ univ.erase i, z j := by exact_mod_cast (sum ▸ b.1)
  have hi' : -∑ j ∈ univ.erase i, z j ≤ (1:ℤ) := by exact_mod_cast (sum ▸ b.2)
  obtain ⟨c, hc⟩ := odd
  have : -∑ j ∈ univ.erase i, z j = 1 ∨ -∑ j ∈ univ.erase i, z j = -1 := by omega
  rcases this with h | h <;> rw [h] at sum <;> norm_num at sum
  · exact hi.1 sum
  · exact hi.2 sum

/-- **All rounds.** `Q` is a quadratic form with polar form `b`. For every set of `m ≥ 2` coordinates there are at most `m / 2` equations that contain the sum and force `Q ≤ B`. -/
theorem balanced_signs (Q : (ι → ℝ) → ℝ) (b : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B) (hQ : ∀ x z, Q (x + z) = Q x + 2 * b x z + Q z) (hN : Even (Fintype.card ι))
    (cells : ∀ M : Finset ι, 2 ≤ M.card → ∃ (c : ℕ) (ℓ : Fin c → (ι → ℝ) →ₗ[ℝ] ℝ), c ≤ M.card / 2 ∧
      ∀ y : ι → ℝ, (∀ i, i ∉ M → y i = 0) → (∀ i, |y i| ≤ 2) → (∀ j, ℓ j y = 0) → ∑ i, y i = 0 ∧ Q y ≤ B) :
    ∀ (m : ℕ) (x : ι → ℝ), (free x).card = m → (∀ i, |x i| ≤ 1) → ∑ i, x i = 0 →
      ∃ χ : ι → ℝ, (∀ i, χ i = 1 ∨ χ i = -1) ∧ ∑ i, χ i = 0 ∧ Q χ ≤ Q x + B * Nat.log 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm hx h0
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · refine ⟨x, free_end x hx hN h0 (by omega), h0, ?_⟩
      have : 0 ≤ B * (Nat.log 2 m : ℝ) := by positivity
      linarith
    obtain ⟨c, ℓ, hc, hl⟩ := cells (free x) (hm ▸ h2)
    obtain ⟨x', c1, x1, s1, l1, b1⟩ := free_round ℓ (b x) x _ x rfl hx (fun _ _ => rfl) subset_rfl (fun j => by simp) (by simp)
    obtain ⟨y0, yB⟩ := hl (x' - x) (fun i hi => by simp [s1 i hi]) (fun i => by
      have a := abs_le.1 (hx i); have b := abs_le.1 (x1 i)
      exact abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩) l1
    have sx : ∑ i, x' i = 0 := by simpa [sum_sub_distrib, h0] using y0
    rw [Fintype.card_fin] at c1
    have small : (free x').card ≤ m / 2 := by rw [hm] at hc; omega
    obtain ⟨χ, k1, k2, k3⟩ := ih _ (by omega) x' rfl x1 sx
    refine ⟨χ, k1, k2, ?_⟩
    have e := hQ x (x' - x); rw [add_sub_cancel] at e
    have lg : Nat.log 2 (free x').card + 1 ≤ Nat.log 2 m := by
      rw [Nat.log_of_one_lt_of_le one_lt_two h2]; exact Nat.succ_le_succ (Nat.log_mono_right small)
    have lg' : (Nat.log 2 (free x').card : ℝ) + 1 ≤ Nat.log 2 m := by exact_mod_cast lg
    nlinarith

end rounds

section cells
variable {ι S : Type*} [Fintype ι] [Fintype S]

lemma upto_total (x b : S → ℝ) (hx : ∀ s, x s ≤ 1) : upto x b 1 = ∑ s, b s := by simp [upto, step, hx]

/-- The first place where the mass reaches `c`. -/
lemma exists_shift_level (x : S → ℝ) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) {c T : ℝ} (hc : 0 < c) (h : c ≤ upto x b T) :
    ∃ τ, c ≤ upto x b τ ∧ ∀ t, t < τ → upto x b t < c := by
  classical
  have last : ∀ t, c ≤ upto x b t → ∃ s, x s ≤ t ∧ c ≤ upto x b (x s) := fun t ht => by
    have ne : (univ.filter fun s => x s ≤ t).Nonempty := by
      by_contra hn; rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
      have : upto x b t = 0 := sum_eq_zero fun s _ => by simp [step, hn (mem_univ s)]
      linarith
    obtain ⟨s, hs, hm⟩ := exists_max_image _ x ne
    refine ⟨s, by simpa using hs, ht.trans (weight_mono hb fun r => ?_)⟩
    unfold step
    by_cases hr : x r ≤ t
    · simp [hr, hm r (by simp [hr])]
    · simp [hr]; split_ifs <;> norm_num
  obtain ⟨s₀, -, h₀⟩ := last T h
  obtain ⟨s, hs, hm⟩ := exists_min_image (univ.filter fun s => c ≤ upto x b (x s)) x ⟨s₀, by simp [h₀]⟩
  refine ⟨x s, by simpa using hs, fun t ht => ?_⟩
  by_contra hn; push Not at hn
  obtain ⟨r, hr, hc'⟩ := last t hn
  linarith [hm r (by simp [hc'])]

/-- The signed sum of distribution functions at `t`, as a functional of the signs. -/
noncomputable def signedAt (x : S → ℝ) (β : ι → S → ℝ) (t : ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, y i * upto x (β i) t
  map_add' y z := by simp [add_mul, sum_add_distrib]
  map_smul' c y := by simp [mul_assoc, mul_sum]

/-- **Cells.** At most `m / 4 + 1` equations keep the signed sum of `m` laws below `8` everywhere. -/
lemma cells_bound (x : S → ℝ) (hx1 : ∀ s, x s ≤ 1) (β : ι → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) (mass : ∀ i, ∑ s, β i s = 1) (M : Finset ι) :
    ∃ ℓ : Fin (M.card / 4 + 1) → (ι → ℝ) →ₗ[ℝ] ℝ, ∀ y : ι → ℝ, (∀ i, i ∉ M → y i = 0) → (∀ i, |y i| ≤ 2) → (∀ j, ℓ j y = 0) →
      ∑ i, y i = 0 ∧ ∀ t, |signedAt x β t y| ≤ 8 := by
  classical
  let μ : S → ℝ := fun s => ∑ i ∈ M, β i s
  have μ0 : ∀ s, 0 ≤ μ s := fun s => sum_nonneg fun i _ => hβ i s
  have μu : ∀ t, upto x μ t = ∑ i ∈ M, upto x (β i) t := fun t => by simp only [upto, μ, sum_mul]; exact sum_comm
  have μ1 : upto x μ 1 = M.card := by rw [μu, sum_congr rfl fun i _ => (upto_total x (β i) hx1).trans (mass i)]; simp
  have lev : ∀ j : Fin (M.card / 4), ∃ τ, (4 * (j.val + 1) : ℝ) ≤ upto x μ τ ∧ ∀ t, t < τ → upto x μ t < 4 * (j.val + 1) := fun j => by
    refine exists_shift_level x μ0 (by positivity) (T := 1) ?_
    rw [μ1]; have := j.2; have h : 4 * (j.val + 1) ≤ M.card := by omega
    exact_mod_cast h
  choose τ hτ hτ' using lev
  let ℓ : Fin (M.card / 4 + 1) → (ι → ℝ) →ₗ[ℝ] ℝ := Fin.cons (∑ i, LinearMap.proj i) fun j => signedAt x β (τ j)
  refine ⟨ℓ, fun y hs h2 hl => ⟨by simpa [ℓ] using hl 0, fun t => ?_⟩⟩
  have hl' : ∀ j, signedAt x β (τ j) y = 0 := fun j => by simpa [ℓ] using hl j.succ
  have bd : ∀ g : ι → ℝ, (∀ i, 0 ≤ g i) → |∑ i, y i * g i| ≤ 2 * ∑ i ∈ M, g i := fun g hg => by
    have e : ∑ i, y i * g i = ∑ i ∈ M, y i * g i := (sum_subset (subset_univ M) fun i _ hi => by rw [hs i hi, zero_mul]).symm
    rw [e, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hg i)]; exact mul_le_mul_of_nonneg_right (h2 i) (hg i)
  -- the last cut before `t`
  obtain ⟨g₀, z0, lo, close⟩ : ∃ g₀ : ι → ℝ, ∑ i, y i * g₀ i = 0 ∧ (∀ i, g₀ i ≤ upto x (β i) t) ∧ ∑ i ∈ M, upto x (β i) t - ∑ i ∈ M, g₀ i ≤ 4 := by
    have top : ∑ i ∈ M, upto x (β i) t ≤ M.card := by
      have := sum_le_sum fun i (_ : i ∈ M) => (upto_le (x := x) (hβ i) t).trans (mass i).le
      simpa using this
    by_cases ne : (univ.filter fun j : Fin (M.card / 4) => τ j ≤ t).Nonempty
    · obtain ⟨j, hj, hm⟩ := exists_max_image _ (fun j => j.val) ne
      have hjt : τ j ≤ t := by simpa using hj
      refine ⟨fun i => upto x (β i) (τ j), hl' j, fun i => weight_mono (hβ i) fun s => ?_, ?_⟩
      · unfold step; split_ifs <;> first | (exfalso; linarith) | norm_num
      have a := hτ j; rw [μu] at a
      by_cases hn : j.val + 1 < M.card / 4
      · have nt : t < τ ⟨j.val + 1, hn⟩ := by
          by_contra h; push Not at h
          have := hm ⟨j.val + 1, hn⟩ (by simp [h]); simp at this
        have b := hτ' _ t nt; rw [μu] at b; push_cast at b
        linarith
      · have h : M.card < 4 * (j.val + 1) + 4 := by have := j.2; omega
        have h' : (M.card : ℝ) < 4 * (j.val + 1) + 4 := by exact_mod_cast h
        linarith
    · refine ⟨0, by simp, fun i => upto_nonneg (hβ i) t, ?_⟩
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at ne
      by_cases hn : 0 < M.card / 4
      · have b := hτ' ⟨0, hn⟩ t (not_le.1 (ne (mem_univ _))); rw [μu] at b
        simp at b ⊢; linarith
      · have h : M.card < 4 := by omega
        have h' : (M.card : ℝ) < 4 := by exact_mod_cast h
        simp; linarith
  have e : signedAt x β t y = ∑ i, y i * (upto x (β i) t - g₀ i) := by
    have : signedAt x β t y = ∑ i, y i * upto x (β i) t := rfl
    rw [this]; simp only [mul_sub, sum_sub_distrib, z0, sub_zero]
  rw [e]
  refine (bd _ fun i => sub_nonneg.2 (lo i)).trans ?_
  rw [sum_sub_distrib]; linarith

/-- The squared norm of the signed sum. -/
noncomputable def signedSq (x : S → ℝ) (β : ι → S → ℝ) (y : ι → ℝ) : ℝ := ∫ t in (0:ℝ)..1, signedAt x β t y * signedAt x β t y

lemma nice_signed (x : S → ℝ) (β : ι → S → ℝ) (y : ι → ℝ) : Nice fun t => signedAt x β t y :=
  Nice.sum _ fun i _ => (Nice.const _).mul (nice_upto x (β i))

/-- Its polar form. -/
noncomputable def signedPolar (x : S → ℝ) (β : ι → S → ℝ) (y : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∫ t in (0:ℝ)..1, signedAt x β t y * signedAt x β t z
  map_add' u v := by
    simp only [map_add, mul_add]
    exact intervalIntegral.integral_add ((nice_signed x β y).mul (nice_signed x β u)).integrable ((nice_signed x β y).mul (nice_signed x β v)).integrable
  map_smul' c u := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring

lemma signedSq_add (x : S → ℝ) (β : ι → S → ℝ) (y z : ι → ℝ) : signedSq x β (y + z) = signedSq x β y + 2 * signedPolar x β y z + signedSq x β z := by
  have a := (nice_signed x β y).mul (nice_signed x β y)
  have b := (nice_signed x β y).mul (nice_signed x β z)
  have c := (nice_signed x β z).mul (nice_signed x β z)
  show _ = _ + 2 * (∫ t in (0:ℝ)..1, signedAt x β t y * signedAt x β t z) + _
  rw [signedSq, signedSq, signedSq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add a.integrable (b.integrable.const_mul 2),
    ← intervalIntegral.integral_add (a.integrable.add (b.integrable.const_mul 2)) c.integrable]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_add]; ring

/-- **Balanced signs for laws.** An even number `N` of laws with finitely many values: signs with sum zero and squared norm at most `64 log₂ N`. -/
theorem signs_for_laws (x : S → ℝ) (hx1 : ∀ s, x s ≤ 1) (β : ι → S → ℝ) (hβ : ∀ i s, 0 ≤ β i s) (mass : ∀ i, ∑ s, β i s = 1) (hN : Even (Fintype.card ι)) :
    ∃ χ : ι → ℝ, (∀ i, χ i = 1 ∨ χ i = -1) ∧ ∑ i, χ i = 0 ∧ signedSq x β χ ≤ 64 * Nat.log 2 (Fintype.card ι) := by
  classical
  have fr : free (0 : ι → ℝ) = univ := by ext i; simp [free]
  obtain ⟨χ, h1, h2, h3⟩ := balanced_signs (signedSq x β) (signedPolar x β) 64 (by norm_num) (signedSq_add x β) hN (fun M hM => by
    obtain ⟨ℓ, hℓ⟩ := cells_bound x hx1 β hβ mass M
    refine ⟨_, ℓ, by omega, fun y a b c => ⟨(hℓ y a b c).1, ?_⟩⟩
    have bd := (hℓ y a b c).2
    have i1 := ((nice_signed x β y).mul (nice_signed x β y)).integrable
    calc signedSq x β y ≤ ∫ _t in (0:ℝ)..1, (64:ℝ) := intervalIntegral.integral_mono_on zero_le_one i1 (by simp) fun t _ => by have := abs_le.1 (bd t); nlinarith
      _ = 64 := by simp) _ 0 rfl (by simp) (by simp)
  refine ⟨χ, h1, h2, ?_⟩
  have z : signedSq x β 0 = 0 := by simp [signedSq]
  rwa [z, zero_add, fr, card_univ] at h3

end cells

end BlendAudit
