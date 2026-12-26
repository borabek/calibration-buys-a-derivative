import BlendAudit.EqualParts

/-!
# The reversal hidden from equal parts

The winning score has its places in the three orders. The losing score has three values and is chosen tangent to it at the uniform blend.
-/

open Finset

namespace BlendAudit

lemma sum_sq_shift (a : ℝ) (m : ℕ) : ∑ j ∈ range m, ((j:ℝ) - a) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 - a * m * (m - 1) + a ^ 2 * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_id (m : ℕ) : ∑ j ∈ range m, (j:ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_abs_shift (M : ℕ) : ∑ j ∈ range (M + (M + 1)), |(j:ℝ) - M| = M * (M + 1) := by
  rw [sum_range_add]
  have a : ∑ j ∈ range M, |(j:ℝ) - M| = ∑ j ∈ range M, ((M:ℝ) - j) := sum_congr rfl fun j hj => by
    have : (j:ℝ) ≤ M := by exact_mod_cast (mem_range.1 hj).le
    rw [abs_of_nonpos (by linarith)]; ring
  have b : ∑ j ∈ range (M + 1), |((M + j : ℕ) : ℝ) - M| = ∑ j ∈ range (M + 1), (j:ℝ) := sum_congr rfl fun j _ => by
    push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg j)]
  rw [a, b, sum_sub_distrib, sum_id, sum_id]; simp; ring

lemma eight_le (h : ℕ) : 8 * h + 1 ≤ 3 * 3 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih => rcases h with _ | h
                 · norm_num
                 · rw [pow_succ] at ih ⊢; have : 1 ≤ 3 ^ h := Nat.one_le_pow _ _ (by norm_num)
                   omega

section
variable {k h : ℕ}

/-- The uniform blend of the `2k` groups. -/
noncomputable def even (k : ℕ) : Fin (2 * k) → ℝ := fun _ => 1 / (2 * (k:ℝ))

lemma even_blend (hk : 0 < k) : IsBlend (even k) := ⟨fun _ => by unfold even; positivity, by simp [even]; field_simp⟩

lemma run_linear (own : ℕ → Fin (2 * k)) (v : Fin (2 * k) → ℝ) (j : ℕ) : run own v j = ∑ g, v g * run own (fun g' => if g' = g then 1 else 0) j := by
  simp only [run, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun m _ => by simp

variable (hn : 3 ^ h ≤ 2 * k)

lemma dev_even (hk : 0 < k) (j : Fin (6 * (2 * k) + 1)) : dev (6 * (2 * k)) 6 (owner hn) (even k) j = ((j:ℝ) - (6 * k : ℕ)) / (12 * k) := by
  have k0 : (k:ℝ) ≠ 0 := by positivity
  simp only [dev, run, even, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp; ring

lemma even_energy (hk : 0 < k) : (∑ j, dev (6 * (2 * k)) 6 (owner hn) (even k) j ^ 2) / (((6 * (2 * k)) : ℕ) + 1 : ℝ) = (6 * k + 1) / (72 * k) := by
  have k0 : (k:ℝ) ≠ 0 := by positivity
  simp only [dev_even hn hk, div_pow, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j:ℝ) - (6 * k : ℕ)) ^ 2) (6 * (2 * k) + 1), sum_sq_shift]
  push_cast; field_simp; ring

lemma even_abs (hk : 0 < k) : (∑ j, |dev (6 * (2 * k)) 6 (owner hn) (even k) j|) / (((6 * (2 * k)) : ℕ) + 1 : ℝ) = (6 * k + 1) / (2 * (12 * k + 1)) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : ∀ j : Fin (6 * (2 * k) + 1), |dev (6 * (2 * k)) 6 (owner hn) (even k) j| = |(j:ℝ) - (6 * k : ℕ)| / (12 * k) := fun j => by rw [dev_even hn hk, abs_div, abs_of_pos (by positivity : (0:ℝ) < 12 * k)]
  simp only [e, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun j => |(j:ℝ) - (6 * k : ℕ)|) (6 * (2 * k) + 1), show (6 * (2 * k)) + 1 = 6 * k + (6 * k + 1) by ring, sum_abs_shift]
  push_cast; field_simp; ring

/-- Correlation of a group with the uniform blend. -/
noncomputable def corr (g : Fin (2 * k)) : ℝ := (∑ j, dev (6 * (2 * k)) 6 (owner hn) (fun g' => if g' = g then 1 else 0) j * dev (6 * (2 * k)) 6 (owner hn) (even k) j) / (((6 * (2 * k)) : ℕ) + 1 : ℝ)

lemma corr_mem (hk : 0 < k) (g : Fin (2 * k)) : 0 ≤ corr hn g ∧ corr hn g ≤ (6 * k + 1) / (4 * (12 * k + 1)) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have H := owner_fair hn
  set e : Fin (2 * k) → ℝ := fun g' => if g' = g then 1 else 0 with he
  have e0 : ∀ g', 0 ≤ e g' := fun g' => by simp only [he]; split_ifs <;> norm_num
  have e1 : ∑ g', e g' = 1 := by simp [he]
  have mono : ∀ a b, a ≤ b → run (owner hn) e a ≤ run (owner hn) e b := fun a b hab =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hab) fun _ _ _ => e0 _
  have r0 : ∀ a, 0 ≤ run (owner hn) e a := fun a => sum_nonneg fun _ _ => e0 _
  have pt : ∀ j : Fin (6 * (2 * k) + 1), 0 ≤ dev (6 * (2 * k)) 6 (owner hn) e j * dev (6 * (2 * k)) 6 (owner hn) (even k) j ∧
      dev (6 * (2 * k)) 6 (owner hn) e j * dev (6 * (2 * k)) 6 (owner hn) (even k) j ≤ |dev (6 * (2 * k)) 6 (owner hn) (even k) j| / 2 := fun j => by
    have hj : j.val ≤ (6 * (2 * k)) := by have := j.2; omega
    have m := H.run_mirror e hj
    rw [e1] at m
    have a0 := r0 j; have a1 := r0 ((6 * (2 * k)) - j)
    have de : dev (6 * (2 * k)) 6 (owner hn) e j = run (owner hn) e j / 6 - 1 / 2 := by simp only [dev]; norm_num
    rcases le_total j.val (6 * k) with c | c
    · have s := mono j ((6 * (2 * k)) - j) (by omega)
      have c' : (j:ℝ) - (6 * k : ℕ) ≤ 0 := sub_nonpos.2 (by exact_mod_cast c)
      have w0 : dev (6 * (2 * k)) 6 (owner hn) (even k) j ≤ 0 := by rw [dev_even hn hk]; exact div_nonpos_of_nonpos_of_nonneg c' (by positivity)
      rw [abs_of_nonpos w0, de]; push_cast at m
      constructor <;> nlinarith
    · have s := mono ((6 * (2 * k)) - j) j (by omega)
      have c' : 0 ≤ (j:ℝ) - (6 * k : ℕ) := sub_nonneg.2 (by exact_mod_cast c)
      have w0 : 0 ≤ dev (6 * (2 * k)) 6 (owner hn) (even k) j := by rw [dev_even hn hk]; exact div_nonneg c' (by positivity)
      rw [abs_of_nonneg w0, de]; push_cast at m
      constructor <;> nlinarith
  constructor
  · exact div_nonneg (sum_nonneg fun j _ => (pt j).1) (by positivity)
  · have s : corr hn g ≤ (∑ j, |dev (6 * (2 * k)) 6 (owner hn) (even k) j| / 2) / (((6 * (2 * k)) : ℕ) + 1 : ℝ) := div_le_div_of_nonneg_right (sum_le_sum fun j _ => (pt j).2) (by positivity)
    rw [← sum_div, div_right_comm, even_abs hn hk] at s
    refine s.trans (le_of_eq ?_)
    field_simp; norm_num

lemma corr_sum {v : Fin (2 * k) → ℝ} (hv : ∑ g, v g = 1) :
    ∑ g, v g * corr hn g = (∑ j, dev (6 * (2 * k)) 6 (owner hn) v j * dev (6 * (2 * k)) 6 (owner hn) (even k) j) / (((6 * (2 * k)) : ℕ) + 1 : ℝ) := by
  have l : ∀ j : Fin (6 * (2 * k) + 1), dev (6 * (2 * k)) 6 (owner hn) v j = ∑ g, v g * dev (6 * (2 * k)) 6 (owner hn) (fun g' => if g' = g then 1 else 0) j := fun j => by
    simp only [dev, mul_sub, sum_sub_distrib, ← sum_mul, hv]
    rw [run_linear, sum_div, one_mul]; congr 1; exact sum_congr rfl fun g _ => by ring
  simp only [corr, l, sum_mul, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]; congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun g _ => by ring

/-- The distance of a blend of `k` equal parts from the uniform blend. -/
lemma far_from_even (hk : 0 < k) (hlt : 3 ^ h < 2 * k) (hgt : 2 * k < 3 ^ (h + 1)) {v : Fin (2 * k) → ℝ} (hv : EqualParts k v) :
    (8 * (h:ℝ) + 1) / (46656 * (k:ℝ) ^ 2) ≤ (∑ j, (dev (6 * (2 * k)) 6 (owner hn) v j - dev (6 * (2 * k)) 6 (owner hn) (even k) j) ^ 2) / (((6 * (2 * k)) : ℕ) + 1 : ℝ) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  let z : Fin (2 * k) → ℝ := fun g => 2 * k * (v g - even k g)
  have hz : ∑ g, z g = 0 := by simp only [z, ← mul_sum, sum_sub_distrib, hv.1.2, (even_blend hk).2]; ring
  have odd : ∀ g, ∃ m : ℤ, z g = 2 * m + 1 := fun g => by
    obtain ⟨m, hm⟩ := hv.2 g
    exact ⟨m - 1, by simp only [z, hm, even]; push_cast; field_simp; ring⟩
  have big := runs_large hn hlt hz odd
  have e : ∀ j : Fin (6 * (2 * k) + 1), (dev (6 * (2 * k)) 6 (owner hn) v j - dev (6 * (2 * k)) 6 (owner hn) (even k) j) ^ 2 = run (owner hn) z j ^ 2 / (144 * (k:ℝ) ^ 2) := fun j => by
    have : run (owner hn) z j = 2 * k * (run (owner hn) v j - run (owner hn) (even k) j) := by simp only [run, z, ← mul_sum, sum_sub_distrib]
    simp only [dev, this]; push_cast; field_simp; ring
  simp only [e, ← sum_div]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have p : (2 * (k:ℝ) + 1) ≤ 3 * 3 ^ h := by have : 2 * k + 1 ≤ 3 * 3 ^ h := by rw [pow_succ] at hgt; omega
                                             exact_mod_cast this
  have q : (0:ℝ) ≤ 8 * h + 1 := by positivity
  have r := mul_le_mul_of_nonneg_right p q
  have t := mul_le_mul_of_nonneg_right big (by positivity : (0:ℝ) ≤ 46656 * (k:ℝ) ^ 2)
  refine le_trans ?_ t
  push_cast
  have k2 : (0:ℝ) < (k:ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right r k2.le, mul_nonneg q k2.le]

/-- **Equal parts cost a logarithm.** `B` wins on no blend of `k` equal parts, and on the uniform blend it wins by at least `(8h + 1) / (500000 k²)`, where `3 ^ h` is the largest power of three below `2k`. -/
theorem equal_parts_lower (hk : 2 ≤ k) (hlt : 3 ^ h < 2 * k) (hgt : 2 * k < 3 ^ (h + 1)) :
    ∃ (A : Model (Fin (2 * k)) (Fin 3 ⊕ Fin 4)) (B : Model (Fin (2 * k)) (Fin (6 * (2 * k)) ⊕ Fin 4)),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      (∀ v, EqualParts k v → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ (8 * (h:ℝ) + 1) / (500000 * (k:ℝ) ^ 2) ≤ B.auroc w - A.auroc w := by
  have hn := hlt.le
  have hk0 : 0 < k := by omega
  have k0 : (0:ℝ) < k := by exact_mod_cast hk0
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have H := owner_fair hn
  set N : ℝ := (6 * k + 1) / (72 * k) with hN
  have N1 : N ≤ 13 / 144 := by rw [hN, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have N0 : 1 / 12 ≤ N := by rw [hN, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  let a : Fin (2 * k) → ℝ := fun g => 19 / 50 + (corr hn g - N) / (19 / 50)
  have top : (6 * (k:ℝ) + 1) / (4 * (12 * k + 1)) - N ≤ 1 / 24 := by
    rw [hN, sub_le_iff_le_add, div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k:ℝ) - 2), mul_pos k0 k0]
  have ha0 : ∀ g, 0 ≤ a g := fun g => by
    have := (corr_mem hn hk0 g).1
    have : -(19 / 50) ≤ (corr hn g - N) / (19 / 50) := by rw [le_div_iff₀ (by norm_num)]; linarith
    simp only [a]; linarith
  have ha1 : ∀ g, a g ≤ 1 / 2 := fun g => by
    have := (corr_mem hn hk0 g).2
    have : (corr hn g - N) / (19 / 50) ≤ 3 / 25 := by rw [div_le_iff₀ (by norm_num)]; linarith
    simp only [a]; linarith
  have av : ∀ v : Fin (2 * k) → ℝ, ∑ g, v g = 1 → ∑ g, v g * a g = 19 / 50 + ((∑ g, v g * corr hn g) - N) / (19 / 50) := fun v hv => by
    have : ∀ g, v g * a g = v g * (19 / 50 - N / (19 / 50)) + v g * corr hn g * (1 / (19 / 50)) := fun g => by simp only [a]; ring
    simp only [this, sum_add_distrib, ← sum_mul, hv]; ring
  have ew := even_energy hn hk0
  have hw := even_blend hk0
  have cw : ∑ g, even k g * corr hn g = N := by rw [corr_sum hn hw.2, hN, ← ew]; congr 1; exact sum_congr rfl fun j _ => by ring
  set A := scoreA a ha0 ha1 with hA
  have winw : H.score.auroc (even k) - A.auroc (even k) = 2 * ((19 / 50) ^ 2 - N) := by
    rw [H.auroc_eq hw, hA, aurocA a ha0 ha1 hw, av _ hw.2, cw, ew, ← hN]; norm_num; ring
  set δ : ℝ := (8 * (h:ℝ) + 1) / (62500 * (k:ℝ) ^ 2) with hδ
  have winv : ∀ v, EqualParts k v → H.score.auroc v - A.auroc v ≤ 2 * ((19 / 50) ^ 2 - N) - δ := fun v hv => by
    have ga := gap_algebra (fun j => dev (6 * (2 * k)) 6 (owner hn) v j) (fun j => dev (6 * (2 * k)) 6 (owner hn) (even k) j) (by positivity : (0:ℝ) < (((6 * (2 * k)) : ℕ) + 1 : ℝ)) (by norm_num : (0:ℝ) < 19 / 50)
    simp only at ga
    rw [ew, ← hN, ← corr_sum hn hv.1.2, ← av v hv.1.2] at ga
    have far := far_from_even hn hk0 hlt hgt hv
    rw [H.auroc_eq hv.1, hA, aurocA a ha0 ha1 hv.1]
    have f : (37 / 100 + 48 / 10000 : ℝ) ≤ 1 - N / (19 / 50) ^ 2 := by
      have : N / (19 / 50) ^ 2 ≤ 1 - (37 / 100 + 48 / 10000) := by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
      linarith
    have q : 0 ≤ (8 * (h:ℝ) + 1) / (46656 * (k:ℝ) ^ 2) := by positivity
    have m := mul_le_mul far f (by norm_num) (q.trans far)
    have dd : δ ≤ 2 * ((8 * (h:ℝ) + 1) / (46656 * (k:ℝ) ^ 2) * (37 / 100 + 48 / 10000)) := by
      have x : 0 ≤ (8 * (h:ℝ) + 1) / (k:ℝ) ^ 2 := by positivity
      have e1 : δ = (8 * (h:ℝ) + 1) / (k:ℝ) ^ 2 * (1 / 62500) := by rw [hδ]; field_simp
      have e2 : (8 * (h:ℝ) + 1) / (46656 * (k:ℝ) ^ 2) = (8 * (h:ℝ) + 1) / (k:ℝ) ^ 2 * (1 / 46656) := by field_simp
      rw [e1, e2]; nlinarith
    linarith
  have small : δ ≤ 1 / 100 := by
    have e8 : (8 * (h:ℝ) + 1) ≤ 6 * k := by
      have := eight_le h; have : 8 * h + 1 ≤ 6 * k := by omega
      exact_mod_cast this
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨A', B', rA, rB, win⟩ := handicap A H.score (rateA a ha0 ha1) H.rate (τ := 2 * ((19 / 50) ^ 2 - N) - δ) (by norm_num; linarith)
    (by have : 0 ≤ δ := by positivity
        norm_num; linarith)
  refine ⟨A', B', rA, rB, fun v hv => ?_, even k, hw, ?_⟩
  · have := win v hv.1; have := winv v hv; linarith
  · rw [win _ hw, winw]
    have : (8 * (h:ℝ) + 1) / (500000 * (k:ℝ) ^ 2) = δ / 8 := by rw [hδ]; field_simp; norm_num
    rw [this]; linarith

end

/-- The same with a logarithm, for every `k ≥ 2`. -/
theorem equal_parts_log (k : ℕ) (hk : 2 ≤ k) :
    ∃ (A : Model (Fin (2 * k)) (Fin 3 ⊕ Fin 4)) (B : Model (Fin (2 * k)) (Fin (6 * (2 * k)) ⊕ Fin 4)),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      (∀ v, EqualParts k v → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ Real.log k / (100000 * (k:ℝ) ^ 2) ≤ B.auroc w - A.auroc w := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set h := Nat.log 3 (2 * k) with hh
  have odd3 : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m => by rw [Nat.pow_mod]; norm_num
  have h1 : 3 ^ h < 2 * k := lt_of_le_of_ne (Nat.pow_log_le_self 3 (by omega)) fun e => by have := odd3 h; omega
  have h2 : 2 * k < 3 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : 1 ≤ h := by rw [hh]; exact Nat.log_pos (by norm_num) (by omega)
  obtain ⟨A, B, a, b, c, w, hw, d⟩ := equal_parts_lower hk h1 h2
  refine ⟨A, B, a, b, c, w, hw, le_trans ?_ d⟩
  have l3 : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have : Real.log ((3:ℝ) ^ 5) ≤ Real.log ((2:ℝ) ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this; exact_mod_cast this
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have lk : Real.log 2 + Real.log k ≤ (h + 1) * Real.log 3 := by
    rw [← Real.log_mul (by norm_num) k0.ne']
    have : Real.log (2 * k) ≤ Real.log ((3:ℝ) ^ (h + 1)) := Real.log_le_log (by positivity) (by exact_mod_cast h2.le)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hr : (1:ℝ) ≤ h := by exact_mod_cast h3
  have key : 5 * Real.log k ≤ 8 * h + 1 := by
    have x : (h + 1 : ℝ) * (5 * Real.log 3) ≤ (h + 1) * (8 * Real.log 2) := mul_le_mul_of_nonneg_left l3 (by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ 100000 * (k:ℝ) ^ 2)]

end BlendAudit
