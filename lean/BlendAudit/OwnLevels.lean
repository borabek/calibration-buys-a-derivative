import BlendAudit.CommonLevels

/-!
# The same points with levels of their own

The points that defeat all common levels are no counterexample to the conjecture. One blend with runs of two neighbouring lengths and all its rotations has mean `w` and stays below the constant.
-/

open Finset MeasureTheory

namespace BlendAudit
namespace Common

/-- Points with runs of the lengths `q` and `q + 1`. -/
def spread (k q b : ℕ) (j : ℤ) : ℤ := q * j + b * j / k

lemma spread_step {k q b : ℕ} (hk : 0 < k) (hb : b ≤ k) (j : ℤ) : spread k q b (j + 1) - spread k q b j = q ∨ spread k q b (j + 1) - spread k q b j = q + 1 := by
  have k0 : (0:ℤ) < k := by omega
  have a := Int.emod_add_mul_ediv (b * j) k; have b0 := Int.emod_nonneg (b * j) k0.ne'; have b1 := Int.emod_lt_of_pos (b * j) k0
  have a' := Int.emod_add_mul_ediv (b * (j + 1)) k; have b0' := Int.emod_nonneg (b * (j + 1)) k0.ne'; have b1' := Int.emod_lt_of_pos (b * (j + 1)) k0
  have hb' : (b:ℤ) ≤ k := by omega
  have b2 : (0:ℤ) ≤ b := by omega
  have h1 : 0 ≤ (b:ℤ) * (j + 1) / k - b * j / k := by by_contra c; push Not at c; nlinarith
  have h2 : (b:ℤ) * (j + 1) / k - b * j / k ≤ 1 := by by_contra c; push Not at c; nlinarith
  unfold spread
  rcases (show (b:ℤ) * (j + 1) / k - b * j / k = 0 ∨ (b:ℤ) * (j + 1) / k - b * j / k = 1 by omega) with h | h
  · left; linarith
  · right; linarith

lemma spread_turn {k q b : ℕ} (hk : 0 < k) (j : ℤ) : spread k q b (j + k) = spread k q b j + (k * q + b : ℕ) := by
  unfold spread
  rw [mul_add (b:ℤ), Int.add_mul_ediv_right _ _ (by omega : (k:ℤ) ≠ 0)]; push_cast; ring

/-- **Own levels.** For `n = kq + b` points at equal distances, with `b ≤ k` and `q ≥ 2`, some random blend of at most `k` groups with mean `w` has a mean squared distance below the constant of the
conjecture. -/
theorem own_levels {k q b n : ℕ} (hk : 0 < k) (hb : b ≤ k) (hq : 2 ≤ q) (hn : n = k * q + b) : ∃ (ρ : Fin n → ℝ) (V : Fin n → Fin n → ℝ), IsDraw k (evenLen n) ρ V ∧
    ∑ t, ρ t * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) ≤ (1 - 1 / 8 * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2)) := by
  classical
  have n0 : 0 < n := by rw [hn]; positivity
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set g := spread k q b with hg
  have st : ∀ j, g (j + 1) - g j = q ∨ g (j + 1) - g j = q + 1 := spread_step hk hb
  have mono : StrictMono g := strictMono_int_of_lt_succ fun j => by rcases st j with h | h <;> omega
  have tn : ∀ j, g (j + k) = g j + n := fun j => by rw [hn]; exact spread_turn hk j
  have rv : ∀ j, run g j = q ∨ run g j = q + 1 := fun j => by
    unfold run; rcases st j with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have rp : ∀ j, 0 ≤ run g j := fun j => by rcases rv j with h | h <;> rw [h] <;> positivity
  have rper : ∀ j, run g (j + k) = run g j := fun j => by
    unfold run; rw [show j + (k:ℤ) + 1 = j + 1 + k by ring, tn, tn]; push_cast; ring
  let ω : ℕ → ℝ := fun j => (run g ((j:ℤ) - 1) + run g j) / 2
  have ω0 : ∀ j, 0 ≤ ω j := fun j => div_nonneg (add_nonneg (rp _) (rp _)) (by norm_num)
  have tot : ∑ j ∈ range k, run g j = n := by
    have : ∀ m : ℕ, ∑ j ∈ range m, run g j = g m - g 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; unfold run; push_cast; ring
    rw [this]; have := tn 0; rw [zero_add] at this; rw [this]; push_cast; ring
  have ωs : ∑ j ∈ range k, ω j = n := by
    have a := (sum_range_succ (fun j : ℕ => run g ((j:ℤ) - 1)) k).symm.trans (sum_range_succ' (fun j : ℕ => run g ((j:ℤ) - 1)) k)
    have e : run g ((k:ℤ) - 1) = run g (((0:ℕ):ℤ) - 1) := by have := rper (-1); rw [show (-1:ℤ) + k = k - 1 by ring] at this; simpa using this
    have e' : ∀ j ∈ range k, run g (((j + 1 : ℕ) : ℤ) - 1) = run g j := fun j _ => by congr 1; push_cast; ring
    rw [sum_congr rfl e', e, tot] at a
    simp only [ω, ← sum_div, sum_add_distrib, tot]; linarith
  let V : Fin n → Fin n → ℝ := fun t i => 1 / n * ∑ j ∈ range k, if place n0 (g j + (t:ℕ)) = i then ω j else 0
  have blend : ∀ t, IsBlend (V t) := fun t => by
    refine ⟨fun i => mul_nonneg (by positivity) (sum_nonneg fun j _ => by split_ifs; exacts [ω0 j, le_rfl]), ?_⟩
    simp only [V, ← mul_sum]; rw [sum_comm]
    have : ∀ j ∈ range k, ∑ i, (if place n0 (g j + (t:ℕ)) = i then ω j else 0) = ω j := fun j _ => by simp
    rw [sum_congr rfl this, ωs]; field_simp
  have inj : ∀ (t : ℕ) (i j : ℕ), i < k → j < k → place n0 (g i + t) = place n0 (g j + t) → i = j := fun t i j hi hj h => by
    have h : ((g i + t) % n).toNat = ((g j + t) % n).toNat := congrArg Fin.val h
    have a := Int.emod_nonneg (g i + t) (by omega : (n:ℤ) ≠ 0); have a' := Int.emod_nonneg (g j + t) (by omega : (n:ℤ) ≠ 0)
    have h : (g i + t) % n = (g j + t) % (n:ℤ) := by omega
    obtain ⟨m, hm⟩ := Int.ModEq.dvd h
    have l1 : g j < g i + n := by rw [← tn]; exact mono (by omega)
    have l2 : g i < g j + n := by rw [← tn]; exact mono (by omega)
    have m0 : m = 0 := by
      have : (n:ℤ) * m < n * 1 := by linarith
      have := lt_of_mul_lt_mul_left this (by omega)
      have : (n:ℤ) * (-1) < n * m := by linarith
      have := lt_of_mul_lt_mul_left this (by omega)
      omega
    rw [m0, mul_zero] at hm
    have := mono.injective (show g i = g j by linarith)
    omega
  have sparse : ∀ t, (supp (V t)).card ≤ k := fun t => by
    have : supp (V t) ⊆ (range k).image fun j : ℕ => place n0 (g (j:ℤ) + (t:ℕ)) := fun i hi => by
      simp only [supp, mem_filter, mem_univ, true_and] at hi
      by_contra c
      refine hi ?_
      simp only [V]; rw [sum_eq_zero, mul_zero]
      intro j hj; exact if_neg fun h => c (mem_image.2 ⟨j, hj, h⟩)
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  refine ⟨fun _ => 1 / n, V, ⟨⟨fun _ => by positivity, by simp [n0.ne']⟩, fun t => ⟨blend t, sparse t⟩, fun i => ?_⟩, ?_⟩
  · -- each point is met once by the rotations of each point of the list
    have hit : ∀ j ∈ range k, ∑ t : Fin n, (if place n0 (g j + (t:ℕ)) = i then ω j else 0) = ω j := fun j _ => by
      have e : ∀ t : Fin n, place n0 (g j + (t:ℕ)) = i ↔ t = place n0 ((i:ℕ) - g j) := fun t => by
        have il := i.2; have tl := t.2
        have a := Int.emod_nonneg (g j + (t:ℕ)) (by omega : (n:ℤ) ≠ 0); have a' := Int.emod_nonneg ((i:ℕ) - g j) (by omega : (n:ℤ) ≠ 0)
        rw [Fin.ext_iff, Fin.ext_iff]
        show ((g j + (t:ℕ)) % n).toNat = (i:ℕ) ↔ (t:ℕ) = (((i:ℕ) - g j) % n).toNat
        have i1 : ((i:ℕ):ℤ) % n = (i:ℕ) := Int.emod_eq_of_lt (by omega) (by omega)
        have t1 : ((t:ℕ):ℤ) % n = (t:ℕ) := Int.emod_eq_of_lt (by omega) (by omega)
        constructor
        · intro h
          have h : (g j + (t:ℕ)) % n = ((i:ℕ):ℤ) % n := by omega
          have h2 : ((t:ℕ):ℤ) % n = ((i:ℕ) - g j) % n := by
            have := Int.ModEq.sub_right (g j) h; rw [add_sub_cancel_left] at this; exact this
          omega
        · intro h
          have h : ((t:ℕ):ℤ) % n = ((i:ℕ) - g j) % n := by omega
          have h2 : (g j + (t:ℕ)) % n = ((i:ℕ):ℤ) % n := by
            have := Int.ModEq.add_left (g j) h; rw [add_sub_cancel] at this; exact this
          omega
      simp only [e]; simp
    simp only [V, ← mul_sum]; rw [sum_comm, sum_congr rfl hit, ωs]; unfold evenLen; field_simp
  -- one rotation
  set r : ℝ := n / k with hr
  have nk : (n:ℝ) = k * r := by rw [hr]; field_simp
  set f : ℝ := b / k with hf
  have kf : (k:ℝ) * f = b := by rw [hf]; field_simp
  have rq : r = q + f := by rw [hr, hf, hn]; push_cast; field_simp
  have f0 : 0 ≤ f := by positivity
  have f1 : f ≤ 1 := (div_le_one k0).2 (by exact_mod_cast hb)
  have r2 : 2 ≤ r := by have : (2:ℝ) ≤ q := by exact_mod_cast hq
                        linarith
  have one : ∀ t, lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) ≤ (1 - 1 / 8 * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2)) := fun t => by
    have u : ∀ j : ℕ, j < k → liftU n0 (V t) (g j + (t:ℕ)) = ω j := fun j hj => by
      unfold liftU
      have : ∀ i ∈ range k, (if place n0 (g i + (t:ℕ)) = place n0 (g j + (t:ℕ)) then ω i else 0) = if i = j then ω i else 0 := fun i hi => by
        by_cases c : i = j
        · rw [if_pos c, if_pos (by rw [c])]
        · rw [if_neg c, if_neg fun h => c (inj _ _ _ (mem_range.1 hi) hj h)]
      simp only [V]; rw [sum_congr rfl this, sum_ite_eq' (range k) j, if_pos (mem_range.2 hj)]; field_simp
    have B : Blend k n (liftU n0 (V t)) (liftG n0 (V t)) (fun j => g j + (t:ℕ)) := by
      refine ⟨fun p => mul_nonneg nr.le ((blend t).1 _), liftG_step n0 (blend t).2, liftG_period n0 _, fun x y h => by have := mono h; show g x + _ < g y + _; omega, fun j => by
        show g (j + k) + _ = g j + _ + _; rw [tn]; ring, fun p hp => ?_⟩
      have : V t (place n0 p) ≠ 0 := fun c => hp (by unfold liftU; rw [c, mul_zero])
      obtain ⟨j, -, hj⟩ : ∃ j ∈ range k, place n0 (g j + (t:ℕ)) = place n0 p := by
        by_contra c; push Not at c
        exact this (by simp only [V]; rw [sum_eq_zero fun j hj => if_neg (c j hj), mul_zero])
      have hj : ((g j + (t:ℕ)) % n).toNat = (p % n).toNat := congrArg Fin.val hj
      have a := Int.emod_nonneg (g j + (t:ℕ)) (by omega : (n:ℤ) ≠ 0); have a' := Int.emod_nonneg p (by omega : (n:ℤ) ≠ 0)
      have hj : (g j + (t:ℕ)) % n = p % (n:ℤ) := by omega
      obtain ⟨m, hm⟩ := Int.ModEq.dvd hj
      have tm : ∀ m : ℤ, g (j + m * k) = g j + n * m := fun m => by
        induction m using Int.induction_on with
        | zero => simp
        | succ m ih => rw [show (j:ℤ) + ((m:ℤ) + 1) * k = j + m * k + k by ring, tn, ih]; ring
        | pred m ih =>
          have := tn (j + (-(m:ℤ) - 1) * k)
          rw [show (j:ℤ) + (-(m:ℤ) - 1) * k + k = j + -(m:ℤ) * k by ring, ih] at this; linarith
      exact ⟨j + m * k, by show g _ + _ = p; rw [tm]; linarith⟩
    set g' : ℤ → ℤ := fun j => g j + (t:ℕ) with hg'
    have rg : ∀ j, run g' j = run g j := fun j => by unfold run; simp only [hg']; push_cast; ring
    set τ := mid (liftG n0 (V t)) g' 0 with hτ
    have flat : ∀ j : ℕ, j < k → mid (liftG n0 (V t)) g' j = τ := fun j => by
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro h
        have w := B.weight j
        have u' := u (j + 1) h
        push_cast at u' ⊢
        rw [rg, rg, show g' ((j:ℤ) + 1) = g ((j:ℤ) + 1) + (t:ℕ) from rfl, u'] at w
        simp only [ω] at w; push_cast at w; rw [add_sub_cancel_right] at w
        have := ih (by omega)
        linarith
    have h1 := lawVar_lift n0 (V t) (blend t).2 (g' 0) τ
    have h2 := excess_eq B nk τ
    have h3 : excess k r τ (liftG n0 (V t)) g' = k * r * (f * (1 - f)) / 4 + k * (f * (1 - f)) * (1 - 2 * f) / 12 := by
      have each : ∀ j ∈ range k, (run g' j - r) ^ 2 * (run g' j + 2 * r) / 12 + run g' j * (mid (liftG n0 (V t)) g' j - τ) ^ 2 =
          (run g j - q) * ((1 - 2 * f) * r / 4 + (1 - 3 * f + 3 * f ^ 2) / 12) + (f ^ 2 * r / 4 - f ^ 3 / 12) := fun j hj => by
        rw [flat j (mem_range.1 hj), rg, sub_self, rq]
        rcases rv j with h | h <;> rw [h] <;> ring
      unfold excess
      rw [sum_congr rfl each, sum_add_distrib, ← sum_mul, sum_sub_distrib, tot]
      simp only [sum_const, card_range, nsmul_eq_mul]
      have : (n:ℝ) - k * q = k * f := by rw [nk, rq]; ring
      rw [this]; ring
    have β : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (f - 1 / 2)]
    have β0 : 0 ≤ f * (1 - f) := mul_nonneg f0 (by linarith)
    have h4 : k * r * (f * (1 - f)) / 4 + k * (f * (1 - f)) * (1 - 2 * f) / 12 ≤ k * r * (7 / 96) := by
      have a := mul_le_mul_of_nonneg_left β (mul_pos k0 (show 0 < r by linarith)).le
      have b : (k:ℝ) * (f * (1 - f)) * (1 - 2 * f) ≤ k * (1 / 4) := (mul_le_of_le_one_right (mul_nonneg k0.le β0) (by linarith)).trans (mul_le_mul_of_nonneg_left β k0.le)
      have c := mul_le_mul_of_nonneg_left r2 k0.le
      linarith
    have n3 : (0:ℝ) < (n:ℝ) ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ n3
    have e2 : (n:ℝ) ^ 3 * ((1 - 1 / 8 * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2))) = n * (r ^ 2 - 1) / 12 + k * r * (7 / 96) := by
      have : r ≠ 0 := by linarith
      rw [nk]; field_simp; ring
    rw [e2, h1, h2, h3]
    have : 0 ≤ (n:ℝ) * (1 / n * ∑ s : Fin n, (liftG n0 (V t) ((s:ℕ) + 1) - ((s:ℕ) + 1)) - τ) ^ 2 := by positivity
    linarith
  calc _ ≤ ∑ _t : Fin n, 1 / (n:ℝ) * ((1 - 1 / 8 * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2))) := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (one t) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end Common
end BlendAudit
