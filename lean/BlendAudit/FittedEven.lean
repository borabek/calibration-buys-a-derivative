import BlendAudit.FittedPoints

/-!
# Evenly spaced levels on `3k/2` points

For every even `k` the groups are `3k/2` points at equal distances, with equal weights in `w`. Every random blend of at most `k` groups with mean `w` that matches evenly spaced levels, at any common
shift, has a mean squared distance of at least `32/27` times the constant of the conjecture.
-/

open Finset MeasureTheory

namespace BlendAudit

lemma cycle_shift {N : ℕ} {F : ℕ → ℝ} (hF : ∀ i, F (i + N) = F i) (o : ℕ) : ∑ i ∈ range N, F (i + o) = ∑ i ∈ range N, F i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [← ih]
    have h := (sum_range_succ (fun i => F (i + o)) N).symm.trans (sum_range_succ' (fun i => F (i + o)) N)
    have e : F (N + o) = F (0 + o) := by rw [add_comm N o, hF, zero_add]
    simp only [e] at h
    have : ∑ i ∈ range N, F (i + (o + 1)) = ∑ i ∈ range N, F (i + 1 + o) := sum_congr rfl fun i _ => by rw [show i + (o + 1) = i + 1 + o by ring]
    rw [this]; linarith

lemma sum_threes (f : ℕ → ℝ) (m : ℕ) : ∑ i ∈ range (3 * m), f i = ∑ u ∈ range m, (f (3 * u) + f (3 * u + 1) + f (3 * u + 2)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- The two inequalities for one group of three points: they compare the square of the middle weight with the number of points that are left out. The numbers `q` and `α` do not depend on the blend. -/
lemma three_points {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1 / 2) :
    ∃ q α M : ℝ, 0 ≤ M ∧ (∀ κ : ℝ, κ * (1 - t) = 1 / 2 + t → 2 / 9 ≤ q * ((κ ^ 2 + 1 + (κ - 1) ^ 2) / 9)) ∧
      ∀ x0 x1 x2 x3 y : ℝ, -1 ≤ x0 → -1 ≤ x1 → -1 ≤ x2 → -1 ≤ x3 → -1 ≤ y → (1 - t) * x0 + (1 / 2 + t) * x1 = 0 → (1 / 2 - t) * x1 + x2 + t * x3 = 0 → (1 - t) * x3 + (1 / 2 + t) * y = 0 →
        q + α * x1 + M * ((if x0 = -1 then 1 else 0) + (if x1 = -1 then 1 else 0) + (if x2 = -1 then 1 else 0) - 1) ≤ x1 ^ 2 := by
  rcases t0.eq_or_lt with h | h
  · subst h
    refine ⟨47 / 32, 1 / 2, 49 / 32, by norm_num, fun κ hκ => ?_, fun x0 x1 x2 x3 y a0 a1 a2 a3 a4 e1 e2 _ => ?_⟩
    · have : κ = 1 / 2 := by linarith
      subst this; norm_num
    · have s0 : x0 = -x1 / 2 := by linarith
      have s2 : x2 = -x1 / 2 := by linarith
      subst s0 s2
      by_cases c : x1 = -1
      · subst c; norm_num
      by_cases c' : x1 = 2
      · subst c'; norm_num
      · have c2 : ¬ -x1 / 2 = -1 := fun h => c' (by linarith)
        rw [if_neg c2, if_neg c]
        nlinarith [sq_nonneg (x1 - 1 / 4)]
  · have k0 : 0 < 1 / 2 + t := by linarith
    have k1 : 0 < 1 - t := by linarith
    set σ := (1 - t) / (1 / 2 + t) with hσ
    have s0 : 0 < σ := div_pos k1 k0
    have sd : σ * (1 / 2 + t) = 1 - t := div_mul_cancel₀ _ k0.ne'
    refine ⟨σ, σ - 1, (σ + 1) ^ 2 / 4, by positivity, fun κ hκ => ?_, fun x0 x1 x2 x3 y a0 a1 a2 a3 a4 e1 e2 e3 => ?_⟩
    · have : σ * κ = 1 := by
        have : (σ * κ - 1) * (1 / 2 + t) = 0 := by linear_combination κ * sd + hκ
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right k0.ne')
      have κ0 : 0 < κ := by by_contra c; push Not at c; nlinarith
      have : σ * ((κ ^ 2 + 1 + (κ - 1) ^ 2) / 9) = 2 / 9 * (σ * κ) + 2 / 9 * σ * (κ - 1) ^ 2 := by ring
      rw [this, ‹σ * κ = 1›]; have : 0 ≤ 2 / 9 * σ * (κ - 1) ^ 2 := by positivity
      linarith
    · -- the third point is never left out
      have n2 : x2 ≠ -1 := fun c => by
        have b1 : (1 / 2 + t) * x1 ≤ 1 - t := by nlinarith
        have b3 : (1 - t) * x3 ≤ 1 / 2 + t := by nlinarith
        rw [c] at e2
        have c1 : (1 / 2 - t) * (1 - t) * ((1 / 2 + t) * x1) ≤ (1 / 2 - t) * (1 - t) * (1 - t) := mul_le_mul_of_nonneg_left b1 (mul_nonneg (by linarith) k1.le)
        have c3 : t * (1 / 2 + t) * ((1 - t) * x3) ≤ t * (1 / 2 + t) * (1 / 2 + t) := mul_le_mul_of_nonneg_left b3 (mul_nonneg h.le k0.le)
        have e : (1 / 2 + t) * (1 - t) = (1 / 2 - t) * (1 - t) * ((1 / 2 + t) * x1) + t * (1 / 2 + t) * ((1 - t) * x3) := by linear_combination -((1 / 2 + t) * (1 - t)) * e2
        have g : 0 < t * (1 / 2 - t) := mul_pos h (by linarith)
        nlinarith
      rw [if_neg n2]
      by_cases c0 : x0 = -1
      · have v : x1 = σ := by rw [hσ, eq_div_iff k0.ne']; rw [c0] at e1; linarith
        rw [if_pos c0, if_neg (by linarith : ¬ x1 = -1), v]; linarith [sq_nonneg σ, (by ring : σ + (σ - 1) * σ = σ ^ 2)]
      · rw [if_neg c0]
        by_cases c1 : x1 = -1
        · rw [if_pos c1, c1]; linarith
        · rw [if_neg c1]; nlinarith [sq_nonneg (x1 - (σ - 1) / 2)]

/-- **Even `k`, `3k/2` points.** -/
theorem fitted_even {m : ℕ} (hm : 0 < m) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) {T : Type*} [Fintype T] {ρ : T → ℝ} {V : T → Fin (3 * m) → ℝ} (hV : IsDraw (2 * m) (evenLen (3 * m)) ρ V)
    (hl : ∀ t, MatchesLevels (below (evenLen (3 * m))) (pointGroup (3 * m)) (evenLen (3 * m)) (V t) (2 * m) θ) :
    32 / 27 * (1 / (12 * (2 * (m:ℝ)) ^ 2)) ≤ ∑ t, ρ t * lawVar (below (evenLen (3 * m))) (mix (pointGroup (3 * m)) (V t)) (mix (pointGroup (3 * m)) (evenLen (3 * m))) := by
  classical
  have m1 : (0:ℝ) < m := by exact_mod_cast hm
  have n0 : 0 < 3 * m := by omega
  -- a level `r + t` with `t < 1/2`, such that all levels are `3u + r + t` and `3u + r + t + 3/2`
  obtain ⟨o, j0, t, t0, t1, ho⟩ : ∃ (o j0 : ℕ) (t : ℝ), 0 ≤ t ∧ t < 1 / 2 ∧ 3 / 2 * (j0 + θ) = o + t := by
    set l := 3 / 2 * θ with hl
    have l0 : 0 ≤ l := by positivity
    have f0 := Nat.floor_le l0; have f1 := Nat.lt_floor_add_one l
    by_cases c : l - ⌊l⌋₊ < 1 / 2
    · exact ⟨⌊l⌋₊, 0, l - ⌊l⌋₊, by linarith, c, by push_cast; rw [zero_add, ← hl]; ring⟩
    · push Not at c
      exact ⟨⌊l⌋₊ + 2, 1, l - ⌊l⌋₊ - 1 / 2, by linarith, by linarith, by push_cast; rw [mul_add, ← hl]; ring⟩
  obtain ⟨q, α, M, M0, hq, three⟩ := three_points t0 t1
  set κ := (1 / 2 + t) / (1 - t) with hκ
  have k1 : 0 < 1 - t := by linarith
  have kk : κ * (1 - t) = 1 / 2 + t := div_mul_cancel₀ _ k1.ne'
  have hq := hq κ kk
  -- weights relative to `w`, on the line
  let X : T → ℕ → ℝ := fun a i => 3 * m * V a ⟨i % (3 * m), Nat.mod_lt _ n0⟩ - 1
  have Xp : ∀ a i, X a (i + 3 * m) = X a i := fun a i => by simp only [X, Nat.add_mod_right]
  have Xge : ∀ a i, -1 ≤ X a i := fun a i => by
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 3 * m) ((hV.sparse a).1.1 ⟨i % (3 * m), Nat.mod_lt _ n0⟩); simp only [X]; linarith
  have Xs : ∀ a (s : Fin (3 * m)), X a s = 3 * m * (V a s - evenLen (3 * m) s) := fun a s => by
    have : (⟨(s:ℕ) % (3 * m), Nat.mod_lt _ n0⟩ : Fin (3 * m)) = s := Fin.ext (Nat.mod_eq_of_lt s.2)
    simp only [X, this, evenLen]; push_cast; field_simp
  let G : T → ℕ → ℝ := fun a i => ∑ j ∈ range i, X a j
  have G1 : ∀ a i, G a (i + 1) = G a i + X a i := fun a i => sum_range_succ _ _
  have G0 : ∀ a, G a (3 * m) = 0 := fun a => by
    show ∑ j ∈ range (3 * m), X a j = 0
    rw [← Fin.sum_univ_eq_sum_range (X a) (3 * m)]; simp only [Xs]
    rw [← mul_sum, sum_sub_distrib, (hV.sparse a).1.2, evenLen_one n0, sub_self, mul_zero]
  have Gp : ∀ a i, G a (i + 3 * m) = G a i := fun a i => by
    induction i with
    | zero => rw [zero_add, G0]; exact (sum_range_zero _).symm
    | succ i ih => rw [show i + 1 + 3 * m = i + 3 * m + 1 by ring, G1, G1, ih, Xp]
  have thr : ∀ a (s : Fin (3 * m)), through (fun i => V a i - evenLen (3 * m) i) s = G a (s + 1) / (3 * m) := fun a s => by
    rw [eq_div_iff (by positivity), mul_comm, ← through_smul]
    simp only [through, Fin.le_def, ← Xs]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ (s:ℕ) then X a i else 0) (3 * m), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; have := s.2; simp only [mem_filter, mem_range]; omega
  -- the heights at the levels
  choose c hc using fun a => (show ∃ c, ∀ (j i : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 → 3 / 2 * (j + θ) = i + τ → G a i + τ * X a i = c by
    obtain ⟨s, b, c, h⟩ := hl a
    refine ⟨3 * m * c, ?_⟩
    have base : ∀ j < 2 * m, ∀ (i : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 → 3 / 2 * (j + θ) = i + τ → G a i + τ * X a i = 3 * m * c := fun j hj i τ τ0 τ1 e => by
      obtain ⟨b0, b1, h1, h2⟩ := h ⟨j, hj⟩
      set p := s ⟨j, hj⟩ with hp
      set z := b ⟨j, hj⟩ with hz
      rw [heightIn_below (evenLen_pos n0), mix_point] at h1 h2
      have w1 : below (evenLen (3 * m)) p = p / (3 * m) := by
        simp only [below, evenLen, Fin.lt_def]
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < (p:ℕ) then (1:ℝ) / (3 * m : ℕ) else 0) (3 * m), ← sum_filter, show (range (3 * m)).filter (fun i => i < (p:ℕ)) = range p by
          ext i; have := p.2; simp only [mem_filter, mem_range]; omega]
        simp; ring
      have d1 : below (V a) p - below (evenLen (3 * m)) p = G a p / (3 * m) := by
        have x := thr a p
        rw [through_sub, through_eq, through_eq, G1, Xs] at x
        have : (3 * (m:ℝ)) ≠ 0 := by positivity
        field_simp at x ⊢; linarith
      have pos : (p:ℝ) + z = i + τ := by
        rw [← e]; rw [w1] at h1; simp only [evenLen] at h1; push_cast at h1; field_simp at h1; linarith
      have val : G a p + z * X a p = 3 * m * c := by
        rw [Xs]
        have : G a p = 3 * m * (below (V a) p - below (evenLen (3 * m)) p) := by rw [d1]; field_simp
        rw [this]; linear_combination 3 * m * (h2 - h1)
      rcases lt_trichotomy (p:ℕ) i with l | l | l
      · have l' : ((p:ℕ):ℝ) + 1 ≤ i := by exact_mod_cast l
        have z1 : z = 1 := by linarith
        have t0 : τ = 0 := by linarith
        have : i = p + 1 := by have : (i:ℝ) = p + 1 := by linarith
                               exact_mod_cast this
        rw [this, G1, t0, zero_mul, add_zero, ← val, z1, one_mul]
      · have : z = τ := by rw [l] at pos; linarith
        rw [← val, this, l]
      · have l' : (i:ℝ) + 1 ≤ (p:ℕ) := by exact_mod_cast l
        have z1 : z = 0 := by linarith
        have t0 : τ = 1 := by linarith
        have : (p:ℕ) = i + 1 := by have : ((p:ℕ):ℝ) = i + 1 := by linarith
                                   exact_mod_cast this
        rw [← val, z1, zero_mul, add_zero, this, G1, t0, one_mul]
    -- further turns
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro i τ τ0 τ1 e
      rcases Nat.lt_or_ge j (2 * m) with l | l
      · exact base j l i τ τ0 τ1 e
      · rcases Nat.lt_or_ge i (3 * m) with q | i3
        · have q : (i:ℝ) + 1 ≤ 3 * m := by exact_mod_cast q
          have l' : 2 * (m:ℝ) ≤ j := by exact_mod_cast l
          -- only the end of the turn is left
          have : τ = 1 := by linarith
          have : θ = 0 := by linarith
          have : (j:ℝ) = 2 * m := by linarith
          have ie : (i:ℝ) + 1 = 3 * m := by linarith
          have ie' : i + 1 = 3 * m := by exact_mod_cast ie
          have b0 := base 0 (by omega) 0 0 le_rfl zero_le_one (by push_cast; rw [‹θ = 0›]; ring)
          rw [‹τ = 1›, one_mul, ← G1, ie', G0]
          rw [zero_mul, add_zero] at b0; exact (sum_range_zero (X a)).symm.trans b0
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' i3
          obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' l
          rw [Gp, Xp]
          exact ih j' (by omega) i' τ τ0 τ1 (by push_cast at e; linarith))
  let Z : T → ℕ → ℝ := fun a u => X a (3 * u + o + 1)
  have A1 : ∀ a u, G a (3 * u + o) + t * X a (3 * u + o) = c a := fun a u => hc a (j0 + 2 * u) (3 * u + o) t t0 (by linarith) (by push_cast; linarith)
  have A2 : ∀ a u, G a (3 * u + o + 1) + (1 / 2 + t) * X a (3 * u + o + 1) = c a := fun a u => hc a (j0 + 2 * u + 1) (3 * u + o + 1) (1 / 2 + t) (by linarith) (by linarith) (by push_cast; linarith)
  have B1 : ∀ a u, (1 - t) * X a (3 * u + o) + (1 / 2 + t) * Z a u = 0 := fun a u => by
    have := A1 a u; have := A2 a u; rw [G1] at this; simp only [Z]; linarith
  have B2 : ∀ a u, (1 / 2 - t) * Z a u + X a (3 * u + o + 2) + t * X a (3 * (u + 1) + o) = 0 := fun a u => by
    have h1 := A1 a (u + 1); have h2 := A2 a u
    have e : 3 * (u + 1) + o = 3 * u + o + 1 + 1 + 1 := by ring
    rw [e, G1, G1] at h1; rw [e]; simp only [Z]
    show _ + X a (3 * u + o + 1 + 1) + _ = 0
    linarith
  have Zp : ∀ a u, Z a (u + m) = Z a u := fun a u => by simp only [Z]; rw [show 3 * (u + m) + o + 1 = 3 * u + o + 1 + 3 * m by ring, Xp]
  have x0 : ∀ a u, X a (3 * u + o) = -κ * Z a u := fun a u => by
    have : (X a (3 * u + o) + κ * Z a u) * (1 - t) = 0 := by linear_combination B1 a u + Z a u * kk
    have := (mul_eq_zero.1 this).resolve_right k1.ne'; linarith
  -- sums over the cycle
  have cyc : ∀ (F : ℕ → ℝ), (∀ i, F (i + 3 * m) = F i) → ∑ i ∈ range (3 * m), F i = ∑ u ∈ range m, (F (3 * u + o) + F (3 * u + o + 1) + F (3 * u + o + 2)) := fun F hF => by
    rw [← cycle_shift hF o, sum_threes]
    exact sum_congr rfl fun u _ => by rw [show 3 * u + 1 + o = 3 * u + o + 1 by ring, show 3 * u + 2 + o = 3 * u + o + 2 by ring]
  -- many points are left out
  have holes : ∀ a, (m:ℝ) ≤ ∑ u ∈ range m, ((if X a (3 * u + o) = -1 then (1:ℝ) else 0) + (if Z a u = -1 then 1 else 0) + if X a (3 * u + o + 2) = -1 then 1 else 0) := fun a => by
    rw [← cyc (fun i => if X a i = -1 then (1:ℝ) else 0) (fun i => by simp only [Xp]), ← Fin.sum_univ_eq_sum_range (fun i => if X a i = -1 then (1:ℝ) else 0) (3 * m), sum_boole]
    have e : (univ.filter fun s : Fin (3 * m) => X a s = -1) = univ \ supp (V a) := by
      ext s
      have : (3 * (m:ℝ)) ≠ 0 := by positivity
      simp only [supp, mem_filter, mem_sdiff, mem_univ, true_and, not_not, Xs, evenLen]
      push_cast
      constructor
      · intro h; field_simp at h
        have : 3 * (m:ℝ) * V a s = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left ‹_›
      · intro h; rw [h]; field_simp; ring
    rw [e, card_univ_diff, Fintype.card_fin]
    have := (hV.sparse a).2
    exact_mod_cast (by omega : m ≤ 3 * m - (supp (V a)).card)
  have big : ∀ a, q * m + α * ∑ u ∈ range m, Z a u ≤ ∑ u ∈ range m, Z a u ^ 2 := fun a => by
    have s := sum_le_sum fun u (_ : u ∈ range m) => three _ _ _ _ (Z a (u + 1)) (Xge a (3 * u + o)) (Xge a (3 * u + o + 1)) (Xge a (3 * u + o + 2)) (Xge a (3 * (u + 1) + o)) (Xge a _) (B1 a u) (B2 a u) (B1 a (u + 1))
    have h := mul_le_mul_of_nonneg_left (sub_nonneg.2 (holes a)) M0
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at s h
    simp only [Z] at *; linarith
  set Γ := (κ ^ 2 + 1 + (κ - 1) ^ 2) / 9 with hΓ
  have Γ0 : 0 ≤ Γ := by positivity
  have var : ∀ a, Γ / (9 * m ^ 3) * ∑ u ∈ range m, Z a u ^ 2 ≤ lawVar (below (evenLen (3 * m))) (mix (pointGroup (3 * m)) (V a)) (mix (pointGroup (3 * m)) (evenLen (3 * m))) := fun a => by
    rw [lawVar_points n0]; simp only [thr]
    set z := ∑ u ∈ range m, Z a u with hz
    set S := ∑ u ∈ range m, Z a u ^ 2 with hS
    have D0 : ∀ u, G a (3 * u + o + 1) - c a = -(1 / 2 + t) * Z a u := fun u => by have := A2 a u; simp only [Z]; linarith
    have D1 : ∀ u, G a (3 * u + o + 1 + 1) - c a = (1 / 2 - t) * Z a u := fun u => by have := A2 a u; rw [G1]; simp only [Z]; linarith
    have D2 : ∀ u, G a (3 * u + o + 2 + 1) - c a = t * κ * Z a (u + 1) := fun u => by
      have h := A1 a (u + 1); rw [x0] at h
      rw [show 3 * u + o + 2 + 1 = 3 * (u + 1) + o by ring]; linarith
    have z' : ∑ u ∈ range m, Z a (u + 1) = z := cycle_shift (Zp a) 1
    have S' : ∑ u ∈ range m, Z a (u + 1) ^ 2 = S := cycle_shift (F := fun u => Z a u ^ 2) (fun u => by simp only [Zp]) 1
    have E1 : ∑ i ∈ range (3 * m), (G a (i + 1) - c a) = (t * κ - 2 * t) * z := by
      rw [cyc _ fun i => by rw [show i + 3 * m + 1 = i + 1 + 3 * m by ring, Gp]]
      simp only [D0, D1, D2, sum_add_distrib, ← mul_sum, z']; rw [← hz]; ring
    have E2 : ∑ i ∈ range (3 * m), (G a (i + 1) - c a) ^ 2 = ((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) * S := by
      rw [cyc _ fun i => by rw [show i + 3 * m + 1 = i + 1 + 3 * m by ring, Gp]]
      simp only [D0, D1, D2, mul_pow, sum_add_distrib, ← mul_sum, S']; rw [← hS]; ring
    have F1 : ∑ s : Fin (3 * m), G a (s + 1) / (3 * m) = ((t * κ - 2 * t) * z + 3 * m * c a) / (3 * m) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => G a (i + 1) / (3 * m)) (3 * m), ← sum_div, ← E1, sum_sub_distrib]; simp
    have F2 : ∑ s : Fin (3 * m), (G a (s + 1) / (3 * m)) ^ 2 = (((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) * S + 2 * c a * ((t * κ - 2 * t) * z) + 3 * m * c a ^ 2) / (3 * m) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (G a (i + 1) / (3 * m)) ^ 2) (3 * m)]
      simp only [div_pow]; rw [← sum_div, ← E1, ← E2]; congr 1
      have : ∀ i, G a (i + 1) ^ 2 = (G a (i + 1) - c a) ^ 2 + 2 * c a * (G a (i + 1) - c a) + c a ^ 2 := fun i => by ring
      simp only [this, sum_add_distrib, ← mul_sum]; simp
    have cs : z ^ 2 ≤ m * S := by
      have := sq_sum_le_card_mul_sum_sq (s := range m) (f := Z a); rwa [card_range] at this
    have g : Γ = ((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) / 3 - (t * κ - 2 * t) ^ 2 / 9 := by
      have e : κ - t * κ - 1 / 2 - t = 0 := by linarith
      rw [hΓ]; linear_combination 2 / 9 * (κ - 1 / 2 + t + t * κ) * e
    rw [F1, F2, g]
    push_cast
    have l := mul_le_mul_of_nonneg_left cs (sq_nonneg (t * κ - 2 * t))
    rw [show 1 / (3 * (m:ℝ)) * ((((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) * S + 2 * c a * ((t * κ - 2 * t) * z) + 3 * m * c a ^ 2) / (3 * m) ^ 2) - (1 / (3 * m) * (((t * κ - 2 * t) * z + 3 * m * c a) / (3 * m))) ^ 2 =
        (3 * m * (((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) * S) - (t * κ - 2 * t) ^ 2 * z ^ 2) / (81 * m ^ 4) by field_simp; ring,
      show (((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) / 3 - (t * κ - 2 * t) ^ 2 / 9) / (9 * (m:ℝ) ^ 3) * S =
        (3 * m * (((1 / 2 + t) ^ 2 + (1 / 2 - t) ^ 2 + (t * κ) ^ 2) * S) - (t * κ - 2 * t) ^ 2 * (m * S)) / (81 * m ^ 4) by field_simp; ring]
    gcongr
  have mean : ∑ a, ρ a * ∑ u ∈ range m, Z a u = 0 := by
    simp only [mul_sum]; rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    have h := hV.mean ⟨(3 * u + o + 1) % (3 * m), Nat.mod_lt _ n0⟩
    have : ∀ a, ρ a * Z a u = 3 * m * (ρ a * V a ⟨(3 * u + o + 1) % (3 * m), Nat.mod_lt _ n0⟩) - ρ a := fun a => by simp only [Z, X]; ring
    simp only [this, sum_sub_distrib, ← mul_sum, h, hV.law.2, evenLen]; push_cast; field_simp; ring
  have all : ∑ a, ρ a * (q * m + α * ∑ u ∈ range m, Z a u) = q * m := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hV.law.2, one_mul]
    have : ∑ a, ρ a * (α * ∑ u ∈ range m, Z a u) = α * ∑ a, ρ a * ∑ u ∈ range m, Z a u := by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [this, mean]; ring
  calc _ = 2 / 9 * m / (9 * (m:ℝ) ^ 3) := by field_simp; norm_num
    _ ≤ q * Γ * m / (9 * (m:ℝ) ^ 3) := by gcongr
    _ = ∑ a, ρ a * (Γ / (9 * m ^ 3) * (q * m + α * ∑ u ∈ range m, Z a u)) := by
        rw [show q * Γ * m / (9 * (m:ℝ) ^ 3) = Γ / (9 * m ^ 3) * (q * m) by ring]; conv_lhs => rw [← all]
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (big a) (by positivity)).trans (var a)) (hV.law.1 a)

end BlendAudit
