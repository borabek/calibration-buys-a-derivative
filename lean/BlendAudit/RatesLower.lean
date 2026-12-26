import BlendAudit.RatesFamily

/-!
# Any event rates: the logarithm is needed

For every `k`, `J` and `ρ` there are at most `8 k` groups with all event rates in `[ρ, 1 - ρ]` and two calibrated scores with recurrent events, such that `B` wins on no blend of at most `k` groups,
and on the uniform blend by the order `min (J log (2 + min J (1 / ρ)) / k ^ 2) (1 / k)`. Together with `rates_upper_range` this is the law for any event rates in both directions.
-/

open Finset

namespace BlendAudit

/-- A blend of at most half of the groups is far from the uniform blend. -/
lemma uniform_far {G : Type*} [Fintype G] {n : ℕ} (hn : Fintype.card G = n) (n0 : 0 < n) {v : G → ℝ} (h : 2 * (supp v).card ≤ n) :
    1 / (2 * (n:ℝ)) ≤ ∑ g, (v g - 1 / n) ^ 2 := by
  classical
  have p0 : (0:ℝ) < n := by exact_mod_cast n0
  have sub : ∑ g ∈ univ \ supp v, (v g - 1 / n) ^ 2 ≤ ∑ g, (v g - 1 / n) ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have val : ∑ g ∈ univ \ supp v, (v g - 1 / n) ^ 2 = (univ \ supp v).card * (1 / (n:ℝ) ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    have : v g = 0 := by have := (mem_sdiff.1 hg).2; simpa [supp] using this
    rw [this]; ring
  have card : (n:ℝ) ≤ 2 * (univ \ supp v).card := by
    have : (univ \ supp v).card = n - (supp v).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hn]
    rw [this]; exact_mod_cast (by omega : n ≤ 2 * (n - (supp v).card))
  rw [val] at sub
  refine le_trans ?_ sub
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- **The family.** `a` sizes, with `N = 32 * 2 ^ a * m` places for the groups of each size. -/
theorem rates_family {a m J : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hJ : 64 * 2 ^ a ≤ J) :
    ∃ (G : Type) (_ : Fintype G) (A B : Fin J → Model G (G × (Fin 3 ⊕ Bool))),
      Fintype.card G ≤ a * (32 * 2 ^ a * m) ∧ a * (32 * 2 ^ a * m) < 2 * Fintype.card G ∧
      (∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s ∧ 1 / (8 * (a * 2 ^ a : ℝ)) ≤ ∑ s, (B j).pos g s ∧ ∑ s, (B j).pos g s ≤ 1 / 2) ∧
      (∀ v, IsBlend v → 2 * (supp v).card ≤ Fintype.card G → pooled (fun _ => 1) B v ≤ pooled (fun _ => 1) A v) ∧
      ∃ w, IsBlend w ∧ ((min J (32 * 2 ^ a * m) : ℕ) : ℝ) / (1032192 * (a * (32 * 2 ^ a * m : ℕ) ^ 2 : ℝ)) ≤ pooled (fun _ => 1) B w - pooled (fun _ => 1) A w := by
  classical
  set N : ℕ := 32 * 2 ^ a * m with hN
  set J' : ℕ := min J N with hJ'
  have two : 0 < 2 ^ a := by positivity
  have N0 : 0 < N := by positivity
  have pr : ∀ i : Fin a, ∃ q, q.Prime ∧ 2 ^ i.val * m < q ∧ q ≤ 2 * (2 ^ i.val * m) := fun i =>
    Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose q qp q1 q2 using pr
  have : ∀ i, Fact (q i).Prime := fun i => ⟨qp i⟩
  have pw : ∀ i : Fin a, 2 * 2 ^ i.val ≤ 2 ^ a := fun i => by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos i.2
  have qN : ∀ i, q i ≤ N := fun i => (q2 i).trans (by nlinarith [pw i, Nat.zero_le (2 ^ a * m), Nat.mul_le_mul_right m (pw i)])
  have qm : ∀ i, m < q i := fun i => lt_of_le_of_lt (by nlinarith [Nat.one_le_two_pow (n := i.val)]) (q1 i)
  let u : Fin a → ℕ := fun i => N / q i
  have u0 : ∀ i, 0 < u i := fun i => Nat.div_pos (qN i) (qp i).pos
  have uq : ∀ i, u i * q i ≤ N := fun i => Nat.div_mul_le_self _ _
  have uq' : ∀ i, N < 2 * (u i * q i) := fun i => by
    have := Nat.lt_div_mul_add (a := N) (qp i).pos
    have : 1 * q i ≤ u i * q i := Nat.mul_le_mul_right _ (u0 i)
    simp only [u] at *; omega
  let t : Fin a → ℕ := fun i => J' / (2 * u i)
  have u32 : ∀ i, u i ≤ 32 * 2 ^ a := fun i => by
    refine Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (u i) (qm i).le).trans ((uq i).trans (le_of_eq hN))) (by omega)
  have uJ : ∀ i, 2 * u i ≤ J' := fun i => le_min (by have := u32 i; omega) (by have := u32 i; have := Nat.mul_le_mul_left (32 * 2 ^ a) hm; omega)
  have t0 : ∀ i, 1 ≤ t i := fun i => Nat.div_pos (uJ i) (by have := u0 i; omega)
  have tu : ∀ i, u i * (2 * t i) ≤ J' := fun i => by have := Nat.div_mul_le_self J' (2 * u i); simp only [t]; nlinarith
  have tq : ∀ i, t i < q i := fun i => by
    refine Nat.div_lt_of_lt_mul ?_
    have := uq' i; have : J' ≤ N := min_le_right _ _; nlinarith
  have tl : ∀ i, J' < 2 * u i * (t i + 1) := fun i => Nat.lt_mul_div_succ _ (by have := u0 i; omega)
  choose f f1 f2 using fun i => exists_turns (q := q i) (t0 i) (tq i)
  -- the number of groups
  have nle : ∑ i, u i * q i ≤ a * N := (sum_le_sum fun i _ => uq i).trans (by simp)
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have nge : a * N < 2 * ∑ i, u i * q i := by
    rw [mul_sum]; calc a * N = ∑ _i : Fin a, N := by simp
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun i _ => uq' i
  set n : ℕ := ∑ i, u i * q i with hn
  have n0 : 0 < n := by omega
  have rn : (0:ℝ) < n := by exact_mod_cast n0
  have rm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ra : (1:ℝ) ≤ a := by exact_mod_cast ha
  have r2 : (0:ℝ) < 2 ^ a := by positivity
  have rN : (N:ℝ) = 32 * 2 ^ a * m := by rw [hN]; push_cast; ring
  have n1 : (n:ℝ) ≤ a * N := by exact_mod_cast nle
  have n2 : 16 * 2 ^ a * (m:ℝ) ≤ n := by
    have : (N:ℝ) ≤ 2 * n := by exact_mod_cast (Nat.le_mul_of_pos_left N ha).trans nge.le
    rw [rN] at this; linarith
  set l : ℝ := 4 * m / n with hl
  let W : Fin a → ℝ := fun i => 1 / 8 * (1 / 2) ^ i.val
  have lt2 : l ≤ 1 / (4 * 2 ^ a) := by rw [hl, div_le_div_iff₀ rn (by positivity)]; linarith
  have half : ∀ {i j : ℕ}, i < j → 2 * (1 / 8 * (1 / 2 : ℝ) ^ j) ≤ 1 / 8 * (1 / 2) ^ i := fun {i j} h => by
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, pow_succ] at this; linarith
  let D : Scheme a l := {
    q := q, u := u, T := fun i => 2 * t i, f := f, W := W
    q0 := fun i => (qp i).pos, u0 := u0, T0 := fun i => by have := t0 i; omega
    hf := f1, l0 := by positivity
    lW := fun i => by
      have h := half i.2
      have e : 2 * (1 / 8 * (1 / 2 : ℝ) ^ a) = 1 / (4 * 2 ^ a) := by rw [one_div_pow]; field_simp; norm_num
      rw [e] at h; exact lt2.trans h
    W1 := fun i => by
      have := pow_le_one₀ (n := i.val) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num); simp only [W]; linarith
    half := fun i j h => half h }
  have card : Fintype.card D.G = n := by
    rw [Fintype.card_sigma]; simp [D, hn]
  have qW : ∀ i, (m:ℝ) / 8 ≤ W i * q i ∧ q i * W i ≤ m / 4 := fun i => by
    have a1 : (2:ℝ) ^ i.val * m < q i := by exact_mod_cast q1 i
    have a2 : (q i:ℝ) ≤ 2 * (2 ^ i.val * m) := by exact_mod_cast q2 i
    have p : (0:ℝ) < 2 ^ i.val := by positivity
    have e : W i = 1 / (8 * 2 ^ i.val) := by simp only [W, one_div_pow]; field_simp
    rw [e, one_div_mul_eq_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    constructor <;> nlinarith
  have J0 : (0:ℝ) < J' := by exact_mod_cast (by have := uJ ⟨0, ha⟩; have := u0 ⟨0, ha⟩; omega : 0 < J')
  have JN : (J':ℝ) ≤ N := by exact_mod_cast min_le_right _ _
  have rN0 : (1:ℝ) ≤ N := by exact_mod_cast N0
  have l0 : 0 < l := D.l0
  set κ : ℝ := m * J' / (2688 * (N:ℝ) ^ 2) with hκ
  have low := fun z => D.form_low (J := J) (β := fun i => ((t i:ℝ) + 1) ^ 2 / 42) (fun i z => f2 i z) (fun i => (tu i).trans (min_le_left _ _)) (κ := κ) (fun i => by
    show κ ≤ W i / q i * (1 / (2 * ((u i * (2 * t i) : ℕ) : ℝ)) * (((t i:ℝ) + 1) ^ 2 / 42))
    have qi : (0:ℝ) < q i := by exact_mod_cast (qp i).pos
    have ui : (0:ℝ) < u i := by exact_mod_cast u0 i
    have ti : (1:ℝ) ≤ t i := by exact_mod_cast t0 i
    have x1 : (J':ℝ) ≤ 2 * u i * (t i + 1) := by exact_mod_cast (tl i).le
    have x2 : (u i:ℝ) * q i ≤ N := by exact_mod_cast uq i
    have wi : 0 < W i := by simp only [W]; positivity
    have s1 : (J':ℝ) / (336 * u i ^ 2) ≤ 1 / (2 * ((u i * (2 * t i) : ℕ) : ℝ)) * (((t i:ℝ) + 1) ^ 2 / 42) := by
      push_cast
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (J':ℝ) * t i ≤ 2 * u i * ((t i + 1) ^ 2) := by nlinarith [mul_le_mul x1 (by linarith : (t i:ℝ) ≤ t i + 1) (by linarith) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 168 * u i)]
    have s2 : (J':ℝ) * q i ^ 2 / (336 * (N:ℝ) ^ 2) ≤ J' / (336 * u i ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (u i * q i : ℝ) ^ 2 ≤ (N:ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) x2 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 336 * J')]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s2.trans s1) (by positivity))
    have : W i / q i * ((J':ℝ) * q i ^ 2 / (336 * (N:ℝ) ^ 2)) = W i * q i * (J' / (336 * (N:ℝ) ^ 2)) := by field_simp
    rw [this]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (qW i).1 (by positivity))
    rw [hκ]; field_simp; norm_num) z
  let w : D.G → ℝ := fun _ => 1 / n
  have hw : IsBlend w := ⟨fun _ => by positivity, by simp only [w, sum_const, card_univ, card, nsmul_eq_mul]; field_simp⟩
  set θ : ℝ := κ / (4 * n) with hθ
  have κ0 : 0 < κ := by positivity
  have θ1 : θ ≤ l / 16 := by
    have : κ ≤ m := by
      rw [hκ, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) rm.le
    have e : l / 16 = m / (4 * n) := by rw [hl]; field_simp; norm_num
    rw [hθ, e]; exact div_le_div_of_nonneg_right this (by positivity)
  obtain ⟨A, B, rA, rB, no, win⟩ := visits_balance (J := J) (by have := Nat.one_le_two_pow (n := a); omega) l0 (by
      have : (1:ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
      have : 1 / (4 * (2:ℝ) ^ a) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith) (fun j => D.layout j) hw (θ := θ) (R := 6 * a * m / n) (by positivity) θ1 (fun j z => D.psd j z)
    (fun j g => by
      have := D.row_sum j g
      simp only [w, ← mul_sum]
      calc _ ≤ 1 / (n:ℝ) * (m / 4) := mul_le_mul_of_nonneg_left (this.trans (qW g.1).2) (by positivity)
        _ = _ := by rw [hl]; field_simp; norm_num)
    (n / 2) (fun v hv hk => by
      have fr := uniform_far card n0 (v := v) (by omega)
      refine le_trans ?_ (low fun g => v g - w g)
      calc 2 * θ * J = κ * J * (1 / (2 * n)) := by rw [hθ]; field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left fr (by positivity))
    (fun j => by
      have c := D.centre_sum j
      rw [card] at c
      have s : ∑ i, (D.q i : ℝ) * (3 * D.W i) ≤ a * (3 * m / 4) := by
        calc _ ≤ ∑ _i : Fin a, 3 * (m:ℝ) / 4 := sum_le_sum fun i _ => by have := (qW i).2; show (q i:ℝ) * (3 * W i) ≤ _; linarith
          _ = _ := by simp
      have e : ∑ g, w g * (D.layout j).c g = (∑ g, (D.layout j).c g) / n := by rw [sum_div]; exact sum_congr rfl fun g _ => by simp only [w]; ring
      have : (∑ g, (D.layout j).c g) / n ≤ l + a * (3 * m / 4) / n := by
        have x : a * (3 * m / 4) / n * n = (a:ℝ) * (3 * m / 4) := div_mul_cancel₀ _ rn.ne'
        rw [div_le_iff₀ rn, add_mul, x]; linarith
      have x : (m:ℝ) / n ≤ a * m / n := div_le_div_of_nonneg_right (by nlinarith) rn.le
      have y : 0 ≤ (a:ℝ) * m / n := by positivity
      rw [e]
      have e1 : l = 4 * (m / n) := by rw [hl]; ring
      have e2 : (a:ℝ) * (3 * m / 4) / n = 3 / 4 * (a * m / n) := by ring
      have e3 : 6 * (a:ℝ) * m / n = 6 * (a * m / n) := by ring
      linarith [e1, e2, e3])
  refine ⟨D.G, inferInstance, A, B, by rw [card]; exact nle, by rw [card]; exact nge, fun j g => ⟨(rA j g).trans (rB j g).symm, ?_, ?_⟩, fun v hv hs => no v hv (by rw [card] at hs; omega), w, hw, le_trans (le_of_eq ?_) win⟩
  · rw [rB]
    have := (D.centre_mem j g).1
    have : 1 / (8 * (a * 2 ^ a : ℝ)) ≤ l := by
      rw [hl, div_le_div_iff₀ (by positivity) rn]; rw [rN] at n1; nlinarith
    linarith
  · rw [rB]
    have := (D.centre_mem j g).2
    have : (1:ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
    have : 1 / (4 * (2:ℝ) ^ a) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2:ℝ) ^ 1 ≤ 2 ^ a := pow_le_pow_right₀ one_le_two ha
      linarith
    linarith
  · rw [hθ, hκ]; field_simp; norm_num

/-- **Any event rates, the reversals.** At most `8 k` groups with all rates in `[ρ, 1 - ρ]`. `B` wins on no blend of at most `k` groups, and on one blend by the order of the upper bound, with the logarithm. -/
theorem rates_lower {k J : ℕ} (hk : 2 ≤ k) (hJ : 1 ≤ J) {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1 / 4) :
    ∃ (G S T : Type) (_ : Fintype G) (_ : Fintype S) (_ : Fintype T) (A : Fin J → Model G S) (B : Fin J → Model G T),
      Fintype.card G ≤ 8 * k ∧ (∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s ∧ ρ ≤ ∑ s, (B j).pos g s ∧ ∑ s, (B j).pos g s ≤ 1 - ρ) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → pooled (fun _ => 1) B v ≤ pooled (fun _ => 1) A v) ∧
      ∃ w, IsBlend w ∧ 1 / 600000000 * min (J * Real.log (2 + min (J:ℝ) (1 / ρ)) / (k:ℝ) ^ 2) (1 / k) ≤ pooled (fun _ => 1) B w - pooled (fun _ => 1) A w := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have j0 : (0:ℝ) < J := by exact_mod_cast hJ
  have o0 : 0 < 1 / ρ := by positivity
  set X : ℝ := min (J:ℝ) (1 / ρ) with hX
  have X0 : 0 < X := lt_min j0 o0
  set Y : ℕ := min (min J ⌊1 / ρ⌋₊) k with hY
  have eq : min (J * Real.log (2 + X) / (k:ℝ) ^ 2) (1 / k) = min (J * Real.log (2 + X)) k / (k:ℝ) ^ 2 := by
    have : 1 / (k:ℝ) = k / (k:ℝ) ^ 2 := by field_simp
    rw [this, min_div_div_right (by positivity)]
  rw [eq]
  by_cases hY' : Y < 256
  · -- few scales: the reversals with all rates one half
    obtain ⟨n, A, B, hn, rA, rB, no, w, hw, win⟩ := visits_lower k hk hJ
    refine ⟨Fin n, _, _, inferInstance, inferInstance, inferInstance, A, B, by simp; omega, fun j g => ⟨(rA j g).trans (rB j g).symm, by rw [rB]; linarith, by rw [rB]; linarith⟩, no, w, hw, le_trans ?_ win⟩
    have key : min (J * Real.log (2 + X)) k ≤ 6 * ((min J k : ℕ) : ℝ) := by
      rcases le_or_gt k J with c | c
      · rw [min_eq_right c]; exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_left c.le]
        have x : X < 256 := by
          by_contra h
          have a1 := (le_min_iff.1 (not_lt.1 h)).1; have a2 := (le_min_iff.1 (not_lt.1 h)).2
          have b1 : 256 ≤ J := by exact_mod_cast a1
          have b2 : 256 ≤ ⌊1 / ρ⌋₊ := Nat.le_floor (by exact_mod_cast a2)
          exact absurd (le_min (le_min b1 b2) (b1.trans c.le)) (not_le.2 hY')
        have : Real.log (2 + X) ≤ 6 := by
          have e : Real.log (2 + X) ≤ Real.log (2 ^ 8 * (129 / 128)) := Real.log_le_log (by linarith) (by norm_num; linarith)
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at e
          have := Real.log_two_lt_d9
          have h2 : Real.log (129 / 128) ≤ 129 / 128 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          push_cast at e; linarith
        refine (min_le_left _ _).trans ?_; nlinarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have m0 : (0:ℝ) ≤ ((min J k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg (k:ℝ)), mul_nonneg m0 (sq_nonneg (k:ℝ))]
  · have hY' := not_lt.1 hY'
    set a : ℕ := Nat.log 4 (Y / 64) with ha'
    have y4 : 4 ≤ Y / 64 := by omega
    have a1 : 1 ≤ a := Nat.log_pos (by norm_num) y4
    have lo : 4 ^ a ≤ Y / 64 := Nat.pow_log_le_self 4 (by omega)
    have up : Y / 64 < 4 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have lo : 64 * 4 ^ a ≤ Y := by omega
    have up : Y < 256 * 4 ^ a := by rw [pow_succ] at up; omega
    have aa : a < 2 ^ a := Nat.lt_two_pow_self
    have sq : 4 ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
    have YJ : Y ≤ J := (min_le_left _ _).trans (min_le_left _ _)
    have Yk : Y ≤ k := min_le_right _ _
    have Yρ : (Y:ℝ) ≤ 1 / ρ := (Nat.cast_le.2 ((min_le_left _ _).trans (min_le_right _ _))).trans (Nat.floor_le o0.le)
    set d : ℕ := 8 * (a * 2 ^ a) with hd
    have d1 : 8 * d ≤ Y := by
      have : a * 2 ^ a ≤ 4 ^ a := by rw [sq]; exact Nat.mul_le_mul_right _ aa.le
      omega
    have d0 : 0 < d := by positivity
    set m : ℕ := k / d + 1 with hm
    have m2 : 2 ≤ m := by have := Nat.div_pos (by omega : d ≤ k) d0; omega
    obtain ⟨G, iG, A, B, c1, c2, r, no, w, hw, win⟩ := rates_family (J := J) a1 m2 (by nlinarith [Nat.one_le_two_pow (n := a)])
    set N : ℕ := 32 * 2 ^ a * m with hN
    have aN : a * N = 4 * (d * m) := by rw [hN, hd]; ring
    have b1 : k < d * m := Nat.lt_mul_div_succ k d0
    have b2 : d * m ≤ k + d := by rw [hm, mul_add, mul_one]; have := Nat.mul_div_le k d; omega
    refine ⟨G, _, _, iG, inferInstance, inferInstance, A, B, by omega, fun j g => ⟨(r j g).1, le_trans ?_ (r j g).2.1, (r j g).2.2.trans (by linarith)⟩, fun v hv hs => no v hv (by omega), w, hw, le_trans ?_ win⟩
    · have dY : (d:ℝ) ≤ Y := by exact_mod_cast (by omega : d ≤ Y)
      have e : (8 * (a * 2 ^ a : ℝ)) = d := by rw [hd]; push_cast; ring
      rw [e, le_div_iff₀ (by exact_mod_cast d0)]
      calc ρ * d ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left (dY.trans Yρ) ρ0.le
        _ = 1 := by field_simp
    · have ra : (1:ℝ) ≤ a := by exact_mod_cast a1
      have e1 : (a:ℝ) * N ≤ 8 * k := by exact_mod_cast (by omega : a * N ≤ 8 * k)
      have e2 : (k:ℝ) ≤ a * N := by exact_mod_cast (by omega : k ≤ a * N)
      have Np : (0:ℝ) < N := by exact_mod_cast (by positivity : 0 < N)
      have key : min (J * Real.log (2 + X)) k ≤ 8 * (a * ((min J N : ℕ) : ℝ)) := by
        have hh : (a:ℝ) * ((min J N : ℕ) : ℝ) = min ((a:ℝ) * J) ((a:ℝ) * N) := by push_cast; rw [mul_min_of_nonneg _ _ (by linarith)]
        rw [hh]
        rcases le_total ((a:ℝ) * J) (a * N) with c | c
        · rw [min_eq_left c]
          rcases le_or_gt k J with c' | c'
          · have : (k:ℝ) ≤ J := by exact_mod_cast c'
            refine (min_le_right _ _).trans ?_; nlinarith
          · refine (min_le_left _ _).trans ?_
            have x : X ≤ Y + 1 := by
              rcases le_total J ⌊1 / ρ⌋₊ with z | z
              · have : Y = J := by rw [hY, min_eq_left z, min_eq_left c'.le]
                rw [this]; exact (min_le_left _ _).trans (by linarith)
              · have : Y = ⌊1 / ρ⌋₊ := by rw [hY, min_eq_right z, min_eq_left (z.trans c'.le)]
                rw [this]; exact (min_le_right _ _).trans (Nat.lt_floor_add_one _).le
            have u : (Y:ℝ) + 1 ≤ 256 * 4 ^ a := by exact_mod_cast up
            have f1 : (1:ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
            have lg : Real.log (2 + X) ≤ Real.log (2 ^ (9 + 2 * a)) := Real.log_le_log (by linarith) (by rw [pow_add, pow_mul]; norm_num; linarith)
            rw [Real.log_pow] at lg
            have l2 := Real.log_two_lt_d9
            have : Real.log (2 + X) ≤ 8 * a := by push_cast at lg; nlinarith
            nlinarith
        · rw [min_eq_right c]; refine (min_le_right _ _).trans ?_; linarith
      have m0 : (0:ℝ) ≤ ((min J N : ℕ) : ℝ) := Nat.cast_nonneg _
      have e3 : ((min J N : ℕ) : ℝ) / (1032192 * (a * (N:ℝ) ^ 2)) = a * ((min J N : ℕ) : ℝ) / (1032192 * (a * N) ^ 2) := by field_simp
      rw [e3, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have e4 : ((a:ℝ) * N) ^ 2 ≤ 64 * k ^ 2 := by nlinarith [mul_pos (lt_of_lt_of_le one_pos ra) Np]
      have p : 0 ≤ (a:ℝ) * ((min J N : ℕ) : ℝ) := by positivity
      generalize (a:ℝ) * ((min J N : ℕ) : ℝ) = P at key p ⊢
      calc _ ≤ 1 / 600000000 * (8 * P) * (1032192 * (64 * (k:ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left key (by norm_num)) (mul_le_mul_of_nonneg_left e4 (by norm_num)) (by positivity) (by positivity)
        _ = 528482304 / 600000000 * (P * (k:ℝ) ^ 2) := by ring
        _ ≤ P * (k:ℝ) ^ 2 := by linarith [mul_nonneg p (sq_nonneg (k:ℝ))]

end BlendAudit
