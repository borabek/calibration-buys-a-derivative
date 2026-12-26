import BlendAudit.ShellTools
import BlendAudit.ErrorLaw

/-!
# Matching on dyadic shells

A law on `[0, 1]` with a small mean `P` is cut into the shells `(2 ^ (j - 1) P, 2 ^ j P]`. With fewer cells on the shells further out, `C m` conditions make the potential `P ^ γ m ^ (-(1 + γ))` and the energy `P ^ (1 + γ) m ^ (-(2 + γ))`.
-/

open Finset

namespace BlendAudit

variable {S : Type*} [Fintype S] {γ : ℝ}

/-- **One shell.** -/
lemma shell_cells {x b : S → ℝ} (hx : ∀ s, 0 ≤ x s) (b0 : ∀ s, 0 ≤ b s) {e B : ℝ} (e0 : 0 < e) (B0 : 0 < B) (D : S → Prop) [DecidablePred D] (hD : ∀ s, D s → x s ≤ e) (mass : ∑ s, (if D s then b s else 0) ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n : ℕ) (f : Fin 3 × Fin (n + 1) → S → ℝ), n ≤ 3 * m + 6 ∧ ∀ b' : S → ℝ, (∀ s, 0 ≤ b' s) → (∀ i, ∑ s, b' s * f i s = ∑ s, b s * f i s) →
      ∑ s, (if D s then b' s - b s else 0) = 0 ∧ ∀ γ : ℝ, 0 ≤ γ → γ < 1 → Small γ x (fun s => if D s then b' s - b s else 0) (6 * (2 * B / m) * (1 / m) ^ γ * e ^ γ) (12 * (2 * B / m) ^ 2 * (1 / m) ^ γ * e ^ (1 + γ)) := by
  classical
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  let x' : S → ℝ := fun s => if D s then x s / e else 0
  have x01 : ∀ s, 0 ≤ x' s ∧ x' s ≤ 1 := fun s => by
    simp only [x']; split_ifs with h
    · exact ⟨div_nonneg (hx s) e0.le, (div_le_one e0).2 (hD s h)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let bD : S → ℝ := fun s => if D s then b s else 0
  have bD0 : ∀ s, 0 ≤ bD s := fun s => by simp only [bD]; split_ifs <;> [exact b0 s; exact le_rfl]
  let X : Option S → ℝ := fun o => o.elim 0 x'
  let β : Option S → ℝ := fun o => o.elim (1 - (∑ s, bD s) / B) fun s => bD s / B
  have X01 : ∀ o, 0 ≤ X o ∧ X o ≤ 1 := fun o => by cases o with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some s => exact x01 s
  have β0 : ∀ o, 0 ≤ β o := fun o => by cases o with
    | none => show 0 ≤ 1 - (∑ s, bD s) / B; rw [sub_nonneg, div_le_one B0]; exact mass
    | some s => exact div_nonneg (bD0 s) B0.le
  have β1 : ∑ o, β o = 1 := by rw [Fintype.sum_option]; simp only [β, Option.elim, ← sum_div]; ring
  obtain ⟨n, y, nm, mono, y0, y1, cells⟩ := common_cells X01 X01 β0 β0 β1 β1 hm
  let g : Fin 3 → ℕ → S → ℝ := fun j i s => if j = 0 then (if x' s = y i then 1 else 0) else if j = 1 then (if y i < x' s ∧ x' s < y (i + 1) then 1 else 0) else (if y i < x' s ∧ x' s < y (i + 1) then 1 else 0) * x' s
  refine ⟨n, fun p s => if D s then g p.1 p.2 s else 0, by omega, fun b' b0' same => ?_⟩
  set ν : S → ℝ := fun s => if D s then b' s - b s else 0 with hν
  have test : ∀ j, ∀ i ≤ n, ∑ s, ν s * g j i s = 0 := fun j i hi => by
    have := same (j, ⟨i, by omega⟩)
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← this]; refine sum_congr rfl fun s _ => ?_
    simp only [hν]; split_ifs <;> ring
  have pts : ∀ i ≤ n, ∑ s, ν s * (if x' s = y i then 1 else 0) = 0 := fun i hi => by simpa [g] using test 0 i hi
  have cm : ∀ i ≤ n, ∑ s, inCell x' y i ν s = 0 := fun i hi => by simpa [g, inCell] using test 1 i hi
  let bD' : S → ℝ := fun s => if D s then b' s else 0
  have bD0' : ∀ s, 0 ≤ bD' s := fun s => by simp only [bD']; split_ifs <;> [exact b0' s; exact le_rfl]
  have νe : ∀ s, ν s = bD' s - bD s := fun s => by simp only [hν, bD', bD]; split_ifs <;> ring
  have small : ∀ i < n, ∑ s, inCell x' y i bD s ≤ B / m := fun i hi => by
    have c := (cells i hi).2.1
    rw [← Score.open_mass X β (mono (Nat.lt_succ_self i)), Fintype.sum_option] at c
    have p : 0 ≤ inCell X y i β none := mul_nonneg (β0 none) (by split_ifs <;> norm_num)
    have q : ∑ s, inCell X y i β (some s) = (∑ s, inCell x' y i bD s) / B := by
      rw [sum_div]; exact sum_congr rfl fun s _ => by show bD s / B * (if y i < x' s ∧ x' s < y (i + 1) then (1:ℝ) else 0) = bD s * (if y i < x' s ∧ x' s < y (i + 1) then (1:ℝ) else 0) / B; ring
    rw [q] at c
    have : (∑ s, inCell x' y i bD s) / B ≤ 1 / m := by linarith
    rw [div_le_iff₀ B0] at this; exact this.trans (le_of_eq (by ring))
  have mat : Matched x' y n (2 * B / m) (1 / m) ν := by
    refine ⟨pts, fun i hi => cm i hi.le, fun i hi => ?_, fun i hi => ?_, fun i hi => (cells i hi).1⟩
    · have := test 2 i hi.le
      simpa [g, inCell, mul_assoc] using this
    · have z := cm i hi.le
      have e1 : ∀ s, inCell x' y i ν s = inCell x' y i bD' s - inCell x' y i bD s := fun s => by unfold inCell; rw [νe]; ring
      have pos : ∀ {u : S → ℝ}, (∀ s, 0 ≤ u s) → ∀ s, 0 ≤ inCell x' y i u s := fun hu s => mul_nonneg (hu s) (by split_ifs <;> norm_num)
      simp only [e1, sum_sub_distrib] at z ⊢
      calc _ ≤ ∑ s, (inCell x' y i bD' s + inCell x' y i bD s) := sum_le_sum fun s _ => by rw [abs_le]; constructor <;> linarith [pos bD0' s, pos bD0 s]
        _ = 2 * ∑ s, inCell x' y i bD s := by rw [sum_add_distrib]; linarith
        _ ≤ _ := by have := small i hi; rw [mul_div_assoc]; linarith
  have hx' : ∀ s, y 0 ≤ x' s ∧ x' s ≤ y n := fun s => by rw [y0, y1]; exact x01 s
  refine ⟨?_, fun γ h0 h1 => ?_⟩
  · have := sum_cells mono hx' pts (fun _ => 1) (fun _ => 0) 0 fun i hi => by simp [cm i hi.le]
    simpa using this
  · have sm := mat.small mono hx' (by positivity) (by positivity) h0 h1
    rw [y0, y1, sub_zero, mul_one] at sm
    have ep : 0 < e ^ γ := Real.rpow_pos_of_pos e0 _
    have ep' : 0 < e ^ (1 + γ) := Real.rpow_pos_of_pos e0 _
    have on : ∀ s, ν s ≠ 0 → x s = e * x' s := fun s hs => by
      have : D s := by by_contra c; exact hs (by simp [hν, c])
      simp only [x', this, if_true]; field_simp
    refine ⟨fun r => ?_, ?_⟩
    · have : ∑ s, ν s * signPower γ (r - x s) = e ^ γ * ∑ s, ν s * signPower γ (r / e - x' s) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
        by_cases z : ν s = 0
        · simp [z]
        rw [on s z, show r - e * x' s = e * (r / e - x' s) by field_simp, signPower_mul e0]; ring
      rw [this, abs_mul, abs_of_pos ep, mul_comm]
      exact mul_le_mul_of_nonneg_right (sm.1 _) ep.le
    · have : ∑ s, ∑ t, ν s * ν t * |x s - x t| ^ (1 + γ) = e ^ (1 + γ) * ∑ s, ∑ t, ν s * ν t * |x' s - x' t| ^ (1 + γ) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
        by_cases z : ν s = 0
        · simp [z]
        by_cases z' : ν t = 0
        · simp [z']
        rw [on s z, on t z', ← mul_sub, abs_mul, abs_of_pos e0, Real.mul_rpow e0.le (abs_nonneg _)]; ring
      rw [this, abs_mul, abs_of_pos ep', mul_comm]
      exact mul_le_mul_of_nonneg_right sm.2 ep'.le

/-- The ratio of the shells. -/
noncomputable def shellRatio (γ : ℝ) : ℝ := 2 ^ (-((1 - γ) / 8))

lemma ratio_pos : 0 < shellRatio γ := by unfold shellRatio; positivity
lemma ratio_lt (h1 : γ < 1) : shellRatio γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
lemma ratio_pow (j : ℕ) : ((2:ℝ) ^ j) ^ (γ - 1) = shellRatio γ ^ (8 * j) := by
  unfold shellRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; ring

/-- The constant. -/
noncomputable def shellConst (γ : ℝ) : ℝ := 1000 / (1 - shellRatio γ) ^ 2 + 1000 / (1 - γ)

lemma geom_le {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (n : ℕ) : ∑ j ∈ range n, q ^ j ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]; linarith [pow_nonneg q0 n]

/-- **Matching on dyadic shells.** -/
theorem dyadic_shells (h0 : 0 ≤ γ) (h1 : γ < 1) {x b : S → ℝ} (hx : ∀ s, 0 ≤ x s) (b0 : ∀ s, 0 ≤ b s) (b1 : ∑ s, b s ≤ 1) {P : ℝ} (P0 : 0 < P) (mean : ∑ s, b s * x s ≤ P) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (f : I → S → ℝ), (Fintype.card I : ℝ) ≤ shellConst γ * m ∧ ∀ b' : S → ℝ, (∀ s, 0 ≤ b' s) → (∀ i, ∑ s, b' s * f i s = ∑ s, b s * f i s) →
      (∀ r, |∑ s, (b' s - b s) * signPower γ (r - x s)| ≤ shellConst γ * P ^ γ * (1 / m) ^ (1 + γ)) ∧
      -(shellConst γ * P ^ (1 + γ) * (1 / m) ^ (2 + γ)) ≤ ∑ s, ∑ t, (b' s - b s) * (b' t - b t) * |x s - x t| ^ (1 + γ) := by
  classical
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  set z := shellRatio γ with hz
  have z0 : 0 < z := ratio_pos
  have z1 : z < 1 := ratio_lt h1
  have θ0 : 0 < 1 - γ := by linarith
  set L := m * ⌈3 / (1 - γ)⌉₊ with hL
  let Out : ℕ → S → Prop := fun j s => ∀ i < j, 2 ^ i * P < x s
  let D : ℕ → S → Prop := fun j s => Out j s ∧ x s ≤ 2 ^ j * P
  let q : ℕ → ℕ := fun j => ⌈m * z ^ (2 * j)⌉₊
  have q0 : ∀ j, 1 ≤ q j := fun j => Nat.ceil_pos.2 (by positivity)
  have massD : ∀ j, ∑ s, (if D j s then b s else 0) ≤ 2 / 2 ^ j := fun j => by
    rcases j with _ | j
    · calc _ ≤ ∑ s, b s := sum_le_sum fun s _ => by split_ifs <;> [exact le_rfl; exact b0 s]
        _ ≤ _ := by norm_num; linarith
    · have p : 0 < 2 ^ j * P := by positivity
      calc _ ≤ ∑ s, b s * x s / (2 ^ j * P) := sum_le_sum fun s _ => by
            split_ifs with h
            · rw [le_div_iff₀ p]; exact mul_le_mul_of_nonneg_left (h.1 j (Nat.lt_succ_self j)).le (b0 s)
            · exact div_nonneg (mul_nonneg (b0 s) (hx s)) p.le
        _ ≤ P / (2 ^ j * P) := by rw [← sum_div]; exact div_le_div_of_nonneg_right mean p.le
        _ = _ := by rw [pow_succ]; field_simp
  have cell := fun j => shell_cells hx b0 (e := 2 ^ j * P) (B := 2 / 2 ^ j) (by positivity) (by positivity) (D j) (fun s h => h.2) (massD j) (q0 j)
  choose n f nq hf using cell
  let I := (Σ j : Fin (L + 1), Fin 3 × Fin (n j + 1)) ⊕ Bool
  let F : I → S → ℝ := Sum.elim (fun p => f p.1 p.2) fun c s => if c then 1 else x s
  have big : 1 / (1 - z) ≤ 1 / (1 - z) ^ 2 := by
    refine one_div_le_one_div_of_le (by nlinarith [mul_pos (sub_pos.2 z1) (sub_pos.2 z1)]) ?_
    nlinarith
  have g1 : 1 ≤ 1 / (1 - z) := by rw [le_div_iff₀ (by linarith)]; linarith
  have zz : ∀ N, ∑ j ∈ range N, z ^ (2 * j) ≤ 1 / (1 - z) := fun N => (sum_le_sum fun j _ => pow_le_pow_of_le_one z0.le z1.le (by omega)).trans (geom_le z0.le z1 N)
  have zz4 : ∀ N, ∑ j ∈ range N, z ^ (4 * j) ≤ 1 / (1 - z) := fun N => (sum_le_sum fun j _ => pow_le_pow_of_le_one z0.le z1.le (by omega)).trans (geom_le z0.le z1 N)
  refine ⟨I, inferInstance, F, ?_, fun b' b0' same => ?_⟩
  · -- the number of conditions
    have c : Fintype.card I = ∑ j ∈ range (L + 1), 3 * (n j + 1) + 2 := by
      simp only [I, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [Fin.sum_univ_eq_sum_range fun j => 3 * (n j + 1)]
    have each : ∀ j, ((3 * (n j + 1) : ℕ) : ℝ) ≤ 9 * m * z ^ (2 * j) + 30 := fun j => by
      have a : ((n j : ℕ) : ℝ) ≤ 3 * (q j : ℕ) + 6 := by exact_mod_cast nq j
      have b : ((q j : ℕ) : ℝ) < m * z ^ (2 * j) + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast; linarith
    have L1 : ((L : ℕ) : ℝ) ≤ m * (3 / (1 - γ) + 1) := by
      rw [hL]; push_cast
      exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le m0.le
    rw [c]; push_cast
    have s1 : ∑ j ∈ range (L + 1), (3 * ((n j : ℝ) + 1)) ≤ 9 * m * (1 / (1 - z)) + 30 * (L + 1) := by
      calc _ ≤ ∑ j ∈ range (L + 1), (9 * m * z ^ (2 * j) + 30) := sum_le_sum fun j _ => by have := each j; push_cast at this; exact this
        _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]; push_cast
          have := mul_le_mul_of_nonneg_left (zz (L + 1)) (by positivity : 0 ≤ 9 * (m:ℝ)); linarith
    have t : shellConst γ * m = 1000 * m * (1 / (1 - z) ^ 2) + 1000 * m * (1 / (1 - γ)) := by unfold shellConst; rw [← hz]; ring
    rw [t]
    have u1 := mul_le_mul_of_nonneg_left (g1.trans big) m0.le
    have u2 := mul_le_mul_of_nonneg_left big m0.le
    have u3 : 0 ≤ (m:ℝ) * (1 / (1 - γ)) := by positivity
    have u4 : (m:ℝ) * (3 / (1 - γ) + 1) = 3 * (m * (1 / (1 - γ))) + m := by ring
    rw [u4] at L1
    nlinarith
  · -- the shells and the tail
    let δ : S → ℝ := fun s => b' s - b s
    let μ : ℕ → S → ℝ := fun j s => if D j s then δ s else 0
    let τ : S → ℝ := fun s => if Out (L + 1) s then δ s else 0
    have parts : ∀ N s, ∑ j ∈ range N, μ j s + (if Out N s then δ s else 0) = δ s := fun N s => by
      induction N with
      | zero => simp [Out]
      | succ N ih =>
        suffices H : μ N s + (if Out (N + 1) s then δ s else 0) = if Out N s then δ s else 0 by rw [sum_range_succ, add_assoc, H, ih]
        have o : Out (N + 1) s ↔ Out N s ∧ 2 ^ N * P < x s := ⟨fun h => ⟨fun i hi => h i (by omega), h N (by omega)⟩, fun h i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | c
          · exact h.1 i c
          · rw [c]; exact h.2⟩
        simp only [μ, D]
        by_cases a : Out N s
        · by_cases c : x s ≤ 2 ^ N * P
          · have : ¬ Out (N + 1) s := fun h => absurd (o.1 h).2 (not_lt.2 c)
            simp [a, c, this]
          · have : Out (N + 1) s := o.2 ⟨a, not_le.1 c⟩
            simp [a, c, this]
        · have : ¬ Out (N + 1) s := fun h => a (o.1 h).1
          simp [a, this]
    have hs : ∀ j < L + 1, ∑ s, μ j s = 0 ∧ Small γ x (μ j) (6 * (2 * (2 / 2 ^ j) / q j) * (1 / q j) ^ γ * (2 ^ j * P) ^ γ) (12 * (2 * (2 / 2 ^ j) / q j) ^ 2 * (1 / q j) ^ γ * (2 ^ j * P) ^ (1 + γ)) := fun j hj => by
      have := hf j b' b0' fun i => same (.inl ⟨⟨j, hj⟩, i⟩)
      exact ⟨this.1, this.2 γ h0 h1⟩
    have one : ∑ s, δ s = 0 := by
      have := same (.inr true); simp only [F, Sum.elim_inr, if_true, mul_one] at this
      simp only [δ, sum_sub_distrib, this, sub_self]
    have mean' : ∑ s, b' s * x s ≤ P := by
      have := same (.inr false); simp only [F, Sum.elim_inr, Bool.false_eq_true, if_false] at this
      rw [this]; exact mean
    have τ0 : ∑ s, τ s = 0 := by
      have := sum_congr rfl fun s (_ : s ∈ univ) => parts (L + 1) s
      rw [sum_add_distrib, sum_comm, sum_eq_zero fun j hj => (hs j (mem_range.1 hj)).1, zero_add, one] at this; exact this
    have T0 : 0 < 2 ^ L * P := by positivity
    have tl := tail_small h0 h1 hx τ0 T0 (P := P) (by
      calc _ ≤ ∑ s, (b' s * x s + b s * x s) := sum_le_sum fun s _ => by
            rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (hx s)
            simp only [τ, δ]; split_ifs
            · rw [abs_le]; constructor <;> linarith [b0 s, b0' s]
            · rw [abs_zero]; linarith [b0 s, b0' s]
        _ ≤ _ := by rw [sum_add_distrib]; linarith) fun s h => by
      have : Out (L + 1) s := by by_contra c; exact h (by simp [τ, c])
      exact (this L (Nat.lt_succ_self L)).le
    -- sizes
    have Pγ : 0 < P ^ γ := Real.rpow_pos_of_pos P0 _
    have Pγ' : 0 < P ^ (1 + γ) := Real.rpow_pos_of_pos P0 _
    have i0 : 0 < 1 / (m:ℝ) := by positivity
    have i1 : 1 / (m:ℝ) ≤ 1 := (div_le_one m0).2 m1
    set A := (1 / (m:ℝ)) ^ (1 + γ) with hA
    set B := (1 / (m:ℝ)) ^ (2 + γ) with hB
    have A0 : 0 < A := Real.rpow_pos_of_pos i0 _
    have B0 : 0 < B := Real.rpow_pos_of_pos i0 _
    have far : (2 ^ L * P) ^ (γ - 1) ≤ P ^ (γ - 1) * (1 / (m:ℝ)) ^ (3:ℕ) := by
      rw [Real.mul_rpow (by positivity) P0.le, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg P0.le _)
      have c : (3:ℝ) * m ≤ (1 - γ) * L := by
        have := Nat.le_ceil (3 / (1 - γ)); rw [div_le_iff₀ θ0] at this
        have := mul_le_mul_of_nonneg_left this m0.le
        rw [hL]; push_cast; linarith
      have two : (m:ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      calc ((2:ℝ) ^ L) ^ (γ - 1) = 2 ^ (-((1 - γ) * L)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ 2 ^ (-(3 * (m:ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / (2:ℝ) ^ m) ^ (3:ℕ) := by rw [Real.rpow_neg (by norm_num), show (3:ℝ) * m = ((m * 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul, one_div, inv_pow]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le m0 two) 3
    have cube : ∀ p : ℝ, p ≤ 3 → (1 / (m:ℝ)) ^ (3:ℕ) ≤ (1 / (m:ℝ)) ^ p := fun p hp => by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge i0 i1 (by push_cast; exact hp)
    have Pd : P * P ^ (γ - 1) = P ^ γ := by rw [Real.rpow_sub_one P0.ne']; field_simp
    have tK : 4 * P * (2 ^ L * P) ^ (γ - 1) ≤ 4 * P ^ γ * A := by
      calc _ ≤ 4 * P * (P ^ (γ - 1) * (1 / (m:ℝ)) ^ (3:ℕ)) := mul_le_mul_of_nonneg_left far (by positivity)
        _ = 4 * P ^ γ * (1 / (m:ℝ)) ^ (3:ℕ) := by rw [← Pd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cube _ (by linarith)) (by positivity)
    have tE : 16 * P ^ 2 * (2 ^ L * P) ^ (γ - 1) ≤ 16 * P ^ (1 + γ) * B := by
      calc _ ≤ 16 * P ^ 2 * (P ^ (γ - 1) * (1 / (m:ℝ)) ^ (3:ℕ)) := mul_le_mul_of_nonneg_left far (by positivity)
        _ = 16 * P ^ (1 + γ) * (1 / (m:ℝ)) ^ (3:ℕ) := by rw [Real.rpow_add P0, Real.rpow_one, ← Pd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cube _ (by linarith)) (by positivity)
    have fine : ∀ j, ∀ p : ℝ, 0 ≤ p → ∀ N : ℕ, p ≤ N → (1 / (q j : ℝ)) ^ p ≤ (1 / (m:ℝ)) ^ p * (1 / z ^ (2 * j * N)) := fun j p p0 N hN => by
      have w0 : 0 < z ^ (2 * j) := by positivity
      have w1 : z ^ (2 * j) ≤ 1 := pow_le_one₀ z0.le z1.le
      have a : 1 / (q j : ℝ) ≤ 1 / m * (1 / z ^ (2 * j)) := by
        rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)
      calc _ ≤ (1 / (m:ℝ) * (1 / z ^ (2 * j))) ^ p := Real.rpow_le_rpow (by positivity) a p0
        _ = (1 / (m:ℝ)) ^ p * (1 / z ^ (2 * j)) ^ p := Real.mul_rpow i0.le (by positivity)
        _ ≤ (1 / (m:ℝ)) ^ p * (1 / z ^ (2 * j)) ^ (N:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ w0]; linarith) hN) (Real.rpow_nonneg i0.le _)
        _ = _ := by rw [Real.rpow_natCast, div_pow, one_pow, ← pow_mul]
    have qp : ∀ j, (0:ℝ) < q j := fun j => by exact_mod_cast q0 j
    have sK : ∀ j, 6 * (2 * (2 / 2 ^ j) / q j) * (1 / (q j : ℝ)) ^ γ * (2 ^ j * P) ^ γ ≤ 24 * P ^ γ * A * z ^ (4 * j) := fun j => by
      have e1 : 6 * (2 * (2 / 2 ^ j) / q j) * (1 / (q j : ℝ)) ^ γ * (2 ^ j * P) ^ γ = 24 * P ^ γ * ((2:ℝ) ^ j) ^ (γ - 1) * (1 / (q j : ℝ)) ^ (1 + γ) := by
        rw [Real.mul_rpow (by positivity) P0.le, Real.rpow_add (by have := qp j; positivity), Real.rpow_one, Real.rpow_sub_one (by positivity)]; field_simp; norm_num; ring
      rw [e1, ratio_pow, ← hz]
      have := fine j (1 + γ) (by linarith) 2 (by push_cast; linarith)
      calc _ ≤ 24 * P ^ γ * z ^ (8 * j) * (A * (1 / z ^ (2 * j * 2))) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [show 8 * j = 4 * j + 2 * j * 2 by ring, pow_add]; field_simp
    have sE : ∀ j, 12 * (2 * (2 / 2 ^ j) / q j) ^ 2 * (1 / (q j : ℝ)) ^ γ * (2 ^ j * P) ^ (1 + γ) ≤ 192 * P ^ (1 + γ) * B * z ^ (2 * j) := fun j => by
      have e1 : 12 * (2 * (2 / 2 ^ j) / q j) ^ 2 * (1 / (q j : ℝ)) ^ γ * (2 ^ j * P) ^ (1 + γ) = 192 * P ^ (1 + γ) * ((2:ℝ) ^ j) ^ (γ - 1) * (1 / (q j : ℝ)) ^ (2 + γ) := by
        rw [Real.mul_rpow (by positivity) P0.le, Real.rpow_add (by have := qp j; positivity : 0 < 1 / (q j : ℝ)), Real.rpow_two, Real.rpow_sub_one (by positivity), Real.rpow_add (by positivity : (0:ℝ) < 2 ^ j), Real.rpow_one]; field_simp; norm_num; ring
      rw [e1, ratio_pow, ← hz]
      have := fine j (2 + γ) (by linarith) 3 (by push_cast; linarith)
      calc _ ≤ 192 * P ^ (1 + γ) * z ^ (8 * j) * (B * (1 / z ^ (2 * j * 3))) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [show 8 * j = 2 * j + 2 * j * 3 by ring, pow_add]; field_simp
    have C1 : 1000 * (1 / (1 - z) ^ 2) ≤ shellConst γ := by
      unfold shellConst; rw [← hz]; have : 0 ≤ 1000 / (1 - γ) := by positivity
      linarith [show 1000 * (1 / (1 - z) ^ 2) = 1000 / (1 - z) ^ 2 by ring]
    refine ⟨fun r => ?_, ?_⟩
    · have e1 : ∑ s, (b' s - b s) * signPower γ (r - x s) = ∑ j ∈ range (L + 1), ∑ s, μ j s * signPower γ (r - x s) + ∑ s, τ s * signPower γ (r - x s) := by
        rw [sum_comm, ← sum_add_distrib]; refine sum_congr rfl fun s _ => ?_
        rw [← sum_mul, ← add_mul]; congr 1; exact (parts (L + 1) s).symm
      rw [e1]
      calc _ ≤ ∑ j ∈ range (L + 1), 24 * P ^ γ * A * z ^ (4 * j) + 4 * P ^ γ * A := (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ((hs j (mem_range.1 hj)).2.1 r).trans (sK j))) ((tl.1 r).trans tK))
        _ ≤ 24 * P ^ γ * A * (1 / (1 - z)) + 4 * P ^ γ * A := by rw [← mul_sum]; exact add_le_add (mul_le_mul_of_nonneg_left (zz4 _) (by positivity)) le_rfl
        _ = (24 * (1 / (1 - z)) + 4) * (P ^ γ * A) := by ring
        _ ≤ shellConst γ * (P ^ γ * A) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    · let μ' : ℕ → S → ℝ := fun j => if j < L + 1 then μ j else τ
      let a : ℕ → ℝ := fun j => if j < L + 1 then (1 - z) / 2 * z ^ j else 1 / 2
      let E : ℕ → ℝ := fun j => if j < L + 1 then 192 * P ^ (1 + γ) * B * z ^ (2 * j) else 16 * P ^ (1 + γ) * B
      have w1 : 0 < 1 - z := by linarith
      have key := energy_split h0 h1 x (L + 2) μ' (fun j hj => by
        by_cases c : j < L + 1
        · simp only [μ', if_pos c]; exact (hs j c).1
        · simp only [μ', if_neg c]; exact τ0) a (fun j hj => by simp only [a]; split_ifs <;> positivity) (by
        rw [sum_range_succ, sum_congr rfl fun j hj => if_pos (mem_range.1 hj)]
        simp only [a, lt_irrefl, if_false]
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (geom_le z0.le z1 (L + 1)) (by positivity : 0 ≤ (1 - z) / 2)
        have e : (1 - z) / 2 * (1 / (1 - z)) = 1 / 2 := by field_simp
        linarith) (E := E) fun j hj => by
        by_cases c : j < L + 1
        · simp only [μ', E, if_pos c]; exact (hs j c).2.2.trans (sE j)
        · simp only [μ', E, if_neg c]; exact tl.2.trans tE
      have tot : ∀ s, ∑ j ∈ range (L + 2), μ' j s = b' s - b s := fun s => by
        rw [sum_range_succ, sum_congr rfl fun j hj => show μ' j s = μ j s by simp only [μ', if_pos (mem_range.1 hj)]]
        have : μ' (L + 1) s = τ s := by simp only [μ', lt_irrefl, if_false]
        rw [this]; exact parts (L + 1) s
      simp only [tot] at key
      refine le_trans (neg_le_neg ?_) key
      rw [sum_range_succ, sum_congr rfl fun j hj => show E j / a j = 384 * P ^ (1 + γ) * B * (1 / (1 - z)) * z ^ j by
        simp only [E, a, if_pos (mem_range.1 hj)]; rw [show 2 * j = j + j by ring, pow_add]; field_simp; norm_num]
      have last : E (L + 1) / a (L + 1) = 32 * P ^ (1 + γ) * B := by simp only [E, a, lt_irrefl, if_false]; ring
      rw [last, ← mul_sum]
      calc _ ≤ 384 * P ^ (1 + γ) * B * (1 / (1 - z)) * (1 / (1 - z)) + 32 * P ^ (1 + γ) * B := add_le_add (mul_le_mul_of_nonneg_left (geom_le z0.le z1 _) (by positivity)) le_rfl
        _ = (384 * (1 / (1 - z) ^ 2) + 32) * (P ^ (1 + γ) * B) := by field_simp
        _ ≤ shellConst γ * (P ^ (1 + γ) * B) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

end BlendAudit
