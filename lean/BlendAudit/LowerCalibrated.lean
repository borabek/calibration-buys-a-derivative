import BlendAudit.Hidden

/-!
# Calibrated scores: `L` groups are necessary

`B` takes the `n` values `1/(n+1), …, n/(n+1)` and `A` the values `0, 1/2, 1`. Both are calibrated
in every group. There are `n` groups such that `A` wins on every blend of fewer than `n` groups
and `B` wins on a blend of all of them.
-/

open Finset Module

namespace BlendAudit

/-- Rank-one bilinear form. -/
noncomputable def bil {X : Type*} [AddCommGroup X] [Module ℝ X] (f g : X →ₗ[ℝ] ℝ) :
    X →ₗ[ℝ] X →ₗ[ℝ] ℝ := f.smulRight g

@[simp] lemma bil_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (f g : X →ₗ[ℝ] ℝ) (x y : X) :
    bil f g x y = f x * g y := by simp [bil]

/-- A calibrated score from its values and the mass of each group at each value. -/
def Model.ofMass {ι S : Type*} [Fintype S] (x : S → ℝ) (hx : ∀ s, 0 ≤ x s) (hx1 : ∀ s, x s ≤ 1)
    (b : ι → S → ℝ) (hb : ∀ g s, 0 ≤ b g s) (hs : ∀ g, ∑ s, b g s = 1) : Model ι S where
  x := x
  pos g s := x s * b g s
  neg g s := (1 - x s) * b g s
  x_nonneg := hx
  x_le_one := hx1
  pos_nonneg g s := mul_nonneg (hx s) (hb g s)
  neg_nonneg g s := mul_nonneg (sub_nonneg.mpr (hx1 s)) (hb g s)
  mass g := (sum_congr rfl fun s _ => by ring).trans (hs g)
  calibrated g s := by ring

section grid
variable (n : ℕ)

/-- Mass of the lowest `k` values. -/
noncomputable def low (k : Fin (n + 1)) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (if i.val < k.val then (1:ℝ) else 0) • LinearMap.proj i

lemma low_apply (k : Fin (n + 1)) (b : Fin n → ℝ) :
    low n k b = ∑ i : Fin n, if i.val < k.val then b i else 0 := by
  simp only [low, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    ite_mul, one_mul, zero_mul]

/-- Mean of the distribution function on the grid: one minus the outcome rate. -/
noncomputable def avg : (Fin n → ℝ) →ₗ[ℝ] ℝ := (1 / ((n:ℝ) + 1)) • ∑ k, low n k

lemma avg_apply (b : Fin n → ℝ) : avg n b = (∑ k, low n k b) / (n + 1) := by
  simp [avg]; ring

lemma card_above (i : Fin n) : ∑ k : Fin (n + 1), (if i.val < k.val then (1:ℝ) else 0) = n - i := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if i.val < k then (1:ℝ) else 0) (n + 1), sum_boole]
  have : (range (n + 1)).filter (fun k => i.val < k) = Ioc i.val n := by
    ext k; simp only [mem_filter, mem_range, mem_Ioc]; omega
  rw [this, Nat.card_Ioc, Nat.cast_sub i.2.le]

/-- Values of `B`. -/
noncomputable def grid (i : Fin n) : ℝ := ((i:ℝ) + 1) / (n + 1)

lemma mean_grid (b : Fin n → ℝ) : ∑ i, grid n i * b i = ∑ i, b i - avg n b := by
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  have h : ∑ k, low n k b = ∑ i, b i * ((n:ℝ) - i) := by
    simp only [low_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_above n i, mul_sum]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [avg_apply, h, eq_sub_iff_add_eq, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [grid]; field_simp; ring

lemma abs_grid (i j : Fin n) : |grid n i - grid n j| = (∑ k : Fin (n + 1),
    ((if i.val < k.val then (1:ℝ) else 0) - if j.val < k.val then (1:ℝ) else 0) ^ 2) / (n + 1) := by
  wlog h : i.val ≤ j.val generalizing i j
  · rw [abs_sub_comm, this j i (le_of_not_ge h)]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  have hn : (0:ℝ) < n + 1 := by positivity
  have e : ∀ k : Fin (n + 1), ((if i.val < k.val then (1:ℝ) else 0) -
      if j.val < k.val then (1:ℝ) else 0) ^ 2 =
      (if i.val < k.val then (1:ℝ) else 0) - if j.val < k.val then (1:ℝ) else 0 := fun k => by
    by_cases h1 : j.val < k.val
    · simp [h1, lt_of_le_of_lt h h1]
    · by_cases h2 : i.val < k.val <;> simp [h1, h2]
  simp only [e, sum_sub_distrib, card_above]
  have h' : (i:ℝ) ≤ j := by exact_mod_cast h
  rw [abs_of_nonpos]
  · rw [grid, grid]; field_simp; ring
  · rw [grid, grid, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le

lemma gini_grid (b : Fin n → ℝ) :
    ∑ i, ∑ j, |grid n i - grid n j| * b i * b j =
      (2 * (∑ i, b i) * ∑ k, low n k b - 2 * ∑ k, low n k b ^ 2) / (n + 1) := by
  have e : ∀ i j, |grid n i - grid n j| * b i * b j = ∑ k : Fin (n + 1), (
      (if i.val < k.val then b i else 0) * b j + b i * (if j.val < k.val then b j else 0)
      - 2 * ((if i.val < k.val then b i else 0) * if j.val < k.val then b j else 0)) / (n + 1) :=
    fun i j => by
      rw [abs_grid, sum_div, sum_mul, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  have e2 : ∀ k, ∑ i, ∑ j, ((if i.val < k.val then b i else 0) * b j
      + b i * (if j.val < k.val then b j else 0)
      - 2 * ((if i.val < k.val then b i else 0) * if j.val < k.val then b j else 0)) =
      2 * (∑ i, b i) * low n k b - 2 * low n k b ^ 2 := fun k => by
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, low_apply]
    ring
  simp only [e]
  calc _ = ∑ i, ∑ k : Fin (n + 1), ∑ j, (
      (if i.val < k.val then b i else 0) * b j + b i * (if j.val < k.val then b j else 0)
      - 2 * ((if i.val < k.val then b i else 0) * if j.val < k.val then b j else 0)) / (n + 1) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ k : Fin (n + 1), ∑ i, ∑ j, (
      (if i.val < k.val then b i else 0) * b j + b i * (if j.val < k.val then b j else 0)
      - 2 * ((if i.val < k.val then b i else 0) * if j.val < k.val then b j else 0)) / (n + 1) :=
        sum_comm
    _ = ∑ k : Fin (n + 1), (2 * (∑ i, b i) * low n k b - 2 * low n k b ^ 2) / (n + 1) :=
        sum_congr rfl fun k _ => by
          rw [← e2 k, sum_div]; exact sum_congr rfl fun i _ => by rw [sum_div]
    _ = _ := by rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum]

/-- The variance of the distribution function is positive unless there is no mass. -/
lemma var_pos (b : Fin n → ℝ) (hb : b ≠ 0) :
    0 < (∑ k, low n k b ^ 2) / (n + 1) - avg n b ^ 2 := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have h : (∑ k, low n k b ^ 2) / (n + 1) - avg n b ^ 2 =
      (∑ k, (low n k b - avg n b) ^ 2) / (n + 1) := by
    have h1 : ∑ k, low n k b = (n + 1) * avg n b := by rw [avg_apply]; field_simp
    have h2 : ∑ k, (low n k b - avg n b) ^ 2 =
        ∑ k, low n k b ^ 2 - 2 * avg n b * ∑ k, low n k b + (n + 1) * avg n b ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      congr 2
      exact sum_congr rfl fun k _ => by ring
    rw [h2, h1]; field_simp; ring
  rw [h]
  refine div_pos (lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) fun h0 => hb ?_) hn
  have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h0.symm
  have h2 : ∀ k, low n k b = avg n b := fun k => by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (h1 k (mem_univ k)); linarith
  have h3 : avg n b = 0 := by rw [← h2 0, low_apply]; simp
  ext i
  have h4 : low n i.succ b = low n i.castSucc b + b i := by
    have hbi : b i = ∑ j, if j = i then b j else 0 := by simp
    rw [low_apply, low_apply, hbi, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    rcases lt_trichotomy j.val i.val with h | h | h
    · simp [h, h.ne, Nat.lt_succ_of_lt h]
    · simp [h]
    · simp [h.ne', not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]
  rw [h2, h2, h3] at h4
  simpa using h4.symm

end grid

section construction
variable (n : ℕ)

/-- Masses of `B` at its values, and the mass of `A` at one half. -/
abbrev Law := (Fin n → ℝ) × ℝ

noncomputable def q' : Law n →ₗ[ℝ] ℝ := (avg n).comp (LinearMap.fst ℝ _ _)
noncomputable def s' : Law n →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
noncomputable def W' : Law n →ₗ[ℝ] ℝ := (∑ i, LinearMap.proj i).comp (LinearMap.fst ℝ _ _)

/-- Gini difference of `B` over `A` as a quadratic form in the masses. -/
noncomputable def form : Law n →ₗ[ℝ] Law n →ₗ[ℝ] ℝ :=
  (2:ℝ) • bil (q' n) (q' n) - (2 / ((n:ℝ) + 1)) •
    (∑ k, bil ((low n k).comp (LinearMap.fst ℝ _ _)) ((low n k).comp (LinearMap.fst ℝ _ _)))
    + (1 / 2 : ℝ) • bil (s' n) (s' n)

lemma form_apply (x y : Law n) : form n x y = 2 * (avg n x.1 * avg n y.1)
    - 2 / ((n:ℝ) + 1) * (∑ k, low n k x.1 * low n k y.1) + 1 / 2 * (x.2 * y.2) := by
  simp [form, q', s', LinearMap.sum_apply]

/-- What must stay positive: the masses of `B` and of `A`. -/
noncomputable def pos' : Fin n ⊕ Fin 3 → Law n →ₗ[ℝ] ℝ
  | .inl i => (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)
  | .inr 0 => q' n - (1 / 2 : ℝ) • s' n
  | .inr 1 => s' n
  | .inr 2 => W' n - q' n - (1 / 2 : ℝ) • s' n

/-- Masses of `A`. -/
noncomputable def massA (x : Law n) : Fin 3 → ℝ := fun j => pos' n (.inr j) x

lemma massA_sum (x : Law n) : ∑ j, massA n x j = W' n x := by
  simp [Fin.sum_univ_three, massA, pos']; ring

/-- Values of `A`. -/
noncomputable def valA : Fin 3 → ℝ := ![0, 1 / 2, 1]

lemma W'_apply (x : Law n) : W' n x = ∑ i, x.1 i := by simp [W']

lemma giniA' (x : Law n) (h : W' n x = 1) :
    ∑ i, ∑ j, |valA i - valA j| * massA n x i * massA n x j =
      2 * avg n x.1 * (1 - avg n x.1) - x.2 ^ 2 / 2 := by
  have e1 : |(0:ℝ) - 1 / 2| = 1 / 2 := by norm_num
  have e2 : |(1:ℝ) / 2 - 0| = 1 / 2 := by norm_num
  have e3 : |(1:ℝ) / 2 - 1| = 1 / 2 := by norm_num [abs_of_neg]
  have e4 : |(1:ℝ) - 1 / 2| = 1 / 2 := by norm_num [abs_of_pos]
  have m0 : massA n x 0 = avg n x.1 - x.2 / 2 := by simp [massA, pos', q', s']; ring
  have m1 : massA n x 1 = x.2 := by simp [massA, pos', s']
  have m2 : massA n x 2 = 1 - avg n x.1 - x.2 / 2 := by
    have : massA n x 2 = W' n x - avg n x.1 - x.2 / 2 := by simp [massA, pos', q', s']; ring
    rw [this, h]
  simp only [Fin.sum_univ_three, m0, m1, m2, valA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, e1, e2, e3, e4,
    sub_self, abs_zero, zero_sub, abs_neg, sub_zero, abs_one]
  ring

/-- **`n` groups are necessary for calibrated scores.** With `n = m + 1 ≥ 2` values for `B` and
three for `A`, some `n` calibrated groups hide a win of `B` from every blend of `m` groups. -/
theorem calibrated_lower (m : ℕ) (hm : 1 ≤ m) :
    ∃ (A : Model (Fin (m + 1)) (Fin 3)) (B : Model (Fin (m + 1)) (Fin (m + 1))),
      (∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) ∧
      (∀ w, IsBlend w → 0 < B.prev w ∧ B.prev w < 1) ∧
      (∀ w, IsBlend w → (supp w).card ≤ m → B.auroc w < A.auroc w) ∧
      ∃ w, IsBlend w ∧ A.auroc w < B.auroc w := by
  set n := m + 1 with hn
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : (0:ℝ) < n + 1 := by positivity
  -- the uniform law
  let b₀ : Fin n → ℝ := fun _ => 1 / n
  have hlow : ∀ k : Fin (n + 1), low n k b₀ = k / n := fun k => by
    have h1 : low n k b₀ = (∑ i : Fin n, if i.val < k.val then (1:ℝ) else 0) * (1 / n) := by
      rw [low_apply, sum_mul]; exact sum_congr rfl fun i _ => by split_ifs <;> simp [b₀]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => if i < k.val then (1:ℝ) else 0) n, sum_boole]
    have : (range n).filter (fun i => i < k.val) = range k.val := by
      ext i; simp only [mem_filter, mem_range]; have := k.2; omega
    rw [this, card_range]; ring
  have hsumlow : ∑ k, low n k b₀ = (n + 1) / 2 := by
    simp only [hlow, ← sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)) (n + 1)]
    have := Finset.sum_range_id_mul_two (n + 1)
    rw [Nat.add_sub_cancel] at this
    have h2 := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h2
    field_simp; linarith
  have hq0 : avg n b₀ = 1 / 2 := by rw [avg_apply, hsumlow]; field_simp
  have hb0 : b₀ ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    simp [b₀, hn0.ne'] at this
  set v₀ := (∑ k, low n k b₀ ^ 2) / (n + 1) - avg n b₀ ^ 2 with hv0
  have hvpos : 0 < v₀ := var_pos n b₀ hb0
  have hvlt : v₀ < 1 / 4 := by
    have h1 : ∑ k, low n k b₀ ^ 2 < ∑ k, low n k b₀ := by
      refine sum_lt_sum (fun k _ => ?_) ⟨⟨1, by omega⟩, mem_univ _, ?_⟩
      · rw [hlow]
        have h1 : (k:ℝ) / n ≤ 1 := by
          rw [div_le_one hn0]; exact_mod_cast Nat.lt_succ_iff.mp k.2
        have h0 : (0:ℝ) ≤ k / n := by positivity
        nlinarith
      · rw [hlow]
        have h1 : ((1:ℕ):ℝ) / n < 1 := by
          rw [div_lt_one hn0]; exact_mod_cast (by omega : 1 < n)
        have h0 : (0:ℝ) < ((1:ℕ):ℝ) / n := by positivity
        show (((1:ℕ):ℝ) / n) ^ 2 < ((1:ℕ):ℝ) / n
        nlinarith
    rw [hv0, hq0]
    have : (∑ k, low n k b₀ ^ 2) / (n + 1) < 1 / 2 := by
      rw [div_lt_iff₀ hn1]; rw [hsumlow] at h1; linarith
    linarith
  let s₀ := 2 * √v₀
  have hs0 : 0 < s₀ := by positivity
  have hs1 : s₀ < 1 := by
    have : √v₀ < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    simp only [s₀]; linarith
  have hsq : s₀ ^ 2 = 4 * v₀ := by simp only [s₀, mul_pow, Real.sq_sqrt hvpos.le]; ring
  let x₀ : Law n := (b₀, s₀)
  let y : Law n := (0, 1)
  have hW0 : W' n x₀ = 1 := by rw [W'_apply]; simp [x₀, b₀, hn0.ne']
  obtain ⟨z, -, hpos, hW, hneg, w₀, hw₀, hwin⟩ := hidden_normalised (form n) (pos' n) x₀ y
    (by
      rw [form_apply]
      simp only [x₀, ← pow_two]
      rw [hsq, hv0]; field_simp; ring)
    (by
      rw [form_apply, form_apply]
      simp only [x₀, y, map_zero, mul_zero, zero_mul, sum_const_zero]
      linarith)
    (fun e => by
      match e with
      | .inl i => show 0 < b₀ i; simp only [b₀]; positivity
      | .inr 0 => simp [pos', q', s', x₀, hq0]; linarith
      | .inr 1 => simpa [pos', s', x₀] using hs0
      | .inr 2 =>
        have : pos' n (.inr 2) x₀ = W' n x₀ - avg n b₀ - s₀ / 2 := by
          simp [pos', q', s', x₀]; ring
        rw [this, hW0, hq0]; linarith)
    (LinearMap.inl ℝ (Fin n → ℝ) ℝ)
    (fun v hv => by
      have h1 := var_pos n v hv
      rw [form_apply]
      simp only [LinearMap.inl_apply, mul_zero, add_zero, ← pow_two]
      have : 2 / ((n:ℝ) + 1) * ∑ k, low n k v ^ 2 = 2 * ((∑ k, low n k v ^ 2) / (n + 1)) := by ring
      rw [this]; linarith)
    m (by simp [hn]) (W' n)
    (fun x hx => by
      rw [W'_apply]
      exact sum_pos (fun i _ => hx (.inl i)) ⟨⟨0, by omega⟩, mem_univ _⟩)
    ⊤ trivial trivial (fun _ => trivial)
  -- the two scores
  have hval0 : ∀ s, 0 ≤ valA s := fun s => by fin_cases s <;> simp [valA]
  have hval1 : ∀ s, valA s ≤ 1 := fun s => by fin_cases s <;> norm_num [valA]
  have hg0 : ∀ i, 0 ≤ grid n i := fun i => by unfold grid; positivity
  have hg1 : ∀ i, grid n i ≤ 1 := fun i => by
    rw [grid, div_le_one hn1]
    have : ((i.val + 1 : ℕ):ℝ) ≤ n := by exact_mod_cast i.2
    push_cast at this; linarith
  let A := Model.ofMass valA hval0 hval1 (fun g => massA n (z g))
    (fun g s => (hpos g (.inr s)).le) (fun g => by rw [massA_sum, hW])
  let B := Model.ofMass (grid n) hg0 hg1 (fun g => (z g).1)
    (fun g s => (hpos g (.inl s)).le) (fun g => by rw [← W'_apply, hW])
  have pB : ∀ g, ∑ s, B.pos g s = 1 - avg n (z g).1 := fun g => by
    show ∑ s, grid n s * (z g).1 s = _
    rw [mean_grid, ← W'_apply, hW]
  have pA : ∀ g, ∑ s, A.pos g s = 1 - avg n (z g).1 := fun g => by
    show ∑ s, valA s * massA n (z g) s = _
    have : ∑ s, valA s * massA n (z g) s = W' n (z g) - avg n (z g).1 := by
      simp [Fin.sum_univ_three, valA, massA, pos', q', s']
    rw [this, hW]
  have hWb : ∀ w, IsBlend w → W' n (∑ g, w g • z g) = 1 := fun w hw => by
    simp [map_sum, hW, hw.2]
  have hAw : ∀ w, IsBlend w → ∀ s, A.βw w s = massA n (∑ g, w g • z g) s := fun w _ s => by
    simp only [Model.βw, Model.β, massA, map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun g _ => by
      show w g * (valA s * massA n (z g) s + (1 - valA s) * massA n (z g) s) = _
      simp only [massA]; ring
  have hBw : ∀ w, IsBlend w → ∀ s, B.βw w s = (∑ g, w g • z g).1 s := fun w _ s => by
    simp only [Model.βw, Model.β, Prod.fst_sum, Finset.sum_apply]
    exact sum_congr rfl fun g _ => by
      show w g * (grid n s * (z g).1 s + (1 - grid n s) * (z g).1 s) = w g * (z g).1 s
      ring
  have hgap : ∀ w, IsBlend w →
      B.gini w - A.gini w = form n (∑ g, w g • z g) (∑ g, w g • z g) := fun w hw => by
    have h1 : B.gini w = ∑ i, ∑ j, |grid n i - grid n j| * (∑ g, w g • z g).1 i
        * (∑ g, w g • z g).1 j := by simp only [Model.gini, hBw w hw] <;> rfl
    have h2 : A.gini w = ∑ i, ∑ j, |valA i - valA j| * massA n (∑ g, w g • z g) i
        * massA n (∑ g, w g • z g) j := by simp only [Model.gini, hAw w hw] <;> rfl
    have h3 := hWb w hw
    rw [h1, h2, gini_grid, giniA' n _ h3, form_apply, ← W'_apply, h3]
    have h4 : ∑ k, low n k (∑ g, w g • z g).1 = (n + 1) * avg n (∑ g, w g • z g).1 := by
      rw [avg_apply]; field_simp
    rw [h4]
    simp only [← pow_two]
    field_simp; ring
  have hprevA : ∀ w, A.prev w = B.prev w := fun w => by simp only [Model.prev, pA, pB]
  have hprev : ∀ w, IsBlend w → 0 < B.prev w ∧ B.prev w < 1 := fun w hw => by
    have hq : ∀ g, 0 < 1 - avg n (z g).1 ∧ 0 < avg n (z g).1 := fun g => by
      have a0 : 0 < avg n (z g).1 - (z g).2 / 2 := by
        have := hpos g (.inr 0); simp [pos', q', s'] at this; linarith
      have a1 : 0 < (z g).2 := by simpa [pos', s'] using hpos g (.inr 1)
      have a2 : 0 < W' n (z g) - avg n (z g).1 - (z g).2 / 2 := by
        have := hpos g (.inr 2); simp [pos', q', s'] at this; linarith
      rw [hW] at a2
      constructor <;> linarith
    have e : B.prev w = 1 - ∑ g, w g * avg n (z g).1 := by
      simp only [Model.prev, pB, mul_sub, mul_one, sum_sub_distrib, hw.2]
    have hw0 : w ≠ 0 := fun h => by simpa [h] using hw.2
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hw0
    have hg' : 0 < w g := lt_of_le_of_ne (hw.1 g) (Ne.symm hg)
    constructor
    · simp only [Model.prev, pB]
      exact sum_pos' (fun g _ => mul_nonneg (hw.1 g) (hq g).1.le)
        ⟨g, mem_univ g, mul_pos hg' (hq g).1⟩
    · rw [e]
      have : 0 < ∑ g, w g * avg n (z g).1 := sum_pos'
        (fun g _ => mul_nonneg (hw.1 g) (hq g).2.le) ⟨g, mem_univ g, mul_pos hg' (hq g).2⟩
      linarith
  have hdiff : ∀ w, IsBlend w → ∃ c > 0, B.auroc w - A.auroc w =
      form n (∑ g, w g • z g) (∑ g, w g • z g) / c := fun w hw => by
    obtain ⟨h0, h1⟩ := hprev w hw
    refine ⟨4 * (B.prev w * (1 - B.prev w)), by
      have := mul_pos h0 (sub_pos.mpr h1); linarith, ?_⟩
    rw [B.auroc_gini hw h0 h1, A.auroc_gini hw (hprevA w ▸ h0) (hprevA w ▸ h1), hprevA,
      ← hgap w hw]
    ring
  refine ⟨A, B, fun g => by rw [pA, pB], hprev, fun w hw hk => ?_, w₀, hw₀, ?_⟩
  · obtain ⟨c, hc, h⟩ := hdiff w hw
    have := div_neg_of_neg_of_pos (hneg w hw hk) hc
    linarith
  · obtain ⟨c, hc, h⟩ := hdiff w₀ hw₀
    have := div_pos hwin hc
    linarith

end construction

end BlendAudit
