import BlendAudit.GainCurve

/-!
# Average precision: `12 (m + 1)` groups lose at most `14 / (p m²)`

Values are put into cells. A cell with two or more values lies within a score interval of length
`1/m` and between two depths `(j/m)²` and `((j+1)/m)²`. If two laws agree on the mass and the
first moment of every cell, their gain curves differ by at most (cell mass) × (cell length).
-/

open Finset MeasureTheory

namespace BlendAudit

section cells
variable {n : ℕ} {x b b' : Fin n → ℝ}

/-- Two laws have the same mass and first moment in every cell. -/
def Match (x b b' : Fin n → ℝ) (κ : Fin n → ℕ) : Prop :=
  ∀ c, (∑ s, if κ s = c then b s else 0) = (∑ s, if κ s = c then b' s else 0) ∧
    (∑ s, if κ s = c then x s * b s else 0) = ∑ s, if κ s = c then x s * b' s else 0

lemma Match.symm {κ : Fin n → ℕ} (h : Match x b b' κ) : Match x b' b κ :=
  fun c => ⟨(h c).1.symm, (h c).2.symm⟩

/-- Masses and moments below a cell agree too. -/
lemma sum_below (κ : Fin n → ℕ) (f g : Fin n → ℝ)
    (h : ∀ c, (∑ s, if κ s = c then f s else 0) = ∑ s, if κ s = c then g s else 0) (c : ℕ) :
    (∑ s, if κ s < c then f s else 0) = ∑ s, if κ s < c then g s else 0 := by
  have key : ∀ f : Fin n → ℝ, (∑ s, if κ s < c then f s else 0) =
      ∑ d ∈ range c, ∑ s, if κ s = d then f s else 0 := fun f => by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_ite_eq (range c) (κ s) fun _ => f s]
    simp
  rw [key, key]
  exact sum_congr rfl fun d _ => h d

/-- Excess inside the cell of `k`. -/
noncomputable def inner (x b : Fin n → ℝ) (κ : Fin n → ℕ) (k : Fin n) : ℝ :=
  ∑ s, if κ s = κ k then b s * max (x s - x k) 0 else 0

lemma excess_split (hx : StrictAnti x) (κ : Fin n → ℕ) (hκ : Monotone κ) (k : Fin n) :
    excess x b (x k) = (∑ s, if κ s < κ k then x s * b s else 0)
      - x k * (∑ s, if κ s < κ k then b s else 0) + inner x b κ k := by
  rw [excess, inner, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases lt_trichotomy (κ s) (κ k) with h | h | h
  · have h1 : s < k := by
      by_contra h2
      exact absurd (hκ (not_lt.mp h2)) (not_le.mpr h)
    have := hx h1
    rw [max_eq_left (by linarith)]
    simp only [h, h.ne, if_true, if_false]; ring
  · simp [h]
  · have h1 : k < s := by
      by_contra h2
      exact absurd (hκ (not_lt.mp h2)) (not_le.mpr h)
    have := hx h1
    rw [max_eq_right (by linarith)]
    simp [h.ne', not_lt.mpr h.le]

/-- Two matched laws: one gain curve is above the other by at most the excess in one cell. -/
lemma gain_sub_le (hx : StrictAnti x) (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1)
    (hb' : ∀ t, 0 ≤ b' t) (h1' : ∑ t, b' t = 1) (κ : Fin n → ℕ) (hκ : Monotone κ)
    (hm : Match x b b' κ) (k : Fin n) {u : ℝ} (h0 : cum b' k ≤ u) (hu : u ≤ cum b' (k + 1)) :
    gain x b u ≤ gain x b' u + inner x b κ k := by
  have hu0 : 0 ≤ u := (cum_nonneg hb' k).trans h0
  have hu1 : u ≤ 1 := hu.trans (by rw [← h1', ← cum_top]; exact cum_mono hb' k.2)
  have e1 := gain_le_excess (x := x) hb h1 hu0 hu1 (x k)
  have e2 := gain_eq_excess hx hb' h1' k h0 hu
  have e3 := excess_split (b := b) hx κ hκ k
  have e4 := excess_split (b := b') hx κ hκ k
  have e5 := sum_below κ b b' (fun c => (hm c).1) (κ k)
  have e6 := sum_below κ (fun s => x s * b s) (fun s => x s * b' s) (fun c => (hm c).2) (κ k)
  have e7 : 0 ≤ inner x b' κ k := sum_nonneg fun s _ => by
    split_ifs
    · exact mul_nonneg (hb' s) (le_max_right _ _)
    · exact le_rfl
  rw [e5, e6] at e3
  linarith

/-! ### The cells -/

/-- Depth index, on the square root scale. -/
noncomputable def dep (m : ℕ) (b : Fin n → ℝ) (i : ℕ) : ℕ := ⌊(m:ℝ) * √(cum b i)⌋₊

/-- Cell of a value: depth where it starts, depth where it ends, and position of the score. -/
noncomputable def cell (m : ℕ) (x b : Fin n → ℝ) (s : Fin n) : ℕ :=
  dep m b s + dep m b (s + 1) + (m - ⌊(m:ℝ) * x s⌋₊)

lemma dep_mono (m : ℕ) (hb : ∀ t, 0 ≤ b t) : Monotone (dep m b) := fun i j h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (cum_mono hb h)) (Nat.cast_nonneg m))

lemma pos_mono (m : ℕ) (hx : StrictAnti x) : Monotone fun s => m - ⌊(m:ℝ) * x s⌋₊ :=
  fun _ _ h => Nat.sub_le_sub_left
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (hx.antitone h) (Nat.cast_nonneg m))) m

lemma cell_mono (m : ℕ) (hx : StrictAnti x) (hb : ∀ t, 0 ≤ b t) : Monotone (cell m x b) :=
  fun s t h => Nat.add_le_add (Nat.add_le_add (dep_mono m hb h)
    (dep_mono m hb (Nat.succ_le_succ h))) (pos_mono m hx h)

lemma dep_le (m : ℕ) (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) {i : ℕ} (hi : i ≤ n) :
    dep m b i ≤ m := by
  refine Nat.floor_le_of_le ?_
  have h2 : cum b i ≤ 1 := by rw [← h1, ← cum_top]; exact cum_mono hb hi
  have h3 : √(cum b i) ≤ 1 := Real.sqrt_le_one.mpr h2
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma cell_lt (m : ℕ) (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1) (s : Fin n) :
    cell m x b s < 3 * m + 1 := by
  have e1 := dep_le m hb h1 s.2.le
  have e2 : dep m b (s + 1) ≤ m := dep_le m hb h1 s.2
  simp only [cell]
  omega

/-- All three indices are constant on a cell. -/
lemma cell_const (m : ℕ) (hx : StrictAnti x) (hb : ∀ t, 0 ≤ b t) {s t : Fin n}
    (h : cell m x b s = cell m x b t) : dep m b s = dep m b t ∧ dep m b (s + 1) = dep m b (t + 1) ∧
      m - ⌊(m:ℝ) * x s⌋₊ = m - ⌊(m:ℝ) * x t⌋₊ := by
  simp only [cell] at h
  rcases le_total s t with hst | hst
  · have e1 := dep_mono m hb (show (s:ℕ) ≤ t from hst)
    have e2 := dep_mono m hb (Nat.succ_le_succ (show (s:ℕ) ≤ t from hst))
    have e3 := pos_mono m hx hst
    simp only [Nat.succ_eq_add_one] at e2 e3
    omega
  · have e1 := dep_mono m hb (show (t:ℕ) ≤ s from hst)
    have e2 := dep_mono m hb (Nat.succ_le_succ (show (t:ℕ) ≤ s from hst))
    have e3 := pos_mono m hx hst
    simp only [Nat.succ_eq_add_one] at e2 e3
    omega

/-- Excess inside one cell, for the law that defines the cells or any matched law. -/
lemma inner_le (m : ℕ) (hm1 : 1 ≤ m) (hx : StrictAnti x) (hx0 : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (hb : ∀ t, 0 ≤ b t) (β β' : Fin n → ℝ) (hβ : ∀ t, 0 ≤ β t)
    (hβ' : ∀ t, 0 ≤ β' t)
    (hM : Match x β b (cell m x b)) (hM' : Match x β' b (cell m x b)) (k : Fin n) {u : ℝ}
    (hu : cum β' k ≤ u) :
    inner x β (cell m x b) k ≤ (2 * √u / m + 1 / (m:ℝ) ^ 2) / m := by
  classical
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  set κ := cell m x b with hκd
  have hκ : Monotone κ := cell_mono m hx hb
  by_cases hs : ∃ s, s < k ∧ κ s = κ k
  swap
  · have : inner x β κ k = 0 := sum_eq_zero fun s _ => by
      split_ifs with h
      · have h2 : k ≤ s := by
          by_contra h3
          exact hs ⟨s, not_le.mp h3, h⟩
        rw [max_eq_right (by linarith [hx.antitone h2]), mul_zero]
      · rfl
    rw [this]; positivity
  obtain ⟨s₀, hs₀, hc₀⟩ := hs
  set j := dep m b k with hj
  -- start and end depth are both `j` on the whole cell
  have hidx : ∀ s, κ s = κ k → dep m b s = j ∧ dep m b (s + 1) = j := fun s h => by
    obtain ⟨a1, a2, -⟩ := cell_const m hx hb h
    obtain ⟨b1, b2, -⟩ := cell_const m hx hb hc₀
    have b3 : dep m b (s₀ + 1) ≤ dep m b k := dep_mono m hb (Nat.succ_le_of_lt hs₀)
    have b4 : dep m b s₀ ≤ dep m b (s₀ + 1) := dep_mono m hb (Nat.le_succ _)
    omega
  -- the first and last value of the cell
  let C := univ.filter fun s => κ s = κ k
  have hCne : C.Nonempty := ⟨k, by simp [C]⟩
  set f := C.min' hCne with hf
  set l := C.max' hCne with hl
  have hfC : κ f = κ k := by simpa [C] using C.min'_mem hCne
  have hlC : κ l = κ k := by simpa [C] using C.max'_mem hCne
  have hcumf : cum b f = ∑ s, if κ s < κ k then b s else 0 := sum_congr rfl fun s _ => by
    have : (s.val < f.val) ↔ κ s < κ k := by
      constructor
      · intro h
        refine lt_of_le_of_ne (hfC ▸ hκ (show s ≤ f from h.le)) fun e => ?_
        exact absurd (C.min'_le s (by simp [C, e])) (not_le.mpr h)
      · intro h
        by_contra h2
        exact absurd (hfC ▸ hκ (show f ≤ s from not_lt.mp h2)) (not_le.mpr h)
    simp only [this]
  have hstart : ((j:ℝ) / m) ^ 2 ≤ cum b f := by
    have h1 : (j:ℝ) ≤ m * √(cum b f) := by
      rw [← (hidx f hfC).1]; exact Nat.floor_le (by positivity)
    have h2 : (j:ℝ) / m ≤ √(cum b f) := by rw [div_le_iff₀ hm0]; linarith
    calc ((j:ℝ) / m) ^ 2 ≤ √(cum b f) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := Real.sq_sqrt (cum_nonneg hb _)
  have hend : cum b (l + 1) ≤ (((j:ℝ) + 1) / m) ^ 2 := by
    have h1 : (m:ℝ) * √(cum b (l + 1)) < j + 1 := by
      rw [← (hidx l hlC).2]; exact Nat.lt_floor_add_one _
    have h2 : √(cum b (l + 1)) ≤ ((j:ℝ) + 1) / m := by rw [le_div_iff₀ hm0]; linarith
    calc cum b (l + 1) = √(cum b (l + 1)) ^ 2 := (Real.sq_sqrt (cum_nonneg hb _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hmass : (∑ s, if κ s = κ k then b s else 0) ≤ cum b (l + 1) - cum b f := by
    rw [cum, cum, ← sum_sub_distrib]
    refine sum_le_sum fun s _ => ?_
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · exact absurd (C.min'_le s (by simp [C, h1])) (not_le.mpr h3)
    · linarith
    · exact absurd (Nat.lt_succ_of_le (C.le_max' s (by simp [C, h1]))) h2
    · exact absurd (Nat.lt_succ_of_le (C.le_max' s (by simp [C, h1]))) h2
    · linarith
    · linarith [hb s]
    · have : f ≤ l := C.min'_le _ (C.max'_mem hCne)
      exact absurd (Nat.lt_succ_of_lt (lt_of_lt_of_le h3 this)) h2
    · linarith
  -- depth is at least where the cell starts
  have hju : (j:ℝ) / m ≤ √u := by
    have h1 : cum b f ≤ cum β' k := by
      rw [hcumf, ← sum_below κ β' b (fun c => (hM' c).1) (κ k)]
      refine sum_le_sum fun s _ => ?_
      split_ifs with h2 h3 h3
      · exact le_rfl
      · exact absurd (hκ (show k ≤ s from not_lt.mp h3)) (not_le.mpr h2)
      · exact hβ' s
      · exact le_rfl
    exact Real.le_sqrt_of_sq_le (hstart.trans (h1.trans hu))
  have hlen : ∀ s, κ s = κ k → max (x s - x k) 0 ≤ 1 / m := fun s h => by
    obtain ⟨-, -, a3⟩ := cell_const m hx hb h
    have fl : ∀ t, ⌊(m:ℝ) * x t⌋₊ ≤ m := fun t =>
      Nat.floor_le_of_le (by nlinarith [hx1 t])
    have e : ⌊(m:ℝ) * x s⌋₊ = ⌊(m:ℝ) * x k⌋₊ := by
      have := fl s; have := fl k; omega
    have h1 : (⌊(m:ℝ) * x k⌋₊:ℝ) ≤ m * x k := Nat.floor_le (mul_nonneg hm0.le (hx0 k))
    have h2 : (m:ℝ) * x s < ⌊(m:ℝ) * x k⌋₊ + 1 := by rw [← e]; exact Nat.lt_floor_add_one _
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ hm0]; linarith
  calc inner x β κ k ≤ ∑ s, (if κ s = κ k then β s else 0) * (1 / m) := by
        refine sum_le_sum fun s _ => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hlen s h) (hβ s)
        · simp
    _ = (∑ s, if κ s = κ k then b s else 0) / m := by
        rw [← sum_mul, (hM (κ k)).1]; ring
    _ ≤ ((((j:ℝ) + 1) / m) ^ 2 - ((j:ℝ) / m) ^ 2) / m := by
        gcongr
        linarith
    _ = (2 * ((j:ℝ) / m) / m + 1 / (m:ℝ) ^ 2) / m := by field_simp; ring
    _ ≤ _ := by gcongr

/-- **Matched blends have close gain curves**, at every depth. -/
theorem gain_close (m : ℕ) (hm1 : 1 ≤ m) (hx : StrictAnti x) (hx0 : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1)
    (hb' : ∀ t, 0 ≤ b' t) (h1' : ∑ t, b' t = 1) (hM : Match x b' b (cell m x b))
    {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1) :
    |gain x b' u - gain x b u| ≤ (2 * √u / m + 1 / (m:ℝ) ^ 2) / m := by
  have hκ : Monotone (cell m x b) := cell_mono m hx hb
  have hr : Match x b b (cell m x b) := fun _ => ⟨rfl, rfl⟩
  obtain ⟨k, hk0, hk1⟩ := exists_value h1 h0 hu
  obtain ⟨k', hk0', hk1'⟩ := exists_value h1' h0 hu
  have e1 := gain_sub_le hx hb' h1' hb h1 _ hκ hM k hk0 hk1
  have e2 := gain_sub_le hx hb h1 hb' h1' _ hκ hM.symm k' hk0' hk1'
  have e3 := inner_le m hm1 hx hx0 hx1 hb b' b hb' hb hM hr k hk0
  have e4 := inner_le m hm1 hx hx0 hx1 hb b b' hb hb' hr hM k' hk0'
  rw [abs_le]
  constructor <;> linarith

/-- **Average precision of matched blends** agrees up to `7 / m²`, in the scale of `apNum`. -/
theorem apNum_close (m : ℕ) (hm1 : 1 ≤ m) (hx : StrictAnti x) (hx0 : ∀ t, 0 ≤ x t)
    (hx1 : ∀ t, x t ≤ 1) (hb : ∀ t, 0 ≤ b t) (h1 : ∑ t, b t = 1)
    (hb' : ∀ t, 0 ≤ b' t) (h1' : ∑ t, b' t = 1) (hM : Match x b' b (cell m x b))
    (hp : ∑ t, x t * b' t = ∑ t, x t * b t) :
    |apNum x b' - apNum x b| ≤ 7 / (m:ℝ) ^ 2 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hm2 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  set e : ℝ := 1 / (m:ℝ) ^ 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; nlinarith
  rw [apNum_eq hb' h1' hx0 hx1, apNum_eq hb h1 hx0 hx1, hp]
  set G : ℝ → ℝ := fun u => (gain x b' u / u) ^ 2 - (gain x b u / u) ^ 2 with hG
  have hI : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ 1 → IntervalIntegrable G volume c d :=
    fun hc hcd hd => (sq_integrable hb' h1' hx0 hx1 hc hcd hd).sub
      (sq_integrable hb h1 hx0 hx1 hc hcd hd)
  have hdiff : (∫ u in (0:ℝ)..1, (gain x b' u / u) ^ 2) - ∫ u in (0:ℝ)..1, (gain x b u / u) ^ 2
      = (∫ u in (0:ℝ)..e, G u) + ∫ u in e..1, G u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI le_rfl he0.le he1)
      (hI he0.le he1 le_rfl)]
    exact (intervalIntegral.integral_sub (sq_integrable hb' h1' hx0 hx1 le_rfl zero_le_one le_rfl)
      (sq_integrable hb h1 hx0 hx1 le_rfl zero_le_one le_rfl)).symm
  -- precision lies between 0 and 1
  have pr : ∀ β : Fin n → ℝ, (∀ t, 0 ≤ β t) → ∑ t, β t = 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      0 ≤ gain x β u / u ∧ gain x β u / u ≤ 1 := fun β h2 h3 u hu0 hu1 =>
    ⟨div_nonneg (gain_nonneg hx0 u) hu0.le, by
      rw [div_le_one hu0]; exact gain_le h2 h3 hx1 hu0.le hu1⟩
  have p1 : |∫ u in (0:ℝ)..e, G u| ≤ e := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := e) (f := G) (C := 1)
      fun u hu => by
        rw [Set.uIoc_of_le he0.le] at hu
        obtain ⟨a1, a2⟩ := pr b' hb' h1' u hu.1 (hu.2.trans he1)
        obtain ⟨a3, a4⟩ := pr b hb h1 u hu.1 (hu.2.trans he1)
        show |(gain x b' u / u) ^ 2 - (gain x b u / u) ^ 2| ≤ 1
        rw [abs_le]
        constructor <;> nlinarith
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos he0, one_mul] at this
    exact this
  have p2 : |∫ u in e..1, G u| ≤ 12 * e := by
    have hJ : IntervalIntegrable (fun u : ℝ => 6 * e * u ^ (-(1/2) : ℝ)) volume e 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le he1
      (Filter.Eventually.of_forall fun u hu => ?_) hJ (f := G)
    · rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num)),
        Real.one_rpow, Real.norm_eq_abs] at h2
      refine h2.trans ?_
      have : 0 ≤ e ^ (-(1/2) + 1 : ℝ) := Real.rpow_nonneg he0.le _
      have h3 : (1 - e ^ (-(1/2) + 1 : ℝ)) / (-(1/2) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      nlinarith
    · have hu0 : 0 < u := he0.trans hu.1
      obtain ⟨a1, a2⟩ := pr b' hb' h1' u hu0 hu.2
      obtain ⟨a3, a4⟩ := pr b hb h1 u hu0 hu.2
      have hs0 : 0 < √u := Real.sqrt_pos.mpr hu0
      have hs2 : √u ^ 2 = u := Real.sq_sqrt hu0.le
      have hsm : 1 / m ≤ √u := Real.le_sqrt_of_sq_le (by
        rw [div_pow, one_pow]; exact hu.1.le)
      have h3 := gain_close m hm1 hx hx0 hx1 hb h1 hb' h1' hM hu0.le hu.2
      have h4 : |gain x b' u / u - gain x b u / u| ≤ 3 * e * (√u)⁻¹ := by
        rw [← sub_div, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
        refine h3.trans ?_
        have h5 : 3 * e * (√u)⁻¹ * u = 3 * e * √u := by
          rw [mul_assoc]; congr 1; rw [inv_mul_eq_div, div_eq_iff hs0.ne', ← pow_two, hs2]
        rw [h5]
        have h6 : (2 * √u / m + 1 / (m:ℝ) ^ 2) / m = e * (2 * √u + 1 / m) := by
          rw [he]; field_simp
        rw [h6]
        nlinarith
      have h5 : u ^ (-(1/2) : ℝ) = (√u)⁻¹ := by
        rw [Real.rpow_neg hu0.le, Real.sqrt_eq_rpow]
      rw [h5]
      show |(gain x b' u / u) ^ 2 - (gain x b u / u) ^ 2| ≤ 6 * e * (√u)⁻¹
      have h6 : (gain x b' u / u) ^ 2 - (gain x b u / u) ^ 2 =
          (gain x b' u / u - gain x b u / u) * (gain x b' u / u + gain x b u / u) := by ring
      rw [h6, abs_mul, abs_of_nonneg (add_nonneg a1 a3)]
      have h7 := abs_nonneg (gain x b' u / u - gain x b u / u)
      nlinarith
  rw [abs_le] at p1 p2
  have h7 : 7 / (m:ℝ) ^ 2 = 7 * e := by rw [he]; ring
  rw [h7, abs_le]
  constructor <;> linarith

end cells

/-! ### Two models -/

section audit
variable {ι : Type*} [Fintype ι] {n n' : ℕ}

/-- Average precision of a calibrated score on a blend, ties broken at random. The values
are listed from the highest to the lowest. -/
noncomputable def Model.ap (M : Model ι (Fin n)) (w : ι → ℝ) : ℝ :=
  apNum M.x (M.βw w) / M.prev w

lemma Model.βw_nonneg (M : Model ι (Fin n)) {w : ι → ℝ} (hw : ∀ g, 0 ≤ w g) (s) :
    0 ≤ M.βw w s :=
  sum_nonneg fun g _ => mul_nonneg (hw g) (add_nonneg (M.pos_nonneg g s) (M.neg_nonneg g s))

lemma Model.prev_eq (M : Model ι (Fin n)) (w : ι → ℝ) :
    M.prev w = ∑ s, M.x s * M.βw w s := by
  simp only [Model.prev, Model.βw, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun g _ => by
    rw [M.calibrated g s, Model.β]; ring

/-- A small blend with the masses and moments of `w` on given cells, for both models. -/
theorem exists_matched (A : Model ι (Fin n)) (B : Model ι (Fin n')) (κ : Fin n → ℕ)
    (κ' : Fin n' → ℕ) (N : ℕ) (hκ : ∀ s, κ s < N) (hκ' : ∀ s, κ' s < N) (w : ι → ℝ)
    (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 4 * N ∧ Match A.x (A.βw v) (A.βw w) κ ∧
      Match B.x (B.βw v) (B.βw w) κ' := by
  classical
  let J := (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)
  let ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl (.inl c) => lin fun g => ∑ s, if κ s = c then A.β g s else 0
    | .inl (.inr c) => lin fun g => ∑ s, if κ s = c then A.x s * A.β g s else 0
    | .inr (.inl c) => lin fun g => ∑ s, if κ' s = c then B.β g s else 0
    | .inr (.inr c) => lin fun g => ∑ s, if κ' s = c then B.x s * B.β g s else 0
  have e : ∀ {q : ℕ} (M : Model ι (Fin q)) (κ₀ : Fin q → ℕ) (c : ℕ) (v : ι → ℝ),
      lin (fun g => ∑ s, if κ₀ s = c then M.β g s else 0) v =
        ∑ s, if κ₀ s = c then M.βw v s else 0 := fun M κ₀ c v => by
    simp only [lin_apply, mul_sum, Model.βw]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have e' : ∀ {q : ℕ} (M : Model ι (Fin q)) (κ₀ : Fin q → ℕ) (c : ℕ) (v : ι → ℝ),
      lin (fun g => ∑ s, if κ₀ s = c then M.x s * M.β g s else 0) v =
        ∑ s, if κ₀ s = c then M.x s * M.βw v s else 0 := fun M κ₀ c v => by
    simp only [lin_apply, mul_sum, Model.βw]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    split_ifs
    · exact sum_congr rfl fun g _ => by ring
    · simp
  have htot : ∀ v : ι → ℝ, ∑ c : Fin N, ℓ (.inl (.inl c)) v = ∑ g, v g := fun v => by
    have h1 : ∀ s, (∑ c : Fin N, if κ s = (c : ℕ) then A.βw v s else 0) = A.βw v s := fun s => by
      rw [Finset.sum_eq_single ⟨κ s, hκ s⟩]
      · simp
      · intro c _ hc
        rw [if_neg fun h => hc (Fin.ext h.symm)]
      · simp
    calc ∑ c : Fin N, ℓ (.inl (.inl c)) v
        = ∑ c : Fin N, ∑ s, if κ s = (c : ℕ) then A.βw v s else 0 := sum_congr rfl fun c _ => e A κ c v
      _ = ∑ s, A.βw v s := by rw [sum_comm]; exact sum_congr rfl fun s _ => h1 s
      _ = ∑ g, ∑ s, v g * A.β g s := by simp only [Model.βw]; rw [sum_comm]
      _ = _ := sum_congr rfl fun g _ => by
        have : ∑ s, A.β g s = 1 := A.mass g
        rw [← mul_sum, this, mul_one]
  obtain ⟨v, hv0, hv1, hv2, -⟩ := sparse_of_convexOn' ℓ (fun d hd h => by
      by_contra hne
      have := sum_pos_of_ne_zero d hd hne
      rw [← htot, sum_eq_zero fun c _ => h (.inl (.inl c))] at this
      exact lt_irrefl _ this) (fun _ => 0) w hw.1
    (convexOn_const 0 (by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have := mul_nonneg ha (hx.1 i)
        have := mul_nonneg hb (hy.1 i)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]))
  have zero : ∀ {q : ℕ} (κ₀ : Fin q → ℕ) (hκ₀ : ∀ s, κ₀ s < N) (c : ℕ) (_ : ¬ c < N)
      (f : Fin q → ℝ), (∑ s, if κ₀ s = c then f s else 0) = 0 := fun κ₀ hκ₀ c hc f =>
    sum_eq_zero fun s _ => if_neg fun h => hc (by rw [← h]; exact hκ₀ s)
  refine ⟨v, ⟨hv0, by rw [← htot v, ← hw.2, ← htot w]; exact sum_congr rfl fun c _ => hv1 (.inl (.inl c))⟩,
    hv2.trans (by simp [J]; omega), fun c => ?_, fun c => ?_⟩
  · by_cases hc : c < N
    · have h1 := hv1 (.inl (.inl ⟨c, hc⟩))
      have h2 := hv1 (.inl (.inr ⟨c, hc⟩))
      simp only [ℓ, e, e'] at h1 h2
      exact ⟨h1, h2⟩
    · simp only [zero κ hκ c hc, and_self]
  · by_cases hc : c < N
    · have h1 := hv1 (.inr (.inl ⟨c, hc⟩))
      have h2 := hv1 (.inr (.inr ⟨c, hc⟩))
      simp only [ℓ, e, e'] at h1 h2
      exact ⟨h1, h2⟩
    · simp only [zero κ' hκ' c hc, and_self]

/-- Matched on every cell means equal outcome rates. -/
lemma Match.moment {q N : ℕ} {x b b' : Fin q → ℝ} {κ : Fin q → ℕ} (hκ : ∀ s, κ s < N)
    (h : Match x b b' κ) : ∑ s, x s * b s = ∑ s, x s * b' s := by
  have := sum_below κ (fun s => x s * b s) (fun s => x s * b' s) (fun c => (h c).2) N
  simpa [hκ] using this

/-- **The square law for average precision.** For two calibrated scores with ties broken at
random, some blend of at most `12 m + 4` groups has the outcome rate `p` of `w` and loses at
most `14 / (p m²)` of the lead of `B` on `w`. Its gain curves are within `3 / m²` of those of
`w` at every depth. -/
theorem average_precision_law (A : Model ι (Fin n)) (B : Model ι (Fin n'))
    (hA : StrictAnti A.x) (hB : StrictAnti B.x) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (w : ι → ℝ) (hw : IsBlend w) (hp : 0 < B.prev w) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 12 * m + 4 ∧ B.prev v = B.prev w ∧
      B.ap w - A.ap w - 14 / (B.prev w * (m:ℝ) ^ 2) ≤ B.ap v - A.ap v ∧
      ∀ u, 0 ≤ u → u ≤ 1 →
        |gain A.x (A.βw v) u - gain A.x (A.βw w) u| ≤ 3 / (m:ℝ) ^ 2 ∧
        |gain B.x (B.βw v) u - gain B.x (B.βw w) u| ≤ 3 / (m:ℝ) ^ 2 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a0 := A.βw_nonneg hw.1
  have b0 := B.βw_nonneg hw.1
  have a1 := A.sum_βw hw
  have b1 := B.sum_βw hw
  have cA := cell_lt (x := A.x) m a0 a1
  have cB := cell_lt (x := B.x) m b0 b1
  obtain ⟨v, hv, hcard, mA, mB⟩ := exists_matched A B _ _ (3 * m + 1) cA cB w hw
  have pA := mA.moment cA
  have pB := mB.moment cB
  have eB : B.prev v = B.prev w := by rw [B.prev_eq, B.prev_eq, pB]
  have eA : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have kA := apNum_close m hm hA A.x_nonneg A.x_le_one a0 a1 (A.βw_nonneg hv.1) (A.sum_βw hv) mA pA
  have kB := apNum_close m hm hB B.x_nonneg B.x_le_one b0 b1 (B.βw_nonneg hv.1) (B.sum_βw hv) mB pB
  have small : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (2 * √u / m + 1 / (m:ℝ) ^ 2) / m ≤ 3 / (m:ℝ) ^ 2 :=
    fun u _ hu => by
      have h1 : √u ≤ 1 := Real.sqrt_le_one.mpr hu
      have h2 : (2 * √u / m + 1 / (m:ℝ) ^ 2) / m = (2 * √u + 1 / m) / (m:ℝ) ^ 2 := by
        field_simp
      rw [h2]
      have h3 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm1
      gcongr
      linarith
  refine ⟨v, hv, by omega, eB, ?_, fun u h0 h1 =>
    ⟨(gain_close m hm hA A.x_nonneg A.x_le_one a0 a1 (A.βw_nonneg hv.1) (A.sum_βw hv) mA h0
      h1).trans (small u h0 h1),
     (gain_close m hm hB B.x_nonneg B.x_le_one b0 b1 (B.βw_nonneg hv.1) (B.sum_βw hv) mB h0
      h1).trans (small u h0 h1)⟩⟩
  have e14 : 14 / (B.prev w * (m:ℝ) ^ 2) = 14 / (m:ℝ) ^ 2 / B.prev w := by
    rw [div_div, mul_comm]
  simp only [Model.ap]
  rw [eA, eA, eB, e14, ← sub_div, ← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [abs_le] at kA kB
  have : 14 / (m:ℝ) ^ 2 = 7 / (m:ℝ) ^ 2 + 7 / (m:ℝ) ^ 2 := by ring
  linarith

end audit

end BlendAudit
