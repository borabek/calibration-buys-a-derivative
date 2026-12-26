import BlendAudit.RareLaw

/-!
# Scores in a union of intervals, upper bound

If the scores lie in `J` intervals of total length `r`, cells are needed inside the intervals only. This gains the factor `r ^ (1 + γ)` in the smooth part and `r ^ γ` in the rough part.
-/

open Finset

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] {γ : ℝ}

/-- A finite set of points as a list that rises strictly. -/
lemma listed_points {P : Finset ℝ} (h01 : ∀ e ∈ P, 0 ≤ e ∧ e ≤ 1) (h0 : (0:ℝ) ∈ P) (h1 : (1:ℝ) ∈ P) :
    ∃ (n : ℕ) (y : ℕ → ℝ), (StrictMono fun i => y i) ∧ y 0 = 0 ∧ y n = 1 ∧ (∀ i ≤ n, y i ∈ P) ∧ ∀ i < n, ∀ e ∈ P, ¬ (y i < e ∧ e < y (i + 1)) := by
  classical
  obtain ⟨n, p, nP, mono, p0, p1, inc, gap⟩ := sorted_points h01 h0 h1
  have hit : ∀ e ∈ P, ∃ j ≤ n, p j = e := fun e he => by
    by_contra c; push Not at c
    have : ∀ i ≤ n, p i < e := fun i => by
      induction i with
      | zero => exact fun _ => lt_of_le_of_ne (by rw [p0]; exact (h01 e he).1) (c 0 (Nat.zero_le n))
      | succ i ih => exact fun hi => lt_of_le_of_ne (not_lt.1 fun h => gap i hi e he ⟨ih (by omega), h⟩) (c _ hi)
    exact absurd (this n le_rfl) (not_lt.2 (by rw [p1]; exact (h01 e he).2))
  have sub : P ⊆ (range (n + 1)).image p := fun e he => by
    obtain ⟨j, hj, rfl⟩ := hit e he; exact mem_image_of_mem _ (mem_range.2 (by omega))
  have eq : P = (range (n + 1)).image p := eq_of_subset_of_card_le sub (card_image_le.trans (by rw [card_range, nP]))
  let y : ℕ → ℝ := fun i => if i ≤ n then p i else p n + (i - n : ℕ)
  have yl : ∀ i ≤ n, y i = p i := fun i hi => ite_eq_left hi
  refine ⟨n, y, strictMono_nat_of_lt_succ fun i => ?_, by rw [yl 0 (Nat.zero_le n), p0], by rw [yl n le_rfl, p1], fun i hi => ?_, fun i hi => ?_⟩
  · rcases lt_trichotomy i n with h | rfl | h
    · rw [yl i h.le, yl (i + 1) h]; exact inc i h
    · rw [yl i le_rfl]; simp only [y]; rw [ite_eq_right (by omega)]
      have : ((i + 1 - i : ℕ) : ℝ) = 1 := by simp
      rw [this]; linarith
    · simp only [y]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have : i - n < i + 1 - n := by omega
      have : ((i - n : ℕ) : ℝ) < (i + 1 - n : ℕ) := by exact_mod_cast this
      linarith
  · rw [yl i hi, eq]; exact mem_image_of_mem _ (mem_range.2 (by omega))
  · rw [yl i hi.le, yl (i + 1) hi]; exact gap i hi

/-- **The energy**, counted by the cells that hold a score. -/
lemma Matched.energy_active {x ν : S → ℝ} {y : ℕ → ℝ} {n : ℕ} {M ℓ : ℝ} (h : Matched x y n M ℓ ν) (mono : StrictMono fun i => y i) (hx : ∀ s, y 0 ≤ x s ∧ x s ≤ y n) (M0 : 0 ≤ M) (hℓ : 0 < ℓ) (h0 : 0 < γ) (h1 : γ < 1)
    (K : Finset ℕ) (hK : ∀ i < n, i ∉ K → ∀ s, ¬ (y i < x s ∧ x s < y (i + 1))) :
    |∑ s, ν s * ∑ t, ν t * |x s - x t| ^ (1 + γ)| ≤ 12 * M ^ 2 * ℓ ^ γ * ℓ * K.card := by
  classical
  let u : ℝ → ℝ := fun r => ∑ t, ν t * |r - x t| ^ (1 + γ)
  have d : ∀ r, HasDerivAt u (∑ t, ν t * ((1 + γ) * signPower γ (r - x t))) r := fun r => by
    refine HasDerivAt.fun_sum fun t _ => HasDerivAt.const_mul _ ?_
    simpa using (deriv_power h0 (r - x t)).comp_sub_const r (x t)
  have q : 0 ≤ 12 * M * ℓ ^ γ := by positivity
  have lip : ∀ r r', |u r - u r'| ≤ 12 * M * ℓ ^ γ * |r - r'| := fun r r' => by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (fun z _ => (d z).hasDerivWithinAt) (fun z _ => ?_) convex_univ (Set.mem_univ r') (Set.mem_univ r)
    have e : ∑ t, ν t * ((1 + γ) * signPower γ (z - x t)) = (1 + γ) * ∑ t, ν t * signPower γ (z - x t) := by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    have p := h.potential mono hx M0 hℓ h0 h1 z
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 + γ)]
    nlinarith [abs_nonneg (∑ t, ν t * signPower γ (z - x t))]
  let e : ℝ → ℝ := fun t => ((K.filter fun j => y j < t).card : ℝ)
  have emono : ∀ {a b : ℝ}, a ≤ b → e a ≤ e b := fun ab => by
    simp only [e]; exact_mod_cast card_le_card fun j hj => by rw [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans_le ab⟩
  have top : e (y n) - e (y 0) ≤ K.card := by
    have a : e (y n) ≤ K.card := by simp only [e]; exact_mod_cast card_filter_le _ _
    have b : 0 ≤ e (y 0) := by simp only [e]; positivity
    linarith
  refine (sum_cells mono hx h.pts u e (M * (12 * M * ℓ ^ γ * ℓ)) fun i hi => ?_).trans ((mul_le_mul_of_nonneg_left top (by positivity)).trans (le_of_eq (by ring)))
  have m : y i < y (i + 1) := mono (Nat.lt_succ_self i)
  by_cases ik : i ∈ K
  · have step : 1 ≤ e (y (i + 1)) - e (y i) := by
      have : (K.filter fun j => y j < y i).card + 1 ≤ (K.filter fun j => y j < y (i + 1)).card := by
        rw [← card_insert_of_notMem (a := i) (by simp)]
        refine card_le_card fun j hj => ?_
        rcases mem_insert.1 hj with rfl | hj
        · exact mem_filter.2 ⟨ik, m⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.trans m⟩
      have : ((K.filter fun j => y j < y i).card : ℝ) + 1 ≤ (K.filter fun j => y j < y (i + 1)).card := by exact_mod_cast this
      simp only [e]; linarith
    have z : ∑ s, inCell x y i ν s * u (x s) = ∑ s, inCell x y i ν s * (u (x s) - u (y i)) := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.mass i hi]; ring
    rw [z]
    calc _ ≤ ∑ s, |inCell x y i ν s| * (12 * M * ℓ ^ γ * ℓ) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by
          rw [abs_mul]
          by_cases c : y i < x s ∧ x s < y (i + 1)
          · refine mul_le_mul_of_nonneg_left ((lip _ _).trans (mul_le_mul_of_nonneg_left ?_ q)) (abs_nonneg _)
            rw [abs_of_pos (by linarith [c.1])]; linarith [c.2, h.short i hi]
          · simp [inCell, c])
      _ ≤ M * (12 * M * ℓ ^ γ * ℓ) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.size i hi) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) step
  · have z : ∑ s, inCell x y i ν s * u (x s) = 0 := sum_eq_zero fun s _ => by simp [inCell, hK i hi ik s]
    rw [z, abs_zero]; exact mul_nonneg (by positivity) (by linarith [emono m.le])

/-- **Conditions inside the intervals.** -/
lemma interval_cells (h0 : 0 ≤ γ) (h1 : γ < 1) {x b : S → ℝ} (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (b0 : ∀ s, 0 ≤ b s) (b1 : ∑ s, b s = 1) {J : ℕ} (l u : Fin J → ℝ) (lu : ∀ j, 0 ≤ l j ∧ l j ≤ u j ∧ u j ≤ 1)
    (inside : ∀ s, ∃ j, l j ≤ x s ∧ x s ≤ u j) {r : ℝ} (r0 : 0 < r) (total : ∑ j, (u j - l j) ≤ r) {m : ℕ} (hm : 1 ≤ m) (Jm : J ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (f : I → S → ℝ), Fintype.card I ≤ 27 * m ∧ ∀ b' : S → ℝ, (∀ s, 0 ≤ b' s) → (∀ i, ∑ s, b' s * f i s = ∑ s, b s * f i s) →
      Small γ x (fun s => b' s - b s) (12 * r ^ γ * (1 / m) ^ (1 + γ)) (432 * r ^ (1 + γ) * (1 / m) ^ (2 + γ)) := by
  classical
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set ℓ := r / m with hℓ
  have ℓ0 : 0 < ℓ := by positivity
  obtain ⟨E, Ec, E01, hE⟩ := cut_set hx b0 b1 hm
  -- the cuts inside the intervals
  let G : Fin J → Finset ℝ := fun j => insert (u j) ((range ⌈(u j - l j) / ℓ⌉₊).image fun t : ℕ => l j + t * ℓ)
  have Gin : ∀ j, ∀ e ∈ G j, l j ≤ e ∧ e ≤ u j := fun j e he => by
    rcases mem_insert.1 he with rfl | he
    · exact ⟨(lu j).2.1, le_rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 he
      have := Nat.lt_ceil.1 (mem_range.1 ht)
      rw [lt_div_iff₀ ℓ0] at this
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) t], by linarith⟩
  have lG : ∀ j, l j ∈ G j := fun j => by
    rcases (lu j).2.1.eq_or_lt with e | e
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.2 ⟨0, mem_range.2 (Nat.ceil_pos.2 (div_pos (by linarith) ℓ0)), by simp⟩)
  let P₁ : Finset ℝ := univ.biUnion G ∪ (E ∪ {0, 1})
  have GP : ∀ j, ∀ e ∈ G j, e ∈ P₁ := fun j e he => mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ j, he⟩)
  have card₁ : P₁.card ≤ 9 * m := by
    have a : (univ.biUnion G).card ≤ 3 * m := by
      have b : (univ.biUnion G).card ≤ ∑ j, (⌈(u j - l j) / ℓ⌉₊ + 1) := card_biUnion_le.trans (sum_le_sum fun j _ => (card_insert_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range _).le) le_rfl))
      have c : ((∑ j, (⌈(u j - l j) / ℓ⌉₊ + 1) : ℕ) : ℝ) ≤ 3 * m := by
        push_cast
        calc _ ≤ ∑ j, ((u j - l j) / ℓ + 2) := sum_le_sum fun j _ => by
              have := Nat.ceil_lt_add_one (div_nonneg (by linarith [(lu j).2.1]) ℓ0.le : 0 ≤ (u j - l j) / ℓ); linarith
          _ = (∑ j, (u j - l j)) / ℓ + J * 2 := by rw [sum_add_distrib, sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ r / ℓ + m * 2 := add_le_add (div_le_div_of_nonneg_right total ℓ0.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Jm) (by norm_num))
          _ = _ := by rw [hℓ]; field_simp; ring
      exact b.trans (by exact_mod_cast c)
    have b : (E ∪ {0, 1}).card ≤ (m + 3) + 2 := (card_union_le _ _).trans (Nat.add_le_add Ec (card_le_two))
    have := (card_union_le (univ.biUnion G) (E ∪ {0, 1})).trans (Nat.add_le_add a b)
    exact this.trans (by omega)
  -- a fine grid outside
  let Out : ℝ → Prop := fun e => ∀ j, ¬ (l j ≤ e ∧ e ≤ u j)
  set N := ⌈1 / ℓ⌉₊ with hN
  have N1 : 1 ≤ N := Nat.ceil_pos.2 (by positivity)
  have N0 : (0:ℝ) < N := by exact_mod_cast N1
  have Nℓ : 1 / (N:ℝ) ≤ ℓ := by rw [div_le_iff₀ N0]; have := Nat.le_ceil (1 / ℓ); rw [div_le_iff₀ ℓ0] at this; linarith
  let P := P₁ ∪ ((range (N + 1)).image fun i : ℕ => (i:ℝ) / N).filter Out
  have P01 : ∀ e ∈ P, 0 ≤ e ∧ e ≤ 1 := fun e he => by
    rcases mem_union.1 he with h | h
    · rcases mem_union.1 h with h | h
      · obtain ⟨j, -, h⟩ := mem_biUnion.1 h
        have := Gin j e h; have := lu j; constructor <;> linarith
      · rcases mem_union.1 h with h | h
        · exact E01 e h
        · rcases mem_insert.1 h with rfl | h
          · exact ⟨le_rfl, zero_le_one⟩
          · rw [mem_singleton.1 h]; exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_filter.1 h).1
      exact ⟨by positivity, (div_le_one N0).2 (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))⟩
  obtain ⟨n, y, mono, y0, y1, yP, gap⟩ := listed_points P01 (mem_union_left _ (mem_union_right _ (mem_union_right _ (by simp)))) (mem_union_left _ (mem_union_right _ (mem_union_right _ (by simp))))
  have yle : ∀ i ≤ n, 0 ≤ y i ∧ y i ≤ 1 := fun i hi => P01 _ (yP i hi)
  have outside : ∀ i ≤ n, y i ∉ P₁ → Out (y i) := fun i hi h => by
    rcases mem_union.1 (yP i hi) with a | a
    · exact absurd a h
    · exact (mem_filter.1 a).2
  -- a cell with a point of an interval lies in it
  have wrap : ∀ i < n, ∀ e, y i < e → e < y (i + 1) → ∀ j, l j ≤ e → e ≤ u j → l j ≤ y i ∧ y (i + 1) ≤ u j := fun i hi e a b j c d =>
    ⟨not_lt.1 fun h => gap i hi _ (mem_union_left _ (GP j _ (lG j))) ⟨h, by linarith⟩, not_lt.1 fun h => gap i hi _ (mem_union_left _ (GP j _ (mem_insert_self _ _))) ⟨by linarith, h⟩⟩
  have empty : ∀ i ≤ n, y i ∉ P₁ → ∀ s, x s ≠ y i ∧ ¬ (y i < x s ∧ x s < y (i + 1)) := fun i hi h s => by
    obtain ⟨j, j1, j2⟩ := inside s
    refine ⟨fun e => outside i hi h j (by rw [← e]; exact ⟨j1, j2⟩), fun c => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · rw [y1] at c; linarith [(hx s).2, c.1]
    · exact outside i hi.le h j ⟨(wrap i hi _ c.1 c.2 j j1 j2).1, by linarith [c.1]⟩
  have short : ∀ i < n, y (i + 1) - y i ≤ ℓ := fun i hi => by
    by_contra c; push Not at c
    have lt : y i < y (i + 1) := mono (Nat.lt_succ_self i)
    by_cases a : ∃ j, l j ≤ y i ∧ y (i + 1) ≤ u j
    · obtain ⟨j, j1, j2⟩ := a
      have p0 : 0 ≤ (y i - l j) / ℓ := div_nonneg (by linarith) ℓ0.le
      have f1 := Nat.lt_floor_add_one ((y i - l j) / ℓ)
      have f2 := Nat.floor_le p0
      rw [div_lt_iff₀ ℓ0] at f1; rw [le_div_iff₀ ℓ0] at f2
      set t := ⌊(y i - l j) / ℓ⌋₊
      refine gap i hi (l j + ((t + 1 : ℕ) : ℝ) * ℓ) (mem_union_left _ (GP j _ (mem_insert_of_mem (mem_image.2 ⟨t + 1, mem_range.2 (Nat.lt_ceil.2 ?_), rfl⟩)))) ⟨?_, ?_⟩
      · rw [lt_div_iff₀ ℓ0]; push_cast; linarith
      · push_cast; linarith
      · push_cast; linarith
    · have free : ∀ e, y i < e → e < y (i + 1) → Out e := fun e e1 e2 j hj => a ⟨j, wrap i hi e e1 e2 j hj.1 hj.2⟩
      have f1 := Nat.lt_floor_add_one (y i * N)
      have f2 := Nat.floor_le (mul_nonneg (yle i hi.le).1 N0.le)
      set t := ⌊y i * N⌋₊
      have a1 : y i < ((t + 1 : ℕ) : ℝ) / N := by rw [lt_div_iff₀ N0]; push_cast; exact f1
      have a2 : ((t + 1 : ℕ) : ℝ) / N < y (i + 1) := by
        have : ((t + 1 : ℕ) : ℝ) / N ≤ y i + 1 / N := by rw [div_le_iff₀ N0]; push_cast; rw [add_mul, div_mul_cancel₀ _ N0.ne']; linarith
        linarith
      have tN : t + 1 ≤ N := by
        have := a2.le.trans (yle (i + 1) hi).2
        rw [div_le_one N0] at this; exact_mod_cast this
      exact gap i hi _ (mem_union_right _ (mem_filter.2 ⟨mem_image.2 ⟨t + 1, mem_range.2 (by omega), rfl⟩, free _ a1 a2⟩)) ⟨a1, a2⟩
  -- the conditions
  let K : Finset ℕ := (range (n + 1)).filter fun i => y i ∈ P₁
  have cK : K.card ≤ 9 * m := (card_le_card_of_injOn y (fun i hi => (mem_filter.1 hi).2) (mono.injective.injOn)).trans card₁
  let g : Fin 3 → ℕ → S → ℝ := fun j i s => if j = 0 then (if x s = y i then 1 else 0) else if j = 1 then (if y i < x s ∧ x s < y (i + 1) then 1 else 0) else (if y i < x s ∧ x s < y (i + 1) then 1 else 0) * x s
  refine ⟨Fin 3 × K, inferInstance, fun p => g p.1 p.2, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]; omega, fun b' b0' same => ?_⟩
  set ν : S → ℝ := fun s => b' s - b s with hν
  have test : ∀ j, ∀ i ≤ n, ∑ s, ν s * g j i s = 0 := fun j i hi => by
    by_cases c : y i ∈ P₁
    · have := same (j, ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), c⟩⟩)
      rw [← sub_eq_zero, ← sum_sub_distrib] at this
      rw [← this]; exact sum_congr rfl fun s _ => by simp only [hν]; ring
    · refine sum_eq_zero fun s _ => ?_
      have e := empty i hi c s
      simp only [g, e.1, e.2, if_false]; split_ifs <;> ring
  have cm : ∀ i ≤ n, ∑ s, inCell x y i ν s = 0 := fun i hi => by simpa [g, inCell] using test 1 i hi
  have light : ∀ i < n, ∑ s, inCell x y i b s ≤ 1 / m := fun i hi => by
    rw [Score.open_mass x b (mono (Nat.lt_succ_self i))]
    obtain ⟨e, -, e', -, h1, h2, h3⟩ := hE _ _ (yle i hi.le).1 (mono (Nat.lt_succ_self i)) (yle (i + 1) hi).2 fun e he => gap i hi e (mem_union_left _ (mem_union_right _ (mem_union_left _ he)))
    linarith [lower_mono (x := x) b0 h2, upto_mono (x := x) b0 h1]
  have mat : Matched x y n (2 / m) ℓ ν := by
    refine ⟨fun i hi => by simpa [g] using test 0 i hi, fun i hi => cm i hi.le, fun i hi => by simpa [g, inCell, mul_assoc] using test 2 i hi.le, fun i hi => ?_, short⟩
    have z := cm i hi.le
    have e1 : ∀ s, inCell x y i ν s = inCell x y i b' s - inCell x y i b s := fun s => by unfold inCell; simp only [hν]; ring
    have pos : ∀ {u : S → ℝ}, (∀ s, 0 ≤ u s) → ∀ s, 0 ≤ inCell x y i u s := fun hu s => mul_nonneg (hu s) (by split_ifs <;> norm_num)
    simp only [e1, sum_sub_distrib] at z ⊢
    calc _ ≤ ∑ s, (inCell x y i b' s + inCell x y i b s) := sum_le_sum fun s _ => by rw [abs_le]; constructor <;> linarith [pos b0' s, pos b0 s]
      _ = 2 * ∑ s, inCell x y i b s := by rw [sum_add_distrib]; linarith
      _ ≤ _ := by have := light i hi; rw [show (2:ℝ) / m = 2 * (1 / m) by ring]; linarith
  have hx' : ∀ s, y 0 ≤ x s ∧ x s ≤ y n := fun s => by rw [y0, y1]; exact hx s
  have im : (0:ℝ) < 1 / m := by positivity
  have ce : ContinuousAt (fun g : ℝ => 432 * r ^ (1 + g) * (1 / (m:ℝ)) ^ (2 + g)) 0 :=
    (continuousAt_const.mul (ContinuousAt.comp (g := fun y : ℝ => r ^ y) (Real.continuousAt_const_rpow r0.ne') (by fun_prop))).mul (ContinuousAt.comp (g := fun y : ℝ => (1 / (m:ℝ)) ^ y) (Real.continuousAt_const_rpow im.ne') (by fun_prop))
  have ck : ContinuousAt (fun g : ℝ => 12 * r ^ g * (1 / (m:ℝ)) ^ (1 + g)) 0 :=
    (continuousAt_const.mul (Real.continuousAt_const_rpow r0.ne')).mul (ContinuousAt.comp (g := fun y : ℝ => (1 / (m:ℝ)) ^ y) (Real.continuousAt_const_rpow im.ne') (by fun_prop))
  refine small_limit (K := fun g => 12 * r ^ g * (1 / (m:ℝ)) ^ (1 + g)) (E := fun g => 432 * r ^ (1 + g) * (1 / (m:ℝ)) ^ (2 + g)) (fun g g0 g1 => ⟨fun z => ?_, ?_⟩) ck ce h0 h1
  · refine (mat.potential mono hx' (by positivity) ℓ0 g0 g1 z).trans (le_of_eq ?_)
    rw [hℓ, div_eq_mul_one_div r, Real.mul_rpow r0.le im.le, Real.rpow_add im, Real.rpow_one]; ring
  · have e := mat.energy_active mono hx' (by positivity) ℓ0 g0 g1 K fun i hi hK s => (empty i hi.le (fun c => hK (mem_filter.2 ⟨mem_range.2 (by omega), c⟩)) s).2
    simp only [mul_sum, ← mul_assoc] at e
    refine e.trans ?_
    calc _ ≤ 12 * (2 / (m:ℝ)) ^ 2 * ℓ ^ g * ℓ * (9 * m) := mul_le_mul_of_nonneg_left (by exact_mod_cast cK) (by positivity)
      _ = _ := by
        rw [hℓ, div_eq_mul_one_div r, Real.mul_rpow r0.le im.le, Real.rpow_add im, Real.rpow_add r0, Real.rpow_one, Real.rpow_two]; field_simp; ring

/-- **Resolution, upper bound.** The scores of each side lie in `J` intervals of total length `r`. -/
theorem narrow_law_upper (h0 : 0 ≤ γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ ε : ℝ} (hρ : 0 < ρ) (rate : ∀ g, ρ ≤ ∑ s, B.pos g s ∧ ∑ s, B.pos g s ≤ 1 - ρ)
    (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {J : ℕ} (hJ : 1 ≤ J) (l u l' u' : Fin J → ℝ) (lu : ∀ j, 0 ≤ l j ∧ l j ≤ u j ∧ u j ≤ 1) (lu' : ∀ j, 0 ≤ l' j ∧ l' j ≤ u' j ∧ u' j ≤ 1)
    (inA : ∀ s, ∃ j, l j ≤ A.x s ∧ A.x s ≤ u j) (inB : ∀ s, ∃ j, l' j ≤ B.x s ∧ B.x s ≤ u' j) {r : ℝ} (r0 : 0 < r) (tA : ∑ j, (u j - l j) ≤ r) (tB : ∑ j, (u' j - l' j) ≤ r)
    {k : ℕ} (hk : 56 * J ≤ k) {D : ℝ} (hD : ∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v - A.gain γ v ≤ D) {w : ι → ℝ} (hw : IsBlend w) :
    B.gain γ w - A.gain γ w ≤ D + 700000000 / ρ * (r ^ (1 + γ) * (k:ℝ) ^ (-(2 + γ)) + ε * r ^ γ * (k:ℝ) ^ (-(1 + γ))) := by
  set m := k / 56 with hm
  have Jm : J ≤ m := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have m1 : 1 ≤ m := hJ.trans Jm
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have mk : 56 * m ≤ k := Nat.mul_div_le k 56
  have km : k ≤ 112 * m := by omega
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c; have := hw.2; simp at this
  have ε0 : 0 ≤ ε := (sum_nonneg fun s _ => abs_nonneg _).trans (hA g₀)
  have pAB : ∀ v, A.prev v = B.prev v := fun v => by unfold Score.prev; simp only [hAB]
  obtain ⟨I, i1, f, cI, hf⟩ := interval_cells h0 h1 (fun s => ⟨A.x_nonneg s, A.x_le_one s⟩) (mix_nonneg A.β_nonneg hw.1) (A.sum_β hw) l u lu inA r0 tA m1 Jm
  obtain ⟨I', i1', f', cI', hf'⟩ := interval_cells h0 h1 (fun s => ⟨B.x_nonneg s, B.x_le_one s⟩) (mix_nonneg B.β_nonneg hw.1) (B.sum_β hw) l' u' lu' inB r0 tB m1 Jm
  obtain ⟨v, hv, cv, pv, big⟩ := sparse_law h0 h1 A B hA hB hw f f' (KA := 12 * r ^ γ * (1 / m) ^ (1 + γ)) (KB := 12 * r ^ γ * (1 / m) ^ (1 + γ)) (E := 432 * r ^ (1 + γ) * (1 / m) ^ (2 + γ)) (by positivity) (by positivity)
    (fun v hv _ same => (hf _ (mix_nonneg A.β_nonneg hv.1) same).1) (fun v hv _ same => ⟨(hf' _ (mix_nonneg B.β_nonneg hv.1) same).1, (abs_le.1 (hf' _ (mix_nonneg B.β_nonneg hv.1) same).2).1⟩)
  have d := hD v hv (by omega)
  set p := B.prev w with hp
  have pr := B.prev_range rate hw
  rw [← hp] at pr
  have pq : ρ / 2 ≤ p * (1 - p) := by nlinarith [mul_nonneg (sub_nonneg.2 pr.1) (by linarith [pr.2] : 0 ≤ 1 - ρ - p)]
  have pq0 : 0 < p * (1 - p) := by linarith
  have gA : ∀ v, B.prev v = p → A.gain γ v = A.num γ v / (p * (1 - p)) := fun v hv => by unfold Score.gain Score.num; rw [pAB, hv]
  have gB : ∀ v, B.prev v = p → B.gain γ v = B.num γ v / (p * (1 - p)) := fun v hv => by unfold Score.gain Score.num; rw [hv]
  have up : ∀ q : ℝ, 0 ≤ q → q ≤ 3 → (1 / (m:ℝ)) ^ q ≤ 112 ^ (3:ℕ) * (k:ℝ) ^ (-q) := fun q q0 q3 => by
    have : 1 / (m:ℝ) ≤ 112 / k := by rw [div_le_div_iff₀ m0 k0]; have : (k:ℝ) ≤ 112 * m := by exact_mod_cast km
                                     linarith
    calc _ ≤ (112 / (k:ℝ)) ^ q := Real.rpow_le_rpow (by positivity) this q0
      _ = 112 ^ q * (k:ℝ) ^ (-q) := by rw [Real.div_rpow (by norm_num) k0.le, Real.rpow_neg k0.le]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact q3)
  have u1 := mul_le_mul_of_nonneg_left (up (2 + γ) (by linarith) (by linarith)) (by positivity : 0 ≤ r ^ (1 + γ))
  have u2 := mul_le_mul_of_nonneg_left (up (1 + γ) (by linarith) (by linarith)) (by positivity : 0 ≤ ε * r ^ γ)
  set X := r ^ (1 + γ) * (k:ℝ) ^ (-(2 + γ)) + ε * r ^ γ * (k:ℝ) ^ (-(1 + γ)) with hX
  have X0 : 0 ≤ X := by positivity
  have total : B.num γ w - A.num γ w ≤ B.num γ v - A.num γ v + 350000000 * X := by
    refine big.trans (add_le_add le_rfl ?_)
    calc _ = 216 * (r ^ (1 + γ) * (1 / m) ^ (2 + γ)) + 48 * (ε * r ^ γ * (1 / m) ^ (1 + γ)) := by ring
      _ ≤ 216 * (r ^ (1 + γ) * (112 ^ (3:ℕ) * (k:ℝ) ^ (-(2 + γ)))) + 48 * (ε * r ^ γ * (112 ^ (3:ℕ) * (k:ℝ) ^ (-(1 + γ)))) := add_le_add (mul_le_mul_of_nonneg_left u1 (by norm_num)) (mul_le_mul_of_nonneg_left u2 (by norm_num))
      _ ≤ _ := by
        rw [hX]
        have a : 0 ≤ r ^ (1 + γ) * (k:ℝ) ^ (-(2 + γ)) := by positivity
        have b : 0 ≤ ε * r ^ γ * (k:ℝ) ^ (-(1 + γ)) := by positivity
        nlinarith
  rw [gA v pv, gB v pv, ← sub_div] at d
  rw [gA w rfl, gB w rfl, ← sub_div]
  calc _ ≤ (B.num γ v - A.num γ v + 350000000 * X) / (p * (1 - p)) := div_le_div_of_nonneg_right total pq0.le
    _ = (B.num γ v - A.num γ v) / (p * (1 - p)) + 350000000 * X / (p * (1 - p)) := add_div _ _ _
    _ ≤ D + 350000000 * X / (ρ / 2) := add_le_add d (div_le_div_of_nonneg_left (by positivity) (by positivity) pq)
    _ = _ := by field_simp; ring

end BlendAudit
