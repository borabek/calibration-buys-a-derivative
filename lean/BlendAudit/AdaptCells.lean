import BlendAudit.CellSizes

/-!
# Adaptive cells for a general law

For every probability law on `[0, 1) ^ d` there is a partition into at most `C m` half-open dyadic cubes of side at most `m ^ (-1 / d)`, each with a mass that is small for its size.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {d : ℕ}

/-- The half-open dyadic cube of side `(1 / 2) ^ i` at the place `z`. -/
def dyad (i : ℕ) (z : Fin d → ℕ) : Set (Fin d → ℝ) := {x | ∀ j, (z j : ℝ) ≤ 2 ^ i * x j ∧ 2 ^ i * x j < z j + 1}

/-- The half-open unit cube. -/
def halfCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ j, 0 ≤ x j ∧ x j < 1}

/-- The conclusion of the lemma on adaptive cells: a finite partition of the half-open cube into dyadic cubes of side at most `m ^ (-1 / d)`, each with `mass * side ^ α ≤ m ^ (-(1 + α / d))`. -/
structure Adapted (μ : Measure (Fin d → ℝ)) (α : ℝ) (m : ℕ) (P : Finset (ℕ × (Fin d → ℕ))) : Prop where
  side : ∀ R ∈ P, (1 / 2 : ℝ) ^ R.1 ≤ (m:ℝ) ^ (-(1 / (d:ℝ)))
  mass : ∀ R ∈ P, μ.real (dyad R.1 R.2) * ((1 / 2 : ℝ) ^ R.1) ^ α ≤ (m:ℝ) ^ (-(1 + α / d))
  cover : ∀ x ∈ halfCube d, ∃ R ∈ P, x ∈ dyad R.1 R.2
  unique : ∀ R ∈ P, ∀ R' ∈ P, ∀ x, x ∈ dyad R.1 R.2 → x ∈ dyad R'.1 R'.2 → R = R'
  inside : ∀ R ∈ P, dyad R.1 R.2 ⊆ halfCube d

/-- The place of the cube of level `i` around a point. -/
noncomputable def placeOf (i : ℕ) (x : Fin d → ℝ) : Fin d → ℕ := fun j => ⌊2 ^ i * x j⌋₊

lemma dyad_meas (i : ℕ) (z : Fin d → ℕ) : MeasurableSet (dyad i z) := by
  have : dyad i z = ⋂ j, {x : Fin d → ℝ | (z j : ℝ) ≤ 2 ^ i * x j} ∩ {x | 2 ^ i * x j < z j + 1} := by ext x; simp [dyad]
  rw [this]
  exact MeasurableSet.iInter fun j => (measurableSet_le measurable_const ((measurable_pi_apply j).const_mul _)).inter (measurableSet_lt ((measurable_pi_apply j).const_mul _) measurable_const)

lemma dyad_nonneg {i : ℕ} {z : Fin d → ℕ} {x : Fin d → ℝ} (h : x ∈ dyad i z) (j : Fin d) : 0 ≤ x j := by
  have a : (0:ℝ) ≤ 2 ^ i * x j := (Nat.cast_nonneg _).trans (h j).1
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 a

lemma mem_dyad {i : ℕ} {z : Fin d → ℕ} {x : Fin d → ℝ} (h : ∀ j, 0 ≤ x j) : x ∈ dyad i z ↔ placeOf i x = z := by
  rw [funext_iff]
  exact forall_congr' fun j => (Nat.floor_eq_iff (mul_nonneg (by positivity) (h j))).symm

lemma dyad_place {i : ℕ} {z : Fin d → ℕ} {x : Fin d → ℝ} (h : x ∈ dyad i z) : placeOf i x = z := (mem_dyad (dyad_nonneg h)).1 h

lemma dyad_disjoint (i : ℕ) {z z' : Fin d → ℕ} (h : z ≠ z') : Disjoint (dyad i z) (dyad i z') :=
  Set.disjoint_left.2 fun _ a b => h ((dyad_place a).symm.trans (dyad_place b))

/-- The place at a coarser level. -/
lemma place_coarse (i k : ℕ) (x : Fin d → ℝ) : placeOf i x = fun j => placeOf (i + k) x j / 2 ^ k := by
  funext j
  have := Nat.floor_div_natCast (2 ^ (i + k) * x j) (2 ^ k)
  unfold placeOf
  rw [← this]; congr 1; push_cast; rw [pow_add]; field_simp

lemma place_congr {i i' : ℕ} (h : i' ≤ i) {x y : Fin d → ℝ} (e : placeOf i x = placeOf i y) : placeOf i' x = placeOf i' y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [place_coarse i' k x, place_coarse i' k y, e]

lemma place_lt {x : Fin d → ℝ} (h : x ∈ halfCube d) (i : ℕ) (j : Fin d) : placeOf i x j < 2 ^ i := by
  have p : (0:ℝ) < 2 ^ i := by positivity
  refine (Nat.floor_lt (mul_nonneg p.le (h j).1)).2 ?_
  push_cast; nlinarith [(h j).2]

lemma side_pow (α : ℝ) (i : ℕ) : ((1 / 2 : ℝ) ^ i) ^ α = ((1 / 2 : ℝ) ^ α) ^ i := (Real.rpow_pow_comm (by norm_num) α i).symm

/-- **Adaptive cells.** For every probability law and every `m` there is a partition of `[0, 1) ^ d` into at most `C m` dyadic cubes with `side ≤ m ^ (-1 / d)` and `mass * side ^ α ≤ m ^ (-(1 + α / d))`. -/
theorem adaptive_cells (hd : 1 ≤ d) {α : ℝ} (α0 : 0 < α) : ∃ C, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (m : ℕ), 1 ≤ m →
    ∃ P : Finset (ℕ × (Fin d → ℕ)), (P.card : ℝ) ≤ C * m ∧ Adapted μ α m P := by
  classical
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  set t := (1 / 2 : ℝ) ^ α with ht
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) α0
  have u0 : 0 < 1 - t := by linarith
  refine ⟨2 ^ d * (1 + 1 / (1 - t)), by positivity, fun μ _ m hm => ?_⟩
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  set τ := (m:ℝ) ^ (-(1 + α / d)) with hτ
  have τ0 : 0 < τ := by positivity
  -- the first level
  have ex : ∃ i : ℕ, (1 / 2 : ℝ) ^ i ≤ (m:ℝ) ^ (-(1 / (d:ℝ))) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < (m:ℝ) ^ (-(1 / (d:ℝ))) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num); exact ⟨n, hn.le⟩
  set i₀ := Nat.find ex with hi₀
  have s0 : (1 / 2 : ℝ) ^ i₀ ≤ (m:ℝ) ^ (-(1 / (d:ℝ))) := Nat.find_spec ex
  have grid : ((2 ^ i₀ : ℕ) : ℝ) ^ d ≤ 2 ^ d * m := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · rw [h]; have : (1:ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      simp; nlinarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [zero_add] at hk
      have a := not_le.1 (Nat.find_min ex (show k < i₀ by omega))
      rw [one_div_pow, one_div ((2:ℝ) ^ k), Real.rpow_neg m0.le, inv_lt_inv₀ (by positivity) (by positivity)] at a
      have b := pow_le_pow_left₀ (by positivity) a.le d
      rw [← Real.rpow_natCast ((m:ℝ) ^ (1 / (d:ℝ))), ← Real.rpow_mul m0.le, one_div_mul_cancel d0.ne', Real.rpow_one] at b
      rw [hk]; push_cast; rw [pow_succ, mul_pow, mul_comm]; gcongr
  -- the last level
  obtain ⟨N, hN⟩ : ∃ N : ℕ, i₀ ≤ N ∧ t ^ N ≤ τ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one τ0 t1
    exact ⟨i₀ + n, by omega, (pow_le_pow_of_le_one t0.le t1.le (by omega)).trans hn.le⟩
  let light : ℕ → (Fin d → ℕ) → Prop := fun i z => μ.real (dyad i z) * t ^ i ≤ τ
  have mass1 : ∀ s, μ.real s ≤ 1 := fun s => measureReal_le_one
  have stop : ∀ x : Fin d → ℝ, ∃ i, i₀ ≤ i ∧ light i (placeOf i x) := fun x => ⟨N, hN.1, (mul_le_of_le_one_left (by positivity) (mass1 _)).trans hN.2⟩
  let lvl : (Fin d → ℝ) → ℕ := fun x => Nat.find (stop x)
  have l1 : ∀ x, i₀ ≤ lvl x ∧ light (lvl x) (placeOf (lvl x) x) := fun x => Nat.find_spec (stop x)
  have l2 : ∀ x, lvl x ≤ N := fun x => Nat.find_min' (stop x) ⟨hN.1, (mul_le_of_le_one_left (by positivity) (mass1 _)).trans hN.2⟩
  let P : Finset (ℕ × (Fin d → ℕ)) := (range (N + 1) ×ˢ Fintype.piFinset fun _ => range (2 ^ N)).filter fun R => ∃ x ∈ halfCube d, lvl x = R.1 ∧ placeOf R.1 x = R.2
  have mP : ∀ R, R ∈ P ↔ ∃ x ∈ halfCube d, lvl x = R.1 ∧ placeOf R.1 x = R.2 := fun R => by
    refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
    obtain ⟨x, hx, a, b⟩ := h
    have c : R.1 ≤ N := a ▸ l2 x
    exact mem_product.2 ⟨mem_range.2 (by omega), Fintype.mem_piFinset.2 fun j => mem_range.2 (by rw [← b]; exact (place_lt hx _ _).trans_le (Nat.pow_le_pow_right two_pos c))⟩
  -- a point of a cell has the level of the cell
  have same : ∀ R ∈ P, ∀ x ∈ dyad R.1 R.2, lvl x = R.1 := fun R hR x hx => by
    obtain ⟨y, -, a, b⟩ := (mP R).1 hR
    have e : placeOf R.1 x = placeOf R.1 y := (dyad_place hx).trans b.symm
    refine (Nat.find_eq_iff _).2 ⟨?_, fun i hi hh => ?_⟩
    · rw [e, ← a]; exact l1 y
    · rw [place_congr hi.le e] at hh
      exact Nat.find_min (stop y) (show i < lvl y by rw [a]; exact hi) hh
  -- the heavy cubes of a level
  let heavy : ℕ → Finset (Fin d → ℕ) := fun i => (Fintype.piFinset fun _ => range (2 ^ i)).filter fun z => ¬light i z
  have few : ∀ k, ((heavy (i₀ + k)).card : ℝ) ≤ m * t ^ k := fun k => by
    have tot : ∑ z ∈ heavy (i₀ + k), μ.real (dyad (i₀ + k) z) ≤ 1 := by
      rw [← measureReal_biUnion_finset (fun z _ z' _ h => dyad_disjoint _ h) fun z _ => dyad_meas _ z]; exact mass1 _
    have a : (heavy (i₀ + k)).card * τ ≤ t ^ (i₀ + k) := by
      calc _ = ∑ z ∈ heavy (i₀ + k), τ := by simp
        _ ≤ ∑ z ∈ heavy (i₀ + k), μ.real (dyad (i₀ + k) z) * t ^ (i₀ + k) := sum_le_sum fun z hz => (not_le.1 (mem_filter.1 hz).2).le
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) tot
    have b : t ^ i₀ ≤ m * τ := by
      rw [ht, ← side_pow]
      calc _ ≤ ((m:ℝ) ^ (-(1 / (d:ℝ)))) ^ α := Real.rpow_le_rpow (by positivity) s0 α0.le
        _ = m * τ := by rw [← Real.rpow_mul m0.le, hτ, ← Real.rpow_one_add' m0.le (by have : 0 < α / d := by positivity
                                                                                      linarith)]; congr 1; ring
    rw [← mul_le_mul_iff_left₀ τ0]
    calc _ ≤ t ^ (i₀ + k) := a
      _ = t ^ i₀ * t ^ k := pow_add _ _ _
      _ ≤ m * τ * t ^ k := by gcongr
      _ = _ := by ring
  -- cells below the first level have a heavy parent
  have next : ∀ k, ((P.filter fun R => R.1 = i₀ + k + 1).card : ℝ) ≤ 2 ^ d * m * t ^ k := fun k => by
    have : (P.filter fun R => R.1 = i₀ + k + 1).card ≤ (heavy (i₀ + k) ×ˢ Fintype.piFinset fun _ : Fin d => range 2).card := by
      refine card_le_card_of_injOn (fun R => (fun j => R.2 j / 2, fun j => R.2 j % 2)) (fun R hR => ?_) fun R hR R' hR' h => ?_
      · obtain ⟨a, b⟩ := mem_filter.1 hR
        obtain ⟨x, hx, c, e⟩ := (mP R).1 a
        have p : placeOf (i₀ + k) x = fun j => R.2 j / 2 := by rw [place_coarse (i₀ + k) 1 x, ← e, b]; rfl
        refine mem_product.2 ⟨mem_filter.2 ⟨?_, ?_⟩, Fintype.mem_piFinset.2 fun j => mem_range.2 (Nat.mod_lt _ two_pos)⟩
        · simp only; rw [← p]; exact Fintype.mem_piFinset.2 fun j => mem_range.2 (place_lt hx _ _)
        · simp only; rw [← p]
          exact fun hh => Nat.find_min (stop x) (show i₀ + k < lvl x by rw [c, b]; omega) ⟨by omega, hh⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine Prod.ext ((mem_filter.1 hR).2.trans (mem_filter.1 hR').2.symm) (funext fun j => ?_)
        have a := congrFun h1 j
        have b := congrFun h2 j
        simp only at a b; omega
    have c : (Fintype.piFinset fun _ : Fin d => range 2).card = 2 ^ d := by simp
    rw [card_product, c] at this
    calc _ ≤ (((heavy (i₀ + k)).card * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast this
      _ = (heavy (i₀ + k)).card * 2 ^ d := by push_cast; ring
      _ ≤ m * t ^ k * 2 ^ d := by gcongr; exact few k
      _ = _ := by ring
  have first : ((P.filter fun R => R.1 = i₀).card : ℝ) ≤ 2 ^ d * m := by
    have : (P.filter fun R => R.1 = i₀).card ≤ (Fintype.piFinset fun _ : Fin d => range (2 ^ i₀)).card := by
      refine card_le_card_of_injOn (fun R => R.2) (fun R hR => ?_) fun R hR R' hR' h => Prod.ext ((mem_filter.1 hR).2.trans (mem_filter.1 hR').2.symm) h
      obtain ⟨a, b⟩ := mem_filter.1 hR
      obtain ⟨x, hx, c, e⟩ := (mP R).1 a
      exact Fintype.mem_piFinset.2 fun j => mem_range.2 (by change R.2 j < _; rw [← e, b]; exact place_lt hx _ _)
    refine le_trans ?_ grid
    have c : (Fintype.piFinset fun _ : Fin d => range (2 ^ i₀)).card = (2 ^ i₀) ^ d := by simp
    rw [c] at this; exact_mod_cast this
  have all : P ⊆ (P.filter fun R => R.1 = i₀) ∪ (range N).biUnion fun k => P.filter fun R => R.1 = i₀ + k + 1 := fun R hR => by
    obtain ⟨x, hx, a, b⟩ := (mP R).1 hR
    have p := (l1 x).1
    have r := l2 x
    rcases eq_or_lt_of_le (show i₀ ≤ R.1 by omega) with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hR, h.symm⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨R.1 - i₀ - 1, mem_range.2 (by omega), mem_filter.2 ⟨hR, by omega⟩⟩)
  refine ⟨P, ?_, ⟨fun R hR => ?_, fun R hR => ?_, fun x hx => ⟨(lvl x, placeOf (lvl x) x), (mP _).2 ⟨x, hx, rfl, rfl⟩, (mem_dyad fun j => (hx j).1).2 rfl⟩, fun R hR R' hR' x h h' => ?_, fun R hR x hx j => ?_⟩⟩
  · calc (P.card : ℝ) ≤ (P.filter fun R => R.1 = i₀).card + ∑ k ∈ range N, ((P.filter fun R => R.1 = i₀ + k + 1).card : ℝ) := by
          exact_mod_cast (card_le_card all).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ ≤ 2 ^ d * m + ∑ k ∈ range N, 2 ^ d * m * t ^ k := add_le_add first (sum_le_sum fun k _ => next k)
      _ ≤ 2 ^ d * m + 2 ^ d * m * (1 / (1 - t)) := by
          rw [← mul_sum]; gcongr
          rw [one_div, ← tsum_geometric_of_lt_one t0.le t1]
          exact (summable_geometric_of_lt_one t0.le t1).sum_le_tsum _ fun k _ => by positivity
      _ = _ := by ring
  · obtain ⟨x, -, a, -⟩ := (mP R).1 hR
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (a ▸ (l1 x).1)).trans s0
  · obtain ⟨x, -, a, b⟩ := (mP R).1 hR
    have := (l1 x).2
    rw [a, b] at this
    rw [side_pow]; exact this
  · have e : R.1 = R'.1 := (same R hR x h).symm.trans (same R' hR' x h')
    exact Prod.ext e (by rw [← dyad_place h, ← dyad_place h', e])
  · obtain ⟨y, hy, -, b⟩ := (mP R).1 hR
    refine ⟨dyad_nonneg hx j, ?_⟩
    have c := (hx j).2
    have e : ((R.2 j : ℕ) : ℝ) + 1 ≤ 2 ^ R.1 := by rw [← b]; exact_mod_cast place_lt hy R.1 j
    have p : (0:ℝ) < 2 ^ R.1 := by positivity
    by_contra hh; push Not at hh
    nlinarith

end BlendAudit
