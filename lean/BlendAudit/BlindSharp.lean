import BlendAudit.BlindLevels

/-!
# Levels that see only the blend: two explicit bounds

For all levels the constant of the conjecture fails by a factor that is at least `1 + 1/(8k)`. For evenly spaced levels the factor is `2 - 1/k²` up to any `η`.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- A family of continuous groups with a uniform blend, for which no matched blend of at most `r + 1` groups has a squared distance below `B`. The levels are the ends of the cells of `C`. -/
def Defeats {r : ℕ} (C : Cells r) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (F : Fin n ⊕ Fin r → ℝ → ℝ) (w : Fin n ⊕ Fin r → ℝ), (∀ g, IsCdf (F g)) ∧ IsBlend w ∧ (∀ t, 0 ≤ t → t ≤ 1 → ∑ g, w g * F g t = t) ∧
    (∃ v, IsBlend v ∧ (supp v).card ≤ r + 1 ∧ ∀ a ≤ r + 1, ∑ g, v g * F g (C.T a) = C.T a) ∧
    ∀ v, IsBlend v → (supp v).card ≤ r + 1 → (∀ a ≤ r + 1, ∑ g, v g * F g (C.T a) = C.T a) → B ≤ varOn fun t => ∑ g, v g * F g t - t

namespace Cells
variable {r : ℕ} (C : Cells r)

lemma defeats_of {n : ℕ} (hn : 0 < n) (σ : ℕ → Fin n → Fin n) (hσ : ∀ i ≤ r, Function.Bijective (σ i)) {B η : ℝ} (hη : 0 < η) (h : ∀ g, B + η ≤ C.cost σ C.p g) : Defeats C B := by
  obtain ⟨F, w, a, b, c, d, e⟩ := C.blind_cells hn σ hσ hη
  refine ⟨n, F, w, a, b, c, d, fun v x y z => ?_⟩
  obtain ⟨g, hg⟩ := e v x y z
  linarith [h g]

lemma cost_split {n : ℕ} (σ : ℕ → Fin n → Fin n) (g : Fin n) : C.cost σ C.p g =
    (1 - 1 / n) ^ 2 / 12 * ∑ i ∈ range (r + 1), C.p i ^ 3 + (∑ i ∈ range (r + 1), C.p i * (C.p i * mid σ g i) ^ 2 - (∑ i ∈ range (r + 1), C.p i * (C.p i * mid σ g i)) ^ 2) := by
  unfold cost
  rw [mul_sum, ← add_sub_assoc, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun i _ => by ring

/-- Two cells already bound the variance of a function on the cells. -/
lemma two_cells (z : ℕ → ℝ) {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) (hab : a ≠ b) (h : C.p b ≤ C.p a) :
    C.p b / 2 * (z a - z b) ^ 2 ≤ ∑ i ∈ range (r + 1), C.p i * z i ^ 2 - (∑ i ∈ range (r + 1), C.p i * z i) ^ 2 := by
  set μ := ∑ i ∈ range (r + 1), C.p i * z i with hμ
  have e : ∑ i ∈ range (r + 1), C.p i * z i ^ 2 - μ ^ 2 = ∑ i ∈ range (r + 1), C.p i * (z i - μ) ^ 2 := by
    have : ∀ i, C.p i * (z i - μ) ^ 2 = C.p i * z i ^ 2 - 2 * μ * (C.p i * z i) + μ ^ 2 * C.p i := fun i => by ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, C.p_sum, ← hμ]; ring
  have s : ∑ i ∈ ({a, b} : Finset ℕ), C.p i * (z i - μ) ^ 2 ≤ ∑ i ∈ range (r + 1), C.p i * (z i - μ) ^ 2 := by
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => mul_nonneg (C.p_pos (by have := mem_range.1 hi; omega)).le (sq_nonneg _)
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]; omega
  rw [sum_pair hab] at s
  rw [e]
  have pb := C.p_pos hb
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (z a - μ)), mul_nonneg pb.le (sq_nonneg (z a + z b - 2 * μ))]

lemma cubes : 1 / ((r:ℝ) + 1) ^ 2 ≤ ∑ i ∈ range (r + 1), C.p i ^ 3 := by
  have k0 : (0:ℝ) < r + 1 := by positivity
  set c : ℝ := 1 / (r + 1) with hc
  have c0 : 0 < c := by positivity
  have : ∀ i ∈ range (r + 1), 3 * c ^ 2 * C.p i - 2 * c ^ 3 ≤ C.p i ^ 3 := fun i hi => by
    have := C.p_pos (by have := mem_range.1 hi; omega : i ≤ r)
    nlinarith [mul_nonneg (sq_nonneg (C.p i - c)) (by linarith : 0 ≤ C.p i + 2 * c)]
  have s := sum_le_sum this
  rw [sum_sub_distrib, ← mul_sum, C.p_sum, sum_const, card_range, nsmul_eq_mul] at s
  refine le_trans (le_of_eq ?_) s
  rw [hc]; push_cast; field_simp; ring

/-- Half a turn. -/
def half (m : ℕ) (g : Fin (2 * m)) : Fin (2 * m) := ⟨(g + m) % (2 * m), Nat.mod_lt _ (by have := g.2; omega)⟩
lemma half_half (m : ℕ) : Function.Involutive (half m) := fun g => by
  apply Fin.ext
  show ((g + m) % (2 * m) + m) % (2 * m) = g
  rw [Nat.mod_add_mod, show (g:ℕ) + m + m = g + 2 * m by ring, Nat.add_mod_right, Nat.mod_eq_of_lt g.2]
def turn (m b i : ℕ) : Fin (2 * m) → Fin (2 * m) := if i = b then half m else id
lemma turn_bij (m b i : ℕ) : Function.Bijective (turn m b i) := by
  unfold turn; split_ifs
  · exact (half_half m).bijective
  · exact Function.bijective_id

lemma turn_mid {m : ℕ} (hm : 0 < m) {a b : ℕ} (hab : a ≠ b) (g : Fin (2 * m)) {x y : ℝ} (hy : 0 < y) (h : y ≤ x) : y ^ 2 / 4 ≤ (x * mid (turn m b) g a - y * mid (turn m b) g b) ^ 2 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have A : ((turn m b a g : Fin (2 * m)) : ℕ) = g := by rw [turn, if_neg hab]; rfl
  have B : ((turn m b b g : Fin (2 * m)) : ℕ) = (g + m) % (2 * m) := by rw [turn, if_pos rfl]; rfl
  unfold mid
  rw [A, B]
  push_cast
  rcases Nat.lt_or_ge g m with c | c
  · rw [Nat.mod_eq_of_lt (by omega)]
    have c' : ((g:ℕ):ℝ) + 1 ≤ m := by exact_mod_cast c
    set u : ℝ := 1 / 2 - (g:ℕ) / (2 * m) - 1 / (2 * m) / 2 with hu
    have e : 1 / 2 - (((g:ℕ) + m : ℕ):ℝ) / (2 * m) - 1 / (2 * m) / 2 = u - 1 / 2 := by rw [hu]; push_cast; field_simp; ring
    have u0 : 0 ≤ u := by
      have : u = (2 * m - 2 * (g:ℕ) - 1) / (4 * m) := by rw [hu]; field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by linarith)
    rw [e]
    have : y / 2 ≤ x * u - y * (u - 1 / 2) := by nlinarith
    nlinarith
  · have gl := g.2
    rw [show (g:ℕ) + m = (g - m) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have c' : (m:ℝ) ≤ (g:ℕ) := by exact_mod_cast c
    set u : ℝ := 1 / 2 - (g:ℕ) / (2 * m) - 1 / (2 * m) / 2 with hu
    have e : 1 / 2 - (((g:ℕ) - m : ℕ):ℝ) / (2 * m) - 1 / (2 * m) / 2 = u + 1 / 2 := by rw [hu, Nat.cast_sub c]; field_simp; ring
    have u0 : u ≤ 0 := by
      have : u = (2 * m - 2 * (g:ℕ) - 1) / (4 * m) := by rw [hu]; field_simp; ring
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [e]
    have : y / 2 ≤ -(x * u - y * (u + 1 / 2)) := by nlinarith
    nlinarith

/-- The elementary inequality behind the first bound. -/
lemma main_bound (hr : 1 ≤ r) {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) (hab : a ≠ b) (top : ∀ i ≤ r, i ≠ a → C.p i ≤ C.p b) :
    (1 + 3 / (16 * ((r:ℝ) + 1))) / (12 * ((r:ℝ) + 1) ^ 2) ≤ (∑ i ∈ range (r + 1), C.p i ^ 3) / 12 + C.p b ^ 3 / 8 := by
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  set k : ℝ := r + 1 with hk
  have k2 : 2 ≤ k := by linarith
  have pb := C.p_pos hb
  rcases le_total (1 / (2 * k)) (C.p b) with h | h
  · have c := C.cubes
    have d : (1 / (2 * k)) ^ 3 ≤ C.p b ^ 3 := pow_le_pow_left₀ (by positivity) h 3
    calc _ = 1 / k ^ 2 / 12 + (1 / (2 * k)) ^ 3 / 8 := by field_simp; ring
      _ ≤ _ := by linarith
  · have s := C.p_sum
    rw [← add_sum_erase _ _ (mem_range.2 (by omega : a < r + 1))] at s
    have t : ∑ i ∈ (range (r + 1)).erase a, C.p i ≤ r * (1 / (2 * k)) := by
      have := sum_le_card_nsmul ((range (r + 1)).erase a) C.p (1 / (2 * k)) fun i hi => (top i (by have := mem_range.1 (mem_erase.1 hi).2; omega) (mem_erase.1 hi).1).trans h
      rwa [card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel, nsmul_eq_mul] at this
    have pa : (k + 1) / (2 * k) ≤ C.p a := by
      have : (k + 1) / (2 * k) = 1 - r * (1 / (2 * k)) := by rw [show (r:ℝ) = k - 1 by linarith]; field_simp; ring
      linarith
    have c : C.p a ^ 3 ≤ ∑ i ∈ range (r + 1), C.p i ^ 3 :=
      single_le_sum (f := fun i => C.p i ^ 3) (fun i hi => (pow_pos (C.p_pos (by have := mem_range.1 hi; omega)) 3).le) (mem_range.2 (by omega : a < r + 1))
    have d : ((k + 1) / (2 * k)) ^ 3 ≤ C.p a ^ 3 := pow_le_pow_left₀ (by positivity) pa 3
    have e : (1 + 3 / (16 * k)) / (12 * k ^ 2) ≤ ((k + 1) / (2 * k)) ^ 3 / 12 := by
      rw [show (1 + 3 / (16 * k)) / (12 * k ^ 2) = (8 * k + 3 / 2) / (96 * k ^ 3) by field_simp; ring, show ((k + 1) / (2 * k)) ^ 3 / 12 = (k + 1) ^ 3 / (96 * k ^ 3) by field_simp; ring]
      gcongr; nlinarith [mul_nonneg (by linarith : 0 ≤ k - 2) (sq_nonneg k), sq_nonneg (k - 2)]
    have : 0 < C.p b ^ 3 := by positivity
    linarith

/-- **Levels that see only the blend are not enough.** Let `k = r + 1 ≥ 2` levels be chosen from the distribution function of `w` alone. Then some family with this blend defeats them: every matched blend
of at most `k` groups has a squared distance at least `(1 + 1/(8k))/(12k²)`, whatever the choice among the matched blends. -/
theorem blind_levels (hr : 1 ≤ r) : Defeats C ((1 + 1 / (8 * ((r:ℝ) + 1))) / (12 * ((r:ℝ) + 1) ^ 2)) := by
  obtain ⟨a, ha, ma⟩ := exists_max_image (range (r + 1)) C.p ⟨0, by simp⟩
  have ne : ((range (r + 1)).erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha, card_range]; omega
  obtain ⟨b, hb, mb⟩ := exists_max_image _ C.p ne
  have ha' : a ≤ r := by have := mem_range.1 ha; omega
  have hb' : b ≤ r := by have := mem_range.1 (mem_erase.1 hb).2; omega
  have hab : a ≠ b := fun h => (mem_erase.1 hb).1 h.symm
  have M := C.main_bound hr ha' hb' hab fun i hi hne => mb i (mem_erase.2 ⟨hne, mem_range.2 (by omega)⟩)
  set k : ℝ := r + 1 with hk
  have k0 : 0 < k := by positivity
  set m : ℕ := 32 * (r + 1) ^ 3 with hm
  have m0 : 0 < m := by positivity
  have mc : ((2 * m : ℕ):ℝ) = 64 * k ^ 3 := by rw [hm, hk]; push_cast; ring
  refine C.defeats_of (n := 2 * m) (by omega) (turn m b) (fun i _ => turn_bij m b i) (η := 1 / (384 * k ^ 3)) (by positivity) fun g => ?_
  rw [C.cost_split]
  have pb := C.p_pos hb'
  have v := C.two_cells (fun i => C.p i * mid (turn m b) g i) ha' hb' hab (ma b (mem_erase.1 hb).2)
  have u := mul_le_mul_of_nonneg_left (turn_mid m0 hab g pb (ma b (mem_erase.1 hb).2)) (by linarith : 0 ≤ C.p b / 2)
  have s1 : ∑ i ∈ range (r + 1), C.p i ^ 3 ≤ 1 := by
    rw [← C.p_sum]
    refine sum_le_sum fun i hi => ?_
    have p0 := (C.p_pos (by have := mem_range.1 hi; omega : i ≤ r)).le
    have p1 : C.p i ≤ 1 := by rw [← C.p_sum]; exact single_le_sum (f := C.p) (fun j hj => (C.p_pos (by have := mem_range.1 hj; omega)).le) hi
    nlinarith [mul_nonneg p0 (by nlinarith : 0 ≤ 1 - C.p i ^ 2)]
  have s0 : 0 ≤ ∑ i ∈ range (r + 1), C.p i ^ 3 := le_trans (by positivity) C.cubes
  have l : (∑ i ∈ range (r + 1), C.p i ^ 3) / 12 - 1 / (384 * k ^ 3) ≤ (1 - 1 / ((2 * m : ℕ):ℝ)) ^ 2 / 12 * ∑ i ∈ range (r + 1), C.p i ^ 3 := by
    rw [mc]
    have z : 0 < 1 / (64 * k ^ 3) := by positivity
    have : (1 - 2 * (1 / (64 * k ^ 3))) ≤ (1 - 1 / (64 * k ^ 3)) ^ 2 := by nlinarith [sq_nonneg (1 / (64 * k ^ 3))]
    have q := mul_le_mul_of_nonneg_right this s0
    have q2 := mul_le_mul_of_nonneg_left s1 z.le
    have q3 : 1 / (384 * k ^ 3) = 1 / (64 * k ^ 3) / 6 := by field_simp; ring
    rw [q3]; nlinarith
  have f : (1 + 1 / (8 * k)) / (12 * k ^ 2) + 1 / (384 * k ^ 3) + 1 / (384 * k ^ 3) = (1 + 3 / (16 * k)) / (12 * k ^ 2) := by field_simp; ring
  have w : C.p b / 2 * (C.p b ^ 2 / 4) = C.p b ^ 3 / 8 := by ring
  linarith

end Cells

/-! ### Evenly spaced levels -/

/-- Cells of equal length. -/
noncomputable def evenCells (r : ℕ) : Cells r where
  T i := i / (r + 1)
  zero := by simp
  one := by push_cast; exact div_self (by positivity)
  lt i _ := by push_cast; gcongr; linarith

lemma evenCells_p (r i : ℕ) : (evenCells r).p i = 1 / (r + 1) := by
  show ((i + 1 : ℕ):ℝ) / (r + 1) - i / (r + 1) = _
  push_cast; ring

/-- The arc of a main group moves by a `k`-th of the cell from one cell to the next. -/
def shiftArc (M k i : ℕ) (g : Fin (M * k)) : Fin (M * k) :=
  ⟨g % M + M * ((g / M + i) % k), by
    have h := g.2
    have M0 : 0 < M := Nat.pos_of_ne_zero fun c => by simp [c] at h
    have k0 : 0 < k := Nat.pos_of_ne_zero fun c => by simp [c] at h
    have a := Nat.mod_lt (g:ℕ) M0; have b := Nat.mod_lt ((g:ℕ) / M + i) k0
    calc _ < M + M * ((g / M + i) % k) := by omega
      _ = M * ((g / M + i) % k + 1) := by ring
      _ ≤ M * k := Nat.mul_le_mul_left _ b⟩

lemma shiftArc_bij (M k i : ℕ) : Function.Bijective (shiftArc M k i) := by
  refine Finite.injective_iff_bijective.1 fun g h e => ?_
  have hg := g.2; have hh := h.2
  have M0 : 0 < M := Nat.pos_of_ne_zero fun c => by simp [c] at hg
  have e : (g:ℕ) % M + M * ((g / M + i) % k) = h % M + M * ((h / M + i) % k) := congrArg Fin.val e
  have e1 := congrArg (· % M) e
  have e2 := congrArg (· / M) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ M0, Nat.div_eq_of_lt (Nat.mod_lt _ M0), zero_add] at e1 e2
  have e3 : (g:ℕ) / M ≡ h / M [MOD k] := Nat.ModEq.add_right_cancel' i e2
  have e4 : (g:ℕ) / M = h / M := e3.eq_of_lt_of_lt (Nat.div_lt_of_lt_mul hg) (Nat.div_lt_of_lt_mul hh)
  apply Fin.ext
  rw [← Nat.div_add_mod (g:ℕ) M, ← Nat.div_add_mod (h:ℕ) M, e1, e4]

/-- A full turn meets every residue once. -/
lemma residue_sum (f : ℕ → ℝ) (k b : ℕ) (hk : 0 < k) : ∑ i ∈ range k, f ((b + i) % k) = ∑ i ∈ range k, f i := by
  have inj : Set.InjOn (fun i => (b + i) % k) (range k) := fun x hx y hy h => by
    have hx := mem_range.1 hx; have hy := mem_range.1 hy
    exact (Nat.ModEq.add_left_cancel' b h).eq_of_lt_of_lt hx hy
  have im : (range k).image (fun i => (b + i) % k) = range k :=
    eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact mem_range.2 (Nat.mod_lt _ hk)) (by rw [card_image_of_injOn inj])
  conv_rhs => rw [← im]
  rw [sum_image inj]

lemma sum_ids (k : ℕ) : ∑ i ∈ range k, (i:ℝ) = k * (k - 1) / 2 ∧ ∑ i ∈ range k, (i:ℝ) ^ 2 = k * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; push_cast; constructor <;> ring

/-- **Evenly spaced levels.** For `k = r + 1` evenly spaced levels and every `η > 0` some family has only matched blends of at most `k` groups with squared distance at least `(2 - 1/k² - η)/(12k²)`. -/
theorem blind_even (r : ℕ) {η : ℝ} (hη : 0 < η) : Defeats (evenCells r) ((2 - 1 / ((r:ℝ) + 1) ^ 2 - η) / (12 * ((r:ℝ) + 1) ^ 2)) := by
  set k : ℝ := r + 1 with hk
  have k0 : 0 < k := by positivity
  have k1 : 1 ≤ k := by rw [hk]; have : (0:ℝ) ≤ r := by positivity
                        linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / η)
  have M0' : (0:ℝ) < M := lt_trans (by positivity) hM
  have M0 : 0 < M := by exact_mod_cast M0'
  have nc : ((M * (r + 1) : ℕ):ℝ) = M * k := by push_cast; rfl
  refine (evenCells r).defeats_of (n := M * (r + 1)) (by positivity) (shiftArc M (r + 1)) (fun i _ => shiftArc_bij M (r + 1) i) (η := η / 2 / (12 * k ^ 2)) (by positivity) fun g => ?_
  rw [Cells.cost_split]
  simp only [evenCells_p, ← hk]
  set c : ℝ := 1 / 2 - ((g:ℕ) % M : ℕ) / (M * k) - 1 / (M * k) / 2 with hc
  have md : ∀ i, Cells.mid (shiftArc M (r + 1)) g i = c - (((g:ℕ) / M + i) % (r + 1) : ℕ) / k := fun i => by
    unfold Cells.mid
    rw [nc, show ((shiftArc M (r + 1) i g : Fin _) : ℕ) = (g:ℕ) % M + M * (((g:ℕ) / M + i) % (r + 1)) from rfl, hc, Nat.cast_add, Nat.cast_mul]
    field_simp; ring
  simp only [md]
  rw [residue_sum (fun j => 1 / k * (1 / k * (c - (j:ℝ) / k)) ^ 2) (r + 1) _ (Nat.succ_pos r), residue_sum (fun j => 1 / k * (1 / k * (c - (j:ℝ) / k))) (r + 1) _ (Nat.succ_pos r)]
  obtain ⟨i1, i2⟩ := sum_ids (r + 1)
  rw [show ((r + 1 : ℕ):ℝ) = k by push_cast; rfl] at i1 i2
  have s1 : ∑ j ∈ range (r + 1), 1 / k * (1 / k * (c - (j:ℝ) / k)) = (c - (k - 1) / (2 * k)) / k := by
    rw [show (∑ j ∈ range (r + 1), 1 / k * (1 / k * (c - (j:ℝ) / k))) = ∑ j ∈ range (r + 1), (c / k ^ 2 - 1 / k ^ 3 * (j:ℝ)) from sum_congr rfl fun j _ => by field_simp,
      sum_sub_distrib, ← mul_sum, i1, sum_const, card_range, nsmul_eq_mul, show ((r + 1 : ℕ):ℝ) = k by push_cast; rfl]
    field_simp
  have s2 : ∑ j ∈ range (r + 1), 1 / k * (1 / k * (c - (j:ℝ) / k)) ^ 2 = (c ^ 2 - c * (k - 1) / k + (k - 1) * (2 * k - 1) / (6 * k ^ 2)) / k ^ 2 := by
    rw [show (∑ j ∈ range (r + 1), 1 / k * (1 / k * (c - (j:ℝ) / k)) ^ 2) = ∑ j ∈ range (r + 1), (c ^ 2 / k ^ 3 - 2 * c / k ^ 4 * (j:ℝ) + 1 / k ^ 5 * (j:ℝ) ^ 2) from
        sum_congr rfl fun j _ => by field_simp; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, i1, i2, sum_const, card_range, nsmul_eq_mul, show ((r + 1 : ℕ):ℝ) = k by push_cast; rfl]
    field_simp
  have s3 : ∑ _j ∈ range (r + 1), (1 / k) ^ 3 = 1 / k ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul, show ((r + 1 : ℕ):ℝ) = k by push_cast; rfl]; field_simp
  rw [s1, s2, s3, nc]
  have e : (1 - 1 / (M * k)) ^ 2 / 12 * (1 / k ^ 2) + ((c ^ 2 - c * (k - 1) / k + (k - 1) * (2 * k - 1) / (6 * k ^ 2)) / k ^ 2 - ((c - (k - 1) / (2 * k)) / k) ^ 2) =
      ((1 - 1 / (M * k)) ^ 2 + 1 - 1 / k ^ 2) / (12 * k ^ 2) := by field_simp; ring
  rw [e, ← add_div]
  gcongr
  have z : 1 / (M * k) ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 < M * η := by rwa [div_lt_iff₀ hη] at hM
    nlinarith [mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ M * η)]
  nlinarith [sq_nonneg (1 / (M * k))]

end BlendAudit
