import BlendAudit.LevelGame
import BlendAudit.AuditNumber
import BlendAudit.CalibrationError

/-!
# The game and families of single points

If every group is a single point, the best blend of `k` groups costs at most the value of the game with levels. And the value of the game is at most the largest cost over all such families. The second part uses the minimax theorem.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### The payoff changes slowly -/

lemma levelPay_unit {L : Finset ℝ} (hL : ∀ l ∈ L, 0 ≤ l ∧ l ≤ 1) {l : ℝ} (hl : l ∈ insert 0 (insert 1 L)) : 0 ≤ l ∧ l ≤ 1 := by
  rcases mem_insert.1 hl with rfl | hl
  · norm_num
  rcases mem_insert.1 hl with rfl | hl
  · norm_num
  · exact hL l hl

/-- Moving the height and every level a little moves the payoff a little. -/
lemma levelPay_move {L L' : Finset ℝ} (hL : ∀ l ∈ L, 0 ≤ l ∧ l ≤ 1) (hL' : ∀ l ∈ L', 0 ≤ l ∧ l ≤ 1) {η : ℝ} (near : ∀ l ∈ L, ∃ l' ∈ L', |l - l'| ≤ η) (η0 : 0 ≤ η)
    {u u' : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hu' : 0 ≤ u' ∧ u' ≤ 1) (hd : |u - u'| ≤ η) : levelPay L' u' ≤ levelPay L u + 4 * η := by
  obtain ⟨l, hl, e⟩ := exists_mem_eq_inf' (s := insert 0 (insert 1 L)) ⟨0, mem_insert_self _ _⟩ fun l => (u - l) ^ 2
  have e' : levelPay L u = (u - l) ^ 2 := e
  have : ∃ l' ∈ insert 0 (insert 1 L'), |l - l'| ≤ η := by
    rcases mem_insert.1 hl with rfl | hl
    · exact ⟨0, mem_insert_self _ _, by simpa using η0⟩
    rcases mem_insert.1 hl with rfl | hl
    · exact ⟨1, mem_insert_of_mem (mem_insert_self _ _), by simpa using η0⟩
    · obtain ⟨l', h, d⟩ := near l hl; exact ⟨l', mem_insert_of_mem (mem_insert_of_mem h), d⟩
  obtain ⟨l', h, d⟩ := this
  refine (levelPay_le h).trans ?_
  have b := levelPay_unit hL hl; have b' := levelPay_unit hL' h
  rw [e']
  have s : |(u' - l') - (u - l)| ≤ 2 * η := by
    have : (u' - l') - (u - l) = (l - l') - (u - u') := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have t : |(u' - l') + (u - l)| ≤ 2 := abs_le.2 ⟨by linarith [b.2, b'.2, hu.1, hu'.1], by linarith [b.1, b'.1, hu.2, hu'.2]⟩
  have : (u' - l') ^ 2 - (u - l) ^ 2 ≤ 4 * η := by
    calc _ = ((u' - l') - (u - l)) * ((u' - l') + (u - l)) := by ring
      _ ≤ |(u' - l') - (u - l)| * |(u' - l') + (u - l)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 2 * η * 2 := mul_le_mul s t (abs_nonneg _) (by linarith)
      _ = _ := by ring
  linarith

/-! ### Finite games -/

/-- **The minimax theorem for finite games.** If against every mixed choice of rows some column pays at most `q`, one mixed choice of columns pays at most `q` against every row. -/
lemma finite_minimax {U C : Type*} [Fintype U] [Fintype C] [Nonempty U] [Nonempty C] (a : U → C → ℝ) {q : ℝ} (h : ∀ P : U → ℝ, IsBlend P → ∃ c, ∑ u, P u * a u c ≤ q) :
    ∃ μ : C → ℝ, IsBlend μ ∧ ∀ u, ∑ c, μ c * a u c ≤ q := by
  classical
  let f : (C → ℝ) → (U → ℝ) → ℝ := fun μ P => ∑ u, ∑ c, P u * μ c * a u c
  have neC : (stdSimplex ℝ C).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary C)⟩
  have neU : (stdSimplex ℝ U).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary U)⟩
  obtain ⟨μ, hμ, P, hP, sad⟩ := Sion.exists_isSaddlePointOn (f := f) (X := stdSimplex ℝ C) (Y := stdSimplex ℝ U) neC (convex_stdSimplex ℝ C) (isCompact_stdSimplex ℝ C)
    (fun P _ => (show Continuous fun μ : C → ℝ => f μ P by fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun P _ => ConvexOn.quasiconvexOn ⟨convex_stdSimplex ℝ C, fun x _ y _ s t _ _ _ => le_of_eq (by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun c _ => by ring)⟩)
    (convex_stdSimplex ℝ U) neU (isCompact_stdSimplex ℝ U)
    (fun μ _ => (show Continuous fun P : U → ℝ => f μ P by fun_prop).continuousOn.upperSemicontinuousOn)
    (fun μ _ => ConcaveOn.quasiconcaveOn ⟨convex_stdSimplex ℝ U, fun x _ y _ s t _ _ _ => le_of_eq (by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun c _ => by ring)⟩)
  obtain ⟨c, hc⟩ := h P hP
  refine ⟨μ, hμ, fun u => ?_⟩
  have := sad (Pi.single c 1) (single_mem_stdSimplex ℝ c) (Pi.single u 1) (single_mem_stdSimplex ℝ u)
  have e1 : f μ (Pi.single u 1) = ∑ c, μ c * a u c := by
    simp only [f]; rw [sum_eq_single u (fun u' _ hu' => by simp [hu']) fun h => absurd (mem_univ _) h]
    exact sum_congr rfl fun c _ => by simp
  have e2 : f (Pi.single c 1) P = ∑ u, P u * a u c := by
    simp only [f]; refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single c (fun c' _ hc' => by simp [hc']) fun h => absurd (mem_univ _) h]; simp
  rw [e1, e2] at this
  exact this.trans hc

/-! ### Families of single points -/

/-- Squared distance of two blends of single points at the places `x`. -/
noncomputable def pointGap {n : ℕ} (x : Fin n → ℝ) (v w : Fin n → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (upto x v t - upto x w t) ^ 2

/-- Heights are levels: any law of finitely many heights comes from a family of single points. -/
lemma heights_from_points {N : ℕ} (u : Fin N → ℝ) (P : Fin N → ℝ) (hP : IsBlend P) (mono : Monotone u) (u0 : ∀ i, 0 ≤ u i) (u1 : ∀ i, u i ≤ 1) :
    ∃ (x : Fin (N + 1) → ℝ) (w : Fin (N + 1) → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ IsBlend w ∧
      ∀ v, IsBlend v → pointGap x v w = ∑ i : Fin N, P i * (∑ j : Fin (N + 1), (if j.val ≤ i.val then v j else 0) - u i) ^ 2 := by
  -- the point number `j` sits where the first `j` probabilities end
  let c : ℕ → ℝ := fun j => ∑ i ∈ univ.filter fun i : Fin N => i.val < j, P i
  let U : ℕ → ℝ := fun j => if j = 0 then 0 else if h : j - 1 < N then u ⟨j - 1, h⟩ else 1
  have cm : Monotone c := fun a b hab => sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hi).2; omega⟩) fun i _ _ => hP.1 i
  have c0 : c 0 = 0 := by simp [c]
  have cN : c N = 1 := by simp only [c]; rw [filter_true_of_mem fun i _ => i.2]; exact hP.2
  have cs : ∀ i : Fin N, c (i + 1) = c i + P i := fun i => by
    have : (univ.filter fun i' : Fin N => i'.val < i.val + 1) = insert i (univ.filter fun i' : Fin N => i'.val < i.val) := by ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    simp only [c, this]; rw [sum_insert (by simp)]; ring
  have Um : ∀ j, j ≤ N → U j ≤ U (j + 1) := fun j hj => by
    simp only [U, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    split_ifs with h1 h2 h2 h3 <;> first | exact u0 _ | norm_num | skip
    · exact mono (by simp [Fin.le_def])
    · exact u1 _
    · omega
  have UN : U (N + 1) = 1 := by simp [U]
  let x : Fin (N + 1) → ℝ := fun j => c j
  let w : Fin (N + 1) → ℝ := fun j => U (j + 1) - U j
  have ws : ∀ m, m ≤ N + 1 → ∑ j ∈ range m, (U (j + 1) - U j) = U m := fun m _ => by rw [sum_range_sub]; simp [U]
  refine ⟨x, w, fun i => ⟨c0 ▸ cm (Nat.zero_le _), cN ▸ cm (by omega)⟩, ⟨fun j => sub_nonneg.2 (Um j (by omega)), ?_⟩, fun v hv => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun j => U (j + 1) - U j) (N + 1), ws _ le_rfl, UN]
  -- on the piece between `c i` and `c (i + 1)`
  have val : ∀ (i : Fin N) (z : Fin (N + 1) → ℝ) (t : ℝ), c i ≤ t → t < c (i + 1) → upto x z t = ∑ j : Fin (N + 1), if j.val ≤ i.val then z j else 0 := fun i z t h0 h1 => by
    unfold upto; refine sum_congr rfl fun j _ => ?_
    unfold step; split_ifs with a b b
    · ring
    · exact absurd (lt_of_lt_of_le h1 (cm (by omega : i.val + 1 ≤ j.val))) (not_lt.2 a)
    · exact absurd ((cm b).trans h0) a
    · ring
  have wi : ∀ i : Fin N, ∑ j : Fin (N + 1), (if j.val ≤ i.val then w j else 0) = u i := fun i => by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then U (j + 1) - U j else 0) (N + 1), ← sum_filter]
    have : (range (N + 1)).filter (fun j => j ≤ i.val) = range (i + 1) := by ext j; simp only [mem_filter, mem_range]; omega
    rw [this, ws _ (by omega)]; simp [U]
  have nice : Nice fun t => (upto x v t - upto x w t) * (upto x v t - upto x w t) := ((nice_upto x v).sub (nice_upto x w)).mul ((nice_upto x v).sub (nice_upto x w))
  have int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun t => (upto x v t - upto x w t) ^ 2) volume a b := fun a b h0 h h1 => by
    simp only [sq]
    exact nice.integrable.mono_set (by rw [Set.uIcc_of_le h, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc h0 h1)
  have cb : ∀ j, 0 ≤ c j := fun j => c0 ▸ cm (Nat.zero_le _)
  have ct : ∀ j, c j ≤ 1 := fun j => by simp only [c]; rw [← hP.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hP.1 i
  have split := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => (upto x v t - upto x w t) ^ 2) (μ := volume) (a := c) (n := N) fun k _ => int _ _ (cb _) (cm (Nat.le_succ k)) (ct _)
  rw [c0, cN] at split
  rw [pointGap, ← split, ← Fin.sum_univ_eq_sum_range (fun k => ∫ t in (c k)..(c (k + 1)), (upto x v t - upto x w t) ^ 2) N]
  refine sum_congr rfl fun i _ => ?_
  have : ∫ t in (c i)..(c (i + 1)), (upto x v t - upto x w t) ^ 2 = ∫ _t in (c i)..(c (i + 1)), (∑ j : Fin (N + 1), (if j.val ≤ i.val then v j else 0) - u i) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ c (i + 1) := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht hm
    rw [Set.uIoc_of_le (cm (Nat.le_succ _))] at hm
    rw [val i v t hm.1.le (lt_of_le_of_ne hm.2 ht), val i w t hm.1.le (lt_of_le_of_ne hm.2 ht), wi]
  rw [this, intervalIntegral.integral_const, cs]; simp

/-- The heights of a blend of `k` points are `0`, `1` and at most `k - 1` levels. -/
lemma few_heights {N k : ℕ} (v : Fin (N + 1) → ℝ) (hv : IsBlend v) (hk : (supp v).card ≤ k) :
    ∃ L : Finset ℝ, L.card ≤ k - 1 ∧ (∀ l ∈ L, 0 ≤ l ∧ l ≤ 1) ∧ ∀ i : ℕ, (∑ j : Fin (N + 1), if j.val ≤ i then v j else 0) ∈ insert 0 (insert 1 L) := by
  classical
  let G : ℕ → ℝ := fun i => ∑ j : Fin (N + 1), if j.val ≤ i then v j else 0
  have ne : (supp v).Nonempty := by
    by_contra c
    rw [not_nonempty_iff_eq_empty] at c
    have : ∀ g, v g = 0 := fun g => by by_contra h; have : g ∈ supp v := by simp [supp, h]
                                       rw [c] at this; simp at this
    have := hv.2; simp_all
  let top := (supp v).max' ne
  have G01 : ∀ i, 0 ≤ G i ∧ G i ≤ 1 := fun i => ⟨sum_nonneg fun j _ => by split_ifs <;> [exact hv.1 j; exact le_rfl], by
    rw [← hv.2]; exact sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact hv.1 j]⟩
  refine ⟨((supp v).erase top).image fun j => G j.val, ?_, fun l hl => ?_, fun i => ?_⟩
  · refine card_image_le.trans ?_
    rw [card_erase_of_mem (max'_mem _ _)]; omega
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hl; exact G01 _
  · by_cases h : ∃ j ∈ supp v, j.val ≤ i
    · let T := (supp v).filter fun j => j.val ≤ i
      have Tn : T.Nonempty := by obtain ⟨j, h1, h2⟩ := h; exact ⟨j, mem_filter.2 ⟨h1, h2⟩⟩
      set m := T.max' Tn with hm
      have mT := mem_filter.1 (max'_mem T Tn)
      have e : G i = G m.val := sum_congr rfl fun j _ => by
        by_cases z : v j = 0
        · simp [z]
        · have js : j ∈ supp v := by simp [supp, z]
          have : j.val ≤ i ↔ j.val ≤ m.val := ⟨fun a => Fin.le_def.1 (le_max' T j (mem_filter.2 ⟨js, a⟩)), fun a => a.trans mT.2⟩
          simp only [this]
      show G i ∈ _
      by_cases c : m = top
      · refine mem_insert_of_mem (mem_insert.2 (Or.inl ?_))
        rw [e, c, ← hv.2]
        refine sum_congr rfl fun j _ => ?_
        split_ifs with a
        · rfl
        · by_contra z
          exact a (Fin.le_def.1 (le_max' _ j (by simp [supp]; exact fun h => z h.symm)))
      · rw [e]; exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨m, mem_erase.2 ⟨c, mT.1⟩, rfl⟩))
    · push Not at h
      refine mem_insert.2 (Or.inl ?_)
      refine sum_eq_zero fun j _ => ?_
      split_ifs with a
      · by_contra z; exact absurd a (not_le.2 (h j (by simp [supp, z])))
      · rfl

/-- **The value of the game is at most the largest cost of families of single points.** If in every family of single points every blend `w` has a blend of at most `k` groups within squared distance `q`,
then for every `η > 0` some mixture of finitely many choices of at most `k - 1` levels pays at most `q + η` at every height. -/
theorem game_from_points {k : ℕ} {q : ℝ} (h : ∀ (n : ℕ) (x w : Fin n → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) → IsBlend w → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ pointGap x v w ≤ q) {η : ℝ} (hη : 0 < η) :
    ∃ (C : Finset (Finset ℝ)) (μ : Finset ℝ → ℝ), (∀ L ∈ C, L.card ≤ k - 1 ∧ ∀ l ∈ L, 0 ≤ l ∧ l ≤ 1) ∧ (∀ L ∈ C, 0 ≤ μ L) ∧ ∑ L ∈ C, μ L = 1 ∧
      ∀ u, 0 ≤ u → u ≤ 1 → ∑ L ∈ C, μ L * levelPay L u ≤ q + η := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / η)
  have M0 : (0:ℝ) < M := lt_trans (by positivity) hM
  have M1 : 0 < M := by exact_mod_cast M0
  have fine : 8 * (1 / (M:ℝ)) ≤ η := by rw [mul_one_div, div_le_iff₀ M0]; rw [div_lt_iff₀ hη] at hM; linarith
  let grid : Finset ℝ := (range (M + 1)).image fun i : ℕ => (i:ℝ) / M
  have grid01 : ∀ l ∈ grid, 0 ≤ l ∧ l ≤ 1 := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    have : (i:ℝ) ≤ M := by exact_mod_cast (by have := mem_range.1 hi; omega : i ≤ M)
    exact ⟨by positivity, by rw [div_le_one M0]; exact this⟩
  let rd : ℝ → ℝ := fun l => (⌊(M:ℝ) * l⌋₊ : ℝ) / M
  have rdg : ∀ l, 0 ≤ l → l ≤ 1 → rd l ∈ grid ∧ |l - rd l| ≤ 1 / M := fun l l0 l1 => by
    have a := Nat.floor_le (mul_nonneg M0.le l0)
    have b := (Nat.lt_floor_add_one ((M:ℝ) * l)).le
    refine ⟨mem_image.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith))), rfl⟩, ?_⟩
    have : l - rd l = ((M:ℝ) * l - ⌊(M:ℝ) * l⌋₊) / M := by simp only [rd]; field_simp
    rw [this, abs_of_nonneg (div_nonneg (by linarith) M0.le)]
    exact div_le_div_of_nonneg_right (by linarith) M0.le
  let C : Finset (Finset ℝ) := grid.powerset.filter fun L => L.card ≤ k - 1
  have C01 : ∀ L ∈ C, ∀ l ∈ L, 0 ≤ l ∧ l ≤ 1 := fun L hL l hl => grid01 l (mem_powerset.1 (mem_filter.1 hL).1 hl)
  have : Nonempty C := ⟨⟨∅, mem_filter.2 ⟨empty_mem_powerset _, Nat.zero_le _⟩⟩⟩
  let ht : Fin (M + 1) → ℝ := fun i => (i.val:ℝ) / M
  have ht01 : ∀ i, 0 ≤ ht i ∧ ht i ≤ 1 := fun i => grid01 _ (mem_image.2 ⟨i, mem_range.2 i.2, rfl⟩)
  obtain ⟨μ, hμ, pay⟩ := finite_minimax (U := Fin (M + 1)) (C := C) (fun i L => levelPay L.1 (ht i)) (q := q + 4 * (1 / M)) fun P hP => by
    obtain ⟨x, w, x01, hw, gap⟩ := heights_from_points ht P hP (fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) M0.le) (fun i => (ht01 i).1) fun i => (ht01 i).2
    obtain ⟨v, hv, sv, dv⟩ := h _ x w x01 hw
    obtain ⟨L, cL, L01, inL⟩ := few_heights v hv sv
    rw [gap v hv] at dv
    refine ⟨⟨L.image rd, mem_filter.2 ⟨mem_powerset.2 fun l hl => ?_, card_image_le.trans cL⟩⟩, ?_⟩
    · obtain ⟨l', hl', rfl⟩ := mem_image.1 hl; exact (rdg l' (L01 l' hl').1 (L01 l' hl').2).1
    · have s : ∀ i, levelPay (L.image rd) (ht i) ≤ (∑ j : Fin (M + 1 + 1), (if j.val ≤ i.val then v j else 0) - ht i) ^ 2 + 4 * (1 / M) := fun i => by
        refine (levelPay_move (u := ht i) L01 (fun l hl => ?_) (fun l hl => ⟨rd l, mem_image_of_mem _ hl, (rdg l (L01 l hl).1 (L01 l hl).2).2⟩) (by positivity) (ht01 i) (ht01 i) (by simp)).trans ?_
        · obtain ⟨l', hl', rfl⟩ := mem_image.1 hl; exact grid01 _ (rdg l' (L01 l' hl').1 (L01 l' hl').2).1
        · have := levelPay_le (u := ht i) (inL i.val); rw [sub_sq_comm]; linarith
      calc _ ≤ ∑ i, P i * ((∑ j : Fin (M + 1 + 1), (if j.val ≤ i.val then v j else 0) - ht i) ^ 2 + 4 * (1 / M)) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (s i) (hP.1 i)
        _ = ∑ i, P i * (∑ j : Fin (M + 1 + 1), (if j.val ≤ i.val then v j else 0) - ht i) ^ 2 + 4 * (1 / M) := by simp only [mul_add, sum_add_distrib, ← sum_mul, hP.2, one_mul]
        _ ≤ _ := by linarith
  refine ⟨C, fun L => if hL : L ∈ C then μ ⟨L, hL⟩ else 0, fun L hL => ⟨(mem_filter.1 hL).2, C01 L hL⟩, fun L hL => ?_, ?_, fun u u0 u1 => ?_⟩
  · simp only [hL, dif_pos]; exact hμ.1 _
  · rw [← hμ.2, ← sum_coe_sort C]; exact sum_congr rfl fun L _ => by simp
  · obtain ⟨g, d⟩ := rdg u u0 u1
    obtain ⟨i, hi, e⟩ := mem_image.1 g
    have p := pay ⟨i, mem_range.1 hi⟩
    have : ∑ L ∈ C, (if hL : L ∈ C then μ ⟨L, hL⟩ else 0) * levelPay L u = ∑ L : C, μ L * levelPay L.1 u := by
      rw [← sum_coe_sort C]; exact sum_congr rfl fun L _ => by simp
    rw [this]
    have step : ∀ L : C, levelPay L.1 u ≤ levelPay L.1 (ht ⟨i, mem_range.1 hi⟩) + 4 * (1 / M) := fun L => by
      refine levelPay_move (C01 L.1 L.2) (C01 L.1 L.2) (fun l hl => ⟨l, hl, by simp⟩) (by positivity) (ht01 _) ⟨u0, u1⟩ ?_
      show |(i:ℝ) / M - u| ≤ _
      have e' : (i:ℝ) / M = rd u := e
      rw [e', abs_sub_comm]; exact d
    calc _ ≤ ∑ L : C, μ L * (levelPay L.1 (ht ⟨i, mem_range.1 hi⟩) + 4 * (1 / M)) := sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (step L) (hμ.1 L)
      _ = ∑ L : C, μ L * levelPay L.1 (ht ⟨i, mem_range.1 hi⟩) + 4 * (1 / M) := by simp only [mul_add, sum_add_distrib, ← sum_mul, hμ.2, one_mul]
      _ ≤ _ := by linarith

end BlendAudit
