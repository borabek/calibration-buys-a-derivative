import BlendAudit.SharpLower

/-!
# Small shifts: the order is attained

All weights lie between `(1 - δ) / (4 k + 2)` and `(1 + δ) / (4 k + 2)`. A group is free if its weight lies strictly between the two limits.
`A` never loses on such a blend with at most `k` free groups, but `B` wins by `δ² / (3456 k²)` on the equal blend.
-/

open Finset

namespace BlendAudit

/-- If every weight is at a limit except at most `k`, both limits are taken more than `k` times. Hence for each `α` more than `k` weights are at least `δ` away from `1 + α`. -/
lemma many_far {n k : ℕ} (hnk : n = 2 * k + 1) {δ : ℝ} (hδ : 0 < δ) (r : Fin (2 * n) → ℝ) (lo : ∀ g, 1 - δ ≤ r g) (hi : ∀ g, r g ≤ 1 + δ) (tot : ∑ g, r g = 2 * n)
    (free : (univ.filter fun g => 1 - δ < r g ∧ r g < 1 + δ).card ≤ k) (α : ℝ) : k + 1 ≤ (univ.filter fun g => δ ≤ |1 + α - r g|).card := by
  classical
  set F := univ.filter fun g => 1 - δ < r g ∧ r g < 1 + δ
  have size : ((univ : Finset (Fin (2 * n))).card : ℝ) = 2 * n := by simp
  have s0 : ∑ g, (r g - 1) = 0 := by rw [sum_sub_distrib, tot, sum_const, nsmul_eq_mul, size]; ring
  have fr : ((F.card : ℕ) : ℝ) ≤ k := by exact_mod_cast free
  have nr : (n:ℝ) = 2 * k + 1 := by rw [hnk]; push_cast; ring
  -- one side at a time
  have side : ∀ (P : Finset (Fin (2 * n))) (σ : ℝ), σ ^ 2 = 1 → (∀ g, g ∉ P → g ∉ F → σ * (r g - 1) ≤ -δ) → k + 1 ≤ P.card := fun P σ hσ out => by
    have b : ∀ g, σ * (r g - 1) ≤ δ * (2 * (if g ∈ P then 1 else 0) + 2 * (if g ∈ F then 1 else 0) - 1) := fun g => by
      have ab : σ * (r g - 1) ≤ δ := by
        have h1 := lo g
        have h2 := hi g
        rcases mul_self_eq_one_iff.1 ((sq σ).symm.trans hσ) with h | h
        all_goals (rw [h]; linarith)
      by_cases p : g ∈ P <;> by_cases f : g ∈ F <;> simp only [p, f, ite_true, ite_false]
      · linarith
      · linarith
      · linarith
      · have := out g p f; linarith
    have t := sum_le_sum fun g (_ : g ∈ (univ : Finset (Fin (2 * n)))) => b g
    rw [← mul_sum, s0, mul_zero, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, size] at t
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at t
    have t2 := nonneg_of_mul_nonneg_right t hδ
    have : (k:ℝ) + 1 ≤ P.card := by linarith
    exact_mod_cast this
  rcases le_total α 0 with h | h
  · refine side _ 1 (by norm_num) fun g hg hf => ?_
    simp only [F, mem_filter, mem_univ, true_and, not_and, not_lt, not_le] at hg hf
    by_cases e : 1 - δ < r g
    · have := hf e
      have a := le_abs_self (-(1 + α - r g)); rw [abs_neg] at a; linarith
    · linarith
  · refine side _ (-1) (by norm_num) fun g hg hf => ?_
    simp only [F, mem_filter, mem_univ, true_and, not_and, not_lt, not_le] at hg hf
    by_cases e : 1 - δ < r g
    · have := hf e; linarith
    · have a := le_abs_self (1 + α - r g); linarith

/-- Many jumps make a step function long. Every cell has length at least `1 / (4 n)` and is next to at most two jumps. -/
lemma jumps_long {n : ℕ} (hn : 1 ≤ n) (D : ℕ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (T : Finset ℕ) (hT : ∀ i ∈ T, i + 1 < 2 * n ∧ θ ≤ |D (i + 1) - D i|) :
    T.card * (θ ^ 2 / (16 * n)) ≤ ∑ i ∈ range (2 * n), len n i * D i ^ 2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have long : ∀ i ∈ range (2 * n), 1 / (4 * n) * D i ^ 2 ≤ len n i * D i ^ 2 := fun i hi => by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi := mem_range.1 hi
    obtain ⟨a1, a2⟩ := uu_pos hn hi.le
    obtain ⟨b1, b2⟩ := uu_pos hn (show i + 1 ≤ 2 * n by omega)
    have e : len n i = 1 / n / (uu n i * uu n (i + 1)) := by
      by_cases h : i < n
      · exact len_left hn h
      · exact len_right hn (not_lt.1 h) hi
    rw [e, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [mul_le_mul a2 b2 (by linarith) (by norm_num)]
  have one : ∀ i ∈ T, θ ^ 2 / 2 ≤ D i ^ 2 + D (i + 1) ^ 2 := fun i hi => by
    have := pow_le_pow_left₀ hθ (hT i hi).2 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (D (i + 1) + D i)]
  have sub1 : T ⊆ range (2 * n) := fun i hi => mem_range.2 (by have := (hT i hi).1; omega)
  have p1 : ∑ i ∈ T, D i ^ 2 ≤ ∑ i ∈ range (2 * n), D i ^ 2 := sum_le_sum_of_subset_of_nonneg sub1 fun i _ _ => sq_nonneg _
  have p2 : ∑ i ∈ T, D (i + 1) ^ 2 ≤ ∑ i ∈ range (2 * n), D i ^ 2 := by
    rw [← sum_image (s := T) (g := fun i => i + 1) (f := fun i => D i ^ 2) fun a _ b _ h => by simpa using h]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hj; exact mem_range.2 (hT i hi).1) fun i _ _ => sq_nonneg _
  have all := sum_le_sum one
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at all
  have low := sum_le_sum long
  rw [← mul_sum] at low
  refine le_trans ?_ low
  have : (T.card:ℝ) * (θ ^ 2 / (16 * n)) = 1 / (4 * n) * (T.card * (θ ^ 2 / 2) / 2) := by field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma last_step {N ε α V M : ℝ} (h : M ≤ N) (low : ε ≤ V - (1 + α) ^ 2 * N) : 1 - 2 * V ≤ 1 - 2 * (N + ε + 2 * α * N + α ^ 2 * M) := by
  have := mul_le_mul_of_nonneg_left h (sq_nonneg α)
  have e : (1 + α) ^ 2 * N = N + 2 * α * N + α ^ 2 * N := by ring
  rw [e] at low
  linarith

lemma cube_step {k n δ : ℝ} (k0 : 0 < k) (n0 : 0 < n) (h : n ≤ 3 * k) : δ ^ 2 / (6912 * k ^ 2) ≤ k * ((δ / (4 * n)) ^ 2 / (16 * n)) := by
  have e : k * ((δ / (4 * n)) ^ 2 / (16 * n)) = δ ^ 2 * k / (256 * n ^ 3) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n0.le h 3) (sq_nonneg δ)
  calc δ ^ 2 * (256 * n ^ 3) = 256 * (δ ^ 2 * n ^ 3) := by ring
    _ ≤ 256 * (δ ^ 2 * (3 * k) ^ 3) := by linarith
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **Small shifts, lower bound.** The order `δ² / k²` cannot be improved. -/
theorem shift_lower (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (A : Model (Fin (2 * (2 * k + 1))) (Fin 3)) (B : Model (Fin (2 * (2 * k + 1))) (Fin (2 * (2 * k + 1)) ⊕ Bool)),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      B.auroc (fun _ => 1 / (4 * (k:ℝ) + 2)) - A.auroc (fun _ => 1 / (4 * (k:ℝ) + 2)) = δ ^ 2 / (3456 * (k:ℝ) ^ 2) ∧
      ∀ v, IsBlend v → (∀ g, (1 - δ) / (4 * k + 2) ≤ v g ∧ v g ≤ (1 + δ) / (4 * k + 2)) →
        (univ.filter fun g => (1 - δ) / (4 * k + 2) < v g ∧ v g < (1 + δ) / (4 * k + 2)).card ≤ k → B.auroc v ≤ A.auroc v := by
  set n := 2 * k + 1 with hnk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn : 1 ≤ n := by omega
  have nr : (n:ℝ) = 2 * k + 1 := by rw [hnk]; push_cast; ring
  have n0 : (0:ℝ) < n := by linarith
  have two : 4 * (k:ℝ) + 2 = 2 * n := by rw [nr]; ring
  rw [two]
  set N : ℝ := (7 - 1 / (n:ℝ) ^ 2) / 96 with hN
  have hi : 1 / (n:ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hi0 : 0 < 1 / (n:ℝ) ^ 2 := by positivity
  have N1 : N ≤ 7 / 96 := by rw [hN]; linarith
  have N2 : (7 - 1 / 9) / 96 ≤ N := by rw [hN]; linarith
  set ε : ℝ := δ ^ 2 / (6912 * (k:ℝ) ^ 2) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 6912 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_le_one₀ hδ.le hδ1 (n := 2), one_le_pow₀ k1 (n := 2)]
  set c := √(N + ε) with hc
  have cc : c ^ 2 = N + ε := Real.sq_sqrt (by linarith)
  have c1 : 267 / 1000 ≤ c := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have c2 : c ≤ 271 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have c0 : 0 < c := by linarith
  let l : Fin (2 * n) → ℝ := fun g => (uu n g - 1) * (4 - uu n g) / 16
  let a : Fin (2 * n) → ℝ := fun g => c + (l g - N) / c
  have hl : ∀ g, 0 ≤ l g ∧ l g ≤ 1 / 8 := fun g => by
    obtain ⟨h1, h2⟩ := uu_pos hn g.2.le
    simp only [l]
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have ha0 : ∀ g, 0 ≤ a g := fun g => by
    have := (hl g).1
    have : -c ≤ (l g - N) / c := by rw [le_div_iff₀ c0]; nlinarith
    simp only [a]; linarith
  have ha1 : ∀ g, a g ≤ 1 / 2 := fun g => by
    have := (hl g).2
    have : (l g - N) / c ≤ 1 / 2 - c := by rw [div_le_iff₀ c0]; nlinarith
    simp only [a]; linarith
  have av : ∀ v, IsBlend v → ∑ g, v g * a g = c + ((∑ g, v g * l g) - N) / c := by
    intro v hv
    have : ∀ g, v g * a g = v g * (c - N / c) + v g * l g * (1 / c) := fun g => by simp only [a]; ring
    simp only [this, sum_add_distrib, ← sum_mul, hv.2]
    ring
  have lv : ∀ v : Fin (2 * n) → ℝ, ∑ g, v g * l g = ∑ i ∈ range (2 * n), len n i * fv n v i * bb n i := fun v => by
    have : ∀ g : Fin (2 * n), v g * l g = ∑ i ∈ range (2 * n), v g * (len n i * ff n g i * bb n i) := fun g => by rw [← mul_sum, ff_bb hn g g.2.le]
    simp only [this, fv]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun g _ => by ring
  let w : Fin (2 * n) → ℝ := fun _ => 1 / (2 * (n:ℝ))
  have hw : IsBlend w := ⟨fun _ => by positivity, by simp [w]; field_simp⟩
  have fw : ∀ i ∈ range (2 * n), fv n w i = bb n i := fun i hi => by
    rw [← blend_eq hn i (mem_range.mp hi), fv, ← Fin.sum_univ_eq_sum_range (fun g => 1 / (2 * (n:ℝ)) * ff n g i)]
  have lw : ∑ g, w g * l g = N := by
    rw [lv, hN, ← bb_energy hn]; exact sum_congr rfl fun i hi => by rw [fw i hi]; ring
  have ew : ∑ i ∈ range (2 * n), len n i * fv n w i ^ 2 = N := by
    rw [hN, ← bb_energy hn]; exact sum_congr rfl fun i hi => by rw [fw i hi]
  refine ⟨scoreA a ha0 ha1, scoreB hn, rateA a ha0 ha1, rateB hn, ?_, fun v hv box free => ?_⟩
  · change (scoreB hn).auroc w - (scoreA a ha0 ha1).auroc w = _
    rw [aurocA a ha0 ha1 hw, aurocB hn hw, ew, av w hw, lw]
    have : δ ^ 2 / (3456 * (k:ℝ) ^ 2) = 2 * ε := by rw [hε]; field_simp; norm_num
    rw [this, sub_self, zero_div, add_zero, cc]; ring
  · have hN0 : 0 < N := by linarith
    set V := ∑ i ∈ range (2 * n), len n i * fv n v i ^ 2 with hV
    set α : ℝ := (∑ g, v g * l g) / N - 1 with hα
    have hlα : ∑ g, v g * l g = (1 + α) * N := by rw [hα]; field_simp; ring
    have d2 : ∑ i ∈ range (2 * n), len n i * ((1 + α) * bb n i - fv n v i) ^ 2 = V - (1 + α) ^ 2 * N := by
      have e : ∀ i, len n i * ((1 + α) * bb n i - fv n v i) ^ 2 =
          (1 + α) ^ 2 * (len n i * bb n i ^ 2) - 2 * (1 + α) * (len n i * fv n v i * bb n i) + len n i * fv n v i ^ 2 := fun i => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [← lv, hlα, bb_energy hn, ← hN]; ring
    -- many weights are far from the multiple of the equal blend
    have m0 : (0:ℝ) < 2 * n := by linarith
    have many := many_far hnk hδ (fun g => 2 * n * v g) (fun g => by have := (div_le_iff₀ m0).1 (box g).1; linarith) (fun g => by have := (le_div_iff₀ m0).1 (box g).2; linarith)
      (by rw [← mul_sum, hv.2, mul_one]) (by
        convert free using 3
        rw [div_lt_iff₀ m0, lt_div_iff₀ m0, mul_comm (v _)]) α
    set Q := univ.filter fun g : Fin (2 * n) => δ ≤ |1 + α - 2 * n * v g| with hQ
    let T : Finset ℕ := ((Q.map Fin.valEmbedding).erase 0).image fun j => j - 1
    have Tcard : k ≤ T.card := by
      rw [card_image_of_injOn (fun a ha b hb h => by
        have := (mem_erase.1 (mem_coe.1 ha)).1
        have := (mem_erase.1 (mem_coe.1 hb)).1
        have h : a - 1 = b - 1 := h
        omega)]
      have := pred_card_le_card_erase (s := Q.map Fin.valEmbedding) (a := 0)
      rw [card_map] at this; omega
    have jump := jumps_long hn (fun i => (1 + α) * bb n i - fv n v i) (θ := δ / (4 * n)) (by positivity) T fun i hi => by
      obtain ⟨j, hj, e⟩ := mem_image.1 hi
      obtain ⟨j0, hj⟩ := mem_erase.1 hj
      obtain ⟨g, hg, rfl⟩ := mem_map.1 hj
      have gi : (g : ℕ) = i + 1 := by simp only [Fin.valEmbedding_apply] at e j0; omega
      have lt : i + 1 < 2 * n := gi ▸ g.2
      refine ⟨lt, ?_⟩
      have st : fv n v (i + 1) - fv n v i = v g * (uu n (i + 1) / 2) := by
        simp only [fv]
        rw [← sum_sub_distrib, sum_eq_single g]
        · simp only [ff]; rw [gi, ite_eq_left le_rfl, ite_eq_right (by omega)]; ring
        · intro h _ hne
          have hne' : (h : ℕ) ≠ i + 1 := fun h' => hne (Fin.ext (h'.trans gi.symm))
          simp only [ff]
          by_cases h' : (h : ℕ) ≤ i
          · rw [ite_eq_left h', ite_eq_left (by omega)]; ring
          · rw [ite_eq_right h', ite_eq_right (by omega)]; ring
        · intro h; exact absurd (mem_univ g) h
      have sb := bb_step hn i
      have far : δ ≤ |1 + α - 2 * n * v g| := (mem_filter.1 hg).2
      have u1 := (uu_pos hn lt.le).1
      have e : (1 + α) * bb n (i + 1) - fv n v (i + 1) - ((1 + α) * bb n i - fv n v i) = uu n (i + 1) / (4 * n) * (1 + α - 2 * n * v g) := by
        have : (1 + α) * bb n (i + 1) - fv n v (i + 1) - ((1 + α) * bb n i - fv n v i) = (1 + α) * (bb n (i + 1) - bb n i) - (fv n v (i + 1) - fv n v i) := by ring
        rw [this, sb, st]; field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      calc δ / (4 * n) = 1 / (4 * n) * δ := by ring
        _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right u1 (by positivity)) far hδ.le (by positivity)
    have big : ε ≤ T.card * ((δ / (4 * n)) ^ 2 / (16 * n)) := by
      have t : (k:ℝ) ≤ T.card := by exact_mod_cast Tcard
      exact (cube_step (by linarith) n0 (by linarith)).trans (mul_le_mul_of_nonneg_right t (by positivity))
    have low := big.trans jump
    rw [d2] at low
    rw [aurocA a ha0 ha1 hv, aurocB hn hv, av v hv, hlα]
    have f4 : (c + ((1 + α) * N - N) / c) ^ 2 = c ^ 2 + 2 * α * N + α ^ 2 * (N * (N / c ^ 2)) := by field_simp; ring
    have f5 : N * (N / c ^ 2) ≤ N := by
      have : N / c ^ 2 ≤ 1 := by rw [div_le_one (by positivity), cc]; linarith
      nlinarith
    rw [f4, cc]
    exact last_step (by rw [← cc]; exact f5) low

end BlendAudit
