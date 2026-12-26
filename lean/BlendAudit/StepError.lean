import BlendAudit.StoppedWalk

/-!
# A step function with few steps is far from a line

`b` has at most `K` steps on `{0, …, n - 1}` and `u` rises by `p l` at `l`. Then `∑ (b - u)²` is at least `(1 - η) (n³ / K² - n) / (12 n²)`, up to a multiple of `∑ (p l - 1 / n)²`.
-/

open Finset

namespace BlendAudit

/-- The least squared distance of `m` places in a row from a constant. -/
lemma line_const (m : ℕ) (h c : ℝ) : h ^ 2 * ((m:ℝ) ^ 3 - m) / 12 ≤ ∑ i ∈ range m, (c - h * i) ^ 2 := by
  have s1 : ∀ m : ℕ, ∑ i ∈ range m, (c - h * i) ^ 2 = m * c ^ 2 - c * h * (m * (m - 1)) + h ^ 2 * (m * (m - 1) * (2 * m - 1) / 6) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [s1]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : (0:ℝ) ≤ m := by positivity
  nlinarith [mul_nonneg this (sq_nonneg (c - h * (m - 1) / 2))]

section
variable {b u p : ℕ → ℝ} {n m₀ : ℕ} {η : ℝ}

/-- One piece on which `b` is constant. -/
lemma piece_error (hn : 0 < n) (hη : 0 < η) (h1 : η ≤ 1) (hu : ∀ l, u (l + 1) = u l + p (l + 1)) (a m : ℕ) (hm : m ≤ m₀) (hb : ∀ i < m, b (a + i) = b a) :
    (1 - η) * ((m:ℝ) ^ 3 - m) / (12 * (n:ℝ) ^ 2) ≤
      ∑ i ∈ range m, (b (a + i) - u (a + i)) ^ 2 + (m₀:ℝ) ^ 2 / η * ∑ i ∈ range m, (p (a + i) - 1 / n) ^ 2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set D := ∑ i ∈ range m, (p (a + i) - 1 / n) ^ 2 with hD
  have D0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  let e : ℕ → ℝ := fun i => ∑ j ∈ range i, (p (a + (j + 1)) - 1 / n)
  have ue : ∀ i, u (a + i) = u a + 1 / n * i + e i := fun i => by
    induction i with
    | zero => simp [e]
    | succ i ih => rw [← add_assoc, hu, ih]; simp only [e, sum_range_succ]; push_cast; ring_nf
  have e2 : ∀ i < m, e i ^ 2 ≤ m * D := fun i hi => by
    have c := sq_sum_le_card_mul_sum_sq (s := range i) (f := fun j => p (a + (j + 1)) - 1 / (n:ℝ))
    rw [card_range] at c
    have le : ∑ j ∈ range i, (p (a + (j + 1)) - 1 / (n:ℝ)) ^ 2 ≤ D := by
      have := sum_range_succ' (fun j => (p (a + j) - 1 / (n:ℝ)) ^ 2) i
      calc _ ≤ ∑ j ∈ range (i + 1), (p (a + j) - 1 / (n:ℝ)) ^ 2 := by rw [this]; linarith [sq_nonneg (p (a + 0) - 1 / (n:ℝ))]
        _ ≤ D := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hi) fun _ _ _ => sq_nonneg _
    have im : (i:ℝ) ≤ m := by exact_mod_cast hi.le
    calc e i ^ 2 ≤ _ := c
      _ ≤ i * D := mul_le_mul_of_nonneg_left le (by positivity)
      _ ≤ m * D := mul_le_mul_of_nonneg_right im D0
  have split : ∀ x y : ℝ, (1 - η) * x ^ 2 - 1 / η * y ^ 2 ≤ (x - y) ^ 2 := fun x y => by
    have : (x - y) ^ 2 - ((1 - η) * x ^ 2 - 1 / η * y ^ 2) = (η * x - y) ^ 2 / η + y ^ 2 := by field_simp; ring
    have : 0 ≤ (η * x - y) ^ 2 / η + y ^ 2 := by positivity
    linarith
  have each : ∀ i ∈ range m, (1 - η) * ((b a - u a) - 1 / n * i) ^ 2 - 1 / η * (m * D) ≤ (b (a + i) - u (a + i)) ^ 2 := fun i hi => by
    have hi := mem_range.1 hi
    rw [hb i hi, ue]
    have := split ((b a - u a) - 1 / n * i) (e i)
    have := mul_le_mul_of_nonneg_left (e2 i hi) (one_div_pos.2 hη).le
    calc _ ≤ ((b a - u a) - 1 / n * i - e i) ^ 2 := by linarith
      _ = _ := by ring
  have S := sum_le_sum each
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at S
  have L := mul_le_mul_of_nonneg_left (line_const m (1 / (n:ℝ)) (b a - u a)) (sub_nonneg.2 h1)
  have mm : (m:ℝ) * (m * D) ≤ (m₀:ℝ) ^ 2 * D := by
    have : (m:ℝ) ≤ m₀ := by exact_mod_cast hm
    have : (m:ℝ) ^ 2 ≤ (m₀:ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  have mm' := mul_le_mul_of_nonneg_left mm (one_div_pos.2 hη).le
  have e1 : (1 - η) * ((m:ℝ) ^ 3 - m) / (12 * (n:ℝ) ^ 2) = (1 - η) * ((1 / (n:ℝ)) ^ 2 * ((m:ℝ) ^ 3 - m) / 12) := by field_simp
  have e3 : (m₀:ℝ) ^ 2 / η * D = 1 / η * ((m₀:ℝ) ^ 2 * D) := by ring
  rw [e1, e3]
  linarith

/-- All pieces. The places where `b` steps, and `0`, are in `C`, and no piece is longer than `m₀`. -/
lemma pieces_error (hn : 0 < n) (hη : 0 < η) (h1 : η ≤ 1) (hu : ∀ l, u (l + 1) = u l + p (l + 1)) {C : Finset ℕ} (C0 : 0 ∈ C) (hb : ∀ l, l + 1 ∉ C → b (l + 1) = b l)
    (short : ∀ a N, a < N → N ≤ n → (∀ l, a < l → l < N → l ∉ C) → N ≤ a + m₀) {h : ℝ} (h0 : 0 ≤ h) (N : ℕ) (hN : N ≤ n) :
    (1 - η) * (3 * h ^ 2 * N - 2 * h ^ 3 * (C.filter (· < N)).card - N) / (12 * (n:ℝ) ^ 2) ≤
      ∑ i ∈ range N, (b i - u i) ^ 2 + (m₀:ℝ) ^ 2 / η * ∑ i ∈ range N, (p i - 1 / n) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | N0
  · simp
  have ne : (C.filter (· < N)).Nonempty := ⟨0, by simp [C0, N0]⟩
  obtain ⟨a, ha, top⟩ : ∃ a ∈ C.filter (· < N), ∀ c ∈ C.filter (· < N), c ≤ a := ⟨_, max'_mem _ ne, fun c hc => le_max' _ c hc⟩
  obtain ⟨aC, aN⟩ := mem_filter.1 ha
  have free : ∀ l, a < l → l < N → l ∉ C := fun l l1 l2 hl => by have := top l (mem_filter.2 ⟨hl, l2⟩); omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le aN.le
  have const : ∀ i < m, b (a + i) = b a := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih' => intro hi; exact (hb (a + i) (free (a + i + 1) (by omega) (by omega))).trans (ih' (by omega))
  have P := piece_error hn hη h1 hu a m (Nat.le_of_add_le_add_left (short a (a + m) aN hN free)) const
  have I := ih a aN (by omega)
  have card : (C.filter (· < a + m)).card = (C.filter (· < a)).card + 1 := by
    have : C.filter (· < a + m) = insert a (C.filter (· < a)) := by
      ext l; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨l1, l2⟩
        by_cases la : a < l
        · exact absurd l1 (free l la l2)
        · rcases (not_lt.1 la).eq_or_lt with e | e
          · exact Or.inl e
          · exact Or.inr ⟨l1, e⟩
      · rintro (rfl | ⟨l1, l2⟩)
        · exact ⟨aC, aN⟩
        · exact ⟨l1, by omega⟩
    rw [this, card_insert_of_notMem (by simp)]
  rw [card, sum_range_add _ a m, sum_range_add _ a m, mul_add ((m₀:ℝ) ^ 2 / η)]
  have cube : 3 * h ^ 2 * (m:ℝ) - 2 * h ^ 3 ≤ (m:ℝ) ^ 3 := by
    have : (0:ℝ) ≤ m := by positivity
    nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ) + 2 * h) (sq_nonneg ((m:ℝ) - h))]
  have den : (0:ℝ) < 12 * (n:ℝ) ^ 2 := by positivity
  have P' : (1 - η) * (3 * h ^ 2 * m - 2 * h ^ 3 - m) / (12 * (n:ℝ) ^ 2) ≤ (1 - η) * ((m:ℝ) ^ 3 - m) / (12 * (n:ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h1)) den.le
  have : (1 - η) * (3 * h ^ 2 * ((a + m : ℕ):ℝ) - 2 * h ^ 3 * (((C.filter (· < a)).card + 1 : ℕ):ℝ) - ((a + m : ℕ):ℝ)) / (12 * (n:ℝ) ^ 2)
      = (1 - η) * (3 * h ^ 2 * a - 2 * h ^ 3 * (C.filter (· < a)).card - a) / (12 * (n:ℝ) ^ 2) + (1 - η) * (3 * h ^ 2 * m - 2 * h ^ 3 - m) / (12 * (n:ℝ) ^ 2) := by
    push_cast; ring
  rw [this]
  linarith

/-- **Few steps, far from the line.** -/
theorem few_steps (hn : 0 < n) (hη : 0 < η) (h1 : η ≤ 1) (hu : ∀ l, u (l + 1) = u l + p (l + 1)) {C : Finset ℕ} (C0 : 0 ∈ C) (hb : ∀ l, l + 1 ∉ C → b (l + 1) = b l)
    (short : ∀ a N, a < N → N ≤ n → (∀ l, a < l → l < N → l ∉ C) → N ≤ a + m₀) {K : ℝ} (hK : 0 < K) (hC : (C.card : ℝ) ≤ K) :
    (1 - η) * ((n:ℝ) / K ^ 2 - 1 / n) / 12 ≤ ∑ i ∈ range n, (b i - u i) ^ 2 + (m₀:ℝ) ^ 2 / η * ∑ i ∈ range n, (p i - 1 / n) ^ 2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans ?_ (pieces_error hn hη h1 hu C0 hb short (h := n / K) (by positivity) n le_rfl)
  have c : ((C.filter (· < n)).card : ℝ) ≤ K := le_trans (by exact_mod_cast card_filter_le _ _) hC
  have : (1 - η) * ((n:ℝ) / K ^ 2 - 1 / n) / 12 = (1 - η) * (3 * (n / K) ^ 2 * n - 2 * (n / K) ^ 3 * K - n) / (12 * (n:ℝ) ^ 2) := by
    field_simp; ring
  rw [this]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h1)) (by positivity)
  have := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2 * ((n:ℝ) / K) ^ 3)
  linarith

end

end BlendAudit
