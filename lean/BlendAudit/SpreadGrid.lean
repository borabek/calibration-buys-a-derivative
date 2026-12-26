import BlendAudit.SpreadCells

/-!
# The points of the spread law

For a common law on `[0,1]` and a spread `s` with `s N ≥ 1` there are at most `1159 N` points as `group_cells` needs them. The scales are `2^i s`. At scale `i` the law is cut at multiples of about `2^i s / 32`, and around
each cut the points have distances `2^{-r} / N` within `2^{-r} s`, for `r ≤ i`.
-/

open Finset

namespace BlendAudit

variable {S : Type*} [Fintype S]

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp_mem (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clamp_id {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp t = t := by rw [clamp, min_eq_right h1, max_eq_right h0]

/-- Points at distance `h` to the left of `e` make the cells there short. -/
lemma short_left {e h u u' : ℝ} {q : ℕ} (hh : 0 < h) (u0 : 0 ≤ u) (uu : u < u') (u1 : u' ≤ 1) (ue : u' ≤ e) (hq : (e - u') / h + 1 ≤ q) (free : ∀ j ≤ q, ¬ (u < clamp (e - j * h) ∧ clamp (e - j * h) < u')) : u' - u ≤ h := by
  have a := Nat.floor_le (div_nonneg (sub_nonneg.2 ue) hh.le)
  have b := Nat.lt_floor_add_one ((e - u') / h)
  set j := ⌊(e - u') / h⌋₊
  have jq : j + 1 ≤ q := by exact_mod_cast (by linarith : (j:ℝ) + 1 ≤ q)
  rw [div_lt_iff₀ hh] at b; rw [le_div_iff₀ hh] at a
  have f := free (j + 1) jq
  push_cast at f
  have lt : e - (j + 1) * h < u' := by linarith
  have c : clamp (e - (j + 1) * h) < u' := by rw [clamp, min_eq_right (by linarith)]; exact max_lt (by linarith) lt
  have d : clamp (e - (j + 1) * h) ≤ u := by by_contra no; exact f ⟨not_le.1 no, c⟩
  have g : e - (j + 1) * h ≤ clamp (e - (j + 1) * h) := by rw [clamp, min_eq_right (by linarith)]; exact le_max_right _ _
  linarith

/-- The mirror image. -/
lemma short_right {e h u u' : ℝ} {q : ℕ} (hh : 0 < h) (u0 : 0 ≤ u) (uu : u < u') (u1 : u' ≤ 1) (ue : e ≤ u) (hq : (u - e) / h + 1 ≤ q) (free : ∀ j ≤ q, ¬ (u < clamp (e + j * h) ∧ clamp (e + j * h) < u')) : u' - u ≤ h := by
  have a := Nat.floor_le (div_nonneg (sub_nonneg.2 ue) hh.le)
  have b := Nat.lt_floor_add_one ((u - e) / h)
  set j := ⌊(u - e) / h⌋₊
  have jq : j + 1 ≤ q := by exact_mod_cast (by linarith : (j:ℝ) + 1 ≤ q)
  rw [div_lt_iff₀ hh] at b; rw [le_div_iff₀ hh] at a
  have f := free (j + 1) jq
  push_cast at f
  have lt : u < e + (j + 1) * h := by linarith
  have m : 0 ≤ min 1 (e + (j + 1) * h) := le_min zero_le_one (by linarith)
  have c : u < clamp (e + (j + 1) * h) := by rw [clamp, max_eq_right m]; exact lt_min (by linarith) lt
  have d : u' ≤ clamp (e + (j + 1) * h) := by by_contra no; exact f ⟨c, not_le.1 no⟩
  have g : clamp (e + (j + 1) * h) ≤ e + (j + 1) * h := by rw [clamp, max_eq_right m]; exact min_le_right _ _
  linarith

/-- Quantiles in the unit interval. -/
lemma cut_unit {x b : S → ℝ} (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (hb : ∀ s, 0 ≤ b s) (b1 : ∑ s, b s = 1) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 1 ∧ q ≤ upto x b τ ∧ lower x b τ ≤ q := by
  have : Nonempty S := by
    by_contra h; rw [not_nonempty_iff] at h; simp at b1
  obtain ⟨τ, a, c⟩ := exists_cut (x := x) hb h0 (h1.trans b1.ge)
  have full : upto x b 1 = 1 := (sum_congr rfl fun s _ => by simp [step, (hx s).2]).trans b1
  have none : lower x b 0 = 0 := sum_eq_zero fun s _ => by simp [not_lt.2 (hx s).1]
  rcases lt_or_ge τ 0 with h | h
  · exact ⟨0, le_rfl, zero_le_one, a.trans (upto_mono hb h.le), none.trans_le h0⟩
  rcases le_or_gt τ 1 with h' | h'
  · exact ⟨τ, h, h', a, c⟩
  · exact ⟨1, zero_le_one, le_rfl, h1.trans full.ge, (lower_mono hb h'.le).trans c⟩

/-- At most `K + 3` points such that the law rises by at most `1 / K` between neighbours. -/
lemma cut_set {x b : S → ℝ} (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (hb : ∀ s, 0 ≤ b s) (b1 : ∑ s, b s = 1) {K : ℕ} (hK : 1 ≤ K) :
    ∃ E : Finset ℝ, E.card ≤ K + 3 ∧ (∀ e ∈ E, 0 ≤ e ∧ e ≤ 1) ∧
      ∀ u u', 0 ≤ u → u < u' → u' ≤ 1 → (∀ e ∈ E, ¬ (u < e ∧ e < u')) → ∃ e ∈ E, ∃ e' ∈ E, e ≤ u ∧ u' ≤ e' ∧ lower x b e' - upto x b e ≤ 1 / K := by
  classical
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  have q01 : ∀ l : Fin (K + 1), 0 ≤ (l:ℝ) / K ∧ (l:ℝ) / K ≤ 1 := fun l => ⟨by positivity, (div_le_one K0).2 (by exact_mod_cast Nat.lt_succ_iff.1 l.2)⟩
  choose τ t0 t1 t2 t3 using fun l : Fin (K + 1) => cut_unit hx hb b1 (q01 l).1 (q01 l).2
  refine ⟨insert 0 (insert 1 (univ.image τ)), ?_, ?_, fun u u' u0 uu u1 free => ?_⟩
  · refine (card_insert_le _ _).trans ?_
    have := card_insert_le (1:ℝ) (univ.image τ)
    have := (card_image_le (s := univ) (f := τ)).trans_eq (by simp : (univ : Finset (Fin (K + 1))).card = K + 1)
    omega
  · intro e he
    simp only [mem_insert, mem_image, mem_univ, true_and] at he
    rcases he with rfl | rfl | ⟨l, rfl⟩
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨t0 l, t1 l⟩]
  set E := insert 0 (insert 1 (univ.image τ)) with hE
  have l0 : (E.filter (· ≤ u)).Nonempty := ⟨0, by simp [hE, u0]⟩
  have r0 : (E.filter (u' ≤ ·)).Nonempty := ⟨1, by simp [hE, u1]⟩
  set e := (E.filter (· ≤ u)).max' l0 with he
  set e' := (E.filter (u' ≤ ·)).min' r0 with he'
  have me := mem_filter.1 ((E.filter (· ≤ u)).max'_mem l0)
  have me' := mem_filter.1 ((E.filter (u' ≤ ·)).min'_mem r0)
  refine ⟨e, me.1, e', me'.1, me.2, me'.2, ?_⟩
  by_contra no; push Not at no
  -- a multiple of 1 / K lies strictly between
  have g0 : 0 ≤ upto x b e * K := mul_nonneg (upto_nonneg hb _) K0.le
  have low1 : lower x b e' ≤ 1 := (lower_le_upto hb _).trans ((upto_le hb _).trans b1.le)
  have f1 := Nat.floor_le g0
  have f2 := Nat.lt_floor_add_one (upto x b e * K)
  set j := ⌊upto x b e * K⌋₊
  have gap : upto x b e * K + 1 < lower x b e' * K := by
    have := mul_lt_mul_of_pos_right no K0
    rw [div_mul_cancel₀ _ K0.ne'] at this; linarith
  have jK : j + 1 < K + 1 := by
    have : lower x b e' * K ≤ K := by nlinarith
    exact_mod_cast (by linarith : (j:ℝ) + 1 < K + 1)
  have c2 := t2 ⟨j + 1, jK⟩; have c3 := t3 ⟨j + 1, jK⟩
  push_cast at c2 c3
  rw [div_le_iff₀ K0] at c2; rw [le_div_iff₀ K0] at c3
  have mem : τ ⟨j + 1, jK⟩ ∈ E := by simp [hE]
  set θ := τ ⟨j + 1, jK⟩
  have a1 : e < θ := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right (upto_mono (x := x) hb h) K0.le
    linarith
  have a2 : θ < e' := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right (lower_mono (x := x) hb h) K0.le
    linarith
  have a3 : u < θ := by
    by_contra h; push Not at h
    exact absurd ((E.filter (· ≤ u)).le_max' θ (mem_filter.2 ⟨mem, h⟩)) (not_le.2 a1)
  have a4 : θ < u' := by
    by_contra h; push Not at h
    exact absurd ((E.filter (u' ≤ ·)).min'_le θ (mem_filter.2 ⟨mem, h⟩)) (not_le.2 a2)
  exact free θ mem ⟨a3, a4⟩

lemma sum_scales (n : ℕ) : ∑ i ∈ range n, ((i:ℝ) + 1) / 2 ^ i ≤ 4 - (2 * n + 4) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans (le_of_eq ?_)
    push_cast; field_simp; ring

/-- From distances at all levels `r ≤ i` to one bound. -/
lemma levels_short {ℓ R s : ℝ} (hs : 0 < s) (i : ℕ) (one : ℓ ≤ 1) (fine : ∀ r ≤ i, R ≤ s / 2 ^ r → ℓ ≤ 1 / 2 ^ r) : ℓ ≤ 2 * R / s ∨ ℓ ≤ 1 / 2 ^ i := by
  induction i with
  | zero => right; simpa using one
  | succ i ih =>
    by_cases h : R ≤ s / 2 ^ (i + 1)
    · exact .inr (fine _ le_rfl h)
    · left
      rcases ih fun r hr => fine r (hr.trans (Nat.le_succ i)) with a | a
      · exact a
      · refine a.trans ?_
        rw [not_le, div_lt_iff₀ (by positivity), pow_succ] at h
        rw [div_le_div_iff₀ (by positivity) hs]; linarith

/-- **The points.** -/
theorem fine_points {x b : S → ℝ} (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (hb : ∀ s, 0 ≤ b s) (b1 : ∑ s, b s = 1) {N : ℕ} {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (hN : 1 ≤ s * N) :
    ∃ P : Finset ℝ, P.card ≤ 1159 * N ∧ (∀ e ∈ P, 0 ≤ e ∧ e ≤ 1) ∧ 0 ∈ P ∧ 1 ∈ P ∧
      ∀ u u', 0 ≤ u → u < u' → u' ≤ 1 → (∀ e ∈ P, ¬ (u < e ∧ e < u')) → (u' - u) * N ≤ 1 ∧ lower x b u' - upto x b u ≤ 1 / N ∧ ∀ X, 64 * s ≤ X → X ≤ 1 → FineAt x b N s X u u' := by
  classical
  have N1 : (1:ℝ) ≤ N := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have N0 : (0:ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast N1
  have Kpos : ∀ i : ℕ, 1 ≤ ⌈32 / (2 ^ i * s)⌉₊ := fun i => Nat.one_le_ceil_iff.2 (by positivity)
  choose E Ec E1 E2 using fun i : ℕ => cut_set hx hb b1 (Kpos i)
  obtain ⟨E', Ec', E1', E2'⟩ := cut_set hx hb b1 hN1
  set q := ⌈s * N⌉₊ + 1 with hq
  have q1 : s * N + 1 ≤ q := by rw [hq]; push_cast; linarith [Nat.le_ceil (s * N)]
  have q2 : ((q:ℝ) + 1) ≤ 4 * (s * N) := by rw [hq]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ s * N)]
  let I := (range N).filter fun i => 2 ^ i * s ≤ 1
  let Lf : ℕ → ℕ → Finset ℝ := fun i r => (E i ×ˢ range (q + 1)).image fun z => clamp (z.1 - z.2 * (1 / (2 ^ r * N)))
  let Rt : ℕ → ℕ → Finset ℝ := fun i r => (E i ×ˢ range (q + 1)).image fun z => clamp (z.1 + z.2 * (1 / (2 ^ r * N)))
  let P0 := (range (N + 2)).image fun j : ℕ => clamp (0 + j * (1 / N))
  let P1 := I.biUnion fun i => (range (i + 1)).biUnion fun r => Lf i r ∪ Rt i r
  refine ⟨E' ∪ P0 ∪ P1, ?_, ?_, ?_, ?_, ?_⟩
  · have c0 : P0.card ≤ N + 2 := card_image_le.trans_eq (card_range _)
    have c1 : (P1.card : ℝ) ≤ 1152 * N := by
      have each : ∀ i r, (Lf i r ∪ Rt i r).card ≤ 2 * ((E i).card * (q + 1)) := fun i r => by
        refine (card_union_le _ _).trans ?_
        have a := card_image_le (s := E i ×ˢ range (q + 1)) (f := fun z => clamp (z.1 - z.2 * (1 / (2 ^ r * (N:ℝ)))))
        have b := card_image_le (s := E i ×ˢ range (q + 1)) (f := fun z => clamp (z.1 + z.2 * (1 / (2 ^ r * (N:ℝ)))))
        rw [card_product, card_range] at a b
        show (image _ _).card + (image _ _).card ≤ _
        omega
      have scale : ∀ i ∈ I, ((range (i + 1)).biUnion fun r => Lf i r ∪ Rt i r).card ≤ (i + 1) * (2 * ((E i).card * (q + 1))) := fun i _ => by
        refine card_biUnion_le.trans ((sum_le_sum fun r _ => each i r).trans_eq ?_)
        rw [sum_const, card_range, smul_eq_mul]
      have real : ∀ i ∈ I, (((i + 1) * (2 * ((E i).card * (q + 1))) : ℕ) : ℝ) ≤ 288 * N * (((i:ℝ) + 1) / 2 ^ i) := fun i hi => by
        have a1 : (2:ℝ) ^ i * s ≤ 1 := (mem_filter.1 hi).2
        have a0 : (0:ℝ) < 2 ^ i * s := by positivity
        have e1 : ((E i).card : ℝ) ≤ 36 / (2 ^ i * s) := by
          have : ((E i).card : ℝ) ≤ (⌈32 / (2 ^ i * s)⌉₊ : ℝ) + 3 := by exact_mod_cast Ec i
          have c := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 32 / (2 ^ i * s))
          have d : (1:ℝ) ≤ 1 / (2 ^ i * s) := by rwa [le_div_iff₀ a0, one_mul]
          have : 36 / (2 ^ i * s) = 32 / (2 ^ i * s) + 4 * (1 / (2 ^ i * s)) := by ring
          linarith
        push_cast
        calc ((i:ℝ) + 1) * (2 * ((E i).card * ((q:ℝ) + 1))) ≤ ((i:ℝ) + 1) * (2 * (36 / (2 ^ i * s) * (4 * (s * N)))) := by gcongr
          _ = _ := by field_simp; norm_num
      calc (P1.card : ℝ) ≤ ∑ i ∈ I, 288 * N * (((i:ℝ) + 1) / 2 ^ i) := by
            have : P1.card ≤ ∑ i ∈ I, (i + 1) * (2 * ((E i).card * (q + 1))) := card_biUnion_le.trans (sum_le_sum scale)
            refine (Nat.cast_le.2 this).trans ?_
            rw [Nat.cast_sum]; exact sum_le_sum real
        _ ≤ ∑ i ∈ range N, 288 * N * (((i:ℝ) + 1) / 2 ^ i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
        _ ≤ 288 * N * 4 := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ((sum_scales N).trans (sub_le_self _ (by positivity))) (by positivity)
        _ = _ := by ring
    have c1' : P1.card ≤ 1152 * N := by exact_mod_cast c1
    have a := card_union_le (E' ∪ P0) P1
    have b := card_union_le E' P0
    omega
  · intro e he
    simp only [mem_union, P0, P1, Lf, Rt, mem_biUnion, mem_image] at he
    rcases he with (h | ⟨j, -, rfl⟩) | ⟨i, -, r, -, ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩⟩
    exacts [E1' e h, clamp_mem _, clamp_mem _, clamp_mem _]
  · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨0, by simp, ?_⟩))
    simp [clamp]
  · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨N, by simp, ?_⟩))
    rw [zero_add, mul_one_div, div_self N0.ne', clamp_id zero_le_one le_rfl]
  · intro u u' u0 uu u1 free
    have one : u' - u ≤ 1 / N := by
      refine short_right (e := 0) (q := N + 1) (by positivity) u0 uu u1 u0 ?_ fun j hj => free _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨j, by rw [mem_range]; omega, rfl⟩)))
      push_cast; rw [sub_zero, div_div_eq_mul_div, div_one]; nlinarith
    have one' : (u' - u) * N ≤ 1 := by rwa [le_div_iff₀ N0] at one
    refine ⟨one', ?_, fun X X64 X1 => ?_⟩
    · obtain ⟨e, -, e', -, a, c, d⟩ := E2' u u' u0 uu u1 fun e he => free e (mem_union_left _ (mem_union_left _ he))
      linarith [upto_mono (x := x) hb a, lower_mono (x := x) hb c]
    obtain ⟨i, i1, i2⟩ := exists_nat_pow_near (x := X / s) (y := 2) (by rw [le_div_iff₀ s0]; linarith) one_lt_two
    rw [le_div_iff₀ s0] at i1; rw [div_lt_iff₀ s0] at i2
    have iI : i ∈ I := by
      refine mem_filter.2 ⟨mem_range.2 ?_, i1.trans X1⟩
      have a : (2:ℝ) ^ i ≤ N := by
        have : (2:ℝ) ^ i * s ≤ s * N := (i1.trans X1).trans hN
        nlinarith
      exact (Nat.lt_two_pow_self).trans_le (by exact_mod_cast a)
    have inL : ∀ r ≤ i, ∀ e ∈ E i, ∀ j ≤ q, ¬ (u < clamp (e - j * (1 / (2 ^ r * N))) ∧ clamp (e - j * (1 / (2 ^ r * N))) < u') := fun r hr e he j hj =>
      free _ (mem_union_right _ (mem_biUnion.2 ⟨i, iI, mem_biUnion.2 ⟨r, mem_range.2 (by omega), mem_union_left _ (mem_image.2 ⟨(e, j), mem_product.2 ⟨he, mem_range.2 (by omega)⟩, rfl⟩)⟩⟩))
    have inR : ∀ r ≤ i, ∀ e ∈ E i, ∀ j ≤ q, ¬ (u < clamp (e + j * (1 / (2 ^ r * N))) ∧ clamp (e + j * (1 / (2 ^ r * N))) < u') := fun r hr e he j hj =>
      free _ (mem_union_right _ (mem_biUnion.2 ⟨i, iI, mem_biUnion.2 ⟨r, mem_range.2 (by omega), mem_union_right _ (mem_image.2 ⟨(e, j), mem_product.2 ⟨he, mem_range.2 (by omega)⟩, rfl⟩)⟩⟩))
    obtain ⟨e, he, e', he', a, c, d⟩ := E2 i u u' u0 uu u1 fun e he => by
      have := inL 0 (Nat.zero_le i) e he 0 (Nat.zero_le q)
      rwa [Nat.cast_zero, zero_mul, sub_zero, clamp_id (E1 i e he).1 (E1 i e he).2] at this
    have X0 : 0 < X := by linarith
    have far : ∀ r : ℕ, ∀ R ≤ s / 2 ^ r, R / (1 / (2 ^ r * N)) + 1 ≤ q := fun r R hR => by
      refine le_trans ?_ q1
      have : R * 2 ^ r ≤ s := by rwa [le_div_iff₀ (by positivity)] at hR
      rw [div_div_eq_mul_div, div_one]
      nlinarith [mul_le_mul_of_nonneg_right this N0.le]
    have fin : ∀ R, 0 ≤ R → ((u' - u) * N ≤ 2 * R / s ∨ (u' - u) * N ≤ 1 / 2 ^ i) → (u' - u) * N ≤ 2 * min R s / s + 2 * s / X := fun R R0 h => by
      have t : 0 ≤ 2 * s / X := by positivity
      have m0 : 0 ≤ 2 * min R s / s := div_nonneg (mul_nonneg two_pos.le (le_min R0 s0.le)) s0.le
      rcases h with h | h
      · rcases le_total R s with g | g
        · rw [min_eq_left g]; linarith
        · rw [min_eq_right g, mul_div_assoc, div_self s0.ne']; linarith
      · have : 1 / 2 ^ i ≤ 2 * s / X := by
          rw [div_le_div_iff₀ (by positivity) X0]; rw [pow_succ] at i2; linarith
        linarith
    have scaleup : ∀ r : ℕ, u' - u ≤ 1 / (2 ^ r * N) → (u' - u) * N ≤ 1 / 2 ^ r := fun r h => by
      rw [← div_div, le_div_iff₀ N0] at h; exact h
    refine ⟨e, e', (E1 i e he).1, a, c, (E1 i e' he').2, d.trans ?_, fin _ (sub_nonneg.2 c) ?_, fin _ (sub_nonneg.2 a) ?_⟩
    · have k0 : (0:ℝ) < ⌈32 / (2 ^ i * s)⌉₊ := by exact_mod_cast Kpos i
      have := Nat.le_ceil (32 / (2 ^ i * s))
      rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_div_iff₀ k0 (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left i1 k0.le]
    · exact levels_short s0 i one' fun r hr hR => scaleup r (short_left (by positivity) u0 uu u1 c (far r _ hR) (inL r hr e' he'))
    · exact levels_short s0 i one' fun r hr hR => scaleup r (short_right (by positivity) u0 uu u1 a (far r _ hR) (inR r hr e he))

end BlendAudit
