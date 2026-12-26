import BlendAudit.LevelPlaces

/-!
# Common levels for equally spaced points

The groups are points at equal distances and `w` has equal weights. Every random blend that matches common levels and has mean `w` keeps a mean squared distance above the constant of the conjecture if
there are few points. The reason is a closed polygon: its steps are the weights, and one step up and one step down already bound the variance of the heights.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- The groups are the places themselves. -/
def pointGroup (n : ℕ) (g s : Fin n) : ℝ := if g = s then 1 else 0
lemma mix_point {n : ℕ} (v : Fin n → ℝ) : mix (pointGroup n) v = v := by
  funext s; simp [mix, pointGroup]
/-- Equal distances and equal weights. -/
noncomputable def evenLen (n : ℕ) (_ : Fin n) : ℝ := 1 / n
lemma evenLen_pos {n : ℕ} (hn : 0 < n) (i : Fin n) : 0 < evenLen n i := by unfold evenLen; positivity
lemma evenLen_one {n : ℕ} (hn : 0 < n) : ∑ i, evenLen n i = 1 := by
  have : (n:ℝ) ≠ 0 := by positivity
  simp [evenLen, this]

lemma through_sub {n : ℕ} (b c : Fin n → ℝ) (s : Fin n) : through (fun i => b i - c i) s = through b s - through c s := by
  unfold through; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
lemma through_smul {n : ℕ} (r : ℝ) (b : Fin n → ℝ) (s : Fin n) : through (fun i => r * b i) s = r * through b s := by
  unfold through; rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> ring

/-- The place before `s`, on the cycle. -/
def prev {n : ℕ} (s : Fin n) : Fin n := if (s:ℕ) = 0 then ⟨n - 1, by have := s.2; omega⟩ else ⟨s - 1, by have := s.2; omega⟩
lemma prev_val {n : ℕ} (s : Fin n) : ((prev s : Fin n) : ℕ) = if (s:ℕ) = 0 then n - 1 else s - 1 := by unfold prev; split_ifs <;> rfl

lemma through_prev {n : ℕ} {x : Fin n → ℝ} (hx : ∑ i, x i = 0) (s : Fin n) : through x s = through x (prev s) + x s := by
  have pv := prev_val s
  rw [through_eq]; congr 1
  split_ifs at pv with h
  · have a : below x s = 0 := sum_eq_zero fun i _ => if_neg (by rw [Fin.lt_def]; omega)
    have b : through x (prev s) = 0 := by
      rw [← hx]; exact sum_congr rfl fun i _ => if_pos (by have := i.2; rw [Fin.le_def]; omega)
    rw [a, b]
  · exact sum_congr rfl fun i _ => by
      have : i < s ↔ i ≤ prev s := by rw [Fin.lt_def, Fin.le_def]; omega
      simp only [this]

/-- **A closed polygon.** One step up by `a` and one step down by `b` force the squared deviations of the heights to add up to `2ab/3`. -/
theorem closed_polygon {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∑ i, x i = 0) {p q : Fin n} (hp : 0 < x p) (hq : x q < 0) (μ : ℝ) :
    2 / 3 * (x p * -x q) ≤ ∑ s, (through x s - μ) ^ 2 := by
  have pq : p ≠ q := fun h => by rw [h] at hp; linarith
  have P := through_prev hx p; have Q := through_prev hx q
  have vp := prev_val p; have vq := prev_val q
  have pq' : (p:ℕ) ≠ q := fun h => pq (Fin.ext h)
  have lp := p.2; have lq := q.2
  have sub : ∀ T : Finset (Fin n), ∑ s ∈ T, (through x s - μ) ^ 2 ≤ ∑ s, (through x s - μ) ^ 2 := fun T => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h1 : prev p ≠ p := fun h => by have := congrArg Fin.val h; rw [vp] at this; split_ifs at this <;> omega
  have h2 : prev q ≠ q := fun h => by have := congrArg Fin.val h; rw [vq] at this; split_ifs at this <;> omega
  by_cases c1 : p = prev q
  · have h3 : prev p ≠ q := fun h => by
      have := congrArg Fin.val h; have := congrArg Fin.val c1; rw [vp] at *; rw [vq] at this; split_ifs at * <;> omega
    have := sub {prev p, p, q}
    rw [sum_insert (by simp [h1, h3]), sum_pair pq] at this
    rw [← c1] at Q
    nlinarith [sq_nonneg (through x (prev p) + through x p + through x q - 3 * μ), sq_nonneg (x p + x q)]
  by_cases c2 : q = prev p
  · have h3 : prev q ≠ p := fun h => c1 h.symm
    have := sub {prev q, q, p}
    rw [sum_insert (by simp [h2, h3]), sum_pair pq.symm] at this
    rw [← c2] at P
    nlinarith [sq_nonneg (through x (prev q) + through x p + through x q - 3 * μ), sq_nonneg (x p + x q)]
  have h4 : prev p ≠ prev q := fun h => by
    have := congrArg Fin.val h; rw [vp, vq] at this; split_ifs at this <;> omega
  have := sub {prev p, p, prev q, q}
  rw [sum_insert (by simp [h1, h4, Ne.symm c2]), sum_insert (by simp [c1, pq]), sum_pair h2] at this
  nlinarith [sq_nonneg (through x (prev p) + through x p - 2 * μ), sq_nonneg (through x (prev q) + through x q - 2 * μ), sq_nonneg (x p + x q)]

/-- `d` has the same height at the levels, which are given by a place and a share of its weight each. -/
def Flat {n k : ℕ} (s : Fin k → Fin n) (a : Fin k → ℝ) (d : Fin n → ℝ) : Prop := ∃ c, ∀ j, below d (s j) + a j * d (s j) = c

/-- The conditions of the levels and the total weight are independent: the solutions form a line. -/
def IndependentLevels {n k : ℕ} (s : Fin k → Fin n) (a : Fin k → ℝ) : Prop :=
  ∀ d d' : Fin n → ℝ, ∑ i, d i = 0 → ∑ i, d' i = 0 → Flat s a d → Flat s a d' → d ≠ 0 → ∃ r : ℝ, ∀ i, d' i = r * d i

lemma lawVar_points {n : ℕ} (hn : 0 < n) (v w : Fin n → ℝ) : lawVar (below (evenLen n)) (mix (pointGroup n) v) (mix (pointGroup n) w) =
    1 / n * ∑ s, through (fun i => v i - w i) s ^ 2 - (1 / n * ∑ s, through (fun i => v i - w i) s) ^ 2 := by
  rw [lawVar_below (evenLen_pos hn) (evenLen_one hn), mix_point, mix_point]
  simp only [evenLen, ← mul_sum, through_sub]

lemma fitted_points_aux {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1) {s : Fin k → Fin n} {a : Fin k → ℝ} (ind : IndependentLevels s a) {T : Type*} [Fintype T] {ρ : T → ℝ} {V : T → Fin n → ℝ}
    (hV : IsDraw k (evenLen n) ρ V)
    (hm : ∀ t, ∃ c, ∀ j, heightIn (below (evenLen n)) (mix (pointGroup n) (V t)) (s j) (a j) = heightIn (below (evenLen n)) (mix (pointGroup n) (evenLen n)) (s j) (a j) + c) :
    8 * (k:ℝ) ^ 2 / (k + 1) ^ 3 * (1 / (12 * k ^ 2)) ≤ ∑ t, ρ t * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) := by
  classical
  have n0 : 0 < n := by omega
  have n1 : (0:ℝ) < n := by exact_mod_cast n0
  haveI : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  set w := evenLen n with hw
  have w1 : ∀ i, w i = 1 / n := fun _ => rfl
  have pos := evenLen_pos n0
  let d : T → Fin n → ℝ := fun t i => V t i - w i
  have d0 : ∀ t, ∑ i, d t i = 0 := fun t => by simp only [d, sum_sub_distrib, (hV.sparse t).1.2]; rw [evenLen_one n0, sub_self]
  have fl : ∀ t, Flat s a (d t) := fun t => by
    obtain ⟨c, hc⟩ := hm t
    refine ⟨c, fun j => ?_⟩
    have := hc j
    rw [heightIn_below pos, heightIn_below pos, mix_point, mix_point] at this
    have e : below (d t) (s j) = below (V t) (s j) - below w (s j) := by
      unfold below; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [d]; split_ifs <;> ring
    rw [e]; simp only [d]; linarith
  have hole : ∀ t, ∃ i, V t i = 0 := fun t => by
    by_contra c; push Not at c
    have : supp (V t) = univ := by ext i; simp [supp, c i]
    have h := (hV.sparse t).2
    rw [this, card_univ, Fintype.card_fin] at h; omega
  obtain ⟨t0⟩ : Nonempty T := by
    by_contra c; rw [not_nonempty_iff] at c
    have := hV.law.2; simp at this
  set x := d t0 with hx
  have x0 : x ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := hole t0
    have : d t0 i = 0 := congrFun h i
    simp only [d, hi, w1] at this
    have : (0:ℝ) < 1 / n := by positivity
    linarith
  choose r hr using fun t => ind x (d t) (d0 t0) (d0 t) (fl t0) (fl t) x0
  obtain ⟨p, hp⟩ := Finite.exists_max x
  obtain ⟨q, hq⟩ := Finite.exists_min x
  have hp0 : 0 < x p := by
    by_contra c; push Not at c
    exact x0 (funext fun i => (sum_eq_zero_iff_of_nonpos fun i _ => (hp i).trans c).1 (d0 t0) i (mem_univ i))
  have hq0 : x q < 0 := by
    by_contra c; push Not at c
    exact x0 (funext fun i => (sum_eq_zero_iff_of_nonneg fun i _ => c.trans (hq i)).1 (d0 t0) i (mem_univ i))
  have ge : ∀ t i, -(1 / (n:ℝ)) ≤ r t * x i := fun t i => by
    rw [← hr]; have := (hV.sparse t).1.1 i; simp only [d, w1]; linarith
  -- every blend is one of the two ends
  have ends : ∀ t, (n * r t * -x q - 1) * (n * r t * x p + 1) = 0 := fun t => by
    obtain ⟨i, hi⟩ := hole t
    have e : r t * x i = -(1 / (n:ℝ)) := by rw [← hr]; simp only [d, hi, w1]; ring
    have pi : (0:ℝ) < 1 / n := by positivity
    have inv : (n:ℝ) * (1 / n) = 1 := by field_simp
    rcases lt_trichotomy (r t) 0 with h | h | h
    · have : r t * x p = -(1 / (n:ℝ)) := le_antisymm (e ▸ mul_le_mul_of_nonpos_left (hp i) h.le) (ge t p)
      rw [mul_eq_zero]; right; rw [mul_assoc, this]; linarith
    · rw [h] at e; linarith
    · have : r t * x q = -(1 / (n:ℝ)) := le_antisymm (e ▸ mul_le_mul_of_nonneg_left (hq i) h.le) (ge t q)
      rw [mul_eq_zero]; left; rw [mul_neg, mul_assoc, this]; linarith
  have mean : ∑ t, ρ t * r t = 0 := by
    have : ∑ t, ρ t * d t p = 0 := by
      simp only [d, mul_sub, sum_sub_distrib, hV.mean, ← sum_mul, hV.law.2, one_mul, sub_self]
    simp only [hr, ← mul_assoc, ← sum_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hp0.ne'
  have sq : (n:ℝ) ^ 2 * (x p * -x q) * ∑ t, ρ t * r t ^ 2 = 1 := by
    have : ∑ t, ρ t * ((n * r t * -x q - 1) * (n * r t * x p + 1)) = 0 := sum_eq_zero fun t _ => by rw [ends, mul_zero]
    have e : ∑ t, ρ t * ((n * r t * -x q - 1) * (n * r t * x p + 1)) = (n:ℝ) ^ 2 * (x p * -x q) * ∑ t, ρ t * r t ^ 2 + n * (-x q - x p) * ∑ t, ρ t * r t - ∑ t, ρ t := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [e, mean, hV.law.2] at this; linarith
  set W := 1 / (n:ℝ) * ∑ s, through x s ^ 2 - (1 / (n:ℝ) * ∑ s, through x s) ^ 2 with hW
  have var : ∀ t, lawVar (below w) (mix (pointGroup n) (V t)) (mix (pointGroup n) w) = r t ^ 2 * W := fun t => by
    rw [lawVar_points n0]
    have : ∀ s, through (fun i => V t i - w i) s = r t * through x s := fun s => by
      rw [← through_smul]; congr 1; funext i; exact hr t i
    simp only [this, mul_pow, ← mul_sum]; ring
  have low : 1 / (n:ℝ) * (2 / 3 * (x p * -x q)) ≤ W := by
    set μ := 1 / (n:ℝ) * ∑ s, through x s with hμ
    have h := closed_polygon (by omega) (d0 t0) hp0 hq0 μ
    have e : W = 1 / (n:ℝ) * ∑ s, (through x s - μ) ^ 2 := by
      have : ∑ s, (through x s - μ) ^ 2 = ∑ s, through x s ^ 2 - 2 * μ * ∑ s, through x s + n * μ ^ 2 := by
        have : ∀ s, (through x s - μ) ^ 2 = through x s ^ 2 - 2 * μ * through x s + μ ^ 2 := fun s => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have s : ∑ s, through x s = n * μ := by rw [hμ]; field_simp
      rw [this, hW, s]; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left h (by positivity)
  simp only [var]
  set E := ∑ t, ρ t * r t ^ 2 with hE
  have E0 : 0 ≤ E := sum_nonneg fun t _ => mul_nonneg (hV.law.1 t) (sq_nonneg _)
  calc _ = 2 / (3 * (n:ℝ) ^ 3) * ((n:ℝ) ^ 2 * (x p * -x q) * E) := by
        have : (k:ℝ) ≠ 0 := by positivity
        rw [sq, hn]; push_cast; field_simp; norm_num
    _ = E * (1 / (n:ℝ) * (2 / 3 * (x p * -x q))) := by field_simp
    _ ≤ E * W := mul_le_mul_of_nonneg_left low E0
    _ = _ := by rw [hE, sum_mul]; exact sum_congr rfl fun t _ => by ring

/-- **Common levels for `k + 1` points.** For independent levels every matched random blend of at most `k` groups with the right mean has a mean squared distance of at least `2 / (3 (k + 1)³)`, which is
`8k²/(k + 1)³` times the constant of the conjecture. The factor exceeds `1` for `k = 2, 3, 4`. -/
theorem fitted_points {k : ℕ} (hk : 2 ≤ k) {s : Fin k → Fin (k + 1)} {a : Fin k → ℝ} (ind : IndependentLevels s a) {T : Type*} [Fintype T] {ρ : T → ℝ} {V : T → Fin (k + 1) → ℝ}
    (hV : IsDraw k (evenLen (k + 1)) ρ V)
    (hm : ∀ t, ∃ c, ∀ j, heightIn (below (evenLen (k + 1))) (mix (pointGroup (k + 1)) (V t)) (s j) (a j) = heightIn (below (evenLen (k + 1))) (mix (pointGroup (k + 1)) (evenLen (k + 1))) (s j) (a j) + c) :
    8 * (k:ℝ) ^ 2 / (k + 1) ^ 3 * (1 / (12 * k ^ 2)) ≤ ∑ t, ρ t * lawVar (below (evenLen (k + 1))) (mix (pointGroup (k + 1)) (V t)) (mix (pointGroup (k + 1)) (evenLen (k + 1))) :=
  fitted_points_aux hk rfl ind hV hm

/-- For three points any two different levels are independent. -/
theorem three_independent {s : Fin 2 → Fin 3} {a : Fin 2 → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (l0 : (s 0 : ℕ) + a 0 < (s 1 : ℕ) + a 1) (l1 : (s 1 : ℕ) + a 1 < (s 0 : ℕ) + a 0 + 3) :
    IndependentLevels s a := by
  -- the share of each point between the two levels
  obtain ⟨p, hp, np⟩ : ∃ p : Fin 3 → ℝ, (∀ d, Flat s a d → ∑ i, p i * d i = 0) ∧ ¬ (p 0 = p 1 ∧ p 1 = p 2) := by
    refine ⟨fun i => ((if i < s 1 then 1 else 0) + if i = s 1 then a 1 else 0) - ((if i < s 0 then 1 else 0) + if i = s 0 then a 0 else 0), fun d hd => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hd
      have h0 := hc 0; have h1 := hc 1
      have e : ∀ j : Fin 2, ∑ i, ((if i < s j then 1 else 0) + if i = s j then a j else 0) * d i = below d (s j) + a j * d (s j) := fun j => by
        simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]; congr 1
        simp
      simp only [sub_mul, sum_sub_distrib]
      rw [e 0, e 1, h0, h1, sub_self]
    · have a0 := ha 0; have a1 := ha 1
      generalize a 0 = u at *; generalize a 1 = v at *
      generalize s 0 = y at *; generalize s 1 = z at *
      fin_cases y <;> fin_cases z <;> simp at l0 l1 ⊢ <;> intros <;> linarith
  intro d d' h h' f f' d0
  have q := hp d f; have q' := hp d' f'
  rw [Fin.sum_univ_three] at h h' q q'
  set N : Fin 3 → ℝ := ![p 1 - p 2, p 2 - p 0, p 0 - p 1] with hN
  have N0 : N 0 = p 1 - p 2 := rfl
  have N1 : N 1 = p 2 - p 0 := rfl
  have N2 : N 2 = p 0 - p 1 := rfl
  set Q := (p 1 - p 2) ^ 2 + (p 2 - p 0) ^ 2 + (p 0 - p 1) ^ 2 with hQ
  have Q0 : 0 < Q := by
    by_contra c; push Not at c
    apply np
    have x1 := sq_nonneg (p 1 - p 2); have x2 := sq_nonneg (p 2 - p 0); have x3 := sq_nonneg (p 0 - p 1)
    have y3 : (p 0 - p 1) ^ 2 = 0 := by linarith
    have y1 : (p 1 - p 2) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 y3), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 y1)⟩
  -- every solution is a multiple of `N`
  have line : ∀ d : Fin 3 → ℝ, d 0 + d 1 + d 2 = 0 → p 0 * d 0 + p 1 * d 1 + p 2 * d 2 = 0 → ∃ r : ℝ, ∀ i, d i = r * N i := fun d h q => by
    refine ⟨(d 0 * (p 1 - p 2) + d 1 * (p 2 - p 0) + d 2 * (p 0 - p 1)) / Q, fun i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff Q0.ne', hQ]
    have d2 : d 2 = -d 0 - d 1 := by linarith
    rw [d2] at q
    fin_cases i
    · show d 0 * _ = _ * N 0
      rw [N0, d2]; linear_combination (2 * p 0 - p 1 - p 2) * q
    · show d 1 * _ = _ * N 1
      rw [N1, d2]; linear_combination (2 * p 1 - p 0 - p 2) * q
    · show d 2 * _ = _ * N 2
      rw [N2, d2]; linear_combination (2 * p 2 - p 0 - p 1) * q
  obtain ⟨r, hr⟩ := line d h q
  obtain ⟨r', hr'⟩ := line d' h' q'
  have r0 : r ≠ 0 := fun c => d0 (funext fun i => by rw [hr, c, zero_mul]; rfl)
  exact ⟨r' / r, fun i => by rw [hr, hr']; field_simp⟩

/-- **Three points, two groups.** The law that takes each pair of points with the same probability and equal weights has the right mean, and `8/9` of the constant of the conjecture. Its pairs match
different levels. So common levels lose what a law with varying levels gains. -/
theorem three_pairs : ∃ (ρ : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ), IsDraw 2 (evenLen 3) ρ V ∧
    ∑ t, ρ t * lawVar (below (evenLen 3)) (mix (pointGroup 3) (V t)) (mix (pointGroup 3) (evenLen 3)) = 8 / 9 * (1 / (12 * 2 ^ 2)) := by
  refine ⟨fun _ => 1 / 3, fun t i => if i = t then 0 else 1 / 2, ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩, fun t => ⟨⟨fun i => by show (0:ℝ) ≤ if i = t then 0 else 1 / 2; split_ifs <;> norm_num, ?_⟩, ?_⟩, fun i => ?_⟩, ?_⟩
  · show ∑ i : Fin 3, (if i = t then (0:ℝ) else 1 / 2) = 1
    rw [Fin.sum_univ_three]; fin_cases t <;> simp <;> norm_num
  · have : supp (fun i : Fin 3 => if i = t then (0:ℝ) else 1 / 2) = univ.erase t := by ext i; by_cases h : i = t <;> simp [supp, h]
    rw [this, card_erase_of_mem (mem_univ _)]; simp
  · fin_cases i <;> norm_num [Fin.sum_univ_three, Fin.ext_iff, evenLen]
  · simp only [lawVar_points (by norm_num : 0 < 3), through, evenLen, Fin.sum_univ_three]
    norm_num [Fin.ext_iff, Fin.le_def]

end BlendAudit
