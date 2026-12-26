import BlendAudit.NearUnbiasedLaws
import BlendAudit.SharpUpper

/-!
# Levels that see only the blend

Levels cut the circle into `k` cells. Suppose that they are chosen with the distribution function of `w` alone. Then a family with the same blend can be chosen after the levels, for which every
matched blend of at most `k` groups is far from `w`. Its main groups have one short arc in each cell. They have slightly too little mass in all cells but the last, and `k - 1` further groups, each
uniform on one cell, have to repair this. So a matched blend has room for one main group only.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- Distribution function of the uniform law on `[a, b]`. -/
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

/-- A continuous distribution function on `[0, 1]`. -/
def IsCdf (F : ℝ → ℝ) : Prop := Continuous F ∧ Monotone F ∧ F 0 = 0 ∧ F 1 = 1

/-- The squared distance to the nearest constant. -/
noncomputable def varOn (D : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..1, D t ^ 2) - (∫ t in (0:ℝ)..1, D t) ^ 2

section ramps
variable {a b t : ℝ}

lemma ramp_low (h : a < b) (ht : t ≤ a) : ramp a b t = 0 := by
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [ramp, min_eq_right (by linarith), max_eq_left this]
lemma ramp_high (h : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  have : 1 ≤ (t - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [ramp, min_eq_left this, max_eq_right zero_le_one]
lemma ramp_mid (h : a < b) (h1 : a ≤ t) (h2 : t ≤ b) : ramp a b t = (t - a) / (b - a) := by
  have : (t - a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [ramp, min_eq_right this, max_eq_right (div_nonneg (by linarith) (by linarith))]
lemma ramp_continuous (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop
lemma ramp_monotone (h : a < b) : Monotone (ramp a b) := fun s t hs => by
  unfold ramp; gcongr
lemma ramp_scale {p : ℝ} (hp : 0 < p) (T u v x : ℝ) : ramp (T + p * u) (T + p * v) (p * x + T) = ramp u v x := by
  unfold ramp; congr 2
  rw [show p * x + T - (T + p * u) = p * (x - u) by ring, show T + p * v - (T + p * u) = p * (v - u) by ring, mul_div_mul_left _ _ hp.ne']

lemma ramp_cdf (h0 : 0 ≤ a) (h : a < b) (h1 : b ≤ 1) : IsCdf (ramp a b) := ⟨ramp_continuous a b, ramp_monotone h, ramp_low h h0, ramp_high h h1⟩

lemma pow_integral (r s : ℝ) (α β : ℝ) : ∫ x in r..s, (α * x + β) = α * (s ^ 2 - r ^ 2) / 2 + β * (s - r) := by
  rw [intervalIntegral.integral_add (by fun_prop : Continuous fun x => α * x).continuousOn.intervalIntegrable (by simp), intervalIntegral.integral_const_mul]
  simp; ring
lemma pow_integral_sq (r s : ℝ) (α β : ℝ) : ∫ x in r..s, (α * x + β) ^ 2 = α ^ 2 * (s ^ 3 - r ^ 3) / 3 + α * β * (s ^ 2 - r ^ 2) + β ^ 2 * (s - r) := by
  have e : ∀ x, (α * x + β) ^ 2 = α ^ 2 * x ^ 2 + (2 * α * β * x + β ^ 2) := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ => α ^ 2 * x ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun x : ℝ => 2 * α * β * x + β ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, pow_integral]
  push_cast; ring

/-- The integrals of an arc with length `h` that starts at `u`, less the uniform law. -/
lemma arc_integrals {u h : ℝ} (u0 : 0 ≤ u) (h0 : 0 < h) (h1 : u + h ≤ 1) :
    (∫ x in (0:ℝ)..1, (ramp u (u + h) x - x)) = 1 / 2 - u - h / 2 ∧ (∫ x in (0:ℝ)..1, (ramp u (u + h) x - x) ^ 2) = (1 - h) ^ 2 / 12 + (1 / 2 - u - h / 2) ^ 2 := by
  have uh : u < u + h := by linarith
  have c : Continuous fun x => ramp u (u + h) x - x := (ramp_continuous _ _).sub continuous_id
  have A : ∀ x ∈ Set.uIcc 0 u, ramp u (u + h) x - x = -1 * x + 0 := fun x hx => by
    rw [Set.uIcc_of_le u0] at hx; rw [ramp_low uh hx.2]; ring
  have B : ∀ x ∈ Set.uIcc u (u + h), ramp u (u + h) x - x = (1 / h - 1) * x + (-u / h) := fun x hx => by
    rw [Set.uIcc_of_le uh.le] at hx; rw [ramp_mid uh hx.1 hx.2]; field_simp; ring
  have C : ∀ x ∈ Set.uIcc (u + h) 1, ramp u (u + h) x - x = -1 * x + 1 := fun x hx => by
    rw [Set.uIcc_of_le h1] at hx; rw [ramp_high uh hx.1]; ring
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (u + h)) (c.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 u) (c.intervalIntegrable _ _),
      intervalIntegral.integral_congr A, intervalIntegral.integral_congr B, intervalIntegral.integral_congr C, pow_integral, pow_integral, pow_integral]
    field_simp; ring
  · have c2 : Continuous fun x => (ramp u (u + h) x - x) ^ 2 := c.pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable 0 (u + h)) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable 0 u) (c2.intervalIntegrable _ _),
      show (∫ x in (0:ℝ)..u, (ramp u (u + h) x - x) ^ 2) = ∫ x in (0:ℝ)..u, (-1 * x + 0) ^ 2 from intervalIntegral.integral_congr fun x hx => by simp only [A x hx],
      show (∫ x in u..(u + h), (ramp u (u + h) x - x) ^ 2) = ∫ x in u..(u + h), ((1 / h - 1) * x + (-u / h)) ^ 2 from intervalIntegral.integral_congr fun x hx => by simp only [B x hx],
      show (∫ x in (u + h)..1, (ramp u (u + h) x - x) ^ 2) = ∫ x in (u + h)..1, (-1 * x + 1) ^ 2 from intervalIntegral.integral_congr fun x hx => by simp only [C x hx],
      pow_integral_sq, pow_integral_sq, pow_integral_sq]
    field_simp; ring

end ramps

/-! ### The family -/

/-- The levels as the ends of `r + 1` cells, with the circle cut at one of them. -/
structure Cells (r : ℕ) where
  T : ℕ → ℝ
  zero : T 0 = 0
  one : T (r + 1) = 1
  lt : ∀ i ≤ r, T i < T (i + 1)

namespace Cells
variable {r : ℕ} (C : Cells r)

/-- Length of a cell. -/
def p (i : ℕ) : ℝ := C.T (i + 1) - C.T i
lemma p_pos {i : ℕ} (hi : i ≤ r) : 0 < C.p i := sub_pos.2 (C.lt i hi)
lemma mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ r + 1) : C.T i ≤ C.T j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (C.lt j (by omega)).le
lemma T_sum (i : ℕ) : C.T i = ∑ a ∈ range i, C.p a := by
  unfold p; rw [sum_range_sub, C.zero, sub_zero]
lemma p_sum : ∑ i ∈ range (r + 1), C.p i = 1 := by rw [← T_sum, C.one]

/-- Mass of a main group in a cell. -/
noncomputable def M (e : ℝ) (i : ℕ) : ℝ := if i < r then C.p i - e else C.p r + r * e
/-- Total weight of the main groups in a matched blend, and mass that they put on a cell. -/
noncomputable def al (e : ℝ) : ℝ := C.p r / (C.p r + r * e)
noncomputable def mu (e : ℝ) (i : ℕ) : ℝ := C.al e * C.M e i

/-- The arc of a main group in a cell, and the groups. -/
noncomputable def arc (n i j : ℕ) (t : ℝ) : ℝ := ramp (C.T i + C.p i * (j / n)) (C.T i + C.p i * (j / n + 1 / n)) t
noncomputable def grp (e : ℝ) {n : ℕ} (σ : ℕ → Fin n → Fin n) : Fin n ⊕ Fin r → ℝ → ℝ
  | .inl g, t => ∑ i ∈ range (r + 1), C.M e i * C.arc n i (σ i g) t
  | .inr i, t => ramp (C.T i) (C.T (i + 1)) t
noncomputable def wt (e : ℝ) (n : ℕ) : Fin n ⊕ Fin r → ℝ
  | .inl _ => C.al e / n
  | .inr i => C.p i - C.mu e i

variable {e : ℝ} (he : 0 < e) (hr : ∀ i < r, e < C.p i) {n : ℕ} (hn : 0 < n)

lemma last_pos (he : 0 < e) : 0 < C.p r + r * e := by have := C.p_pos le_rfl; positivity
lemma al_pos (he : 0 < e) : 0 < C.al e := div_pos (C.p_pos le_rfl) (C.last_pos he)
lemma al_le (he : 0 < e) : C.al e ≤ 1 := by
  rw [al, div_le_one (C.last_pos he)]; have : 0 ≤ (r:ℝ) * e := by positivity
  linarith
lemma mu_last (he : 0 < e) : C.mu e r = C.p r := by
  rw [mu, M, if_neg (lt_irrefl r), al, div_mul_cancel₀ _ (C.last_pos he).ne']
include he hr in
lemma mu_lt {i : ℕ} (hi : i < r) : C.mu e i < C.p i := by
  have a := C.al_le he; have b := C.al_pos he; have c := hr i hi
  rw [mu, M, if_pos hi]; nlinarith
include he hr in
lemma M_pos {i : ℕ} (hi : i ≤ r) : 0 < C.M e i := by
  unfold M; split_ifs with h
  · linarith [hr i h]
  · exact C.last_pos he
lemma M_sum : ∑ i ∈ range (r + 1), C.M e i = 1 := by
  rw [sum_range_succ, ← C.p_sum, sum_range_succ (C.p)]
  have : ∑ i ∈ range r, C.M e i = ∑ i ∈ range r, C.p i - r * e := by
    rw [sum_congr rfl fun i hi => by rw [M, if_pos (mem_range.1 hi)], sum_sub_distrib]; simp
  rw [this, M, if_neg (lt_irrefl r)]; ring

include hn in
lemma arc_ends {i : ℕ} (hi : i ≤ r) (j : Fin n) : C.T i ≤ C.T i + C.p i * (j / n) ∧ C.T i + C.p i * (j / n) < C.T i + C.p i * (j / n + 1 / n) ∧
    C.T i + C.p i * (j / n + 1 / n) ≤ C.T (i + 1) := by
  have p0 := C.p_pos hi
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have j1 : (j:ℝ) + 1 ≤ n := by exact_mod_cast j.2
  refine ⟨by have : 0 ≤ C.p i * (j / n) := by positivity
             linarith, by have : 0 < C.p i * (1 / n) := by positivity
                          rw [mul_add]; linarith, ?_⟩
  have : (j:ℝ) / n + 1 / n ≤ 1 := by rw [← add_div, div_le_one n0]; exact j1
  have h := mul_le_mul_of_nonneg_left this p0.le
  have e : C.T (i + 1) = C.T i + C.p i := by unfold p; ring
  rw [e]; linarith

include hn in
lemma arc_before {i a : ℕ} (hi : i ≤ r) (h : a ≤ i) (j : Fin n) {t : ℝ} (ht : t ≤ C.T a) : C.arc n i j t = 0 := by
  obtain ⟨x, y, _⟩ := C.arc_ends hn hi j
  exact ramp_low y ((ht.trans (C.mono h (by omega))).trans x)
include hn in
lemma arc_after {i a : ℕ} (hi : a ≤ r) (h : i + 1 ≤ a) (j : Fin n) {t : ℝ} (ht : C.T a ≤ t) : C.arc n i j t = 1 := by
  obtain ⟨_, y, z⟩ := C.arc_ends hn (by omega : i ≤ r) j
  exact ramp_high y ((z.trans (C.mono h (by omega))).trans ht)

/-- A sum of functions that each climb inside one cell. -/
lemma climb {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {i : ℕ} (hi : i ≤ r) {t : ℝ} (lo : ∀ a, a ≤ r → i < a → f a t = 0) (hi' : ∀ a, a < i → f a t = 1) :
    ∑ a ∈ range (r + 1), c a * f a t = ∑ a ∈ range i, c a + c i * f i t := by
  rw [← sum_range_add_sum_Ico _ (by omega : i + 1 ≤ r + 1), sum_range_succ]
  have x : ∑ a ∈ range i, c a * f a t = ∑ a ∈ range i, c a := sum_congr rfl fun a ha => by rw [hi' a (mem_range.1 ha), mul_one]
  have y : ∑ a ∈ Ico (i + 1) (r + 1), c a * f a t = 0 := sum_eq_zero fun a ha => by
    have := mem_Ico.1 ha; rw [lo a (by omega) (by omega), mul_zero]
  rw [x, y, add_zero]

include hn in
/-- A main group at the ends of the cells. -/
lemma main_at (σ : ℕ → Fin n → Fin n) (g : Fin n) {a : ℕ} (ha : a ≤ r + 1) : C.grp e σ (.inl g) (C.T a) = ∑ i ∈ range a, C.M e i := by
  show ∑ i ∈ range (r + 1), C.M e i * C.arc n i (σ i g) (C.T a) = _
  rcases Nat.lt_or_ge r a with h | h
  · obtain rfl : a = r + 1 := by omega
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    obtain ⟨_, y, z⟩ := C.arc_ends hn (by omega : i ≤ r) (σ i g)
    rw [arc, ramp_high y (z.trans (C.mono (by omega) le_rfl)), mul_one]
  · rw [climb h (fun b hb hab => C.arc_before hn hb hab.le _ le_rfl) (fun b hb => C.arc_after hn h hb _ le_rfl), C.arc_before hn h le_rfl _ le_rfl, mul_zero, add_zero]

lemma flat_at (σ : ℕ → Fin n → Fin n) (i : Fin r) {a : ℕ} (ha : a ≤ r + 1) : C.grp e σ (.inr i) (C.T a) = if (i:ℕ) < a then 1 else 0 := by
  have hi := i.2
  show ramp _ _ _ = _
  split_ifs with h
  · exact ramp_high (C.lt i (by omega)) (C.mono h ha)
  · exact ramp_low (C.lt i (by omega)) (C.mono (by omega) (by omega))

include he hr hn in
lemma grp_cdf (σ : ℕ → Fin n → Fin n) : ∀ g, IsCdf (C.grp e σ g)
  | .inl g => by
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (ramp_continuous _ _), fun s t h => sum_le_sum fun i hi => ?_, ?_, ?_⟩
    · have hi : i ≤ r := by have := mem_range.1 hi; omega
      exact mul_le_mul_of_nonneg_left (ramp_monotone (C.arc_ends hn hi _).2.1 h) (C.M_pos he hr hi).le
    · have := C.main_at (e := e) hn σ g (Nat.zero_le _); rwa [C.zero] at this
    · have := C.main_at (e := e) hn σ g le_rfl; rwa [C.one, C.M_sum] at this
  | .inr i => by
    have hi := i.2
    exact ramp_cdf (C.zero ▸ C.mono (Nat.zero_le _) (by omega)) (C.lt i (by omega)) (C.one ▸ C.mono (by omega) le_rfl)

include he hr hn in
lemma wt_blend : IsBlend (C.wt e n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun g => ?_, ?_⟩
  · rcases g with g | i
    · exact div_nonneg (C.al_pos he).le n0.le
    · exact sub_nonneg.2 (C.mu_lt he hr i.2).le
  · rw [Fintype.sum_sum_type]
    show ∑ _ : Fin n, C.al e / n + ∑ i : Fin r, (C.p i - C.mu e i) = 1
    have a : ∑ i ∈ range (r + 1), C.mu e i = C.al e := by unfold mu; rw [← mul_sum, C.M_sum, mul_one]
    have b := C.p_sum
    rw [sum_range_succ] at a b
    rw [Fin.sum_univ_eq_sum_range (fun i => C.p i - C.mu e i) r, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ n0.ne']
    rw [C.mu_last he] at a
    linarith

/-! ### Matched blends -/

lemma T_strict {i a : ℕ} (h : i < a) (ha : a ≤ r + 1) : C.T i < C.T a := (C.lt i (by omega)).trans_le (C.mono h ha)

include he hr hn in
/-- A matched blend of at most `r + 1` groups uses one main group and all the flat ones. -/
lemma matched_form (σ : ℕ → Fin n → Fin n) {v : Fin n ⊕ Fin r → ℝ} (hv : IsBlend v) (hk : (supp v).card ≤ r + 1) (hm : ∀ a ≤ r + 1, ∑ g, v g * C.grp e σ g (C.T a) = C.T a) :
    ∃ g : Fin n, v = Sum.elim (fun h => if h = g then C.al e else 0) (fun i : Fin r => C.p i - C.mu e i) := by
  set A := ∑ g : Fin n, v (.inl g) with hA
  have val : ∀ a ≤ r + 1, A * ∑ i ∈ range a, C.M e i + ∑ i : Fin r, v (.inr i) * (if (i:ℕ) < a then 1 else 0) = C.T a := fun a ha => by
    rw [← hm a ha, Fintype.sum_sum_type, hA, sum_mul]
    congr 1
    · exact sum_congr rfl fun g _ => by rw [C.main_at hn σ g ha]
    · exact sum_congr rfl fun i _ => by rw [C.flat_at σ i ha]
  have dif : ∀ a ≤ r, A * C.M e a + ∑ i : Fin r, v (.inr i) * (if (i:ℕ) = a then 1 else 0) = C.p a := fun a ha => by
    have x := val a (by omega); have y := val (a + 1) (by omega)
    rw [sum_range_succ] at y
    have z : ∑ i : Fin r, v (.inr i) * (if (i:ℕ) < a + 1 then (1:ℝ) else 0) = ∑ i : Fin r, v (.inr i) * (if (i:ℕ) < a then 1 else 0) + ∑ i : Fin r, v (.inr i) * (if (i:ℕ) = a then 1 else 0) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (i:ℕ) a with h | h | h
      · simp [h, h.ne, Nat.lt_succ_of_lt h]
      · simp [h]
      · simp [not_lt.2 h.le, h.ne', show ¬ (i:ℕ) < a + 1 by omega]
    unfold p; rw [← x, ← y, z]; ring
  have Aal : A = C.al e := by
    have x := dif r le_rfl
    rw [sum_eq_zero fun i _ => by rw [if_neg (by have := i.2; omega), mul_zero], add_zero, M, if_neg (lt_irrefl r)] at x
    rw [al, eq_div_iff (C.last_pos he).ne']; exact x
  have flat : ∀ i : Fin r, v (.inr i) = C.p i - C.mu e i := fun i => by
    have x := dif i i.2.le
    have : ∑ j : Fin r, v (.inr j) * (if (j:ℕ) = i then (1:ℝ) else 0) = v (.inr i) := by
      rw [sum_eq_single i (fun j _ h => by rw [if_neg (fun c => h (Fin.ext c)), mul_zero]) (by simp)]; simp
    rw [this, Aal] at x; rw [mu]; linarith
  have card : (univ.filter fun g : Fin n => v (.inl g) ≠ 0).card ≤ 1 := by
    have sub : (univ.filter fun g : Fin n => v (.inl g) ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (univ : Finset (Fin r)).map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ supp v := by
      intro x hx
      simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨g, h, rfl⟩ | ⟨i, rfl⟩
      · simpa [supp] using h
      · have := C.mu_lt he hr i.2
        simp only [supp, mem_filter, mem_univ, true_and, flat]; linarith
    have dj : Disjoint ((univ.filter fun g : Fin n => v (.inl g) ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩) ((univ : Finset (Fin r)).map (⟨Sum.inr, Sum.inr_injective⟩ : Fin r ↪ Fin n ⊕ Fin r)) := by
      rw [disjoint_left]; intro x hx hy
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; simp at h
    have := (card_le_card sub).trans hk
    rw [card_union_of_disjoint dj, card_map, card_map, card_univ, Fintype.card_fin] at this
    omega
  have ex : ∃ g : Fin n, v (.inl g) ≠ 0 := by
    by_contra c; push Not at c
    have := C.al_pos he
    rw [← Aal, hA, sum_eq_zero fun g _ => c g] at this; exact lt_irrefl _ this
  obtain ⟨g, hg⟩ := ex
  have only : ∀ h, h ≠ g → v (.inl h) = 0 := fun h hne => by
    by_contra c
    exact hne (card_le_one.1 card h (by simpa using c) g (by simpa using hg))
  refine ⟨g, funext fun x => ?_⟩
  rcases x with h | i
  · show _ = if h = g then _ else _
    split_ifs with c
    · rw [c, ← Aal, hA, sum_eq_single g (fun b _ hb => only b hb) (by simp)]
    · exact only h c
  · exact flat i

include he hn in
/-- Inside a cell such a blend differs from the uniform law by one arc. -/
lemma form_cell (σ : ℕ → Fin n → Fin n) (g : Fin n) {i : ℕ} (hi : i ≤ r) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∑ h, Sum.elim (fun h => if h = g then C.al e else 0) (fun i : Fin r => C.p i - C.mu e i) h * C.grp e σ h (C.p i * x + C.T i) - (C.p i * x + C.T i) =
      C.mu e i * (ramp ((σ i g : ℕ) / n) ((σ i g : ℕ) / n + 1 / n) x - x) := by
  have p0 := C.p_pos hi
  have t0 : C.T i ≤ C.p i * x + C.T i := by have := mul_nonneg p0.le x0; linarith
  have t1 : C.p i * x + C.T i ≤ C.T (i + 1) := by
    have := mul_le_mul_of_nonneg_left x1 p0.le; have e : C.T (i + 1) = C.T i + C.p i := by unfold p; ring
    rw [e]; linarith
  set t := C.p i * x + C.T i with ht
  rw [Fintype.sum_sum_type]
  have a : ∑ h : Fin n, (if h = g then C.al e else 0) * C.grp e σ (.inl h) t = ∑ a ∈ range i, C.mu e a + C.mu e i * ramp ((σ i g : ℕ) / n) ((σ i g : ℕ) / n + 1 / n) x := by
    rw [sum_eq_single g (fun b _ hb => by rw [if_neg hb, zero_mul]) (by simp), if_pos rfl]
    show C.al e * ∑ a ∈ range (r + 1), C.M e a * C.arc n a (σ a g) t = _
    rw [climb (f := fun a => C.arc n a (σ a g)) hi (fun b hb hab => C.arc_before hn hb hab _ t1) (fun b hb => C.arc_after hn hi hb _ t0), mul_add, mul_sum]
    unfold mu
    have : C.arc n i (σ i g) t = ramp ((σ i g : ℕ) / n) ((σ i g : ℕ) / n + 1 / n) x := ramp_scale p0 _ _ _ _
    rw [this]; ring
  have b : ∑ j : Fin r, (C.p j - C.mu e j) * C.grp e σ (.inr j) t = ∑ a ∈ range i, (C.p a - C.mu e a) + (C.p i - C.mu e i) * x := by
    show ∑ j : Fin r, (C.p j - C.mu e j) * ramp (C.T j) (C.T (j + 1)) t = _
    rw [Fin.sum_univ_eq_sum_range (fun j => (C.p j - C.mu e j) * ramp (C.T j) (C.T (j + 1)) t) r]
    have last : (C.p r - C.mu e r) * ramp (C.T r) (C.T (r + 1)) t = 0 := by rw [C.mu_last he, sub_self, zero_mul]
    rw [← add_zero (∑ j ∈ range r, _), ← last, ← sum_range_succ (fun j => (C.p j - C.mu e j) * ramp (C.T j) (C.T (j + 1)) t) r,
      climb (f := fun a => ramp (C.T a) (C.T (a + 1))) (c := fun a => C.p a - C.mu e a) hi (fun b hb hab => ramp_low (C.lt b hb) (t1.trans (C.mono hab (by omega))))
        (fun b hb => ramp_high (C.lt b (by omega)) ((C.mono hb (by omega)).trans t0))]
    congr 2
    have : C.T (i + 1) - C.T i = C.p i := rfl
    rw [ramp_mid (C.lt i hi) t0 t1, this, ht]; field_simp; ring
  rw [show (∑ h : Fin n, Sum.elim (fun h => if h = g then C.al e else 0) (fun i : Fin r => C.p i - C.mu e i) (Sum.inl h) * C.grp e σ (.inl h) t) = _ from a,
    show (∑ j : Fin r, Sum.elim (fun h : Fin n => if h = g then C.al e else 0) (fun i : Fin r => C.p i - C.mu e i) (Sum.inr j) * C.grp e σ (.inr j) t) = _ from b, sum_sub_distrib, ← C.T_sum, ht]
  ring

/-! ### The distance -/

/-- Mean of an arc of a main group less the uniform law. -/
noncomputable def mid {n : ℕ} (σ : ℕ → Fin n → Fin n) (g : Fin n) (i : ℕ) : ℝ := 1 / 2 - (σ i g : ℕ) / n - 1 / n / 2

/-- The squared distance, for masses `m i` of the main group in the cells. -/
noncomputable def cost {n : ℕ} (σ : ℕ → Fin n → Fin n) (m : ℕ → ℝ) (g : Fin n) : ℝ :=
  ∑ i ∈ range (r + 1), C.p i * (m i ^ 2 * ((1 - 1 / n) ^ 2 / 12 + mid σ g i ^ 2)) - (∑ i ∈ range (r + 1), C.p i * (m i * mid σ g i)) ^ 2

lemma cell_integral {f : ℝ → ℝ} (hf : Continuous f) : ∫ t in (0:ℝ)..1, f t = ∑ i ∈ range (r + 1), C.p i * ∫ x in (0:ℝ)..1, f (C.p i * x + C.T i) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := C.T) (n := r + 1) fun i _ => hf.intervalIntegrable _ _
  rw [C.zero, C.one] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.mul_integral_comp_mul_add, mul_zero, zero_add, mul_one]
  congr 1; unfold p; ring

include hn in
lemma cost_eq (σ : ℕ → Fin n → Fin n) (g : Fin n) {D : ℝ → ℝ} (hD : Continuous D) {m : ℕ → ℝ}
    (h : ∀ i ≤ r, ∀ x, 0 ≤ x → x ≤ 1 → D (C.p i * x + C.T i) = m i * (ramp ((σ i g : ℕ) / n) ((σ i g : ℕ) / n + 1 / n) x - x)) : varOn D = C.cost σ m g := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have I : ∀ i, _ := fun i => arc_integrals (u := (σ i g : ℕ) / n) (h := 1 / n) (by positivity) (by positivity) (by
    have : ((σ i g : ℕ):ℝ) + 1 ≤ n := by exact_mod_cast (σ i g).2
    rw [← add_div, div_le_one n0]; exact this)
  rw [varOn, C.cell_integral hD, C.cell_integral (f := fun t => D t ^ 2) (hD.pow 2), cost]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ r := by have := mem_range.1 hi; omega
    rw [intervalIntegral.integral_congr (g := fun x => m i ^ 2 * (ramp ((σ i g : ℕ) / n) ((σ i g : ℕ) / n + 1 / n) x - x) ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx; simp only [h i hi x hx.1 hx.2]; ring), intervalIntegral.integral_const_mul, (I i).2]; rfl
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ r := by have := mem_range.1 hi; omega
    rw [intervalIntegral.integral_congr (g := fun x => m i * (ramp ((σ i g : ℕ) / n) ((σ i g : ℕ) / n + 1 / n) x - x)) (fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx; simp only [h i hi x hx.1 hx.2]), intervalIntegral.integral_const_mul, (I i).1]; rfl

/-! ### The blend is uniform -/

lemma arc_step {n : ℕ} (hn : 0 < n) (j : ℕ) {x : ℝ} (x0 : 0 ≤ x) : ramp ((j:ℝ) / n) (j / n + 1 / n) x / n = min x ((j + 1 : ℕ) / n) - min x (j / n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have l : (j:ℝ) / n < j / n + 1 / n := lt_add_of_pos_right _ (by positivity)
  have e : (((j + 1 : ℕ) : ℝ)) / n = j / n + 1 / n := by push_cast; ring
  rw [e]
  rcases le_total x (j / n) with h | h
  · rw [ramp_low l h, min_eq_left h, min_eq_left (h.trans l.le)]; ring
  rcases le_total x (j / n + 1 / n) with h' | h'
  · rw [ramp_mid l h h', min_eq_left h', min_eq_right h]; field_simp; ring
  · rw [ramp_high l h', min_eq_right h', min_eq_right h]; ring

include hn in
lemma arc_mean {i : ℕ} (hi : i ≤ r) (t : ℝ) : ∑ j : Fin n, C.arc n i j t / n = ramp (C.T i) (C.T (i + 1)) t := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have p0 := C.p_pos hi
  rcases le_total t (C.T i) with h | h
  · rw [ramp_low (C.lt i hi) h]; exact sum_eq_zero fun j _ => by rw [C.arc_before hn hi le_rfl j h, zero_div]
  rcases le_total (C.T (i + 1)) t with h' | h'
  · rw [ramp_high (C.lt i hi) h', sum_congr rfl fun j _ => by rw [show C.arc n i j t = 1 from by
      obtain ⟨_, y, z⟩ := C.arc_ends hn hi j; exact ramp_high y (z.trans h')]]
    simp [n0.ne']
  · set x := (t - C.T i) / C.p i with hx
    have x0 : 0 ≤ x := div_nonneg (by linarith) p0.le
    have x1 : x ≤ 1 := by rw [hx, div_le_one p0]; unfold p; linarith
    have tx : t = C.p i * x + C.T i := by rw [hx]; field_simp; ring
    have e : ∀ j : Fin n, C.arc n i j t / n = min x (((j:ℕ) + 1 : ℕ) / n) - min x ((j:ℕ) / n) := fun j => by
      rw [← arc_step hn _ x0, tx]; congr 1; exact ramp_scale p0 _ _ _ _
    rw [sum_congr rfl fun j _ => e j, Fin.sum_univ_eq_sum_range (fun j => min x (((j:ℕ) + 1 : ℕ) / n) - min x ((j:ℕ) / n)) n, sum_range_sub (fun j : ℕ => min x ((j:ℝ) / n)),
      div_self n0.ne', min_eq_left x1, Nat.cast_zero, zero_div, min_eq_right x0, sub_zero, ramp_mid (C.lt i hi) h h']; rfl

lemma find_cell {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : ∃ i ≤ r, C.T i ≤ t ∧ t ≤ C.T (i + 1) := by
  by_contra c; push Not at c
  have : ∀ i ≤ r + 1, C.T i ≤ t := fun i => by
    induction i with
    | zero => intro _; rw [C.zero]; exact t0
    | succ i ih => intro h; exact (c i (by omega) (ih (by omega))).le
  have h := c r le_rfl (this r (by omega))
  rw [C.one] at h; linarith

include he hn in
lemma uniform (σ : ℕ → Fin n → Fin n) (hσ : ∀ i ≤ r, Function.Bijective (σ i)) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : ∑ g, C.wt e n g * C.grp e σ g t = t := by
  rw [Fintype.sum_sum_type]
  have a : ∑ g : Fin n, C.wt e n (.inl g) * C.grp e σ (.inl g) t = ∑ i ∈ range (r + 1), C.mu e i * ramp (C.T i) (C.T (i + 1)) t := by
    show ∑ g : Fin n, C.al e / n * ∑ i ∈ range (r + 1), C.M e i * C.arc n i (σ i g) t = _
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ r := by have := mem_range.1 hi; omega
    have h := (Equiv.ofBijective _ (hσ i hi)).sum_comp (fun j => C.arc n i j t / n)
    rw [← C.arc_mean hn hi t, ← h, mul_sum]
    exact sum_congr rfl fun g _ => by simp only [Equiv.ofBijective_apply, mu]; ring
  have b : ∑ j : Fin r, C.wt e n (.inr j) * C.grp e σ (.inr j) t = ∑ i ∈ range (r + 1), (C.p i - C.mu e i) * ramp (C.T i) (C.T (i + 1)) t := by
    show ∑ j : Fin r, (C.p j - C.mu e j) * ramp (C.T j) (C.T (j + 1)) t = _
    rw [sum_range_succ, C.mu_last he, sub_self, zero_mul, add_zero, Fin.sum_univ_eq_sum_range (fun j => (C.p j - C.mu e j) * ramp (C.T j) (C.T (j + 1)) t) r]
  rw [a, b, ← sum_add_distrib]
  obtain ⟨i, hi, h1, h2⟩ := C.find_cell t0 t1
  have c := climb (f := fun a => ramp (C.T a) (C.T (a + 1))) (c := C.p) hi (t := t) (fun b hb hab => ramp_low (C.lt b hb) (h2.trans (C.mono hab (by omega))))
    (fun b hb => ramp_high (C.lt b (by omega)) ((C.mono hb (by omega)).trans h1))
  have p0 := C.p_pos hi
  have pe : C.T (i + 1) - C.T i = C.p i := rfl
  rw [ramp_mid (C.lt i hi) h1 h2, ← C.T_sum, pe, mul_div_cancel₀ _ p0.ne'] at c
  rw [sum_congr rfl fun i _ => (by ring : C.mu e i * ramp (C.T i) (C.T (i + 1)) t + (C.p i - C.mu e i) * ramp (C.T i) (C.T (i + 1)) t = C.p i * ramp (C.T i) (C.T (i + 1)) t), c]
  ring

/-! ### Small defects -/

lemma mu_tendsto {i : ℕ} (hi : i ≤ r) : Filter.Tendsto (fun e => C.mu e i) (nhds 0) (nhds (C.p i)) := by
  have p0 := (C.p_pos (le_refl r)).ne'
  have a : Filter.Tendsto (fun e : ℝ => C.p r + r * e) (nhds 0) (nhds (C.p r)) := by
    have := ((Filter.tendsto_id (x := nhds (0:ℝ))).const_mul (r:ℝ)).const_add (C.p r)
    simpa using this
  have b : Filter.Tendsto (fun e => C.al e) (nhds 0) (nhds 1) := by
    have := (tendsto_const_nhds (x := C.p r)).div a p0
    rwa [div_self p0] at this
  have c : Filter.Tendsto (fun e => C.M e i) (nhds 0) (nhds (C.p i)) := by
    unfold M; split_ifs with h
    · simpa using (Filter.tendsto_id (x := nhds (0:ℝ))).const_sub (C.p i)
    · obtain rfl : i = r := by omega
      exact a
  simpa [mu] using b.mul c

/-- **Levels that see only the blend, for any cells.** Every main group has one arc in each cell, in the order given by `σ`. Up to `η` no matched blend of at most `r + 1` groups is closer to the
uniform blend than the best of the numbers `cost σ p g`. -/
theorem blind_cells (hn : 0 < n) (σ : ℕ → Fin n → Fin n) (hσ : ∀ i ≤ r, Function.Bijective (σ i)) {η : ℝ} (hη : 0 < η) :
    ∃ (F : Fin n ⊕ Fin r → ℝ → ℝ) (w : Fin n ⊕ Fin r → ℝ), (∀ g, IsCdf (F g)) ∧ IsBlend w ∧ (∀ t, 0 ≤ t → t ≤ 1 → ∑ g, w g * F g t = t) ∧
      (∃ v, IsBlend v ∧ (supp v).card ≤ r + 1 ∧ ∀ a ≤ r + 1, ∑ g, v g * F g (C.T a) = C.T a) ∧
      ∀ v, IsBlend v → (supp v).card ≤ r + 1 → (∀ a ≤ r + 1, ∑ g, v g * F g (C.T a) = C.T a) → ∃ g, C.cost σ C.p g - η ≤ varOn fun t => ∑ g, v g * F g t - t := by
  have ev1 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i ∈ range (r + 1), e < C.p i :=
    (Filter.eventually_all_finset _).2 fun i hi => nhdsWithin_le_nhds (eventually_lt_nhds (C.p_pos (by have := mem_range.1 hi; omega)))
  have ev2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ g, C.cost σ C.p g - η ≤ C.cost σ (C.mu e) g := by
    refine Filter.eventually_all.2 fun g => nhdsWithin_le_nhds ?_
    have lim : Filter.Tendsto (fun e => C.cost σ (C.mu e) g) (nhds 0) (nhds (C.cost σ C.p g)) := by
      unfold cost
      refine Filter.Tendsto.sub (tendsto_finsetSum _ fun i hi => ?_) (Filter.Tendsto.pow (tendsto_finsetSum _ fun i hi => ?_) 2)
      · exact (((C.mu_tendsto (by have := mem_range.1 hi; omega)).pow 2).mul_const _).const_mul _
      · exact ((C.mu_tendsto (by have := mem_range.1 hi; omega)).mul_const _).const_mul _
    exact (lim.eventually (lt_mem_nhds (sub_lt_self _ hη))).mono fun _ h => h.le
  obtain ⟨e, ⟨h1, h2⟩, he⟩ := ((ev1.and ev2).and self_mem_nhdsWithin).exists
  have he : 0 < e := he
  have hr : ∀ i < r, e < C.p i := fun i hi => h1 i (mem_range.2 (by omega))
  have cdf := C.grp_cdf he hr hn σ
  refine ⟨C.grp e σ, C.wt e n, cdf, C.wt_blend he hr hn, fun t t0 t1 => C.uniform he hn σ hσ t0 t1, ?_, fun v hv hk hm => ?_⟩
  · obtain ⟨v, a, b, c, -⟩ := exists_sparse_rows' (fun (j : Fin r) g => C.grp e σ g (C.T (j + 1))) (fun _ => 0) (convexOn_const 0 convex_univ) (C.wt e n) (C.wt_blend he hr hn)
    refine ⟨v, a, by simpa using b, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [C.zero]; exact sum_eq_zero fun g _ => by rw [(cdf g).2.2.1, mul_zero]
    rcases Nat.lt_or_ge r j with h' | h'
    · obtain rfl : j = r + 1 := by omega
      rw [C.one]; exact (sum_congr rfl fun g _ => by rw [(cdf g).2.2.2, mul_one]).trans a.2
    · have := c ⟨j - 1, by omega⟩
      simp only [show j - 1 + 1 = j by omega] at this
      rw [this]
      exact C.uniform he hn σ hσ (C.zero ▸ C.mono (Nat.zero_le _) hj) (C.one ▸ C.mono hj le_rfl)
  · obtain ⟨g, rfl⟩ := C.matched_form he hr hn σ hv hk hm
    refine ⟨g, (h2 g).trans (le_of_eq ?_)⟩
    exact (C.cost_eq hn σ g ((continuous_finsetSum _ fun h _ => continuous_const.mul (cdf h).1).sub continuous_id) fun i hi x x0 x1 => C.form_cell he hn σ g hi x0 x1).symm

end Cells

end BlendAudit
