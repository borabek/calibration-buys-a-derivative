import BlendAudit.StepError
import BlendAudit.Reversal

/-!
# At least one sixth

Two calibrated scores for which `B` gains at least `(1 - 78 / q) / (6 k²)` from more than `k` groups, for every `q ≥ 2` and `k ≥ q⁸`.
The groups are places `x` with outcome rate `x`. Score `B` is `x`. Score `A` is the place at which a random walk from `x` stops.
-/

open Finset

namespace BlendAudit

/-! ### Scores on a grid -/

lemma abs_places (n : ℕ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : |(i:ℝ) - j| =
    ∑ l ∈ range n, ((if i ≤ l then (1:ℝ) else 0) * (1 - if j ≤ l then (1:ℝ) else 0) + (1 - if i ≤ l then (1:ℝ) else 0) * if j ≤ l then (1:ℝ) else 0) := by
  have cnt : ∀ a b, a ≤ b → b ≤ n → ∑ l ∈ range n, (if a ≤ l then (1:ℝ) else 0) * (1 - if b ≤ l then (1:ℝ) else 0) = b - a := fun a b ab bn => by
    have : ∀ l ∈ range n, (if a ≤ l then (1:ℝ) else 0) * (1 - if b ≤ l then (1:ℝ) else 0) = if l ∈ Ico a b then 1 else 0 := fun l _ => by
      simp only [mem_Ico]
      by_cases h1 : a ≤ l <;> by_cases h2 : b ≤ l <;> simp [h1, h2]
    rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.2 fun l hl => mem_range.2 (by have := mem_Ico.1 hl; omega)]
    simp [Nat.cast_sub ab]
  have zer : ∀ a b, a ≤ b → ∑ l ∈ range n, (1 - if a ≤ l then (1:ℝ) else 0) * (if b ≤ l then (1:ℝ) else 0) = 0 := fun a b ab => by
    refine sum_eq_zero fun l _ => ?_
    by_cases h2 : b ≤ l
    · simp [ab.trans h2]
    · simp [h2]
  rw [sum_add_distrib]
  rcases le_total i j with h | h
  · have h' : (i:ℝ) - j ≤ 0 := by have : (i:ℝ) ≤ j := by exact_mod_cast h
                                  linarith
    rw [cnt i j h hj, zer i j h, abs_of_nonpos h']; ring
  · have e1 : ∑ l ∈ range n, (if i ≤ l then (1:ℝ) else 0) * (1 - if j ≤ l then (1:ℝ) else 0) = 0 := by
      refine Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) (zer j i h)
    have e2 : ∑ l ∈ range n, (1 - if i ≤ l then (1:ℝ) else 0) * (if j ≤ l then (1:ℝ) else 0) = i - j := by
      refine Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) (cnt j i h hi)
    have h' : 0 ≤ (i:ℝ) - j := by have : (j:ℝ) ≤ i := by exact_mod_cast h
                                  linarith
    rw [e1, e2, abs_of_nonneg h']; ring

/-- Mean difference of two people whose places have the law `f`. -/
lemma grid_gini (n : ℕ) (f : ℕ → ℝ) (total : ∑ j ∈ range (n + 1), f j = 1) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), |(i:ℝ) / n - j / n| * f i * f j = 2 / n * ∑ l ∈ range n, (∑ i ∈ range (l + 1), f i) * (1 - ∑ i ∈ range (l + 1), f i) := by
  have low : ∀ l ∈ range n, ∑ i ∈ range (n + 1), (if i ≤ l then (1:ℝ) else 0) * f i = ∑ i ∈ range (l + 1), f i := fun l hl => by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1; ext i; simp only [mem_filter, mem_range]; have := mem_range.1 hl; omega
  have e : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1), |(i:ℝ) / n - j / n| * f i * f j =
      1 / n * ∑ l ∈ range n, (((if i ≤ l then (1:ℝ) else 0) * f i) * (f j - (if j ≤ l then (1:ℝ) else 0) * f j) + (f i - (if i ≤ l then (1:ℝ) else 0) * f i) * ((if j ≤ l then (1:ℝ) else 0) * f j)) := fun i hi j hj => by
    rw [← sub_div, abs_div, Nat.abs_cast, abs_places n (Nat.lt_succ_iff.1 (mem_range.1 hi)) (Nat.lt_succ_iff.1 (mem_range.1 hj)), sum_div, sum_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
  simp only [← mul_sum]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, low l hl, total]
  ring

/-! ### The two scores -/

section scores
variable (T : ℝ) (n m g : ℕ)

/-- Law of the place at the end, with the mass at the two ends. -/
noncomputable def ending (x j : ℕ) : ℝ := if j = 0 then T * walkStay T n x 1 else if j = n then T * walkStay T n x (n - 1) else walkStay T n x j

lemma single_stops {T : ℝ} {n : ℕ} (hT : 0 < T) {x : ℕ} (h1 : x < n) : Stops T n (fun j => if j = x then 1 else 0) (walkStay T n x) :=
  ⟨walkStay_zero, walkStay_end, fun j hj => walkStay_eq hT h1 j hj⟩

lemma sum_ends {n : ℕ} (hn : 2 ≤ n) (F : ℕ → ℝ) : ∑ j ∈ range (n + 1), F j = F 0 + ∑ j ∈ range (n - 1), F (j + 1) + F n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [sum_range_succ, sum_range_succ', Nat.add_sub_cancel]; ring

lemma ending_inner {T : ℝ} {n : ℕ} {x j : ℕ} (hj : j + 1 < n) : ending T n x (j + 1) = walkStay T n x (j + 1) := by
  rw [ending, if_neg (by omega), if_neg (by omega)]

lemma ending_total {T : ℝ} {n : ℕ} (hT : 0 < T) {x : ℕ} (h0 : 0 < x) (h1 : x < n) : ∑ j ∈ range (n + 1), ending T n x j = 1 := by
  have t := (single_stops hT h1).total (by omega)
  have : ∑ j ∈ range (n - 1), (if j + 1 = x then (1:ℝ) else 0) = 1 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h0
    simp only [Nat.add_right_cancel_iff]
    rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
  rw [this] at t
  rw [sum_ends (by omega), sum_congr rfl fun j hj => ending_inner (by have := mem_range.1 hj; omega)]
  simp only [ending, if_true]
  rw [if_neg (by omega)]
  linarith

/-- The end is on average where the start was. -/
lemma ending_mean {T : ℝ} {n : ℕ} (hT : 0 < T) {x : ℕ} (h0 : 0 < x) (h1 : x < n) : ∑ j ∈ range (n + 1), (j:ℝ) / n * ending T n x j = x / n := by
  have n0 : (n:ℝ) ≠ 0 := by have : 0 < n := by omega
                            positivity
  have t := (single_stops hT h1).parts (fun j => (j:ℝ) / n) (by omega)
  have : ∑ j ∈ range (n - 1), (if j + 1 = x then (1:ℝ) else 0) * (((j + 1 : ℕ):ℝ) / n) = x / n := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h0
    simp only [Nat.add_right_cancel_iff, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
  rw [this] at t
  rw [sum_ends (by omega), sum_congr rfl fun j hj => by rw [ending_inner (by have := mem_range.1 hj; omega)], t]
  simp only [ending, if_true]
  rw [if_neg (by omega), div_self n0]
  have : ∀ j : ℕ, (((j + 1 : ℕ):ℝ) / n - T * (((j + 2 : ℕ):ℝ) / n - 2 * (((j + 1 : ℕ):ℝ) / n) + (j:ℝ) / n)) = ((j + 1 : ℕ):ℝ) / n := fun j => by push_cast; ring
  simp only [this]
  rw [sum_congr rfl fun j _ => mul_comm (walkStay T n x (j + 1)) _]
  simp

lemma ending_nonneg {T : ℝ} {n : ℕ} (hT : 0 < T) {x : ℕ} (h1 : x < n) (j : ℕ) : 0 ≤ ending T n x j := by
  have := fun j => walkStay_nonneg hT h1 j
  unfold ending; split_ifs
  · exact mul_nonneg hT.le (this _)
  · exact mul_nonneg hT.le (this _)
  · exact this _

/-- Few people are stopped at the ends. -/
lemma few_ends {T : ℝ} {n : ℕ} (hT : 0 < T) {x m : ℕ} (hm : 0 < m) (h0 : m ≤ x) (h1 : x + m ≤ n) : T * (walkStay T n x 1 + walkStay T n x (n - 1)) ≤ 2 * T / m ^ 2 := by
  have hx : x < n := by omega
  have S := single_stops hT hx
  have t := S.parts (fun j => ((j:ℝ) - x) ^ 2) (by omega)
  have z : ∑ j ∈ range (n - 1), (if j + 1 = x then (1:ℝ) else 0) * (((j + 1 : ℕ):ℝ) - x) ^ 2 = 0 := sum_eq_zero fun j _ => by
    split_ifs with h
    · rw [h]; ring
    · ring
  have tot := S.total (by omega)
  have one : ∑ j ∈ range (n - 1), (if j + 1 = x then (1:ℝ) else 0) = 1 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ x)
    simp only [Nat.add_right_cancel_iff]
    rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
  rw [one] at tot
  rw [z] at t
  have p1 := walkStay_nonneg hT hx 1
  have p2 := walkStay_nonneg hT hx (n - 1)
  have le : -(2 * T) * ∑ j ∈ range (n - 1), walkStay T n x (j + 1) ≤ ∑ j ∈ range (n - 1), walkStay T n x (j + 1) * ((((j + 1 : ℕ):ℝ) - x) ^ 2 - T * ((((j + 2 : ℕ):ℝ) - x) ^ 2 - 2 * (((j + 1 : ℕ):ℝ) - x) ^ 2 + ((j:ℝ) - x) ^ 2)) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have e : ((((j + 2 : ℕ):ℝ) - x) ^ 2 - 2 * (((j + 1 : ℕ):ℝ) - x) ^ 2 + ((j:ℝ) - x) ^ 2) = 2 := by push_cast; ring
    rw [e]
    nlinarith [mul_nonneg (walkStay_nonneg hT hx (j + 1)) (sq_nonneg (((j + 1 : ℕ):ℝ) - x))]
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have b1 : (m:ℝ) ^ 2 ≤ (((0:ℕ):ℝ) - x) ^ 2 := by
    have : (m:ℝ) ≤ x := by exact_mod_cast h0
    push_cast; nlinarith
  have b2 : (m:ℝ) ^ 2 ≤ ((n:ℝ) - x) ^ 2 := by
    have : (x:ℝ) + m ≤ n := by exact_mod_cast h1
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have c1 := mul_le_mul_of_nonneg_left b1 (mul_nonneg hT.le p1)
  have c2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg hT.le p2)
  have a0 : 0 ≤ T * (walkStay T n x 1 + walkStay T n x (n - 1)) := mul_nonneg hT.le (add_nonneg p1 p2)
  nlinarith

variable {T n m g}

/-- Score `A`: the place at the end. -/
noncomputable def endScore (hT : 0 < T) (hm : 0 < m) (hn : m + g ≤ n) : Model (Fin g) (Fin (n + 1)) :=
  Model.ofMass (fun s => (s:ℝ) / n) (fun s => by positivity) (fun s => div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 s.2) (by positivity))
    (fun i s => ending T n (m + i) s) (fun i s => ending_nonneg hT (by omega) _) (fun i => by
      rw [Fin.sum_univ_eq_sum_range (fun j => ending T n (m + i) j) (n + 1)]; exact ending_total hT (by omega) (by omega))

lemma point_total {x : ℕ} (hx : x < n + 1) (F : ℕ → ℝ) : ∑ s : Fin (n + 1), F s * (if (s:ℕ) = x then (1:ℝ) else 0) = F x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F j * (if j = x then (1:ℝ) else 0)) (n + 1)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', if_pos (mem_range.2 hx)]

/-- Score `B`: the starting place. -/
noncomputable def startScore (hn : m + g ≤ n) : Model (Fin g) (Fin (n + 1)) :=
  Model.ofMass (fun s => (s:ℝ) / n) (fun s => by positivity) (fun s => div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 s.2) (by positivity))
    (fun i s => if (s:ℕ) = m + i then 1 else 0) (fun i s => by split_ifs <;> norm_num) (fun i => by
      have := point_total (n := n) (x := m + i) (by omega) (fun _ => 1)
      simpa using this)

/-- Law of the starting place in a blend. -/
def startLaw (m : ℕ) {g : ℕ} (w : Fin g → ℝ) (j : ℕ) : ℝ := ∑ i, w i * if j = m + i then 1 else 0
/-- Law of the place at the end in a blend. -/
noncomputable def endLaw (T : ℝ) (n m : ℕ) {g : ℕ} (w : Fin g → ℝ) (j : ℕ) : ℝ := ∑ i, w i * walkStay T n (m + i) j

lemma blend_stops (hT : 0 < T) (hm : 0 < m) (hn : m + g ≤ n) (w : Fin g → ℝ) : Stops T n (startLaw m w) (endLaw T n m w) where
  zero := by simp [endLaw, walkStay_zero]
  last := by simp [endLaw, walkStay_end]
  eq j hj := by
    simp only [endLaw, startLaw, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← walkStay_eq hT (show m + (i:ℕ) < n by omega) j hj]; ring

lemma ofMass_βw {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (hx hx1) (b : ι → S → ℝ) (hb hs) (w : ι → ℝ) (s : S) : (Model.ofMass x hx hx1 b hb hs).βw w s = ∑ i, w i * b i s := by
  simp only [Model.βw, Model.β, Model.ofMass]
  exact sum_congr rfl fun i _ => by ring

lemma startScore_rate (hn : m + g ≤ n) (i : Fin g) : ∑ s, (startScore hn).pos i s = ((m + i : ℕ):ℝ) / n := by
  simp only [startScore, Model.ofMass]
  exact point_total (by omega) (fun j => (j:ℝ) / n)

lemma endScore_rate (hT : 0 < T) (hm : 0 < m) (hn : m + g ≤ n) (i : Fin g) : ∑ s, (endScore hT hm hn).pos i s = ((m + i : ℕ):ℝ) / n := by
  simp only [endScore, Model.ofMass]
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ) / n * ending T n (m + i) j) (n + 1)]
  exact ending_mean hT (by omega) (by omega)

lemma endScore_gini (hT : 0 < T) (hm : 0 < m) (hn : m + g ≤ n) (hg : 0 < g) {w : Fin g → ℝ} (hw : IsBlend w) :
    (endScore hT hm hn).gini w = 2 / n * ∑ l ∈ range n, endCdf T (endLaw T n m w) l * (1 - endCdf T (endLaw T n m w) l) := by
  let f : ℕ → ℝ := fun j => ∑ i : Fin g, w i * ending T n (m + i) j
  have tot : ∑ j ∈ range (n + 1), f j = 1 := by
    simp only [f]; rw [sum_comm]; simp only [← mul_sum]
    rw [sum_congr rfl fun i _ => by rw [ending_total hT (show 0 < m + (i:ℕ) by omega) (show m + (i:ℕ) < n by omega), mul_one], hw.2]
  have G := grid_gini n f tot
  have low : ∀ l ∈ range n, ∑ i ∈ range (l + 1), f i = endCdf T (endLaw T n m w) l := fun l hl => by
    have hl := mem_range.1 hl
    rw [sum_range_succ', endCdf, add_comm]
    congr 1
    · simp only [f, ending, if_true, endLaw, mul_sum]; exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun j hj => by
        simp only [f, endLaw]
        exact sum_congr rfl fun i _ => by rw [ending_inner (by have := mem_range.1 hj; omega)]
  have R : ∑ l ∈ range n, (∑ i ∈ range (l + 1), f i) * (1 - ∑ i ∈ range (l + 1), f i) = ∑ l ∈ range n, endCdf T (endLaw T n m w) l * (1 - endCdf T (endLaw T n m w) l) :=
    sum_congr rfl fun l hl => by rw [low l hl]
  rw [← R, ← G, Model.gini, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n + 1), |(i:ℝ) / n - j / n| * f i * f j)]
  refine sum_congr rfl fun s _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => |((s:ℕ):ℝ) / n - j / n| * f s * f j)]
  refine sum_congr rfl fun t _ => ?_
  simp only [endScore, ofMass_βw]; rfl

lemma startLaw_total (hn : m + g ≤ n) {w : Fin g → ℝ} (hw : IsBlend w) : ∑ j ∈ range (n + 1), startLaw m w j = 1 := by
  simp only [startLaw]; rw [sum_comm]; simp only [← mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hw.2
  rw [sum_ite_eq', if_pos (mem_range.2 (by omega)), mul_one]

lemma startLaw_zero (hm : 0 < m) (w : Fin g → ℝ) : startLaw m w 0 = 0 := sum_eq_zero fun i _ => by rw [if_neg (by omega), mul_zero]

lemma startScore_gini (hm : 0 < m) (hn : m + g ≤ n) {w : Fin g → ℝ} (hw : IsBlend w) :
    (startScore hn).gini w = 2 / n * ∑ l ∈ range n, startCdf (startLaw m w) l * (1 - startCdf (startLaw m w) l) := by
  have G := grid_gini n (startLaw m w) (startLaw_total hn hw)
  have low : ∀ l, ∑ i ∈ range (l + 1), startLaw m w i = startCdf (startLaw m w) l := fun l => by
    rw [sum_range_succ', startLaw_zero hm, add_zero, startCdf]
  simp only [low] at G
  rw [← G, Model.gini, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n + 1), |(i:ℝ) / n - j / n| * startLaw m w i * startLaw m w j)]
  refine sum_congr rfl fun s _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => |((s:ℕ):ℝ) / n - j / n| * startLaw m w s * startLaw m w j)]
  refine sum_congr rfl fun t _ => ?_
  simp only [startScore, ofMass_βw]; rfl

/-- The energy that `B` loses against `A`. -/
noncomputable def loss (T : ℝ) (n m : ℕ) {g : ℕ} (w : Fin g → ℝ) : ℝ := ∑ l ∈ range n, (startCdf (startLaw m w) l ^ 2 - endCdf T (endLaw T n m w) l ^ 2)

/-- The win of `B` on a blend. -/
theorem walk_win (hT : 0 < T) (hm : 0 < m) (hn : m + g ≤ n) (hg : 0 < g) {w : Fin g → ℝ} (hw : IsBlend w) (p0 : 0 < (startScore (n := n) hn).prev w) (p1 : (startScore (n := n) hn).prev w < 1) :
    (startScore hn).auroc w - (endScore hT hm hn).auroc w = -(loss T n m w / (2 * n * ((startScore (n := n) hn).prev w * (1 - (startScore (n := n) hn).prev w)))) := by
  have same : (endScore hT hm hn).prev w = (startScore (n := n) hn).prev w := sum_congr rfl fun i _ => by rw [endScore_rate, startScore_rate]
  rw [Model.auroc_gini _ hw p0 p1, Model.auroc_gini _ hw (by rwa [same]) (by rwa [same]), same, startScore_gini hm hn hw, endScore_gini hT hm hn hg hw]
  have L := (blend_stops (T := T) hT hm hn w).level
  have P := mul_pos p0 (sub_pos.2 p1)
  have n0 : (0:ℝ) < n := by have : 0 < n := by omega
                            exact_mod_cast this
  simp only [loss, mul_sub, mul_one, sum_sub_distrib, L, ← sq]
  field_simp; ring

/-- **Few groups lose much.** `K` counts the groups and the cuts at multiples of `m₀`. -/
lemma loss_few (hT : 0 < T) (hm : 0 < m) (hn : m + g + m ≤ n + 1) (hg : 0 < g) {v : Fin g → ℝ} (hv : IsBlend v) {m₀ r : ℕ} (hm₀ : 0 < m₀) (hr : n ≤ m₀ * (r + 1)) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1)
    (hη : (m₀:ℝ) ^ 2 / η = 2 * T) {K : ℝ} (hK : ((supp v).card : ℝ) + (r + 1) ≤ K) :
    (1 - η) * ((n:ℝ) / K ^ 2 - 1 / n) / 12 + 2 * T / n * (1 - 2 * (2 * T / m ^ 2)) ≤ loss T n m v := by
  classical
  have hn' : m + g ≤ n := by omega
  have n1 : 1 ≤ n := by omega
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have St := blend_stops (T := T) hT hm hn' v
  set P := endLaw T n m v
  set V := startLaw m v with hV
  let at' : Fin g → ℕ := fun i => m + i
  let C : Finset ℕ := (range (r + 1)).image (m₀ * ·) ∪ (supp v).image at'
  have cardC : (C.card : ℝ) ≤ K := by
    refine le_trans ?_ hK
    have a : ((range (r + 1)).image (m₀ * ·)).card ≤ r + 1 := card_image_le.trans (card_range _).le
    have b : ((supp v).image at').card ≤ (supp v).card := card_image_le
    have c : C.card ≤ (supp v).card + (r + 1) := (card_union_le _ _).trans (by omega)
    exact_mod_cast c
  have F := few_steps (b := startCdf V) (u := endCdf T P) (p := P) (n := n) (m₀ := m₀) (C := C) (by omega) η0 η1 (fun l => by simp only [endCdf, sum_range_succ]; ring)
    (mem_union_left _ (mem_image.2 ⟨0, by simp, by simp⟩)) (fun l hl => by
      have : V (l + 1) = 0 := sum_eq_zero fun i _ => by
        split_ifs with h
        · have : v i = 0 := by
            by_contra hi
            exact hl (mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, h.symm⟩))
          rw [this, zero_mul]
        · rw [mul_zero]
      simp only [startCdf, sum_range_succ, this, add_zero])
    (fun a N haN hN free => by
      by_contra far
      have d1 := Nat.div_add_mod a m₀
      have d2 := Nat.mod_lt a hm₀
      have e : m₀ * (a / m₀ + 1) = m₀ * (a / m₀) + m₀ := by ring
      refine free (m₀ * (a / m₀ + 1)) (by omega) (by omega) (mem_union_left _ (mem_image.2 ⟨a / m₀ + 1, mem_range.2 ?_, rfl⟩))
      have : m₀ * (a / m₀ + 1) < m₀ * (r + 1) := by omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)) (lt_of_lt_of_le (by positivity) hK) cardC
  rw [hη] at F
  have sq : ∑ l ∈ range n, (P l - 1 / (n:ℝ)) ^ 2 = ∑ l ∈ range n, P l ^ 2 - 2 / n * ∑ l ∈ range n, P l + 1 / n := by
    have : ∀ l ∈ range n, (P l - 1 / (n:ℝ)) ^ 2 = P l ^ 2 - 2 / n * P l + 1 / (n:ℝ) ^ 2 := fun l _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    congr 1; field_simp
  have tot := St.total n1
  have s0 : ∑ l ∈ range n, P l = ∑ j ∈ range (n - 1), P (j + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' n1
    rw [sum_range_succ', St.zero]; simp
  have v1 : ∑ j ∈ range (n - 1), V (j + 1) = 1 := by
    have := startLaw_total hn' hv
    rw [sum_ends (by omega), startLaw_zero hm] at this
    have z : startLaw m v n = 0 := sum_eq_zero fun i _ => by rw [if_neg (by omega), mul_zero]
    rw [z] at this; linarith
  have ends : T * (P 1 + P (n - 1)) ≤ 2 * T / m ^ 2 := by
    have : T * (P 1 + P (n - 1)) = ∑ i, v i * (T * (walkStay T n (m + i) 1 + walkStay T n (m + i) (n - 1))) := by
      simp only [P, endLaw]; rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]
    calc _ ≤ ∑ i, v i * (2 * T / m ^ 2) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (few_ends hT hm (by omega) (by omega)) (hv.1 i)
      _ = _ := by rw [← sum_mul, hv.2, one_mul]
  have E := St.energy
  rw [v1] at tot
  have S : 1 - 2 * T / m ^ 2 ≤ ∑ l ∈ range n, P l := by rw [s0]; linarith
  have S' := mul_le_mul_of_nonneg_left S (by positivity : 0 ≤ 4 * T / n)
  rw [loss, E]
  rw [sq] at F
  have r1 : 2 * T / n * (1 - 2 * (2 * T / m ^ 2)) = 4 * T / n * (1 - 2 * T / m ^ 2) - 2 * T / n := by ring
  have r2 : 2 * T * (∑ l ∈ range n, P l ^ 2 - 2 / n * ∑ l ∈ range n, P l + 1 / n) = 2 * T * ∑ l ∈ range n, P l ^ 2 - 4 * T / n * ∑ l ∈ range n, P l + 2 * T / n := by ring
  rw [r2] at F
  rw [r1]
  linarith

/-- **The equal blend loses little.** -/
lemma loss_equal (hT : 0 < T) (hm : 0 < m) (hn : m + g ≤ n) (hg : 0 < g) : loss T n m (fun _ : Fin g => 1 / (g:ℝ)) ≤ 2 * T / g := by
  have n1 : 1 ≤ n := by omega
  have g0 : (0:ℝ) < g := by exact_mod_cast hg
  have hv : IsBlend fun _ : Fin g => 1 / (g:ℝ) := ⟨fun _ => by positivity, by simp [g0.ne']⟩
  have St := blend_stops (T := T) hT hm hn (fun _ : Fin g => 1 / (g:ℝ))
  set P := endLaw T n m (fun _ : Fin g => 1 / (g:ℝ))
  set V := startLaw m (fun _ : Fin g => 1 / (g:ℝ)) with hV
  have V0 : ∀ j, 0 ≤ V j := fun j => sum_nonneg fun i _ => mul_nonneg (hv.1 i) (by split_ifs <;> norm_num)
  have P0 : ∀ j, 0 ≤ P j := fun j => sum_nonneg fun i _ => mul_nonneg (hv.1 i) (walkStay_nonneg hT (by omega) _)
  have V1 : ∀ j, V j ≤ 1 / g := fun j => by
    simp only [V, startLaw, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (mul_one _).le
    rw [sum_boole]
    have : (univ.filter fun i : Fin g => j = m + i).card ≤ 1 := card_le_one.2 fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    exact_mod_cast this
  have P1 := St.le_max hT (by positivity) V1
  have tot := St.total n1
  have v1 : ∑ j ∈ range (n - 1), V (j + 1) ≤ 1 := by
    have := startLaw_total hn hv
    rw [sum_ends (by omega), startLaw_zero hm] at this
    linarith [V0 n]
  rw [loss, St.overlap n1]
  have : ∑ j ∈ range (n - 1), P (j + 1) * (P (j + 1) + V (j + 1)) ≤ 1 / g * (∑ j ∈ range (n - 1), P (j + 1) + ∑ j ∈ range (n - 1), V (j + 1)) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (P1 _ (by have := mem_range.1 hj; omega)) (add_nonneg (P0 _) (V0 _))
  have s1 : ∑ j ∈ range (n - 1), P (j + 1) ≤ 1 := by linarith [mul_nonneg hT.le (add_nonneg (P0 1) (P0 (n - 1)))]
  calc T * _ ≤ T * (1 / g * (1 + 1)) := mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add s1 v1) (by positivity))) hT.le
    _ = _ := by ring

end scores

/-! ### The numbers -/

/-- The choice `m = k`, `n = q⁴ k`, `m₀ = q⁵`, `2 T = q¹¹`. -/
lemma sixth_numbers {q k g : ℝ} (hq : 2 ≤ q) (hk : q ^ 8 ≤ k) (hg : g = q ^ 4 * k - 2 * k + 1) :
    (1 - 78 / q) / (6 * k ^ 2) ≤ 2 / (q ^ 4 * k) * (((1 - 1 / q) * (q ^ 4 * k / (k * (1 + 2 / q)) ^ 2 - 1 / (q ^ 4 * k)) / 12 + q ^ 11 / (q ^ 4 * k) * (1 - 2 * (q ^ 11 / k ^ 2))) - q ^ 11 / g) := by
  have q0 : 0 < q := by linarith
  have q8 : (1:ℝ) ≤ q ^ 8 := one_le_pow₀ (by linarith)
  have k0 : 0 < k := by linarith
  have q4 : 16 ≤ q ^ 4 := by have := pow_le_pow_left₀ (by norm_num) hq 4; norm_num at this; linarith
  have g0 : 0 < g := by rw [hg]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / q := ⟨_, rfl⟩
  have rq : r * q = 1 := by rw [hr]; field_simp
  have r0 : 0 < r := by rw [hr]; positivity
  have r2 : r ≤ 1 / 2 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hq
  -- the three parts
  have p1 : (1 - 4 * r) / k ^ 2 ≤ 1 / (k * (1 + 2 / q)) ^ 2 := by
    have e : 2 / q = 2 * r := by rw [hr]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 - 4 * r) * (1 + 2 * r) ^ 2 ≤ 1 := by nlinarith [mul_pos r0 r0, mul_pos (mul_pos r0 r0) r0]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg k)]
  have p2 : 1 / (q ^ 4 * k) ^ 2 ≤ r / k ^ 2 := by
    rw [hr, div_div, mul_pow]
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ (q ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have p3 : q ^ 11 / k ^ 2 ≤ r ^ 4 := by
    have : k ^ 2 ≥ (q ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
    have e : r ^ 4 = 1 / q ^ 4 := by rw [hr]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    calc q ^ 11 * q ^ 4 = q ^ 15 := by ring
      _ ≤ q ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = (q ^ 8) ^ 2 := by ring
      _ ≤ 1 * k ^ 2 := by linarith
  have p4 : q ^ 4 * k / g ≤ 1 + 4 * r ^ 4 := by
    rw [div_le_iff₀ g0, hg]
    have e : r ^ 4 * q ^ 4 = 1 := by rw [← mul_pow, rq, one_pow]
    have : (1 + 4 * r ^ 4) * (q ^ 4 * k - 2 * k + 1) = q ^ 4 * k + (2 * k - 8 * r ^ 4 * k + 1 + 4 * r ^ 4) + 4 * k * (r ^ 4 * q ^ 4 - 1) := by ring
    rw [this, e]
    have r4 : r ^ 4 ≤ 1 / 16 := by have := pow_le_pow_left₀ r0.le r2 4; norm_num at this; linarith
    nlinarith [pow_pos r0 4]
  -- the sum
  have shape : 2 / (q ^ 4 * k) * (((1 - 1 / q) * (q ^ 4 * k / (k * (1 + 2 / q)) ^ 2 - 1 / (q ^ 4 * k)) / 12 + q ^ 11 / (q ^ 4 * k) * (1 - 2 * (q ^ 11 / k ^ 2))) - q ^ 11 / g)
      = (1 - r) / 6 * (1 / (k * (1 + 2 / q)) ^ 2 - 1 / (q ^ 4 * k) ^ 2) + 2 * q ^ 3 / k ^ 2 * (1 - 2 * (q ^ 11 / k ^ 2) - q ^ 4 * k / g) := by
    have e : q ^ 3 / k ^ 2 = q ^ 11 / (q ^ 4 * k) ^ 2 := by field_simp
    have gen : ∀ N x Z Q : ℝ, N ≠ 0 → 2 / N * (((1 - r) * (N / x - 1 / N) / 12 + Q / N * (1 - 2 * Z)) - Q / g) = (1 - r) / 6 * (1 / x - 1 / N ^ 2) + 2 * (Q / N ^ 2) * (1 - 2 * Z - N / g) := fun N x Z Q hN => by
      have gn := g0.ne'
      field_simp; ring
    have := gen (q ^ 4 * k) ((k * (1 + 2 / q)) ^ 2) (q ^ 11 / k ^ 2) (q ^ 11) (by positivity)
    rw [← e] at this
    rw [← hr, this]; ring
  rw [shape]
  have a1 := mul_le_mul_of_nonneg_left (sub_le_sub p1 p2) (by linarith : 0 ≤ (1 - r) / 6)
  have a2 : 2 * q ^ 3 / k ^ 2 * (-(6 * r ^ 4)) ≤ 2 * q ^ 3 / k ^ 2 * (1 - 2 * (q ^ 11 / k ^ 2) - q ^ 4 * k / g) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a3 : 2 * q ^ 3 / k ^ 2 * (-(6 * r ^ 4)) = -(12 * r) / k ^ 2 := by
    have : q ^ 3 * r ^ 4 = r := by
      calc _ = (r * q) ^ 3 * r := by ring
        _ = r := by rw [rq]; ring
    calc _ = -(12 * (q ^ 3 * r ^ 4)) / k ^ 2 := by ring
      _ = _ := by rw [this]
  have a4 : (1 - 78 / q) / (6 * k ^ 2) ≤ (1 - r) / 6 * ((1 - 4 * r) / k ^ 2 - r / k ^ 2) + -(12 * r) / k ^ 2 := by
    have e : (78:ℝ) / q = 78 * r := by rw [hr]; ring
    have : (1 - r) / 6 * ((1 - 4 * r) / k ^ 2 - r / k ^ 2) + -(12 * r) / k ^ 2 - (1 - 78 * r) / (6 * k ^ 2) = 5 * r ^ 2 / (6 * k ^ 2) := by field_simp; ring
    have pos : 0 ≤ 5 * r ^ 2 / (6 * k ^ 2) := by positivity
    rw [e]; linarith
  linarith

/-- **At least one sixth, with an error term.** For every `q ≥ 2` and `k ≥ q⁸` there are two calibrated scores and finitely many groups with outcome rates in `(0, 1)`, and a blend `w` with outcome rate `1 / 2`, such that
`B` wins on `w` by at least `(1 - 78 / q) / (6 k²)` more than on any blend of at most `k` groups. -/
theorem sixth_lower {q k : ℕ} (hq : 2 ≤ q) (hk : q ^ 8 ≤ k) :
    ∃ (g n : ℕ) (A B : Model (Fin g) (Fin (n + 1))), (∀ i, ∑ s, A.pos i s = ∑ s, B.pos i s) ∧ (∀ i, 0 < ∑ s, B.pos i s ∧ ∑ s, B.pos i s < 1) ∧
      ∃ w, IsBlend w ∧ B.prev w = 1 / 2 ∧ ∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v - A.auroc v + (1 - 78 / (q:ℝ)) / (6 * (k:ℝ) ^ 2) ≤ B.auroc w - A.auroc w := by
  have q8 : 1 ≤ q ^ 8 := Nat.one_le_pow _ _ (by omega)
  have q4 : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
  have qk : q ≤ k := le_trans (by calc q = q ^ 1 := (pow_one q).symm
                                    _ ≤ q ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)) hk
  have big : 16 * k ≤ q ^ 4 * k := Nat.mul_le_mul_right k q4
  obtain ⟨n, hn⟩ : ∃ n, n = q ^ 4 * k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g + 2 * k = n + 1 := ⟨n + 1 - 2 * k, by omega⟩
  have k1 : 0 < k := by omega
  have g1 : 0 < g := by omega
  have fit : k + g + k ≤ n + 1 := by omega
  have fit' : k + g ≤ n := by omega
  have qr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have kr : (0:ℝ) < k := by exact_mod_cast k1
  have nr : (n:ℝ) = (q:ℝ) ^ 4 * k := by rw [hn]; push_cast; ring
  have n0 : (0:ℝ) < n := by rw [nr]; positivity
  have gr : (g:ℝ) = (q:ℝ) ^ 4 * k - 2 * k + 1 := by have : (g:ℝ) + 2 * k = n + 1 := by exact_mod_cast hg
                                                    linarith
  have g0 : (0:ℝ) < g := by exact_mod_cast g1
  have hT : (0:ℝ) < (q:ℝ) ^ 11 / 2 := by positivity
  have T2 : 2 * ((q:ℝ) ^ 11 / 2) = (q:ℝ) ^ 11 := by ring
  let A := endScore (T := (q:ℝ) ^ 11 / 2) hT k1 fit'
  let B : Model (Fin g) (Fin (n + 1)) := startScore fit'
  have rate : ∀ i, 0 < ∑ s, B.pos i s ∧ ∑ s, B.pos i s < 1 := fun i => by
    rw [startScore_rate]
    have : k + (i:ℕ) < n := by omega
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < k + (i:ℕ))) n0, (div_lt_one n0).2 (by exact_mod_cast this)⟩
  have prev : ∀ v, IsBlend v → 0 < B.prev v ∧ B.prev v < 1 := fun v hv => by
    obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
      by_contra h
      push Not at h
      have := sum_nonpos fun i (_ : i ∈ univ) => h i
      rw [hv.2] at this; linarith
    constructor
    · exact sum_pos' (fun j _ => mul_nonneg (hv.1 j) (rate j).1.le) ⟨i, mem_univ _, mul_pos hi (rate i).1⟩
    · calc B.prev v < ∑ j, v j * 1 := sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (rate j).2.le (hv.1 j)) ⟨i, mem_univ _, mul_lt_mul_of_pos_left (rate i).2 hi⟩
        _ = 1 := by simp only [mul_one, hv.2]
  let w : Fin g → ℝ := fun _ => 1 / (g:ℝ)
  have hw : IsBlend w := ⟨fun _ => by positivity, by simp [w, g0.ne']⟩
  have half : B.prev w = 1 / 2 := by
    show ∑ i, 1 / (g:ℝ) * ∑ s, B.pos i s = _
    simp only [B, startScore_rate]
    rw [← mul_sum, ← sum_div, Fin.sum_univ_eq_sum_range (fun i => ((k + i : ℕ):ℝ)) g]
    have s1 : ∀ m : ℕ, ∑ i ∈ range m, ((k + i : ℕ):ℝ) = m * (2 * k + m - 1) / 2 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
    have e : (2 * (k:ℝ) + g - 1) = n := by have : (g:ℝ) + 2 * k = n + 1 := by exact_mod_cast hg
                                           linarith
    rw [s1, e]; field_simp
  refine ⟨g, n, A, B, fun i => by rw [endScore_rate, startScore_rate], rate, w, hw, half, fun v hv hs => ?_⟩
  obtain ⟨p0, p1⟩ := prev v hv
  have Wv := walk_win hT k1 fit' g1 hv p0 p1
  have Ww := walk_win hT k1 fit' g1 hw (prev w hw).1 (prev w hw).2
  have hdiv : q * (k / q) ≤ k := Nat.mul_div_le k q
  have hmod : k < q * (k / q + 1) := Nat.lt_mul_div_succ k (by omega)
  have low := loss_few hT k1 fit g1 hv (m₀ := q ^ 5) (r := k / q) (by positivity) (by
      rw [hn, show q ^ 5 * (k / q + 1) = q ^ 4 * (q * (k / q + 1)) by ring]; exact Nat.mul_le_mul_left _ hmod.le)
    (η := 1 / q) (by positivity) (by rw [div_le_one (by linarith)]; linarith) (by push_cast; field_simp) (K := k * (1 + 2 / q)) (by
      have a : ((supp v).card : ℝ) ≤ k := by exact_mod_cast hs
      have b : ((k / q : ℕ):ℝ) ≤ k / q := Nat.cast_div_le
      have c : 1 ≤ (k:ℝ) / q := by rw [one_le_div (by linarith)]; exact_mod_cast qk
      have : (k:ℝ) * (1 + 2 / q) = k + k / q + k / q := by ring
      rw [this]; linarith)
  have up := loss_equal hT k1 fit' g1
  have num := sixth_numbers (q := q) (k := k) (g := g) qr (by exact_mod_cast hk) gr
  rw [T2] at low up
  rw [nr] at low
  have L0 : 0 ≤ loss ((q:ℝ) ^ 11 / 2) n k v := by
    rw [loss, (blend_stops hT k1 fit' v).energy]
    exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  have P := mul_pos p0 (sub_pos.2 p1)
  have quarter : B.prev v * (1 - B.prev v) ≤ 1 / 4 := by nlinarith [sq_nonneg (B.prev v - 1 / 2)]
  have few : 2 / n * loss ((q:ℝ) ^ 11 / 2) n k v ≤ loss ((q:ℝ) ^ 11 / 2) n k v / (2 * n * (B.prev v * (1 - B.prev v))) := by
    rw [le_div_iff₀ (by positivity)]
    have : 2 / (n:ℝ) * loss ((q:ℝ) ^ 11 / 2) n k v * (2 * n * (B.prev v * (1 - B.prev v))) = loss ((q:ℝ) ^ 11 / 2) n k v * (4 * (B.prev v * (1 - B.prev v))) := by field_simp; ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left (by linarith) L0).trans (mul_one _).le
  have all : loss ((q:ℝ) ^ 11 / 2) n k w / (2 * n * (B.prev w * (1 - B.prev w))) = 2 / n * loss ((q:ℝ) ^ 11 / 2) n k w := by rw [half]; field_simp; ring
  have join := mul_le_mul_of_nonneg_left (sub_le_sub low up) (by positivity : 0 ≤ 2 / (n:ℝ))
  rw [nr] at join
  rw [show B.auroc v - A.auroc v = _ from Wv, show B.auroc w - A.auroc w = _ from Ww, all]
  rw [nr] at few ⊢
  linarith

/-- **`lim inf k² S_k ≥ 1 / 6`**: for every `ε > 0` and all large `k` some problem has a loss of at least `(1 - ε) / (6 k²)`. -/
theorem sixth_limit {ε : ℝ} (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ (g n : ℕ) (A B : Model (Fin g) (Fin (n + 1))), (∀ i, ∑ s, A.pos i s = ∑ s, B.pos i s) ∧ (∀ i, 0 < ∑ s, B.pos i s ∧ ∑ s, B.pos i s < 1) ∧
      ∃ w, IsBlend w ∧ B.prev w = 1 / 2 ∧ ∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v - A.auroc v + (1 - ε) / (6 * (k:ℝ) ^ 2) ≤ B.auroc w - A.auroc w := by
  obtain ⟨q, hq⟩ := exists_nat_ge (max 2 (78 / ε))
  have q2 : (2:ℝ) ≤ q := (le_max_left _ _).trans hq
  have qe : 78 / (q:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]; have := (le_max_right _ _).trans hq
    rw [div_le_iff₀ hε] at this; linarith
  refine ⟨q ^ 8, fun k hk => ?_⟩
  obtain ⟨g, n, A, B, h1, h2, w, hw, half, h⟩ := sixth_lower (by exact_mod_cast q2) hk
  refine ⟨g, n, A, B, h1, h2, w, hw, half, fun v hv hs => le_trans ?_ (h v hv hs)⟩
  have : (1 - ε) / (6 * (k:ℝ) ^ 2) ≤ (1 - 78 / (q:ℝ)) / (6 * (k:ℝ) ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

end BlendAudit
