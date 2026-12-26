import BlendAudit.SquareLaw

/-!
# A reversal that no sparse audit can see

Two calibrated scores on `2k` groups. On every blend `w`

  AUROC(B) - AUROC(A) = (1/k - ∑ w_i²) / (256 k).

So `B` wins exactly when the effective number of groups `1 / ∑ w_i²` exceeds `k`.
No blend of at most `k` groups shows a win, and the uniform blend shows a win of `1 / (512 k²)`.
-/

open Finset

namespace BlendAudit

variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- Mean absolute difference of the scores of two people drawn from a blend. -/
def Model.gini (M : Model ι S) (w : ι → ℝ) : ℝ :=
  ∑ s, ∑ t, |M.x s - M.x t| * M.βw w s * M.βw w t

/-- Under calibration the AUROC of a blend is its Gini mean difference, up to scale. -/
theorem Model.auroc_gini (M : Model ι S) {w : ι → ℝ} (hw : IsBlend w)
    (h0 : 0 < M.prev w) (h1 : M.prev w < 1) :
    M.auroc w = 1 / 2 + M.gini w / (4 * (M.prev w * (1 - M.prev w))) := by
  set b := M.βw w with hb
  have hpos : ∀ s, ∑ g, w g * M.pos g s = M.x s * b s := fun s => by
    simp only [hb, Model.βw, mul_sum]
    exact sum_congr rfl fun g _ => by rw [M.calibrated g s, Model.β]; ring
  have hneg : ∀ s, ∑ g, w g * M.neg g s = (1 - M.x s) * b s := fun s => by
    have : ∑ g, w g * M.neg g s = b s - ∑ g, w g * M.pos g s := by
      simp only [hb, Model.βw, Model.β, ← sum_sub_distrib]
      exact sum_congr rfl fun g _ => by ring
    rw [this, hpos]; ring
  have hsum : ∑ s, b s = 1 := M.sum_βw hw
  have hp : M.prev w = ∑ s, M.x s * b s := by
    simp only [Model.prev, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => by rw [← hpos s]
  have hq : ∑ t, (1 - M.x t) * b t = 1 - M.prev w := by
    simp only [sub_mul, one_mul, sum_sub_distrib, hsum, ← hp]
  let φ : ℝ → ℝ := fun u => if 0 < u then 1 else if u < 0 then -1 else 0
  have hφ : ∀ u, φ (-u) = -φ u := fun u => by
    simp only [φ]
    rcases lt_trichotomy u 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  have hcr : ∀ c d : ℝ, credit c d = 1 / 2 + φ (c - d) / 2 := fun c d => by
    simp only [credit, φ, sub_pos, sub_neg]
    rcases lt_trichotomy c d with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]; norm_num
    · simp [h]
    · simp [h]; norm_num
  have habs : ∀ u, u * φ u = |u| := fun u => by
    simp only [φ]
    rcases lt_trichotomy u 0 with h | h | h
    · simp [h, not_lt.mpr h.le, abs_of_neg h]
    · simp [h]
    · simp [h, abs_of_pos h]
  have hid := calibration_identity M.x M.x b φ hφ
  simp only [sub_self, zero_mul, sum_const_zero, add_zero, habs] at hid
  have hnum : ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t) =
      M.prev w * (1 - M.prev w) / 2 + M.gini w / 4 := by
    have e2 : ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t) =
        (∑ s, ∑ t, (M.x s * b s) * ((1 - M.x t) * b t)) / 2 +
          (∑ s, ∑ t, (M.x s * b s) * ((1 - M.x t) * b t) * φ (M.x s - M.x t)) / 2 := by
      simp only [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hpos, hneg, hcr]; ring
    rw [e2, hid, ← sum_mul_sum, hq, ← hp, Model.gini]
    ring
  have hne : M.prev w * (1 - M.prev w) ≠ 0 := (mul_pos h0 (by linarith)).ne'
  rw [Model.auroc, hnum]
  field_simp

/-- A calibrated model from score values and masses. -/
def calibratedModel (x : S → ℝ) (m : ι → S → ℝ) (h0 : ∀ s, 0 ≤ x s) (h1 : ∀ s, x s ≤ 1)
    (hm : ∀ g s, 0 ≤ m g s) (hs : ∀ g, ∑ s, m g s = 1) : Model ι S where
  x := x
  pos g s := x s * m g s
  neg g s := (1 - x s) * m g s
  x_nonneg := h0
  x_le_one := h1
  pos_nonneg g s := mul_nonneg (h0 s) (hm g s)
  neg_nonneg g s := mul_nonneg (by linarith [h1 s]) (hm g s)
  mass g := (sum_congr rfl fun s _ => by ring).trans (hs g)
  calibrated g s := by ring

/-- Signs. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

section family

variable (k : ℕ)

/-- Half the spacing of the low scores. -/
noncomputable def aa : ℝ := 1 / (16 * k)

/-- Low scores. -/
noncomputable def lo (i : Fin (2 * k)) : ℝ := (2 * (i.val : ℝ) + 1) * aa k

/-- Scores of `A`: low scores split in two, high scores, and one half. -/
noncomputable def xA : (Fin (2 * k) × Bool) ⊕ (Fin (2 * k) ⊕ Unit) → ℝ
  | .inl (i, b) => lo k i + sg b * aa k
  | .inr (.inl i) => 1 - lo k i
  | .inr (.inr _) => 1 / 2

/-- Scores of `B`: low scores, high scores, and one half split in two. -/
noncomputable def xB : Fin (2 * k) ⊕ (Fin (2 * k) ⊕ Bool) → ℝ
  | .inl i => lo k i
  | .inr (.inl i) => 1 - lo k i
  | .inr (.inr b) => 1 / 2 + sg b * (aa k / (4 * k))

noncomputable def mA (g : Fin (2 * k)) : (Fin (2 * k) × Bool) ⊕ (Fin (2 * k) ⊕ Unit) → ℝ
  | .inl (i, _) => if g = i then 1 / 8 else 0
  | .inr (.inl i) => if g = i then 1 / 4 else 0
  | .inr (.inr _) => 1 / 2

noncomputable def mB (g : Fin (2 * k)) : Fin (2 * k) ⊕ (Fin (2 * k) ⊕ Bool) → ℝ
  | .inl i => if g = i then 1 / 4 else 0
  | .inr (.inl i) => if g = i then 1 / 4 else 0
  | .inr (.inr _) => 1 / 4

variable {k}

lemma aa_pos (hk : 1 ≤ k) : 0 < aa k := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  unfold aa; positivity

lemma aa_le (hk : 1 ≤ k) : aa k ≤ 1 / 16 := by
  have : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold aa
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma lo_ge (hk : 1 ≤ k) (i : Fin (2 * k)) : aa k ≤ lo k i := by
  have h := aa_pos hk
  have : (0:ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  unfold lo; nlinarith

lemma lo_le (hk : 1 ≤ k) (i : Fin (2 * k)) : lo k i + aa k ≤ 1 / 4 := by
  have h := aa_pos hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (i.val : ℝ) + 1 ≤ 2 * k := by exact_mod_cast i.isLt
  have h2 : 4 * (k:ℝ) * aa k = 1 / 4 := by unfold aa; field_simp; norm_num
  unfold lo; nlinarith

lemma small_shift (hk : 1 ≤ k) : 0 ≤ aa k / (4 * k) ∧ aa k / (4 * k) ≤ 1 / 16 := by
  have h := aa_pos hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by positivity, (div_le_self h.le (by linarith)).trans (aa_le hk)⟩

lemma sg_abs (b : Bool) : -1 ≤ sg b ∧ sg b ≤ 1 := by cases b <;> norm_num [sg]

/-- The model whose low scores are spread out. -/
noncomputable def famA (hk : 1 ≤ k) : Model (Fin (2 * k)) ((Fin (2 * k) × Bool) ⊕ (Fin (2 * k) ⊕ Unit)) :=
  calibratedModel (xA k) (mA k)
    (by
      have h := aa_pos hk
      rintro (⟨i, b⟩ | i | u) <;> simp only [xA]
      · have := lo_ge hk i; have := sg_abs b; nlinarith
      · have := lo_le hk i; linarith
      · norm_num)
    (by
      have h := aa_pos hk
      rintro (⟨i, b⟩ | i | u) <;> simp only [xA]
      · have := lo_le hk i; have := sg_abs b; nlinarith
      · have := lo_ge hk i; linarith
      · norm_num)
    (by rintro g (⟨i, b⟩ | i | u) <;> simp only [mA] <;> (try split_ifs) <;> norm_num)
    (by
      intro g
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, mA, sum_add_distrib]
      norm_num)

/-- The model whose middle score is spread out. -/
noncomputable def famB (hk : 1 ≤ k) : Model (Fin (2 * k)) (Fin (2 * k) ⊕ (Fin (2 * k) ⊕ Bool)) :=
  calibratedModel (xB k) (mB k)
    (by
      have h := aa_pos hk
      have hs := small_shift hk
      rintro (i | i | b) <;> simp only [xB]
      · have := lo_ge hk i; linarith
      · have := lo_le hk i; linarith
      · have := sg_abs b; nlinarith)
    (by
      have h := aa_pos hk
      have hs := small_shift hk
      rintro (i | i | b) <;> simp only [xB]
      · have := lo_le hk i; linarith
      · have := lo_ge hk i; linarith
      · have := sg_abs b; nlinarith)
    (by rintro g (i | i | b) <;> simp only [mB] <;> (try split_ifs) <;> norm_num)
    (by
      intro g
      simp [Fintype.sum_sum_type, mB]
      norm_num)

lemma famA_βw (hk : 1 ≤ k) (w : Fin (2 * k) → ℝ) (hw : ∑ i, w i = 1) (s) :
    (famA hk).βw w s = match s with
      | .inl (i, _) => w i / 8
      | .inr (.inl i) => w i / 4
      | .inr (.inr _) => 1 / 2 := by
  have : ∀ g, (famA hk).β g s = mA k g s := fun g => by
    simp only [Model.β, famA, calibratedModel]; ring
  simp only [Model.βw, this]
  rcases s with ⟨i, b⟩ | i | u
  · simp [mA]; ring
  · simp [mA]; ring
  · simp only [mA, ← sum_mul, hw]; norm_num

lemma famB_βw (hk : 1 ≤ k) (w : Fin (2 * k) → ℝ) (hw : ∑ i, w i = 1) (s) :
    (famB hk).βw w s = match s with
      | .inl i => w i / 4
      | .inr (.inl i) => w i / 4
      | .inr (.inr _) => 1 / 4 := by
  have : ∀ g, (famB hk).β g s = mB k g s := fun g => by
    simp only [Model.β, famB, calibratedModel]; ring
  simp only [Model.βw, this]
  rcases s with i | i | u
  · simp [mB]; ring
  · simp [mB]; ring
  · simp only [mB, ← sum_mul, hw]; norm_num

/-- Splitting two low scores changes their distance only if they are equal. -/
lemma low_low (hk : 1 ≤ k) (i j : Fin (2 * k)) :
    ∑ b, ∑ b', |lo k i + sg b * aa k - (lo k j + sg b' * aa k)| =
      4 * |lo k i - lo k j| + if i = j then 4 * aa k else 0 := by
  have ha := aa_pos hk
  by_cases h : i = j
  · subst h
    have e1 : lo k i + 1 * aa k - (lo k i + -1 * aa k) = 2 * aa k := by ring
    have e2 : lo k i + -1 * aa k - (lo k i + 1 * aa k) = -(2 * aa k) := by ring
    simp only [Fintype.sum_bool, sg, if_true, sub_self, abs_zero, e1, e2, abs_neg,
      abs_of_pos (show 0 < 2 * aa k by linarith), Bool.false_eq_true, if_false]
    ring
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false, h, add_zero]
    rcases lt_or_gt_of_ne hv with hlt | hlt
    · have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      have h2 : lo k i + 2 * aa k ≤ lo k j := by unfold lo; nlinarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have h1 : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      have h2 : lo k j + 2 * aa k ≤ lo k i := by unfold lo; nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring

/-- The part of the Gini mean difference that both models share. -/
noncomputable def common (k : ℕ) (w : Fin (2 * k) → ℝ) : ℝ :=
  ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 8 + ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 8
    + ∑ i, (1 / 2 - lo k i) * w i / 2

lemma swap_abs (a b : ℝ) : |1 - a - (1 - b)| = |a - b| := by
  rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]

lemma giniA (hk : 1 ≤ k) (w : Fin (2 * k) → ℝ) (hw : ∑ i, w i = 1) :
    (famA hk).gini w = common k w + aa k / 16 * ∑ i, w i ^ 2 := by
  have ha := aa_pos hk
  have hlo := lo_le hk
  have hge := lo_ge hk
  have hx : (famA hk).x = xA k := rfl
  simp only [Model.gini, famA_βw hk w hw, hx, Fintype.sum_sum_type, Fintype.sum_prod_type, xA,
    Finset.univ_unique, sum_singleton]
  have b1 : ∑ i, ∑ b, ∑ j, ∑ b', |lo k i + sg b * aa k - (lo k j + sg b' * aa k)| * (w i / 8) * (w j / 8)
      = ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 16 + aa k / 16 * ∑ i, w i ^ 2 := by
    have : ∀ i, ∑ b, ∑ j, ∑ b', |lo k i + sg b * aa k - (lo k j + sg b' * aa k)| * (w i / 8) * (w j / 8)
        = ∑ j, |lo k i - lo k j| * w i * w j / 16 + aa k / 16 * w i ^ 2 := by
      intro i
      rw [sum_comm]
      have e : ∀ j, ∑ b, ∑ b', |lo k i + sg b * aa k - (lo k j + sg b' * aa k)| * (w i / 8) * (w j / 8)
          = |lo k i - lo k j| * w i * w j / 16 + if i = j then aa k / 16 * w i * w j else 0 := by
        intro j
        simp only [← sum_mul]
        rw [low_low hk i j]
        split_ifs <;> ring
      simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
      ring
    simp only [this, sum_add_distrib, ← mul_sum]
  have b2 : ∀ i j (b : Bool), |lo k i + sg b * aa k - (1 - lo k j)| = 1 - lo k i - lo k j - sg b * aa k := by
    intro i j b
    have := hlo i; have := hlo j; have := sg_abs b
    rw [abs_of_nonpos (by nlinarith)]; ring
  have b2' : ∀ i j (b : Bool), |1 - lo k j - (lo k i + sg b * aa k)| = 1 - lo k i - lo k j - sg b * aa k := by
    intro i j b; rw [abs_sub_comm, b2]
  have b3 : ∀ i (b : Bool), |lo k i + sg b * aa k - 1 / 2| = 1 / 2 - lo k i - sg b * aa k := by
    intro i b
    have := hlo i; have := sg_abs b
    rw [abs_of_nonpos (by nlinarith)]; ring
  have b3' : ∀ i (b : Bool), |1 / 2 - (lo k i + sg b * aa k)| = 1 / 2 - lo k i - sg b * aa k := by
    intro i b; rw [abs_sub_comm, b3]
  have b4 : ∀ i, |1 - lo k i - 1 / 2| = 1 / 2 - lo k i := by
    intro i; have := hlo i; rw [abs_of_nonneg (by linarith)]; ring
  have b4' : ∀ i, |1 / 2 - (1 - lo k i)| = 1 / 2 - lo k i := by
    intro i; rw [abs_sub_comm, b4]
  simp only [sum_add_distrib]
  rw [b1]
  have t2 := fun i j => b2 i j true
  have f2 := fun i j => b2 i j false
  have t2' := fun i j => b2' i j true
  have f2' := fun i j => b2' i j false
  have t3 := fun i => b3 i true
  have f3 := fun i => b3 i false
  have t3' := fun i => b3' i true
  have f3' := fun i => b3' i false
  simp only [Fintype.sum_bool, t2, f2, t2', f2', t3, f3, t3', f3', b4, b4', swap_abs, sub_self,
    abs_zero, zero_mul, add_zero, sum_add_distrib]
  simp only [sg, if_true, Bool.false_eq_true, if_false, common]
  have c1 : ∑ i, ∑ j, (1 - lo k j - lo k i - 1 * aa k) * (w i / 4) * (w j / 8)
      + ∑ i, ∑ j, (1 - lo k j - lo k i - -1 * aa k) * (w i / 4) * (w j / 8)
      = ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 16 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have c2 : ∑ i, ∑ j, (1 - lo k i - lo k j - 1 * aa k) * (w i / 8) * (w j / 4)
      + ∑ i, ∑ j, (1 - lo k i - lo k j - -1 * aa k) * (w i / 8) * (w j / 4)
      = ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 16 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have d1 : ∑ i, ∑ j, |lo k i - lo k j| * (w i / 4) * (w j / 4)
      = ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 16 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have d2 : ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 8
      = 2 * ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 16 := by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have d3 : ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 8
      = 2 * ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 16 := by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e1 : ∑ i, (1 / 2 - lo k i - 1 * aa k) * (w i / 8) * (1 / 2)
      + ∑ i, (1 / 2 - lo k i - -1 * aa k) * (w i / 8) * (1 / 2) = ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (1 / 2 - lo k i - 1 * aa k) * (1 / 2) * (w i / 8)
      + ∑ i, (1 / 2 - lo k i - -1 * aa k) * (1 / 2) * (w i / 8) = ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, (1 / 2 - lo k i) * (w i / 4) * (1 / 2) = ∑ i, (1 / 2 - lo k i) * w i / 8 :=
    sum_congr rfl fun i _ => by ring
  have e4 : ∑ i, (1 / 2 - lo k i) * (1 / 2) * (w i / 4) = ∑ i, (1 / 2 - lo k i) * w i / 8 :=
    sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, (1 / 2 - lo k i) * w i / 2 = 4 * ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [d2, d3, e5]
  linarith [c1, c2, d1, e1, e2, e3, e4]

lemma giniB (hk : 1 ≤ k) (w : Fin (2 * k) → ℝ) (hw : ∑ i, w i = 1) :
    (famB hk).gini w = common k w + aa k / (16 * k) := by
  have ha := aa_pos hk
  have hs := small_shift hk
  have hlo := lo_le hk
  have hx : (famB hk).x = xB k := rfl
  simp only [Model.gini, famB_βw hk w hw, hx, Fintype.sum_sum_type, xB]
  set s := aa k / (4 * k) with hsdef
  have b2 : ∀ i j, |lo k i - (1 - lo k j)| = 1 - lo k i - lo k j := by
    intro i j; have := hlo i; have := hlo j
    rw [abs_of_nonpos (by linarith)]; ring
  have b2' : ∀ i j, |1 - lo k j - lo k i| = 1 - lo k i - lo k j := by
    intro i j; rw [abs_sub_comm, b2]
  have b3 : ∀ i (b : Bool), |lo k i - (1 / 2 + sg b * s)| = 1 / 2 - lo k i + sg b * s := by
    intro i b; have := hlo i; have := sg_abs b
    rw [abs_of_nonpos (by nlinarith)]; ring
  have b3' : ∀ i (b : Bool), |1 / 2 + sg b * s - lo k i| = 1 / 2 - lo k i + sg b * s := by
    intro i b; rw [abs_sub_comm, b3]
  have b4 : ∀ i (b : Bool), |1 - lo k i - (1 / 2 + sg b * s)| = 1 / 2 - lo k i - sg b * s := by
    intro i b; have := hlo i; have := sg_abs b
    rw [abs_of_nonneg (by nlinarith)]; ring
  have b4' : ∀ i (b : Bool), |1 / 2 + sg b * s - (1 - lo k i)| = 1 / 2 - lo k i - sg b * s := by
    intro i b; rw [abs_sub_comm, b4]
  have b5 : ∑ b, ∑ b', |1 / 2 + sg b * s - (1 / 2 + sg b' * s)| * (1 / 4) * (1 / 4) = aa k / (16 * k) := by
    have e1 : (1:ℝ) / 2 + 1 * s - (1 / 2 + -1 * s) = 2 * s := by ring
    have e2 : (1:ℝ) / 2 + -1 * s - (1 / 2 + 1 * s) = -(2 * s) := by ring
    simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false, sub_self, abs_zero, e1, e2,
      abs_neg, abs_of_nonneg (show 0 ≤ 2 * s by linarith [hs.1])]
    rw [hsdef]
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    field_simp; ring
  simp only [sum_add_distrib]
  rw [b5]
  have t3 := fun i => b3 i true
  have f3 := fun i => b3 i false
  have t3' := fun i => b3' i true
  have f3' := fun i => b3' i false
  have t4 := fun i => b4 i true
  have f4 := fun i => b4 i false
  have t4' := fun i => b4' i true
  have f4' := fun i => b4' i false
  simp only [Fintype.sum_bool, b2, b2', t3, f3, t3', f3', t4, f4, t4', f4', swap_abs, sum_add_distrib]
  simp only [sg, if_true, Bool.false_eq_true, if_false, common]
  have d1 : ∑ i, ∑ j, |lo k i - lo k j| * (w i / 4) * (w j / 4)
      = ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 16 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have d2 : ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 8
      = 2 * ∑ i, ∑ j, |lo k i - lo k j| * w i * w j / 16 := by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have d3 : ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 8
      = 2 * ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 16 := by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have c1 : ∑ i, ∑ j, (1 - lo k j - lo k i) * (w i / 4) * (w j / 4)
      = ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 16 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have c2 : ∑ i, ∑ j, (1 - lo k i - lo k j) * (w i / 4) * (w j / 4)
      = ∑ i, ∑ j, (1 - lo k i - lo k j) * w i * w j / 16 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e1 : ∑ i, (1 / 2 - lo k i + 1 * s) * (w i / 4) * (1 / 4)
      + ∑ i, (1 / 2 - lo k i + -1 * s) * (w i / 4) * (1 / 4) = ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (1 / 2 - lo k i + 1 * s) * (1 / 4) * (w i / 4)
      + ∑ i, (1 / 2 - lo k i + -1 * s) * (1 / 4) * (w i / 4) = ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, (1 / 2 - lo k i - 1 * s) * (w i / 4) * (1 / 4)
      + ∑ i, (1 / 2 - lo k i - -1 * s) * (w i / 4) * (1 / 4) = ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e4 : ∑ i, (1 / 2 - lo k i - 1 * s) * (1 / 4) * (w i / 4)
      + ∑ i, (1 / 2 - lo k i - -1 * s) * (1 / 4) * (w i / 4) = ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, (1 / 2 - lo k i) * w i / 2 = 4 * ∑ i, (1 / 2 - lo k i) * w i / 8 := by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [d2, d3, e5]
  linarith [c1, c2, d1, e1, e2, e3, e4]

lemma famA_group (hk : 1 ≤ k) (g : Fin (2 * k)) : ∑ s, (famA hk).pos g s = 1 / 2 := by
  simp only [famA, calibratedModel, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, xA, mA,
    sg, if_true, Bool.false_eq_true, if_false, mul_ite, mul_zero, sum_ite_eq, mem_univ, sum_add_distrib,
    Finset.univ_unique, sum_singleton]
  ring

lemma famB_group (hk : 1 ≤ k) (g : Fin (2 * k)) : ∑ s, (famB hk).pos g s = 1 / 2 := by
  simp only [famB, calibratedModel, Fintype.sum_sum_type, Fintype.sum_bool, xB, mB,
    sg, if_true, Bool.false_eq_true, if_false, mul_ite, mul_zero, sum_ite_eq, mem_univ]
  ring

/-- **The difference on every blend.** -/
theorem family_difference (hk : 1 ≤ k) (w : Fin (2 * k) → ℝ) (hw : IsBlend w) :
    (famB hk).auroc w - (famA hk).auroc w = (1 / k - ∑ i, w i ^ 2) / (256 * k) := by
  have hA : (famA hk).prev w = 1 / 2 := by
    simp only [Model.prev, famA_group, ← sum_mul, hw.2, one_mul]
  have hB : (famB hk).prev w = 1 / 2 := by
    simp only [Model.prev, famB_group, ← sum_mul, hw.2, one_mul]
  rw [(famB hk).auroc_gini hw (by rw [hB]; norm_num) (by rw [hB]; norm_num),
    (famA hk).auroc_gini hw (by rw [hA]; norm_num) (by rw [hA]; norm_num), hA, hB,
    giniA hk w hw.2, giniB hk w hw.2]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold aa
  field_simp
  ring

lemma one_le_card_mul_sq (w : ι → ℝ) (hw : IsBlend w) : 1 ≤ ((supp w).card : ℝ) * ∑ i, w i ^ 2 := by
  classical
  have h1 : ∑ i ∈ supp w, w i = 1 := by
    rw [← hw.2]
    exact sum_subset (subset_univ _) fun i _ hi => by simpa [supp] using hi
  have h2 := sq_sum_le_card_mul_sum_sq (s := supp w) (f := w)
  rw [h1, one_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- **An invisible reversal.** For every `k ≥ 1` there are two scores on `2k` groups, calibrated in every
group and with outcome rate one half everywhere, such that `B` never beats `A` in AUROC on a blend of at
most `k` groups, and beats it by `1 / (512 k²)` on some blend. -/
theorem invisible_reversal (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A : Model (Fin (2 * k)) ((Fin (2 * k) × Bool) ⊕ (Fin (2 * k) ⊕ Unit)))
      (B : Model (Fin (2 * k)) (Fin (2 * k) ⊕ (Fin (2 * k) ⊕ Bool))),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ B.auroc w - A.auroc w = 1 / (512 * (k : ℝ) ^ 2) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨famA hk, famB hk, famA_group hk, famB_group hk, fun v hv hc => ?_,
    fun _ => 1 / (2 * k), ⟨fun _ => by positivity, ?_⟩, ?_⟩
  · have h1 := one_le_card_mul_sq v hv
    have h2 : ((supp v).card : ℝ) ≤ k := by exact_mod_cast hc
    have h3 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h4 : 1 ≤ (k : ℝ) * ∑ i, v i ^ 2 := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    have h5 : 1 / (k : ℝ) ≤ ∑ i, v i ^ 2 := by rw [div_le_iff₀ hk']; linarith
    have := family_difference hk v hv
    have h6 : (1 / (k : ℝ) - ∑ i, v i ^ 2) / (256 * k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · simp; field_simp
  · have hb : IsBlend (fun _ : Fin (2 * k) => 1 / (2 * (k : ℝ))) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    rw [family_difference hk _ hb]
    simp
    field_simp
    norm_num

end family

end BlendAudit
