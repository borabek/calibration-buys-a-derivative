import BlendAudit.Reversal

/-!
# The AUROC with a calibration error

The scores need not be calibrated. The calibration error of a group is the mean distance between
the score and the outcome rate among people of the group with that score. For errors at most `ε`
and outcome rate `p`, blends of `4 m - 2` groups lose at most
`1 / (8 p (1 - p) m²) + 2 ε / (p (1 - p) m)`, and for any scores at all at most `2 / m`.
An exact family shows that the order `1/k² + min (1, ε/p) / k` is right.
-/

open Finset MeasureTheory

namespace BlendAudit

section weights
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- Weights of a blend. -/
def mix (f : ι → S → ℝ) (w : ι → ℝ) (s : S) : ℝ := ∑ g, w g * f g s

/-- Weight at values up to `t`, and below `t`. -/
noncomputable def upto (x b : S → ℝ) (t : ℝ) : ℝ := ∑ s, b s * step (x s) t
noncomputable def lower (x b : S → ℝ) (t : ℝ) : ℝ := ∑ s, b s * (if x s < t then 1 else 0)

/-- Credit of the value `t` against the weights `b`. -/
noncomputable def beats (x b : S → ℝ) (t : ℝ) : ℝ := ∑ s, b s * credit t (x s)

lemma beats_eq (x b : S → ℝ) (t : ℝ) : beats x b t = (upto x b t + lower x b t) / 2 := by
  rw [beats, upto, lower, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [credit, step]
  rcases lt_trichotomy (x s) t with h | h | h
  · simp [h, h.le]
  · simp [h]; ring
  · simp [not_lt.mpr h.le, not_le.mpr h, h.ne]

lemma sum_mix (f : ι → S → ℝ) (c : S → ℝ) (w : ι → ℝ) :
    ∑ s, mix f w s * c s = ∑ g, w g * ∑ s, f g s * c s := by
  simp only [mix, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun s _ => by ring

lemma upto_mix (x : S → ℝ) (f : ι → S → ℝ) (w : ι → ℝ) (t : ℝ) :
    upto x (mix f w) t = ∑ g, w g * upto x (f g) t := sum_mix f _ w
lemma lower_mix (x : S → ℝ) (f : ι → S → ℝ) (w : ι → ℝ) (t : ℝ) :
    lower x (mix f w) t = ∑ g, w g * lower x (f g) t := sum_mix f _ w

lemma mix_nonneg {f : ι → S → ℝ} (hf : ∀ g s, 0 ≤ f g s) {w : ι → ℝ} (hw : ∀ g, 0 ≤ w g) (s) :
    0 ≤ mix f w s := sum_nonneg fun g _ => mul_nonneg (hw g) (hf g s)

variable {x b : S → ℝ}

lemma nice_upto (x b : S → ℝ) : Nice (upto x b) :=
  Nice.sum _ fun _ _ => (Nice.const _).mul (Nice.step _)

lemma weight_mono (hb : ∀ s, 0 ≤ b s) {f h : S → ℝ} (hfh : ∀ s, f s ≤ h s) :
    ∑ s, b s * f s ≤ ∑ s, b s * h s :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hfh s) (hb s)

lemma upto_nonneg (hb : ∀ s, 0 ≤ b s) (t : ℝ) : 0 ≤ upto x b t :=
  sum_nonneg fun s _ => mul_nonneg (hb s) (by unfold step; split_ifs <;> norm_num)
lemma lower_nonneg (hb : ∀ s, 0 ≤ b s) (t : ℝ) : 0 ≤ lower x b t :=
  sum_nonneg fun s _ => mul_nonneg (hb s) (by split_ifs <;> norm_num)

lemma upto_le (hb : ∀ s, 0 ≤ b s) (t : ℝ) : upto x b t ≤ ∑ s, b s := by
  have := weight_mono hb (f := fun s => step (x s) t) (h := fun _ => 1)
    fun s => by unfold step; split_ifs <;> norm_num
  simpa [upto] using this

lemma lower_le_upto (hb : ∀ s, 0 ≤ b s) (t : ℝ) : lower x b t ≤ upto x b t :=
  weight_mono hb fun s => by
    unfold step
    by_cases h : x s < t
    · simp [h, h.le]
    · rw [ite_eq_right h]; split_ifs <;> norm_num

lemma upto_mono (hb : ∀ s, 0 ≤ b s) {t t' : ℝ} (h : t ≤ t') : upto x b t ≤ upto x b t' :=
  weight_mono hb fun s => by
    unfold step
    by_cases h1 : x s ≤ t
    · simp [h1, h1.trans h]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num

lemma lower_mono (hb : ∀ s, 0 ≤ b s) {t t' : ℝ} (h : t ≤ t') : lower x b t ≤ lower x b t' :=
  weight_mono hb fun s => by
    by_cases h1 : x s < t
    · simp [h1, h1.trans_le h]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num

lemma upto_le_lower (hb : ∀ s, 0 ≤ b s) {t t' : ℝ} (h : t < t') : upto x b t ≤ lower x b t' :=
  weight_mono hb fun s => by
    unfold step
    by_cases h1 : x s ≤ t
    · simp [h1, h1.trans_lt h]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- Quantiles. -/
lemma exists_cut [Nonempty S] (hb : ∀ s, 0 ≤ b s) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ ∑ s, b s) :
    ∃ τ, q ≤ upto x b τ ∧ lower x b τ ≤ q := by
  classical
  obtain ⟨s1, _, hs1⟩ := exists_max_image (univ : Finset S) x univ_nonempty
  have hs1' : q ≤ upto x b (x s1) := h1.trans (le_of_eq
    (sum_congr rfl fun s _ => by simp [step, hs1 s (mem_univ s)]))
  obtain ⟨s, hs, hmin⟩ := exists_min_image (univ.filter fun s => q ≤ upto x b (x s)) x
    ⟨s1, by simp [hs1']⟩
  refine ⟨x s, by simpa using hs, ?_⟩
  by_cases hE : (univ.filter fun r => x r < x s).Nonempty
  · obtain ⟨r, hr, hmax⟩ := exists_max_image _ x hE
    have hr' : x r < x s := by simpa using hr
    have : lower x b (x s) = upto x b (x r) := by
      refine sum_congr rfl fun u _ => ?_
      congr 1
      unfold step
      by_cases hu : x u < x s
      · simp [hu, hmax u (by simp [hu])]
      · simp [hu, not_le.mpr (hr'.trans_le (not_lt.mp hu))]
    rw [this]
    by_contra hcon
    have := hmin r (by simp [(not_le.mp hcon).le])
    linarith
  · have hz : ∀ u, ¬ x u < x s := fun u hu => hE ⟨u, by simp [hu]⟩
    have : lower x b (x s) = 0 := by simp [lower, hz]
    rw [this]; exact h0

/-! ### Bands around a fixed step function -/

variable {n : ℕ}

/-- The cuts `τ` split the weight `(n + 1) u` into pieces of size `u`. -/
def Cuts (x b : S → ℝ) (τ : Fin n → ℝ) (u : ℝ) : Prop :=
  ∀ j : Fin n, ((j.val : ℝ) + 1) * u ≤ upto x b (τ j) ∧ lower x b (τ j) ≤ ((j.val : ℝ) + 1) * u

lemma exists_cuts [Nonempty S] (hb : ∀ s, 0 ≤ b s) {u : ℝ} (hu : 0 ≤ u)
    (h : ∑ s, b s = ((n:ℝ) + 1) * u) : ∃ τ : Fin n → ℝ, Cuts x b τ u := by
  have : ∀ j : Fin n, ∃ τ, ((j.val : ℝ) + 1) * u ≤ upto x b τ ∧ lower x b τ ≤ ((j.val : ℝ) + 1) * u :=
    fun j => exists_cut hb (by positivity) (by
      rw [h]
      have : ((j.val : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      exact mul_le_mul_of_nonneg_right (by linarith) hu)
  choose τ hτ using this
  exact ⟨τ, hτ⟩

lemma band_core (s : Finset (Fin n)) {v u : ℝ} (hu : 0 ≤ u) (h0 : 0 ≤ v)
    (h1 : v ≤ ((n:ℝ) + 1) * u) (lo : ∀ j ∈ s, ((j.val : ℝ) + 1) * u ≤ v)
    (hi : ∀ j ∉ s, v ≤ ((j.val : ℝ) + 1) * u) : |v - (1 / 2 + (s.card : ℝ)) * u| ≤ u / 2 := by
  have a1 : (s.card : ℝ) * u ≤ v := by
    by_cases hne : s.Nonempty
    · obtain ⟨j, hj, hcard⟩ := exists_large s hne
      have : (s.card : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast hcard
      exact (mul_le_mul_of_nonneg_right this hu).trans (lo j hj)
    · rw [not_nonempty_iff_eq_empty.mp hne]; simpa using h0
  have a2 : v ≤ ((s.card : ℝ) + 1) * u := by
    have hcc : s.card + sᶜ.card = n := by simpa using card_add_card_compl s
    by_cases hne : (sᶜ).Nonempty
    · obtain ⟨j, hj, hcard⟩ := exists_small sᶜ hne
      have : (j.val : ℝ) + 1 ≤ (s.card : ℝ) + 1 := by
        have : j.val ≤ s.card := by omega
        exact_mod_cast Nat.succ_le_succ this
      exact (hi j (mem_compl.mp hj)).trans (mul_le_mul_of_nonneg_right this hu)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, add_zero] at hcc
      rwa [hcc]
  rw [abs_le]
  constructor <;> linarith

/-- The fixed step functions. -/
noncomputable def midUp (τ : Fin n → ℝ) (u t : ℝ) : ℝ := (1 / 2 + ∑ j, step (τ j) t) * u
noncomputable def midLow (τ : Fin n → ℝ) (u t : ℝ) : ℝ :=
  (1 / 2 + ∑ j, if τ j < t then (1:ℝ) else 0) * u

lemma nice_midUp (τ : Fin n → ℝ) (u : ℝ) : Nice (midUp τ u) :=
  ((Nice.const (1 / 2)).add (Nice.sum univ fun j _ => Nice.step (τ j))).mul (Nice.const u)

lemma Cuts.band {τ : Fin n → ℝ} {u : ℝ} (h : Cuts x b τ u) (hb : ∀ s, 0 ≤ b s) (hu : 0 ≤ u)
    (h1 : ∑ s, b s = ((n:ℝ) + 1) * u) (t : ℝ) :
    |upto x b t - midUp τ u t| ≤ u / 2 ∧ |lower x b t - midLow τ u t| ≤ u / 2 := by
  constructor
  · have e : ∑ j, step (τ j) t = ((univ.filter fun j => τ j ≤ t).card : ℝ) := by
      simp [step, sum_boole]
    rw [midUp, e]
    refine band_core _ hu (upto_nonneg hb t) (h1 ▸ upto_le hb t) (fun j hj => ?_) fun j hj => ?_
    · exact (h j).1.trans (upto_mono hb (by simpa using hj))
    · exact (upto_le_lower hb (by simpa using hj)).trans (h j).2
  · have e : (∑ j, if τ j < t then (1:ℝ) else 0) = ((univ.filter fun j => τ j < t).card : ℝ) := by
      simp [sum_boole]
    rw [midLow, e]
    refine band_core _ hu (lower_nonneg hb t) (h1 ▸ (lower_le_upto hb t).trans (upto_le hb t))
      (fun j hj => ?_) fun j hj => ?_
    · exact (h j).1.trans (upto_le_lower hb (by simpa using hj))
    · exact (lower_mono hb (by simpa using hj)).trans (h j).2

/-- Testing the band against signed weights. -/
lemma Cuts.test {τ : Fin n → ℝ} {u : ℝ} (h : Cuts x b τ u) (hb : ∀ s, 0 ≤ b s) (hu : 0 ≤ u)
    (h1 : ∑ s, b s = ((n:ℝ) + 1) * u) (e : S → ℝ) {E : ℝ} (hE : ∑ s, |e s| ≤ E) :
    |∑ s, e s * (upto x b (x s) + lower x b (x s)) -
      ∑ s, e s * (midUp τ u (x s) + midLow τ u (x s))| ≤ E * u := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hE hu))
  rw [sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨k1, k2⟩ := h.band hb hu h1 (x s)
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith

end weights

/-! ### Scores without calibration -/

/-- A score with finitely many values in `[0, 1]`, observed in groups `ι`. -/
structure Score (ι S : Type*) [Fintype S] where
  x : S → ℝ
  pos : ι → S → ℝ
  neg : ι → S → ℝ
  x_nonneg : ∀ s, 0 ≤ x s
  x_le_one : ∀ s, x s ≤ 1
  pos_nonneg : ∀ g s, 0 ≤ pos g s
  neg_nonneg : ∀ g s, 0 ≤ neg g s
  mass : ∀ g, ∑ s, (pos g s + neg g s) = 1

namespace Score
variable {ι S : Type*} [Fintype ι] [Fintype S] (M : Score ι S)

/-- Outcome rate of a blend. -/
def prev (w : ι → ℝ) : ℝ := ∑ g, w g * ∑ s, M.pos g s

/-- AUROC on a blend. -/
noncomputable def auroc (w : ι → ℝ) : ℝ :=
  (∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * credit (M.x s) (M.x t)) /
    (M.prev w * (1 - M.prev w))

/-- Mass at a value. -/
def β (g : ι) (s : S) : ℝ := M.pos g s + M.neg g s

/-- Signed error at a value: positives minus the number that the score announces. -/
def err (g : ι) (s : S) : ℝ := M.pos g s - M.x s * M.β g s

/-- **Calibration error** of a group: the mean of `|outcome rate at the score - score|`. -/
def calErr (g : ι) : ℝ := ∑ s, |M.pos g s - M.x s * (M.pos g s + M.neg g s)|

lemma β_nonneg (g : ι) (s : S) : 0 ≤ M.β g s := add_nonneg (M.pos_nonneg g s) (M.neg_nonneg g s)

variable {w : ι → ℝ}

lemma sum_pos (w : ι → ℝ) : ∑ s, mix M.pos w s = M.prev w := by
  simpa [prev] using sum_mix M.pos (fun _ => 1) w

lemma sum_β (hw : IsBlend w) : ∑ s, mix M.β w s = 1 := by
  have := sum_mix M.β (fun _ => 1) w
  have h1 : ∀ g, ∑ s, M.β g s = 1 := M.mass
  simpa [h1, hw.2] using this

lemma mix_β (w : ι → ℝ) (s : S) : mix M.β w s = mix M.pos w s + mix M.neg w s := by
  simp only [mix, β, mul_add, sum_add_distrib]

lemma sum_neg (hw : IsBlend w) : ∑ s, mix M.neg w s = 1 - M.prev w := by
  have := M.sum_β hw
  simp only [mix_β, sum_add_distrib, sum_pos] at this
  linarith

lemma mix_err (w : ι → ℝ) (s : S) : mix M.err w s = mix M.pos w s - M.x s * mix M.β w s := by
  simp only [mix, err, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun g _ => by ring

lemma sum_err (hw : IsBlend w) {ε : ℝ} (h : ∀ g, M.calErr g ≤ ε) : ∑ s, |mix M.err w s| ≤ ε := by
  calc ∑ s, |mix M.err w s| ≤ ∑ s, ∑ g, w g * |M.err g s| := sum_le_sum fun s _ =>
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun g _ => by
          rw [abs_mul, abs_of_nonneg (hw.1 g)]))
    _ = ∑ g, w g * M.calErr g := by
        rw [sum_comm]; exact sum_congr rfl fun g _ => by rw [← mul_sum]; rfl
    _ ≤ ∑ g, w g * ε := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (hw.1 g)
    _ = ε := by rw [← sum_mul, hw.2, one_mul]

include M in
lemma nonempty (hw : IsBlend w) : Nonempty S := by
  by_contra h
  have := M.sum_β hw
  rw [not_nonempty_iff] at h
  simp at this

/-- The numerator of the AUROC, from the side of the positives. -/
lemma num_beats (w : ι → ℝ) :
    M.auroc w = (∑ s, mix M.pos w s * beats M.x (mix M.neg w) (M.x s)) /
      (M.prev w * (1 - M.prev w)) := by
  rw [auroc]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [beats, mul_sum]
  exact sum_congr rfl fun t _ => by simp only [mix]; ring

end Score

/-! ### The identity with an error term -/

section identity
variable {S : Type*} [Fintype S]

lemma double_integral {x b : S → ℝ} (h0 : ∀ s, 0 ≤ x s) (h1 : ∀ s, x s ≤ 1) (hsum : ∑ s, b s = 1) :
    ∑ s, ∑ t, |x s - x t| * b s * b t =
      2 * ∫ t in (0:ℝ)..1, (upto x b t - upto x b t * upto x b t) := by
  have hN : ∀ s t, Nice fun u => (step (x s) u + step (x t) u
      - 2 * (step (x s) u * step (x t) u)) * (b s * b t) := fun s t =>
    (((Nice.step _).add (Nice.step _)).sub
      ((Nice.const 2).mul ((Nice.step _).mul (Nice.step _)))).mul (Nice.const _)
  have e1 : ∑ s, ∑ t, |x s - x t| * b s * b t = ∫ u in (0:ℝ)..1, ∑ s, ∑ t,
      (step (x s) u + step (x t) u - 2 * (step (x s) u * step (x t) u)) * (b s * b t) := by
    rw [intervalIntegral.integral_finsetSum fun s _ => (Nice.sum _ fun t _ => hN s t).integrable]
    refine sum_congr rfl fun s _ => ?_
    rw [intervalIntegral.integral_finsetSum fun t _ => (hN s t).integrable]
    refine sum_congr rfl fun t _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_abs (h0 s) (h1 s) (h0 t) (h1 t)]
    ring
  rw [e1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have a1 : ∑ s, ∑ t, step (x s) u * (b s * b t) = upto x b u := by
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, ← mul_sum, hsum]; ring
  have a2 : ∑ s, ∑ t, step (x t) u * (b s * b t) = upto x b u := by
    rw [sum_comm, ← a1]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have a3 : ∑ s, ∑ t, (step (x s) u * step (x t) u) * (b s * b t) =
      upto x b u * upto x b u := by
    rw [upto, sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  have : ∑ s, ∑ t, (step (x s) u + step (x t) u
      - 2 * (step (x s) u * step (x t) u)) * (b s * b t) =
      ∑ s, ∑ t, step (x s) u * (b s * b t) + ∑ s, ∑ t, step (x t) u * (b s * b t)
        - 2 * ∑ s, ∑ t, (step (x s) u * step (x t) u) * (b s * b t) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  rw [this, a1, a2, a3]; ring

/-- Positives against negatives, by the energy of all people and the calibration error. -/
lemma error_identity {x P N b : S → ℝ} (h0 : ∀ s, 0 ≤ x s) (h1 : ∀ s, x s ≤ 1)
    (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (hb : ∀ s, b s = P s + N s) (hsum : ∑ s, b s = 1) :
    ∑ s, P s * beats x N (x s) = (∑ s, P s) * (∑ s, N s) / 2 +
      ((∫ t in (0:ℝ)..1, (upto x b t - upto x b t * upto x b t)) +
        (∑ s, (P s - x s * b s) * (upto x b (x s) + lower x b (x s)) -
          ∑ s, (P s - x s * b s))) / 2 := by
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
  have hr : ∀ s, P s / b s * b s = P s := fun s => by
    by_cases h : b s = 0
    · have := hb s; have := hP s; have := hN s
      rw [h, mul_zero]; linarith
    · exact div_mul_cancel₀ _ h
  have hid := calibration_identity x (fun s => P s / b s) b φ hφ
  have hr' : ∀ s, (1 - P s / b s) * b s = N s := fun s => by
    rw [sub_mul, hr, hb]; ring
  have hr2 : ∀ s, (P s / b s - x s) * b s = P s - x s * b s := fun s => by rw [sub_mul, hr]
  simp only [hr, hr', hr2, habs] at hid
  rw [double_integral h0 h1 hsum] at hid
  have hJ : ∀ s, ∑ t, φ (x s - x t) * b t = upto x b (x s) + lower x b (x s) - 1 := fun s => by
    have h2 : beats x b (x s) = 1 / 2 + (∑ t, φ (x s - x t) * b t) / 2 := by
      rw [beats, sum_div]
      calc ∑ t, b t * credit (x s) (x t) = ∑ t, (b t / 2 + φ (x s - x t) * b t / 2) :=
            sum_congr rfl fun t _ => by rw [hcr]; ring
        _ = _ := by rw [sum_add_distrib, ← sum_div, hsum]
    rw [beats_eq] at h2
    linarith
  simp only [hJ] at hid
  have e : ∑ s, P s * beats x N (x s) = (∑ s, ∑ t, P s * N t) / 2 +
      (∑ s, ∑ t, P s * N t * φ (x s - x t)) / 2 := by
    simp only [beats, mul_sum, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hcr]; ring
  rw [e, hid, ← sum_mul_sum]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  ring

end identity

/-! ### The upper bounds -/

section upper
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] {n : ℕ}

/-- A blend of at most `4 n + 2` groups that keeps a rate and the weights at the cuts of two
families, and does not lower a given convex function. -/
lemma exists_sparse_cuts (xA : S → ℝ) (fA : ι → S → ℝ) (xB : T → ℝ) (fB : ι → T → ℝ)
    (r : ι → ℝ) (τA τB : Fin n → ℝ) (G : (ι → ℝ) → ℝ) (hG : ConvexOn ℝ Set.univ G) (w : ι → ℝ)
    (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 4 * n + 2 ∧ ∑ g, v g * r g = ∑ g, w g * r g ∧
      (∀ u, Cuts xA (mix fA w) τA u → Cuts xA (mix fA v) τA u) ∧
      (∀ u, Cuts xB (mix fB w) τB u → Cuts xB (mix fB v) τB u) ∧ G w ≤ G v := by
  let ℓ : Bool ⊕ ((Fin n × Bool) ⊕ (Fin n × Bool)) → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl true => total
    | .inl false => lin r
    | .inr (.inl (j, true)) => lin fun g => upto xA (fA g) (τA j)
    | .inr (.inl (j, false)) => lin fun g => lower xA (fA g) (τA j)
    | .inr (.inr (j, true)) => lin fun g => upto xB (fB g) (τB j)
    | .inr (.inr (j, false)) => lin fun g => lower xB (fB g) (τB j)
  have hcv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i)
      have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl true)
    (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1
    (hG.subset (Set.subset_univ _) hcv)
  have hcard : Fintype.card (Bool ⊕ ((Fin n × Bool) ⊕ (Fin n × Bool))) = 4 * n + 2 := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
    omega
  refine ⟨v, ⟨v1, ?_⟩, hcard ▸ v3, ?_, fun u h j => ?_, fun u h j => ?_, v4⟩
  · have := v2 (.inl true)
    simpa [ℓ, hw.2] using this
  · have := v2 (.inl false)
    simpa [ℓ] using this
  · have e1 : upto xA (mix fA v) (τA j) = upto xA (mix fA w) (τA j) := by
      rw [upto_mix, upto_mix]; simpa [ℓ] using v2 (.inr (.inl (j, true)))
    have e2 : lower xA (mix fA v) (τA j) = lower xA (mix fA w) (τA j) := by
      rw [lower_mix, lower_mix]; simpa [ℓ] using v2 (.inr (.inl (j, false)))
    rw [e1, e2]; exact h j
  · have e1 : upto xB (mix fB v) (τB j) = upto xB (mix fB w) (τB j) := by
      rw [upto_mix, upto_mix]; simpa [ℓ] using v2 (.inr (.inr (j, true)))
    have e2 : lower xB (mix fB v) (τB j) = lower xB (mix fB w) (τB j) := by
      rw [lower_mix, lower_mix]; simpa [ℓ] using v2 (.inr (.inr (j, false)))
    rw [e1, e2]; exact h j

namespace Score
variable (M : Score ι S) {τ : Fin n → ℝ} {z : ι → ℝ} {u p : ℝ}

lemma est_rough (hz : IsBlend z) (hzp : M.prev z = p) (hu0 : 0 ≤ u)
    (hnu : ((n:ℝ) + 1) * u = 1 - p) (hc : Cuts M.x (mix M.neg z) τ u) :
    |2 * (∑ s, mix M.pos z s * beats M.x (mix M.neg z) (M.x s)) -
      ∑ g, z g * (∑ s, M.pos g s * (midUp τ u (M.x s) + midLow τ u (M.x s)))| ≤ p * u := by
  have h2 := hc.test (mix_nonneg M.neg_nonneg hz.1) hu0 (by rw [M.sum_neg hz, hzp, hnu])
    (mix M.pos z) (E := p) (le_of_eq (by
      rw [← hzp, ← M.sum_pos z]
      exact sum_congr rfl fun s _ => abs_of_nonneg (mix_nonneg M.pos_nonneg hz.1 s)))
  rw [sum_mix M.pos (fun s => midUp τ u (M.x s) + midLow τ u (M.x s))] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 2
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by rw [beats_eq]; ring

lemma est_error {ε : ℝ} (hz : IsBlend z) (hε : ∀ g, M.calErr g ≤ ε) (hu0 : 0 ≤ u)
    (hnu : ((n:ℝ) + 1) * u = 1) (hc : Cuts M.x (mix M.β z) τ u) :
    |(∑ s, mix M.err z s * (upto M.x (mix M.β z) (M.x s) + lower M.x (mix M.β z) (M.x s)) -
      ∑ s, mix M.err z s) -
      ∑ g, z g * (∑ s, M.err g s * (midUp τ u (M.x s) + midLow τ u (M.x s) - 1))| ≤ ε * u := by
  have h2 := hc.test (mix_nonneg M.β_nonneg hz.1) hu0 ((M.sum_β hz).trans hnu.symm)
    (mix M.err z) (M.sum_err hz hε)
  rw [← sum_mix M.err (fun s => midUp τ u (M.x s) + midLow τ u (M.x s) - 1)]
  refine le_trans (le_of_eq ?_) h2
  congr 1
  simp only [mul_sub, mul_one, sum_sub_distrib]
  ring

lemma num_error (hz : IsBlend z) (hzp : M.prev z = p) :
    ∑ s, mix M.pos z s * beats M.x (mix M.neg z) (M.x s) = p * (1 - p) / 2 +
      ((∫ t in (0:ℝ)..1, (upto M.x (mix M.β z) t - upto M.x (mix M.β z) t *
        upto M.x (mix M.β z) t)) +
      (∑ s, mix M.err z s * (upto M.x (mix M.β z) (M.x s) + lower M.x (mix M.β z) (M.x s)) -
        ∑ s, mix M.err z s)) / 2 := by
  rw [error_identity M.x_nonneg M.x_le_one (mix_nonneg M.pos_nonneg hz.1)
    (mix_nonneg M.neg_nonneg hz.1) (M.mix_β z) (M.sum_β hz), M.sum_pos, M.sum_neg hz, hzp]
  simp only [M.mix_err]

end Score

lemma lin_convex (a : ι → ℝ) (c : ℝ) : ConvexOn ℝ Set.univ fun v : ι → ℝ => c * ∑ g, v g * a g := by
  refine ⟨convex_univ, fun x _ y _ p q _ _ _ => le_of_eq ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun g _ => by ring

/-- **Any scores**: blends of at most `4 m - 2` groups lose at most `2 / m` in AUROC, whatever
the calibration error and the outcome rate. -/
theorem rough_law (A : Score ι S) (B : Score ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 4 * m - 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 2 / m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have hn0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  set p := B.prev w with hp
  set u : ℝ := (1 - p) / ((n:ℝ) + 1) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hn0.le
  have hnu : ((n:ℝ) + 1) * u = 1 - p := by rw [hu]; field_simp
  have nA := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg A.neg_nonneg hv.1
  have nB := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg B.neg_nonneg hv.1
  have sA : ∀ {v}, IsBlend v → B.prev v = p → ∑ s, mix A.neg v s = ((n:ℝ) + 1) * u := fun hv h => by
    rw [A.sum_neg hv, hprev, h, hnu]
  have sB : ∀ {v}, IsBlend v → B.prev v = p → ∑ s, mix B.neg v s = ((n:ℝ) + 1) * u := fun hv h => by
    rw [B.sum_neg hv, h, hnu]
  have := A.nonempty hw
  have := B.nonempty hw
  obtain ⟨τA, cA⟩ := exists_cuts (x := A.x) (nA hw) hu0 (sA hw rfl)
  obtain ⟨τB, cB⟩ := exists_cuts (x := B.x) (nB hw) hu0 (sB hw rfl)
  let CA : S → ℝ := fun s => midUp τA u (A.x s) + midLow τA u (A.x s)
  let CB : T → ℝ := fun s => midUp τB u (B.x s) + midLow τB u (B.x s)
  let G : (ι → ℝ) → ℝ := fun v =>
    1 * ∑ g, v g * (∑ s, B.pos g s * CB s) + (-1) * ∑ g, v g * (∑ s, A.pos g s * CA s)
  obtain ⟨v, hv, hcard, hr, cA', cB', hG⟩ := exists_sparse_cuts A.x A.neg B.x B.neg
    (fun g => ∑ s, B.pos g s) τA τB G ((lin_convex _ 1).add (lin_convex _ (-1))) w hw
  have hpv : B.prev v = p := hr
  refine ⟨v, hv, by omega, hpv, ?_⟩
  have k1 := A.est_rough hw (hprev w) hu0 hnu cA
  have k2 := B.est_rough hw rfl hu0 hnu cB
  have k3 := A.est_rough hv ((hprev v).trans hpv) hu0 hnu (cA' u cA)
  have k4 := B.est_rough hv hpv hu0 hnu (cB' u cB)
  have hP : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have e2 : (2:ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (p * u) / (p * (1 - p)) := by
    have h4 : (1 - p) ≠ 0 := by linarith
    have h5 : p ≠ 0 := h0.ne'
    rw [hu]; push_cast; field_simp
  rw [A.num_beats, B.num_beats, A.num_beats, B.num_beats, hprev, hprev, hpv, e2, ← sub_div,
    ← sub_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hP.le
  simp only [G] at hG
  rw [abs_le] at k1 k2 k3 k4
  linarith

/-- **The AUROC law with a calibration error.** If the calibration errors of `A` and `B` are at
most `εA` and `εB` in every group, blends of at most `4 m - 2` groups lose at most
`1 / (8 p (1 - p) m²) + (εA + εB) / (p (1 - p) m)`. -/
theorem calibration_error_law (A : Score ι S) (B : Score ι T)
    (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (εA εB : ℝ) (hA : ∀ g, A.calErr g ≤ εA)
    (hB : ∀ g, B.calErr g ≤ εB) (w : ι → ℝ) (hw : IsBlend w)
    (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 4 * m - 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v +
        1 / (8 * (B.prev w * (1 - B.prev w)) * (m:ℝ) ^ 2) +
        (εA + εB) / (B.prev w * (1 - B.prev w) * m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have hn0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  set p := B.prev w with hp
  set u : ℝ := 1 / ((n:ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hnu : ((n:ℝ) + 1) * u = 1 := by rw [hu]; field_simp
  have := A.nonempty hw
  have := B.nonempty hw
  obtain ⟨τA, cA⟩ := exists_cuts (x := A.x) (mix_nonneg A.β_nonneg hw.1) hu0
    ((A.sum_β hw).trans hnu.symm)
  obtain ⟨τB, cB⟩ := exists_cuts (x := B.x) (mix_nonneg B.β_nonneg hw.1) hu0
    ((B.sum_β hw).trans hnu.symm)
  let c := midUp τB u
  have hc : Nice c := nice_midUp τB u
  let FA : (ι → ℝ) → ℝ → ℝ := fun v => upto A.x (mix A.β v)
  let FB : (ι → ℝ) → ℝ → ℝ := fun v => upto B.x (mix B.β v)
  have nA : ∀ v, Nice (FA v) := fun v => nice_upto _ _
  have nB : ∀ v, Nice (FB v) := fun v => nice_upto _ _
  let CA : S → ℝ := fun s => midUp τA u (A.x s) + midLow τA u (A.x s) - 1
  let CB : T → ℝ := fun s => midUp τB u (B.x s) + midLow τB u (B.x s) - 1
  let D : (ι → ℝ) → ℝ := fun v => ∫ t in (0:ℝ)..1,
    ((FB v t - FB v t * FB v t) - (FA v t - FA v t * FA v t))
  let G₁ : (ι → ℝ) → ℝ := fun v => ∫ t in (0:ℝ)..1,
    ((FB v t - FB v t * FB v t) - (FA v t - FA v t * FA v t) + (FB v t - c t) * (FB v t - c t))
  have nD : ∀ v, Nice fun t => (FB v t - FB v t * FB v t) - (FA v t - FA v t * FA v t) := fun v =>
    ((nB v).sub ((nB v).mul (nB v))).sub ((nA v).sub ((nA v).mul (nA v)))
  have nE : ∀ v, Nice fun t => (FB v t - c t) * (FB v t - c t) := fun v =>
    ((nB v).sub hc).mul ((nB v).sub hc)
  have hDG : ∀ v, D v ≤ G₁ v := fun v =>
    intervalIntegral.integral_mono_on zero_le_one (nD v).integrable ((nD v).add (nE v)).integrable
      fun t _ => by linarith [mul_self_nonneg (FB v t - c t)]
  have hconv : ConvexOn ℝ Set.univ G₁ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have lB : ∀ t, FB (a • x + b • y) t = a * FB x t + b * FB y t := fun t => by
      simp only [FB, upto_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]
    have lA : ∀ t, FA (a • x + b • y) t = a * FA x t + b * FA y t := fun t => by
      simp only [FA, upto_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]
    have n1 := (nD x).add (nE x)
    have n2 := (nD y).add (nE y)
    have : a • G₁ x + b • G₁ y = ∫ t in (0:ℝ)..1,
        (a * ((FB x t - FB x t * FB x t) - (FA x t - FA x t * FA x t)
          + (FB x t - c t) * (FB x t - c t))
        + b * ((FB y t - FB y t * FB y t) - (FA y t - FA y t * FA y t)
          + (FB y t - c t) * (FB y t - c t))) := by
      rw [intervalIntegral.integral_add ((Nice.const a).mul n1).integrable
        ((Nice.const b).mul n2).integrable, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [G₁, smul_eq_mul]
    rw [this]
    refine intervalIntegral.integral_mono_on zero_le_one ((nD _).add (nE _)).integrable
      (((Nice.const a).mul n1).add ((Nice.const b).mul n2)).integrable fun t _ => ?_
    rw [lB t, lA t]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_self_nonneg (FA x t - FA y t))]
  let G : (ι → ℝ) → ℝ := fun v => G₁ v +
    (1 * ∑ g, v g * (∑ s, B.err g s * CB s) + (-1) * ∑ g, v g * (∑ s, A.err g s * CA s))
  obtain ⟨v, hv, hcard, hr, cA', cB', hG⟩ := exists_sparse_cuts A.x A.β B.x B.β
    (fun g => ∑ s, B.pos g s) τA τB G
    (hconv.add ((lin_convex _ 1).add (lin_convex _ (-1)))) w hw
  have hpv : B.prev v = p := hr
  refine ⟨v, hv, by omega, hpv, ?_⟩
  have hGD : G₁ v ≤ D v + u ^ 2 / 4 := by
    have : D v + u ^ 2 / 4 = ∫ t in (0:ℝ)..1,
        ((FB v t - FB v t * FB v t) - (FA v t - FA v t * FA v t) + u ^ 2 / 4) := by
      rw [intervalIntegral.integral_add (nD v).integrable (Nice.const _).integrable]
      simp [D]
    rw [this]
    refine intervalIntegral.integral_mono_on zero_le_one ((nD v).add (nE v)).integrable
      ((nD v).add (Nice.const _)).integrable fun t _ => ?_
    have hb := ((cB' u cB).band (mix_nonneg B.β_nonneg hv.1) hu0
      ((B.sum_β hv).trans hnu.symm) t).1
    have h2 : (FB v t - c t) ^ 2 ≤ (u / 2) ^ 2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    nlinarith
  -- the error terms
  have k1 := A.est_error hw hA hu0 hnu cA
  have k2 := B.est_error hw hB hu0 hnu cB
  have k3 := A.est_error hv hA hu0 hnu (cA' u cA)
  have k4 := B.est_error hv hB hu0 hnu (cB' u cB)
  have hD : ∀ z, D z = (∫ t in (0:ℝ)..1, (FB z t - FB z t * FB z t)) -
      ∫ t in (0:ℝ)..1, (FA z t - FA z t * FA z t) := fun z =>
    intervalIntegral.integral_sub ((nB z).sub ((nB z).mul (nB z))).integrable
      ((nA z).sub ((nA z).mul (nA z))).integrable
  have hP : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have e2 : 1 / (8 * (p * (1 - p)) * (((n + 1 : ℕ) : ℝ)) ^ 2) +
      (εA + εB) / (p * (1 - p) * ((n + 1 : ℕ) : ℝ)) =
      (u ^ 2 / 8 + (εA + εB) * u) / (p * (1 - p)) := by
    have h4 : (1 - p) ≠ 0 := by linarith
    have h5 : p ≠ 0 := h0.ne'
    rw [hu]; push_cast; field_simp
  rw [add_assoc, e2, A.num_beats, B.num_beats, A.num_beats, B.num_beats, hprev, hprev, hpv,
    ← sub_div, ← sub_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hP.le
  rw [A.num_error hw (hprev w), B.num_error hw rfl, A.num_error hv ((hprev v).trans hpv),
    B.num_error hv hpv]
  have d1 := hD w
  have d2 := hD v
  have g1 := hDG w
  simp only [G] at hG
  rw [abs_le] at k1 k2 k3 k4
  simp only [FA, FB] at d1 d2
  linarith

end upper

/-! ### The lower bound -/

/-- A calibrated model as a score. -/
def Model.toScore {ι S : Type*} [Fintype S] (M : Model ι S) : Score ι S :=
  ⟨M.x, M.pos, M.neg, M.x_nonneg, M.x_le_one, M.pos_nonneg, M.neg_nonneg, M.mass⟩

lemma Model.toScore_auroc {ι S : Type*} [Fintype ι] [Fintype S] (M : Model ι S) (w : ι → ℝ) :
    M.toScore.auroc w = M.auroc w := rfl

lemma Model.toScore_calErr {ι S : Type*} [Fintype S] (M : Model ι S) (g : ι) :
    M.toScore.calErr g = 0 :=
  sum_eq_zero fun s _ => by
    show |M.pos g s - M.x s * (M.pos g s + M.neg g s)| = 0
    rw [← M.calibrated g s, sub_self, abs_zero]

section family
variable {K : ℕ}

/-- Each group has its own two low values, the lower one for its negatives. -/
noncomputable def errA (K : ℕ) (p α δ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : Score (Fin K) (Unit ⊕ (Fin K × Bool)) where
  x
    | .inl _ => 1
    | .inr (i, true) => δ * ((2 * (i.val:ℝ) + 1) / (2 * K))
    | .inr (i, false) => δ * ((2 * (i.val:ℝ)) / (2 * K))
  pos g
    | .inl _ => p * (1 - α)
    | .inr (i, true) => if i = g then p * α else 0
    | .inr (_, false) => 0
  neg g
    | .inl _ => 0
    | .inr (_, true) => 0
    | .inr (i, false) => if i = g then 1 - p else 0
  x_nonneg s := by
    rcases s with _ | ⟨i, _ | _⟩
    · exact zero_le_one
    · show 0 ≤ δ * ((2 * (i.val:ℝ)) / (2 * K)); positivity
    · show 0 ≤ δ * ((2 * (i.val:ℝ) + 1) / (2 * K)); positivity
  x_le_one s := by
    rcases s with _ | ⟨i, b⟩
    · exact le_rfl
    · have h1 : (i.val:ℝ) + 1 ≤ K := by exact_mod_cast i.2
      have h0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
      cases b
      · exact (mul_le_of_le_one_right hδ (div_le_one_of_le₀ (by linarith) (by positivity))).trans hδ1
      · exact (mul_le_of_le_one_right hδ (div_le_one_of_le₀ (by linarith) (by positivity))).trans hδ1
  pos_nonneg g s := by
    rcases s with _ | ⟨i, _ | _⟩
    · exact mul_nonneg hp (by linarith)
    · exact le_rfl
    · show 0 ≤ if i = g then p * α else 0
      split_ifs; exacts [mul_nonneg hp hα, le_rfl]
  neg_nonneg g s := by
    rcases s with _ | ⟨i, _ | _⟩
    · exact le_rfl
    · show 0 ≤ if i = g then 1 - p else 0
      split_ifs; exacts [by linarith, le_rfl]
    · exact le_rfl
  mass g := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]; ring

/-- The same two values in every group. -/
noncomputable def errB (K : ℕ) (p η : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    Score (Fin K) Bool where
  x b := if b then 1 else 0
  pos _ b := if b then p * (1 - η) else p * η
  neg _ b := if b then 0 else 1 - p
  x_nonneg b := by cases b <;> simp
  x_le_one b := by cases b <;> simp
  pos_nonneg _ b := by
    cases b
    · simpa using mul_nonneg hp hη
    · simpa using mul_nonneg hp (by linarith)
  neg_nonneg _ b := by cases b <;> simp [hp1]
  mass _ := by simp; ring

/-- Ordered pairs of groups. -/
lemma sum_ordered {w : Fin K → ℝ} (hw : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j * (if j ≤ i then (1:ℝ) else 0) = (1 + ∑ i, w i ^ 2) / 2 := by
  have h1 : ∑ i, ∑ j, w i * w j * (if j ≤ i then (1:ℝ) else 0) =
      ∑ i, ∑ j, w i * w j * (if i ≤ j then (1:ℝ) else 0) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, w i * w j * (if j ≤ i then (1:ℝ) else 0) +
      ∑ i, ∑ j, w i * w j * (if i ≤ j then (1:ℝ) else 0) =
        ∑ i, ∑ j, w i * w j + ∑ i, w i ^ 2 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : w i ^ 2 = ∑ j, if j = i then w i * w j else 0 := by simp; ring
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h.le, not_le.mpr h, h.ne']
    · subst h; simp
    · simp [h.le, not_le.mpr h, h.ne]
  have e : ∑ i, ∑ j, w i * w j = 1 := by rw [← sum_mul_sum, hw, one_mul]
  linarith

end family

/-- **An exact reversal from the calibration error.** There are `2 k` groups with outcome rate `p`
and two scores with calibration error at most `ε` in every group. On every blend `w`

  `AUROC(B) - AUROC(A) = min 1 (ε / (2 p)) / 2 * (1 / k - ∑ wᵢ²)`. -/
theorem calibration_error_reversal (k : ℕ) (hk : 1 ≤ k) (p ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (A : Score (Fin (2 * k)) (Unit ⊕ (Fin (2 * k) × Bool))) (B : Score (Fin (2 * k)) Bool),
      (∀ g, ∑ s, A.pos g s = p) ∧ (∀ g, ∑ s, B.pos g s = p) ∧
      (∀ g, A.calErr g ≤ ε) ∧ (∀ g, B.calErr g ≤ ε) ∧
      ∀ w, IsBlend w →
        B.auroc w - A.auroc w = min 1 (ε / (2 * p)) / 2 * (1 / k - ∑ i, w i ^ 2) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set α := min 1 (ε / (2 * p)) with hα
  have ha0 : 0 ≤ α := le_min zero_le_one (by positivity)
  have ha1 : α ≤ 1 := min_le_left _ _
  have hpa : p * α ≤ ε / 2 := by
    calc p * α ≤ p * (ε / (2 * p)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le
      _ = ε / 2 := by field_simp
  have hq0 : 0 ≤ 1 - 1 / (k:ℝ) := by
    rw [sub_nonneg, div_le_one hk0]; exact hk1
  have hq1 : 1 - 1 / (k:ℝ) ≤ 1 := by
    have : 0 < 1 / (k:ℝ) := by positivity
    linarith
  set η := α * (1 - 1 / (k:ℝ)) with hη
  have he0 : 0 ≤ η := mul_nonneg ha0 hq0
  have he1 : η ≤ α := mul_le_of_le_one_right ha0 hq1
  set δ := ε / 2 with hδ
  have hd0 : 0 < δ := by positivity
  let A := errA (2 * k) p α δ hp.le hp1.le ha0 ha1 hd0.le (by linarith)
  let B := errB (2 * k) p η hp.le hp1.le he0 (he1.trans ha1)
  have pA : ∀ g, ∑ s, A.pos g s = p := fun g => by
    simp [A, errA, Fintype.sum_sum_type, Fintype.sum_prod_type]; ring
  have pB : ∀ g, ∑ s, B.pos g s = p := fun g => by
    simp [B, errB]; ring
  have hKr : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
  have hKpos : (0:ℝ) < ((2 * k : ℕ) : ℝ) := by rw [hKr]; positivity
  have frac : ∀ i : Fin (2 * k), 0 ≤ (2 * (i.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ)) ∧
      (2 * (i.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ)) ≤ 1 ∧
      0 ≤ (2 * (i.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ)) ∧
      (2 * (i.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ)) ≤ 1 := fun i => by
    have h1 : (i.val:ℝ) + 1 ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast i.2
    have h0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith), by positivity,
      (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨A, B, pA, pB, fun g => ?_, fun g => ?_, fun w hw => ?_⟩
  · obtain ⟨f1, f2, f3, f4⟩ := frac g
    have e : A.calErr g = |p * α - δ * ((2 * (g.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) * (p * α)| +
        |δ * ((2 * (g.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) * (1 - p)| := by
      have h1 : ∀ i : Fin (2 * k), |(if i = g then p * α else 0) -
          δ * ((2 * (i.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) * ((if i = g then p * α else 0) + 0)| =
          if i = g then |p * α - δ * ((2 * (g.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) * (p * α)|
            else 0 := fun i => by
        split_ifs with h
        · rw [h, add_zero]
        · simp
      have h2 : ∀ i : Fin (2 * k), |0 -
          δ * ((2 * (i.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) * (0 + if i = g then 1 - p else 0)| =
          if i = g then |δ * ((2 * (g.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) * (1 - p)| else 0 :=
        fun i => by
          split_ifs with h
          · rw [h, zero_add, zero_sub, abs_neg]
          · simp
      rw [Score.calErr, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, A, errA, h1, h2, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      simp
    rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg hd0.le f1) (by linarith))]
    have g1 : 0 ≤ δ * ((2 * (g.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) := mul_nonneg hd0.le f3
    have g2 : δ * ((2 * (g.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) ≤ 1 :=
      (mul_le_of_le_one_right hd0.le f4).trans (by linarith)
    have g3 : 0 ≤ p * α := mul_nonneg hp.le ha0
    have g4 : δ * ((2 * (g.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) * (1 - p) ≤ δ :=
      (mul_le_of_le_one_right (mul_nonneg hd0.le f1) (by linarith)).trans
        (mul_le_of_le_one_right hd0.le f2)
    rw [abs_of_nonneg (by nlinarith)]
    have g5 := mul_nonneg g1 g3
    linarith
  · have e : B.calErr g = |p * η| := by
      simp [Score.calErr, B, errB]
    rw [e, abs_of_nonneg (mul_nonneg hp.le he0)]
    have := mul_le_mul_of_nonneg_left he1 hp.le
    linarith
  · have rA : A.prev w = p := by simp only [Score.prev, pA, ← sum_mul, hw.2, one_mul]
    have rB : B.prev w = p := by simp only [Score.prev, pB, ← sum_mul, hw.2, one_mul]
    have hne : p * (1 - p) ≠ 0 := (mul_pos hp (by linarith)).ne'
    have aB : B.auroc w = 1 - η / 2 := by
      rw [Score.auroc, rB]
      simp only [Fintype.sum_bool, B, errB, ← sum_mul, hw.2, one_mul, credit]
      norm_num
      field_simp
      ring
    have c1 : ∀ j : Fin (2 * k), credit 1 (δ * ((2 * (j.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ)))) = 1 :=
      fun j => by
        have : δ * ((2 * (j.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) < 1 :=
          (mul_le_of_le_one_right hd0.le (frac j).2.1).trans_lt (by linarith)
        rw [credit, ite_eq_left this]
    have c2 : ∀ i j : Fin (2 * k), credit (δ * ((2 * (i.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))))
        (δ * ((2 * (j.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ)))) = if j ≤ i then 1 else 0 := fun i j => by
      by_cases h : j ≤ i
      · have h1 : (j.val:ℝ) ≤ i.val := by exact_mod_cast h
        have : δ * ((2 * (j.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) <
            δ * ((2 * (i.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) (by positivity)) hd0
        rw [credit, ite_eq_left this, ite_eq_left h]
      · have h1 : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (not_le.mp h)
        have : δ * ((2 * (i.val:ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ))) <
            δ * ((2 * (j.val:ℝ)) / (2 * ((2 * k : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) (by positivity)) hd0
        rw [credit, ite_eq_right (not_lt.mpr this.le), ite_eq_right this.ne, ite_eq_right h]
    have aA : A.auroc w = 1 - α / 2 * (1 - ∑ i, w i ^ 2) := by
      have num : ∑ s, ∑ t, (∑ g, w g * A.pos g s) * (∑ g, w g * A.neg g t) *
          credit (A.x s) (A.x t) = p * (1 - α) * (1 - p) * ∑ j, w j +
            p * α * (1 - p) * ∑ i, ∑ j, w i * w j * (if j ≤ i then (1:ℝ) else 0) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, A, errA,
          mul_ite, mul_zero, sum_const_zero, sum_ite_eq, mem_univ, ite_true, zero_mul, zero_add,
          add_zero, c1, c2, ← sum_mul, hw.2, one_mul, mul_one, univ_unique, sum_singleton]
        congr 1
        · rw [← mul_sum, ← sum_mul, hw.2]; ring
        · rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      rw [Score.auroc, num, rA, sum_ordered hw.2, hw.2]
      field_simp
      ring
    rw [aA, aB, hη]
    ring

/-- **The order `1/k² + ε/k` is right.** At outcome rate `1/2` and for every `ε ∈ [0, 1]` there are
`2 k` groups and two scores with calibration error at most `ε` in every group, such that `B` does
not win on any blend of at most `k` groups and wins by at least `1 / (1024 k²) + ε / (8 k)` on
some blend. -/
theorem calibration_error_lower (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (A : Score (Fin (2 * k)) S)
      (B : Score (Fin (2 * k)) T),
      (∀ g, ∑ s, A.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B.pos g s = 1 / 2) ∧
      (∀ g, A.calErr g ≤ ε) ∧ (∀ g, B.calErr g ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.auroc v ≤ A.auroc v) ∧
      ∃ w, IsBlend w ∧ 1 / (1024 * (k:ℝ) ^ 2) + ε / (8 * k) ≤ B.auroc w - A.auroc w := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  rcases le_total ε (1 / (128 * k)) with h | h
  · obtain ⟨A, B, h1, h2, h3, w, hw, h4⟩ := invisible_reversal k hk
    refine ⟨_, _, inferInstance, inferInstance, A.toScore, B.toScore, h1, h2,
      fun g => by rw [A.toScore_calErr]; exact hε, fun g => by rw [B.toScore_calErr]; exact hε,
      h3, w, hw, ?_⟩
    rw [A.toScore_auroc, B.toScore_auroc, h4]
    have h5 : ε / (8 * k) ≤ 1 / (128 * k) / (8 * k) := div_le_div_of_nonneg_right h (by positivity)
    have h6 : 1 / (1024 * (k:ℝ) ^ 2) + 1 / (128 * k) / (8 * k) = 1 / (512 * (k:ℝ) ^ 2) := by
      field_simp; norm_num
    linarith
  · have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h
    obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := calibration_error_reversal k hk (1 / 2) ε (by norm_num)
      (by norm_num) hε0 hε1
    have hmin : min 1 (ε / (2 * (1 / 2))) = ε := by
      rw [show ε / (2 * (1 / 2)) = ε by ring]; exact min_eq_right hε1
    rw [hmin] at h5
    refine ⟨_, _, inferInstance, inferInstance, A, B, h1, h2, h3, h4, fun v hv hc => ?_,
      fun _ => 1 / ((2 * k : ℕ) : ℝ), ?_⟩
    · have k1 := one_le_card_mul_sq v hv
      have k2 : ((supp v).card : ℝ) ≤ k := by exact_mod_cast hc
      have k3 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      have k4 : 1 ≤ (k : ℝ) * ∑ i, v i ^ 2 := k1.trans (mul_le_mul_of_nonneg_right k2 k3)
      have k5 : 1 / (k : ℝ) ≤ ∑ i, v i ^ 2 := by rw [div_le_iff₀ hk0]; linarith
      have := mul_nonneg (by linarith : 0 ≤ ε / 2) (sub_nonneg.mpr k5)
      have := h5 v hv
      linarith
    · have hw : IsBlend (fun _ : Fin (2 * k) => 1 / ((2 * k : ℕ) : ℝ)) :=
        ⟨fun _ => by positivity, by simp; field_simp⟩
      refine ⟨hw, ?_⟩
      have e : ∑ _i : Fin (2 * k), (1 / ((2 * k : ℕ) : ℝ)) ^ 2 = 1 / (2 * (k:ℝ)) := by
        simp; field_simp
      rw [h5 _ hw, e]
      have h6 : 1 / (1024 * (k:ℝ) ^ 2) = 1 / (128 * k) / (8 * k) := by field_simp; norm_num
      have h7 : 1 / (128 * (k:ℝ)) / (8 * k) ≤ ε / (8 * k) := div_le_div_of_nonneg_right h (by positivity)
      have h8 : ε / 2 * (1 / (k:ℝ) - 1 / (2 * k)) = ε / (8 * k) + ε / (8 * k) := by
        field_simp; norm_num
      linarith

end BlendAudit
