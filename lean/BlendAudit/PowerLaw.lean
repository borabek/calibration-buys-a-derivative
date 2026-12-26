import BlendAudit.PowerKernel
import BlendAudit.PowerCells

/-!
# The law for ranking metrics between the AUROC and the Brier score

For `0 ≤ γ < 1` a positive with score `s` gains `sign (s - t) |s - t| ^ γ` against a negative with score `t`. If `B` leads by at most `D` on blends of at most `k` groups, it leads by at most
`D + (C / ρ) (k ^ (-(2 + γ)) + ε k ^ (-(1 + γ)))` on every blend, where `ε` is the calibration error. This needs `γ > 0`; for `γ = 0` see `CalibrationError.lean`. Without calibration error the order is right.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Mean gain of a positive against a negative on a blend. -/
noncomputable def Score.gain (γ : ℝ) (M : Score ι S) (v : ι → ℝ) : ℝ :=
  (∑ s, ∑ t, mix M.pos v s * mix M.neg v t * signPower γ (M.x s - M.x t)) / (M.prev v * (1 - M.prev v))

section forms
variable (K : S → S → ℝ)

lemma crossForm_flip (μ ν : S → ℝ) : crossForm K μ ν = crossForm (fun s t => K t s) ν μ := by
  unfold crossForm; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_mix_left (f : ι → S → ℝ) (v : ι → ℝ) (ν : S → ℝ) : crossForm K (mix f v) ν = ∑ g, v g * crossForm K (f g) ν := crossForm_sum_left K v f ν

lemma crossForm_mix_right (f : ι → S → ℝ) (v : ι → ℝ) (μ : S → ℝ) : crossForm K μ (mix f v) = ∑ g, v g * crossForm K μ (f g) := by
  rw [crossForm_flip, crossForm_mix_left]; exact sum_congr rfl fun g _ => by rw [← crossForm_flip]

lemma crossForm_gap (μ μ' ν ν' : S → ℝ) : crossForm K (fun s => μ s - μ' s) (fun s => ν s - ν' s) = crossForm K μ ν - crossForm K μ ν' - crossForm K μ' ν + crossForm K μ' ν' := by
  simp only [crossForm, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_sup {b e : ℝ} (μ ν : S → ℝ) (he : ∑ s, |μ s| ≤ e) (b0 : 0 ≤ b) (h : ∀ s, |∑ t, ν t * K s t| ≤ b) : |crossForm K μ ν| ≤ e * b := by
  calc _ = |∑ s, μ s * ∑ t, ν t * K s t| := by unfold crossForm; congr 1; exact sum_congr rfl fun s _ => by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ ≤ ∑ s, |μ s| * b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h s) (abs_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right he b0
end forms

namespace Score
variable (M : Score ι S) {γ : ℝ}

/-- The two kernels of a score. -/
noncomputable def far (γ : ℝ) (s t : S) : ℝ := |M.x s - M.x t| ^ (1 + γ)
noncomputable def lead (γ : ℝ) (s t : S) : ℝ := signPower γ (M.x s - M.x t)

/-- The numerator by the law of the score and its error. -/
lemma gain_num (h : 0 ≤ γ) (v : ι → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∑ s, ∑ t, mix M.pos v s * mix M.neg v t * signPower γ (M.x s - M.x t) = crossForm (M.far γ) (mix M.β v) (mix M.β v) / 2 + crossForm (M.lead γ) (mix M.err v) (mix M.β v) := by
  let b := mix M.β v
  have p0 := mix_nonneg M.pos_nonneg hv; have n0 := mix_nonneg M.neg_nonneg hv
  let r : S → ℝ := fun s => mix M.pos v s / b s
  have rb : ∀ s, r s * b s = mix M.pos v s := fun s => by
    by_cases z : b s = 0
    · have : mix M.pos v s + mix M.neg v s = 0 := by rw [← mix_β]; exact z
      have : mix M.pos v s = 0 := by linarith [p0 s, n0 s]
      rw [z, this, mul_zero]
    · exact div_mul_cancel₀ _ z
  have nb : ∀ s, (1 - r s) * b s = mix M.neg v s := fun s => by rw [sub_mul, one_mul, rb]; simp only [b, mix_β]; ring
  have := calibration_identity M.x r b (signPower γ) (signPower_neg)
  simp only [rb, nb] at this
  rw [this]; unfold crossForm; congr 1
  · congr 1; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [mul_signPower h]; unfold far; ring
  · refine sum_congr rfl fun s _ => ?_
    rw [sub_mul, rb, mul_sum]; exact sum_congr rfl fun t _ => by rw [mix_err]; unfold lead; ring

lemma gain_abs (h : 0 ≤ γ) {v : ι → ℝ} (hv : IsBlend v) : |M.gain γ v| ≤ 1 := by
  have p0 := mix_nonneg M.pos_nonneg hv.1; have n0 := mix_nonneg M.neg_nonneg hv.1
  have P0 : 0 ≤ M.prev v := by rw [← M.sum_pos]; exact sum_nonneg fun s _ => p0 s
  have N0 : 0 ≤ 1 - M.prev v := by rw [← M.sum_neg hv]; exact sum_nonneg fun s _ => n0 s
  have num : |∑ s, ∑ t, mix M.pos v s * mix M.neg v t * signPower γ (M.x s - M.x t)| ≤ M.prev v * (1 - M.prev v) := by
    calc _ ≤ ∑ s, ∑ t, mix M.pos v s * mix M.neg v t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (p0 s) (n0 t))]
          refine mul_le_of_le_one_right (mul_nonneg (p0 s) (n0 t)) (signPower_abs h ?_)
          rw [abs_le]; constructor <;> linarith [M.x_nonneg s, M.x_nonneg t, M.x_le_one s, M.x_le_one t]))
      _ = _ := by rw [← sum_mul_sum, M.sum_pos, M.sum_neg hv]
  unfold gain
  rw [abs_div, abs_of_nonneg (mul_nonneg P0 N0)]
  exact div_le_one_of_le₀ num (mul_nonneg P0 N0)

/-- What the blend `v` has to share with `w`. -/
noncomputable def test (y : ℕ → ℝ) (i : ℕ) (j : Fin 3) (s : S) : ℝ :=
  if j = 0 then (if M.x s = y i then 1 else 0) else if j = 1 then (if y i < M.x s ∧ M.x s < y (i + 1) then 1 else 0) else (if y i < M.x s ∧ M.x s < y (i + 1) then 1 else 0) * M.x s

/-- A cell is short and light. -/
def Cells (y : ℕ → ℝ) (n m : ℕ) (b : S → ℝ) : Prop := ∀ i < n, y (i + 1) - y i ≤ 1 / m ∧ lower M.x b (y (i + 1)) - upto M.x b (y i) ≤ 1 / m

variable {M}

lemma open_mass (x : S → ℝ) (b : S → ℝ) {y : ℕ → ℝ} {i : ℕ} (h : y i < y (i + 1)) : ∑ s, inCell x y i b s = lower x b (y (i + 1)) - upto x b (y i) := by
  unfold lower upto; rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold inCell step
  by_cases a : x s ≤ y i
  · rw [ite_eq_right (by intro c; linarith [c.1]), ite_eq_left (by linarith), ite_eq_left a]; ring
  · by_cases c : x s < y (i + 1)
    · rw [ite_eq_left ⟨not_le.1 a, c⟩, ite_eq_left c, ite_eq_right a]; ring
    · rw [ite_eq_right (fun d => c d.2), ite_eq_right c, ite_eq_right a]; ring

lemma matched {y : ℕ → ℝ} {n m : ℕ} (mono : StrictMono fun i => y i) {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w) (cells : M.Cells y n m (mix M.β w))
    (same : ∀ i ≤ n, ∀ j, ∑ s, mix M.β v s * M.test y i j s = ∑ s, mix M.β w s * M.test y i j s) : Matched M.x y n (2 / m) (1 / m) fun s => mix M.β v s - mix M.β w s := by
  have b0 := fun {u : ι → ℝ} (hu : IsBlend u) => mix_nonneg M.β_nonneg hu.1
  have cellv : ∀ i ≤ n, ∑ s, inCell M.x y i (mix M.β v) s = ∑ s, inCell M.x y i (mix M.β w) s := fun i hi => by simpa [test, inCell] using same i hi 1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => (cells i hi).1⟩
  · have := same i hi 0
    simp only [test, if_true] at this
    simp only [sub_mul, sum_sub_distrib, this, sub_self]
  · have := cellv i hi.le
    simp only [inCell, sub_mul, sum_sub_distrib] at this ⊢; rw [this, sub_self]
  · have := same i hi.le 2
    simp only [test, ← mul_assoc] at this
    norm_num at this
    simp only [inCell, sub_mul, sum_sub_distrib]
    simpa [sub_eq_zero, mul_assoc] using this
  · have pos : ∀ {u : ι → ℝ}, IsBlend u → ∀ s, 0 ≤ inCell M.x y i (mix M.β u) s := fun hu s => mul_nonneg (b0 hu s) (by split_ifs <;> norm_num)
    have one : ∑ s, inCell M.x y i (mix M.β w) s ≤ 1 / m := by rw [open_mass M.x _ (mono (Nat.lt_succ_self i))]; exact (cells i hi).2
    calc _ ≤ ∑ s, (inCell M.x y i (mix M.β v) s + inCell M.x y i (mix M.β w) s) := sum_le_sum fun s _ => by
          have e : inCell M.x y i (fun s => mix M.β v s - mix M.β w s) s = inCell M.x y i (mix M.β v) s - inCell M.x y i (mix M.β w) s := by unfold inCell; ring
          rw [e, abs_le]; constructor <;> linarith [pos hv s, pos hw s]
      _ = _ := by rw [sum_add_distrib, cellv i hi.le]
      _ ≤ 2 / m := by have : (2:ℝ) / m = 1 / m + 1 / m := by ring
                      linarith

/-- **The rough part is almost linear.** -/
lemma rough_linear {y : ℕ → ℝ} {n m : ℕ} (hm : 1 ≤ m) (h0 : 0 < γ) (h1 : γ < 1) (mono : StrictMono fun i => y i) (y0 : y 0 = 0) (y1 : y n = 1) {v w : ι → ℝ} (hv : IsBlend v) (hw : IsBlend w)
    (mat : Matched M.x y n (2 / m) (1 / m) fun s => mix M.β v s - mix M.β w s) {ε : ℝ} (hε : ∀ g, M.calErr g ≤ ε) :
    |crossForm (M.lead γ) (mix M.err v) (mix M.β v) - (crossForm (M.lead γ) (mix M.err w) (mix M.β v) + crossForm (M.lead γ) (mix M.err v) (mix M.β w) - crossForm (M.lead γ) (mix M.err w) (mix M.β w))|
      ≤ 24 * ε * (1 / (m:ℝ)) ^ (1 + γ) := by
  have m0 : (0:ℝ) < 1 / m := by have : (0:ℝ) < m := by exact_mod_cast hm
                                positivity
  have hx : ∀ s, y 0 ≤ M.x s ∧ M.x s ≤ y n := fun s => by rw [y0, y1]; exact ⟨M.x_nonneg s, M.x_le_one s⟩
  have e := crossForm_gap (M.lead γ) (mix M.err v) (mix M.err w) (mix M.β v) (mix M.β w)
  have : ∀ a b c d : ℝ, a - (c + b - d) = a - b - c + d := fun a b c d => by ring
  rw [this, ← e]
  have err : ∑ s, |mix M.err v s - mix M.err w s| ≤ 2 * ε := by
    calc _ ≤ ∑ s, (|mix M.err v s| + |mix M.err w s|) := sum_le_sum fun s _ => abs_sub _ _
      _ ≤ _ := by rw [sum_add_distrib]; linarith [M.sum_err hv hε, M.sum_err hw hε]
  refine (crossForm_sup _ _ _ err (b := 6 * (2 / m) * (1 / m) ^ γ) (by positivity) fun s => mat.potential mono hx (by positivity) m0 h0 h1 (M.x s)).trans (le_of_eq ?_)
  rw [Real.rpow_add m0, Real.rpow_one]; ring

/-- **The smooth part loses little.** -/
lemma smooth_linear {y : ℕ → ℝ} {n m : ℕ} (hm : 1 ≤ m) (h0 : 0 < γ) (h1 : γ < 1) (mono : StrictMono fun i => y i) (y0 : y 0 = 0) (y1 : y n = 1) {v w : ι → ℝ}
    (mat : Matched M.x y n (2 / m) (1 / m) fun s => mix M.β v s - mix M.β w s) :
    2 * crossForm (M.far γ) (mix M.β w) (mix M.β v) - crossForm (M.far γ) (mix M.β w) (mix M.β w) - 48 * (1 / (m:ℝ)) ^ (2 + γ) ≤ crossForm (M.far γ) (mix M.β v) (mix M.β v) := by
  have m0 : (0:ℝ) < 1 / m := by have : (0:ℝ) < m := by exact_mod_cast hm
                                positivity
  have hx : ∀ s, y 0 ≤ M.x s ∧ M.x s ≤ y n := fun s => by rw [y0, y1]; exact ⟨M.x_nonneg s, M.x_le_one s⟩
  have e := crossForm_gap (M.far γ) (mix M.β v) (mix M.β w) (mix M.β v) (mix M.β w)
  have sy := crossForm_symm (M.far γ) (fun s t => by unfold far; rw [abs_sub_comm]) (mix M.β v) (mix M.β w)
  have en := mat.energy mono hx (by positivity) m0 h0 h1
  have f : ∑ s, (mix M.β v s - mix M.β w s) * ∑ t, (mix M.β v t - mix M.β w t) * |M.x s - M.x t| ^ (1 + γ) = crossForm (M.far γ) (fun s => mix M.β v s - mix M.β w s) fun s => mix M.β v s - mix M.β w s := by
    unfold crossForm; exact sum_congr rfl fun s _ => by rw [mul_sum]; exact sum_congr rfl fun t _ => by unfold far; ring
  rw [f, e, y0, y1] at en
  have p : 12 * (2 / (m:ℝ)) ^ 2 * (1 / m) ^ γ * (1 - 0) = 48 * (1 / (m:ℝ)) ^ (2 + γ) := by
    rw [Real.rpow_add m0, Real.rpow_two]; ring
  rw [p] at en
  linarith [(abs_le.1 en).1]

/-- **The energy is concave on blends.** -/
lemma far_convex (M : Score ι S) (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ (l : ι → ℝ) (Q : (ι → ℝ) → ℝ), ConvexOn ℝ Set.univ Q ∧ ∀ v, ∑ g, v g = 1 → crossForm (M.far γ) (mix M.β v) (mix M.β v) = ∑ g, v g * l g - Q v := by
  obtain ⟨c₂, -, h⟩ := power_spectrum h0 h1
  have k0 := power_kern_pos h0 h1
  set c := kern (powerDensity γ) fun _ => 1 with hc
  let φ := h.vec one_pos le_rfl
  let a := fun g => ∑ s, M.β g s • φ fun _ => M.x s
  refine ⟨fun g => 1 / c * ∑ s, M.β g s * ‖φ fun _ => M.x s‖ ^ 2, fun v => 1 / c * ‖blendVec a v‖ ^ 2, ?_, fun v hv => ?_⟩
  · have : ConvexOn ℝ Set.univ fun v => ‖blendVec a v‖ ^ 2 := ⟨convex_univ, fun v _ z _ p q hp hq hpq => by
      simp only [blendVec_comb, smul_eq_mul]
      have t := norm_add_le (p • blendVec a v) (q • blendVec a z)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at t
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      have : q = 1 - p := by linarith
      subst this
      nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (‖blendVec a v‖ - ‖blendVec a z‖))]⟩
    exact this.smul (one_div_nonneg.2 k0.le)
  · have e := h.energy_eq one_pos le_rfl (fun s _ => M.x s) M.β M.mass hv
    have f : energyOf (powerDensity γ) (fun s _ => M.x s) M.β v = c * crossForm (M.far γ) (mix M.β v) (mix M.β v) := by
      unfold energyOf crossForm; rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
      have : (fun _ : Fin 1 => M.x s) - (fun _ => M.x t) = fun _ => M.x s - M.x t := rfl
      rw [this, power_kern h0]; unfold far mix; ring
    rw [f] at e
    have : crossForm (M.far γ) (mix M.β v) (mix M.β v) = 1 / c * (c * crossForm (M.far γ) (mix M.β v) (mix M.β v)) := by field_simp
    rw [this, e, mul_sub, mul_sum]; congr 1; exact sum_congr rfl fun g _ => by ring

end Score

/-- Common cells for two laws. -/
lemma common_cells {x b : S → ℝ} {x' b' : T → ℝ} (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (hx' : ∀ s, 0 ≤ x' s ∧ x' s ≤ 1) (hb : ∀ s, 0 ≤ b s) (hb' : ∀ s, 0 ≤ b' s) (b1 : ∑ s, b s = 1) (b1' : ∑ s, b' s = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n : ℕ) (y : ℕ → ℝ), n + 1 ≤ 3 * m + 7 ∧ (StrictMono fun i => y i) ∧ y 0 = 0 ∧ y n = 1 ∧
      ∀ i < n, y (i + 1) - y i ≤ 1 / m ∧ lower x b (y (i + 1)) - upto x b (y i) ≤ 1 / m ∧ lower x' b' (y (i + 1)) - upto x' b' (y i) ≤ 1 / m := by
  classical
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨E, Ec, E01, hE⟩ := cut_set hx hb b1 hm
  obtain ⟨E', Ec', E01', hE'⟩ := cut_set hx' hb' b1' hm
  let G : Finset ℝ := (range (m + 1)).image fun i : ℕ => (i:ℝ) / m
  have Gm : ∀ i : ℕ, i ≤ m → (i:ℝ) / m ∈ G := fun i hi => mem_image.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩
  let P := G ∪ (E ∪ E')
  have Pc : P.card ≤ 3 * m + 7 := by
    have c : G.card ≤ m + 1 := card_image_le.trans (by simp)
    have d : (E ∪ E').card ≤ (m + 3) + (m + 3) := (card_union_le _ _).trans (Nat.add_le_add Ec Ec')
    have e : P.card ≤ (m + 1) + ((m + 3) + (m + 3)) := (card_union_le _ _).trans (Nat.add_le_add c d)
    refine e.trans (le_of_eq ?_); ring
  have P01 : ∀ e ∈ P, 0 ≤ e ∧ e ≤ 1 := fun e he => by
    rcases mem_union.1 he with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact ⟨by positivity, (div_le_one m0).2 (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))⟩
    · rcases mem_union.1 h with h | h
      exacts [E01 e h, E01' e h]
  have z0 : (0:ℝ) ∈ P := mem_union_left _ (by simpa using Gm 0 (Nat.zero_le m))
  have z1 : (1:ℝ) ∈ P := mem_union_left _ (by simpa [m0.ne'] using Gm m le_rfl)
  obtain ⟨n, p, nP, mono, p0, p1, inc, gap⟩ := sorted_points P01 z0 z1
  let y : ℕ → ℝ := fun i => if i ≤ n then p i else p n + (i - n : ℕ)
  have yl : ∀ i ≤ n, y i = p i := fun i hi => ite_eq_left hi
  refine ⟨n, y, nP.le.trans Pc, strictMono_nat_of_lt_succ fun i => ?_, by rw [yl 0 (Nat.zero_le n), p0], by rw [yl n le_rfl, p1], fun i hi => ?_⟩
  · rcases lt_trichotomy i n with h | rfl | h
    · rw [yl i h.le, yl (i + 1) h]; exact inc i h
    · rw [yl i le_rfl]; simp only [y]; rw [ite_eq_right (by omega)]
      have : ((i + 1 - i : ℕ) : ℝ) = 1 := by simp
      rw [this]; linarith
    · simp only [y]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have : i - n < i + 1 - n := by omega
      have : ((i - n : ℕ) : ℝ) < (i + 1 - n : ℕ) := by exact_mod_cast this
      linarith
  · rw [yl i hi.le, yl (i + 1) hi]
    have u0 : 0 ≤ p i := p0.ge.trans (mono (Nat.zero_le i))
    have u1 : p (i + 1) ≤ 1 := (mono hi).trans p1.le
    have lt := inc i hi
    have none := gap i hi
    refine ⟨?_, ?_, ?_⟩
    · by_contra c; push Not at c
      have f1 := Nat.lt_floor_add_one (p i * m)
      have f2 := Nat.floor_le (mul_nonneg u0 m0.le)
      set j := ⌊p i * m⌋₊
      have a : p i < ((j + 1 : ℕ) : ℝ) / m := by rw [lt_div_iff₀ m0]; push_cast; exact f1
      have b : ((j + 1 : ℕ) : ℝ) / m < p (i + 1) := by
        have : ((j + 1 : ℕ) : ℝ) / m ≤ p i + 1 / m := by rw [div_le_iff₀ m0]; push_cast; rw [add_mul, div_mul_cancel₀ _ m0.ne']; linarith
        linarith
      have jm : j + 1 ≤ m := by
        have := b.le.trans u1
        rw [div_le_one m0] at this; exact_mod_cast this
      exact none _ (mem_union_left _ (Gm _ jm)) ⟨a, b⟩
    · obtain ⟨e, -, e', -, h1, h2, h3⟩ := hE _ _ u0 lt u1 fun e he => none e (mem_union_right _ (mem_union_left _ he))
      linarith [lower_mono (x := x) hb h2, upto_mono (x := x) hb h1]
    · obtain ⟨e, -, e', -, h1, h2, h3⟩ := hE' _ _ u0 lt u1 fun e he => none e (mem_union_right _ (mem_union_right _ he))
      linarith [lower_mono (x := x') hb' h2, upto_mono (x := x') hb' h1]

/-- The numerators on a sparse blend. -/
lemma power_sparse {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ε : ℝ} (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {w : ι → ℝ} (hw : IsBlend w) {m : ℕ} (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 18 * m + 44 ∧ B.prev v = B.prev w ∧
      (∑ s, ∑ t, mix B.pos w s * mix B.neg w t * signPower γ (B.x s - B.x t)) - (∑ s, ∑ t, mix A.pos w s * mix A.neg w t * signPower γ (A.x s - A.x t)) ≤
        (∑ s, ∑ t, mix B.pos v s * mix B.neg v t * signPower γ (B.x s - B.x t)) - (∑ s, ∑ t, mix A.pos v s * mix A.neg v t * signPower γ (A.x s - A.x t)) + (24 * (1 / (m:ℝ)) ^ (2 + γ) + 48 * ε * (1 / (m:ℝ)) ^ (1 + γ)) := by
  obtain ⟨n, y, nm, mono, y0, y1, cells⟩ := common_cells (fun s => ⟨A.x_nonneg s, A.x_le_one s⟩) (fun s => ⟨B.x_nonneg s, B.x_le_one s⟩) (mix_nonneg A.β_nonneg hw.1) (mix_nonneg B.β_nonneg hw.1) (A.sum_β hw) (B.sum_β hw) hm
  obtain ⟨l, Q, cQ, eQ⟩ := A.far_convex h0.le h1
  let ℓ : Bool ⊕ (Bool × Fin 3 × Fin (n + 1)) → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl true => total
    | .inl false => lin fun g => ∑ s, B.pos g s
    | .inr (true, j, i) => lin fun g => ∑ s, A.β g s * A.test y i j s
    | .inr (false, j, i) => lin fun g => ∑ s, B.β g s * B.test y i j s
  let L : ι → ℝ := fun g => crossForm (B.far γ) (mix B.β w) (B.β g) + (crossForm (B.lead γ) (mix B.err w) (B.β g) + crossForm (B.lead γ) (B.err g) (mix B.β w))
    - (crossForm (A.lead γ) (mix A.err w) (A.β g) + crossForm (A.lead γ) (A.err g) (mix A.β w)) - l g / 2
  let G : (ι → ℝ) → ℝ := fun v => ∑ g, v g * L g + (1 / 2 : ℝ) • Q v
  have cG : ConvexOn ℝ Set.univ G := by
    have : ConvexOn ℝ Set.univ fun v : ι → ℝ => ∑ g, v g * L g := by simpa using lin_convex L 1
    exact this.add (cQ.smul (by norm_num))
  have hcv : Convex ℝ {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∀ j, ℓ j v = ℓ j w} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := mul_nonneg ha (hx.1 i); have := mul_nonneg hb (hy.1 i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · rw [map_add, map_smul, map_smul, hx.2 j, hy.2 j, ← add_smul, hab, one_smul]
  obtain ⟨v, v1, v2, v3, v4⟩ := sparse_of_convexOn ℓ (.inl true) (fun d hd hd0 => by simpa [ℓ] using sum_pos_of_ne_zero d hd hd0) G w hw.1 (cG.subset (Set.subset_univ _) hcv)
  have hv : IsBlend v := ⟨v1, by have := v2 (.inl true); simpa [ℓ, hw.2] using this⟩
  have hcard : Fintype.card (Bool ⊕ (Bool × Fin 3 × Fin (n + 1))) = 6 * (n + 1) + 2 := by simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]; ring
  have sA : ∀ i ≤ n, ∀ j, ∑ s, mix A.β v s * A.test y i j s = ∑ s, mix A.β w s * A.test y i j s := fun i hi j => by
    have := v2 (.inr (true, j, ⟨i, by omega⟩)); rw [sum_mix, sum_mix]; simpa [ℓ] using this
  have sB : ∀ i ≤ n, ∀ j, ∑ s, mix B.β v s * B.test y i j s = ∑ s, mix B.β w s * B.test y i j s := fun i hi j => by
    have := v2 (.inr (false, j, ⟨i, by omega⟩)); rw [sum_mix, sum_mix]; simpa [ℓ] using this
  have mA := Score.matched mono hv hw (fun i hi => ⟨(cells i hi).1, (cells i hi).2.1⟩) sA
  have mB := Score.matched mono hv hw (fun i hi => ⟨(cells i hi).1, (cells i hi).2.2⟩) sB
  have rA := abs_le.1 (Score.rough_linear hm h0 h1 mono y0 y1 hv hw mA hA)
  have rB := abs_le.1 (Score.rough_linear hm h0 h1 mono y0 y1 hv hw mB hB)
  have eB := Score.smooth_linear hm h0 h1 mono y0 y1 mB
  have form : ∀ u, ∑ g, u g = 1 → G u = crossForm (B.far γ) (mix B.β w) (mix B.β u) + (crossForm (B.lead γ) (mix B.err w) (mix B.β u) + crossForm (B.lead γ) (mix B.err u) (mix B.β w))
      - (crossForm (A.lead γ) (mix A.err w) (mix A.β u) + crossForm (A.lead γ) (mix A.err u) (mix A.β w)) - crossForm (A.far γ) (mix A.β u) (mix A.β u) / 2 := fun u hu => by
    rw [eQ u hu]; simp only [crossForm_mix_right _ _ u, crossForm_mix_left _ _ u]
    simp only [G, L, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, smul_eq_mul]
    have : ∑ g, u g * (l g / 2) = (∑ g, u g * l g) / 2 := by rw [sum_div]; exact sum_congr rfl fun g _ => by ring
    rw [this]; ring
  rw [form w hw.2, form v hv.2] at v4
  refine ⟨v, hv, by omega, by have := v2 (.inl false); simpa [ℓ, Score.prev] using this, ?_⟩
  rw [B.gain_num h0.le w hw.1, A.gain_num h0.le w hw.1, B.gain_num h0.le v hv.1, A.gain_num h0.le v hv.1]
  linarith [rA.1, rA.2, rB.1, rB.2]

/-- **The law for ranking metrics, upper bound.** -/
theorem ranking_law_upper {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (A : Score ι S) (B : Score ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {ρ ε : ℝ} (hρ : 0 < ρ) (r0 : ∀ g, ρ ≤ ∑ s, B.pos g s) (r1 : ∀ g, ∑ s, B.pos g s ≤ 1 - ρ)
    (hA : ∀ g, A.calErr g ≤ ε) (hB : ∀ g, B.calErr g ≤ ε) {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : ∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v - A.gain γ v ≤ D) {w : ι → ℝ} (hw : IsBlend w) :
    B.gain γ w - A.gain γ w ≤ D + 100000000 / ρ * ((k:ℝ) ^ (-(2 + γ)) + ε * (k:ℝ) ^ (-(1 + γ))) := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have range : ∀ v, IsBlend v → ρ ≤ B.prev v ∧ B.prev v ≤ 1 - ρ := fun v hv => by
    constructor
    · calc ρ = ∑ g, v g * ρ := by rw [← sum_mul, hv.2, one_mul]
        _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (r0 g) (hv.1 g)
    · calc _ ≤ ∑ g, v g * (1 - ρ) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (r1 g) (hv.1 g)
        _ = _ := by rw [← sum_mul, hv.2, one_mul]
  have ρ2 : ρ ≤ 1 / 2 := by have := range w hw; linarith
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra c; rw [not_nonempty_iff] at c; have := hw.2; simp at this
  have ε0 : 0 ≤ ε := (sum_nonneg fun s _ => abs_nonneg _).trans (hA g₀)
  have pAB : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB]
  by_cases small : k < 62
  · have one : IsBlend (Pi.single g₀ (1:ℝ)) := ⟨fun g => by by_cases h : g = g₀ <;> simp [Pi.single_apply, h], by simp⟩
    have c1 : (supp (Pi.single g₀ (1:ℝ))).card ≤ k := by
      refine le_trans ?_ hk
      rw [card_le_one]; intro a ha b hb
      simp [supp, Pi.single_apply] at ha hb; rw [ha, hb]
    have d := hD _ one c1
    have a1 := abs_le.1 (A.gain_abs h0.le hw); have a2 := abs_le.1 (B.gain_abs h0.le hw); have a3 := abs_le.1 (A.gain_abs h0.le one); have a4 := abs_le.1 (B.gain_abs h0.le one)
    have p : 1 / 238328 ≤ (k:ℝ) ^ (-(2 + γ)) := by
      have k62 : (k:ℝ) ≤ 62 := by exact_mod_cast small.le
      calc (1:ℝ) / 238328 = 62 ^ (-(3:ℝ)) := by rw [Real.rpow_neg (by norm_num)]; norm_num
        _ ≤ 62 ^ (-(2 + γ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos k0 k62 (by linarith)
    have q : 0 ≤ ε * (k:ℝ) ^ (-(1 + γ)) := by positivity
    have r : (100000000:ℝ) ≤ 100000000 / ρ := le_div_self (by norm_num) hρ (by linarith)
    have : 4 ≤ 100000000 / ρ * ((k:ℝ) ^ (-(2 + γ)) + ε * (k:ℝ) ^ (-(1 + γ))) := by nlinarith
    linarith
  · push Not at small
    set m := k / 62 with hm
    have m1 : 1 ≤ m := by omega
    have mk : (1:ℝ) / m ≤ 124 / k := by
      have : (k:ℝ) ≤ 124 * m := by exact_mod_cast (by omega : k ≤ 124 * m)
      have m0 : (0:ℝ) < m := by exact_mod_cast m1
      rw [div_le_div_iff₀ m0 k0]; linarith
    obtain ⟨v, hv, vk, pv, num⟩ := power_sparse h0 h1 A B hAB hA hB hw m1
    have d := hD v hv (by omega)
    set P := B.prev w * (1 - B.prev w) with hP
    have P0 : ρ / 2 ≤ P := by have := range w hw; rw [hP]; nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sub_nonneg.2 this.2)]
    have Pp : 0 < P := lt_of_lt_of_le (by positivity) P0
    unfold Score.gain at d ⊢
    rw [pAB, pv, ← sub_div] at d
    rw [pAB, ← sub_div]
    have up : ∀ q : ℝ, 0 ≤ q → q ≤ 3 → (1 / (m:ℝ)) ^ q ≤ 1906624 * (k:ℝ) ^ (-q) := fun q q0 q3 => by
      calc _ ≤ (124 / (k:ℝ)) ^ q := Real.rpow_le_rpow (by positivity) mk q0
        _ = 124 ^ q * (k:ℝ) ^ (-q) := by rw [Real.div_rpow (by norm_num) k0.le, Real.rpow_neg k0.le]; ring
        _ ≤ 124 ^ (3:ℝ) * (k:ℝ) ^ (-q) := by gcongr; norm_num
        _ = _ := by norm_num
    have up2 : (1 / (m:ℝ)) ^ (1 + γ) ≤ 15376 * (k:ℝ) ^ (-(1 + γ)) := by
      calc _ ≤ (124 / (k:ℝ)) ^ (1 + γ) := Real.rpow_le_rpow (by positivity) mk (by linarith)
        _ = 124 ^ (1 + γ) * (k:ℝ) ^ (-(1 + γ)) := by rw [Real.div_rpow (by norm_num) k0.le, Real.rpow_neg k0.le]; ring
        _ ≤ 124 ^ (2:ℝ) * (k:ℝ) ^ (-(1 + γ)) := by gcongr <;> linarith
        _ = _ := by norm_num
    have u1 := up (2 + γ) (by linarith) (by linarith)
    have u2 := mul_le_mul_of_nonneg_left up2 ε0
    set a := (k:ℝ) ^ (-(2 + γ)); set b := (k:ℝ) ^ (-(1 + γ))
    have a0 : 0 ≤ a := by positivity
    have b0 : 0 ≤ ε * b := by positivity
    have total : 24 * (1 / (m:ℝ)) ^ (2 + γ) + 48 * ε * (1 / (m:ℝ)) ^ (1 + γ) ≤ 50000000 * (a + ε * b) := by nlinarith
    have last : 50000000 * (a + ε * b) / P ≤ 100000000 / ρ * (a + ε * b) := by
      calc _ ≤ 50000000 * (a + ε * b) / (ρ / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) P0
        _ = _ := by field_simp; ring
    refine le_trans ?_ (add_le_add d last)
    rw [← add_div]; exact div_le_div_of_nonneg_right (num.trans (by linarith)) Pp.le

/-- **The lower bound with few points.** The family below has scores in `4 k + 3` points. -/
theorem ranking_law_points {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), Fintype.card S = 4 * k + 3 ∧ (∀ g, ∑ s, A.pos g s = 1 / 2 ∧ ∑ s, B.pos g s = 1 / 2) ∧ (∀ g, A.calErr g = 0 ∧ B.calErr g = 0) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧ ∃ w, IsBlend w ∧ c * (k:ℝ) ^ (-(2 + γ)) ≤ B.gain γ w - A.gain γ w := by
  obtain ⟨c₂, c2, h⟩ := power_spectrum h0 h1
  obtain ⟨c, c0, hc⟩ := kernel_law_atoms (d := 1) (σ := (2 + γ) / 2) (c₁ := 1) le_rfl (by push_cast; linarith) one_pos c2
  have K0 := power_kern_pos h0 h1
  set K := kern (powerDensity γ) fun _ => 1 with hK
  refine ⟨2 * c / K, by positivity, fun k hk => ?_⟩
  obtain ⟨ι, S, i1, i2, x, β, α, points, cube, pos, mass, mean, no, w, hw, win⟩ := hc _ h k hk
  let mk : (f : ι → S → ℝ) → (∀ g s, 0 ≤ f g s) → (∀ g, ∑ s, f g s = 1) → Score ι S := fun f f0 f1 =>
    { x := fun s => x s 0, pos := fun g s => f g s * x s 0, neg := fun g s => f g s * (1 - x s 0), x_nonneg := fun s => (cube s 0).1, x_le_one := fun s => (cube s 0).2
      pos_nonneg := fun g s => mul_nonneg (f0 g s) (cube s 0).1, neg_nonneg := fun g s => mul_nonneg (f0 g s) (sub_nonneg.2 (cube s 0).2)
      mass := fun g => (sum_congr rfl fun s _ => by ring).trans (f1 g) }
  have gain : ∀ (f : ι → S → ℝ) (f0 : ∀ g s, 0 ≤ f g s) (f1 : ∀ g, ∑ s, f g s = 1), (∀ g, ∑ s, f g s * x s 0 = 1 / 2) → ∀ v, IsBlend v → (mk f f0 f1).gain γ v = 2 / K * energyOf (powerDensity γ) x f v := fun f f0 f1 fm v hv => by
    have b : ∀ g s, (mk f f0 f1).β g s = f g s := fun g s => by show f g s * x s 0 + f g s * (1 - x s 0) = _; ring
    have e : ∀ g s, (mk f f0 f1).err g s = 0 := fun g s => by unfold Score.err; rw [b]; show f g s * x s 0 - x s 0 * f g s = 0; ring
    have p : (mk f f0 f1).prev v = 1 / 2 := by
      show ∑ g, v g * ∑ s, f g s * x s 0 = _
      simp only [fm]; rw [← sum_mul, hv.2, one_mul]
    unfold Score.gain
    rw [(mk f f0 f1).gain_num h0 v hv.1, p]
    have z : crossForm ((mk f f0 f1).lead γ) (mix (mk f f0 f1).err v) (mix (mk f f0 f1).β v) = 0 := by unfold crossForm mix; simp [e]
    have en : energyOf (powerDensity γ) x f v = K * crossForm ((mk f f0 f1).far γ) (mix (mk f f0 f1).β v) (mix (mk f f0 f1).β v) := by
      unfold energyOf crossForm mix; simp only [b]
      rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
      have : x s - x t = fun _ => x s 0 - x t 0 := by funext i; rw [Subsingleton.elim i 0]; rfl
      rw [this, power_kern h0]
      show _ = K * (_ * |x s 0 - x t 0| ^ (1 + γ)); ring
    rw [z, en]; field_simp; norm_num
  have cal : ∀ (f : ι → S → ℝ) (f0 : ∀ g s, 0 ≤ f g s) (f1 : ∀ g, ∑ s, f g s = 1) (g), (mk f f0 f1).calErr g = 0 := fun f f0 f1 g => sum_eq_zero fun s _ => by
    rw [abs_eq_zero]; show f g s * x s 0 - x s 0 * (f g s * x s 0 + f g s * (1 - x s 0)) = 0; ring
  have gA := gain α (fun g s => (pos g s).2) (fun g => (mass g).2) fun g => (mean g 0).2
  have gB := gain β (fun g s => (pos g s).1) (fun g => (mass g).1) fun g => (mean g 0).1
  refine ⟨ι, S, i1, i2, mk α (fun g s => (pos g s).2) fun g => (mass g).2, mk β (fun g s => (pos g s).1) fun g => (mass g).1, by
    have : ⌈2 * (k:ℝ)⌉₊ = 2 * k := by exact_mod_cast Nat.ceil_natCast (R := ℝ) (2 * k)
    rw [points]; norm_num [this]; ring, fun g => ⟨(mean g 0).2, (mean g 0).1⟩, fun g => ⟨cal α (fun g s => (pos g s).2) (fun g => (mass g).2) g, cal β (fun g s => (pos g s).1) (fun g => (mass g).1) g⟩, fun v hv hs => ?_, w, hw, ?_⟩
  · rw [gA v hv, gB v hv]; exact mul_le_mul_of_nonneg_left (by linarith [no v hv hs]) (by positivity)
  · rw [gA w hw, gB w hw, ← mul_sub]
    have : -(2 * ((2 + γ) / 2) / ((1:ℕ):ℝ)) = -(2 + γ) := by push_cast; ring
    rw [this] at win
    calc _ = 2 / K * (c * (k:ℝ) ^ (-(2 + γ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left win (by positivity)

/-- **The law for ranking metrics, lower bound without calibration error.** Both scores are calibrated, and all outcome rates are one half. -/
theorem ranking_law_lower {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), (∀ g, ∑ s, A.pos g s = 1 / 2 ∧ ∑ s, B.pos g s = 1 / 2) ∧ (∀ g, A.calErr g = 0 ∧ B.calErr g = 0) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧ ∃ w, IsBlend w ∧ c * (k:ℝ) ^ (-(2 + γ)) ≤ B.gain γ w - A.gain γ w := by
  obtain ⟨c, c0, H⟩ := ranking_law_points h0 h1
  exact ⟨c, c0, fun k hk => by
    obtain ⟨ι, S, i1, i2, A, B, -, rest⟩ := H k hk
    exact ⟨ι, S, i1, i2, A, B, rest⟩⟩

end BlendAudit
