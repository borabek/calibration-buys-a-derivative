import BlendAudit.Reversal

/-!
# From a gap to a reversal

If `B` wins by more on one blend than on others, a fixed handicap `τ` can be taken from it on every blend. All people keep a compressed score with probability one half.
The others get a score that does not depend on the group, and there `A` separates slightly better than `B`.
-/

open Finset

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Four extra scores around `1/8` and `7/8`, moved by `τ`. -/
noncomputable def side (τ : ℝ) : Fin 4 → ℝ := ![1 / 8 - τ, 1 / 8 + τ, 7 / 8 - τ, 7 / 8 + τ]

lemma side_mem {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) (e : Fin 4) : 0 ≤ side τ e ∧ side τ e ≤ 1 := by
  fin_cases e <;> simp [side] <;> constructor <;> linarith

lemma side_far {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) {z : ℝ} (z0 : 1 / 4 ≤ z) (z1 : z ≤ 3 / 4) : ∑ e, |z - side τ e| = 3 / 2 := by
  simp only [Fin.sum_univ_four, side]
  simp only [Matrix.cons_val]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

lemma side_side {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) : ∑ e, ∑ e', |side τ e - side τ e'| = 6 + 8 * τ := by
  simp only [Fin.sum_univ_four, side]
  simp only [Matrix.cons_val]
  simp only [sub_self, abs_zero]
  rw [abs_of_nonpos (by linarith : 1 / 8 - τ - (1 / 8 + τ) ≤ 0), abs_of_nonpos (by linarith : 1 / 8 - τ - (7 / 8 - τ) ≤ 0), abs_of_nonpos (by linarith : 1 / 8 - τ - (7 / 8 + τ) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 1 / 8 + τ - (1 / 8 - τ)), abs_of_nonpos (by linarith : 1 / 8 + τ - (7 / 8 - τ) ≤ 0), abs_of_nonpos (by linarith : 1 / 8 + τ - (7 / 8 + τ) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 7 / 8 - τ - (1 / 8 - τ)), abs_of_nonneg (by linarith : 0 ≤ 7 / 8 - τ - (1 / 8 + τ)), abs_of_nonpos (by linarith : 7 / 8 - τ - (7 / 8 + τ) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ 7 / 8 + τ - (1 / 8 - τ)), abs_of_nonneg (by linarith : 0 ≤ 7 / 8 + τ - (1 / 8 + τ)), abs_of_nonneg (by linarith : 0 ≤ 7 / 8 + τ - (7 / 8 - τ))]
  ring

/-- With probability one half the score is compressed to `[1/4, 3/4]`, otherwise it is one of the four extra scores. -/
noncomputable def diluted (M : Model ι S) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) : Model ι (S ⊕ Fin 4) :=
  calibratedModel (Sum.elim (fun s => 1 / 4 + M.x s / 2) (side τ)) (fun g => Sum.elim (fun s => M.β g s / 2) fun _ => 1 / 8)
    (by rintro (s | e)
        · have := M.x_nonneg s; simp only [Sum.elim_inl]; linarith
        · exact (side_mem h0 h1 e).1)
    (by rintro (s | e)
        · have := M.x_le_one s; simp only [Sum.elim_inl]; linarith
        · exact (side_mem h0 h1 e).2)
    (by rintro g (s | e)
        · have := M.β_nonneg g s; simp only [Sum.elim_inl]; linarith
        · simp only [Sum.elim_inr]; norm_num)
    (fun g => by
      have : ∑ s, M.β g s = 1 := M.mass g
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_div, this]; norm_num)

lemma diluted_rate (M : Model ι S) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) (g : ι) : ∑ s, (diluted M h0 h1).pos g s = 1 / 2 := by
  have m : ∑ s, M.β g s = 1 := M.mass g
  have p : ∑ s, M.x s * M.β g s = 1 / 2 := by rw [← hM g]; exact sum_congr rfl fun s _ => (M.calibrated g s).symm
  show ∑ s, Sum.elim (fun s => 1 / 4 + M.x s / 2) (side τ) s * Sum.elim (fun s => M.β g s / 2) (fun _ => 1 / 8) s = 1 / 2
  have e : ∀ s, (1 / 4 + M.x s / 2) * (M.β g s / 2) = M.β g s / 8 + M.x s * M.β g s / 4 := fun s => by ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e, sum_add_distrib, ← sum_div, m, p, Fin.sum_univ_four, side]
  simp only [Matrix.cons_val]; ring

lemma diluted_gini (M : Model ι S) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) {v : ι → ℝ} (hv : IsBlend v) : (diluted M h0 h1).gini v = M.gini v / 8 + 9 / 32 + τ / 8 := by
  have b : ∀ g s, (diluted M h0 h1).β g s = Sum.elim (fun s => M.β g s / 2) (fun _ => 1 / 8) s := fun g s => by
    show Sum.elim (fun s => 1 / 4 + M.x s / 2) (side τ) s * _ + (1 - Sum.elim (fun s => 1 / 4 + M.x s / 2) (side τ) s) * _ = _
    ring
  have bl : ∀ s, (diluted M h0 h1).βw v (.inl s) = M.βw v s / 2 := fun s => by
    simp only [Model.βw, b, Sum.elim_inl, sum_div]; exact sum_congr rfl fun g _ => by ring
  have br : ∀ e, (diluted M h0 h1).βw v (.inr e) = 1 / 8 := fun e => by
    simp only [Model.βw, b, Sum.elim_inr, ← sum_mul, hv.2, one_mul]
  have xl : ∀ s, (diluted M h0 h1).x (.inl s) = 1 / 4 + M.x s / 2 := fun _ => rfl
  have xr : ∀ e, (diluted M h0 h1).x (.inr e) = side τ e := fun _ => rfl
  have far : ∀ s, ∑ e, |1 / 4 + M.x s / 2 - side τ e| = 3 / 2 := fun s => side_far h0 h1 (by have := M.x_nonneg s; linarith) (by have := M.x_le_one s; linarith)
  have one := M.sum_βw hv
  have p1 : ∑ s, ∑ t, |1 / 4 + M.x s / 2 - (1 / 4 + M.x t / 2)| * (M.βw v s / 2) * (M.βw v t / 2) = M.gini v / 8 := by
    rw [Model.gini, sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [show 1 / 4 + M.x s / 2 - (1 / 4 + M.x t / 2) = (M.x s - M.x t) / 2 by ring, abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]; ring
  have p2 : ∑ s, ∑ e, |1 / 4 + M.x s / 2 - side τ e| * (M.βw v s / 2) * (1 / 8) = 3 / 32 := by
    have : ∀ s, ∑ e, |1 / 4 + M.x s / 2 - side τ e| * (M.βw v s / 2) * (1 / 8) = M.βw v s * (3 / 32) := fun s => by
      rw [← sum_mul, ← sum_mul, far]; ring
    rw [sum_congr rfl fun s _ => this s, ← sum_mul, one, one_mul]
  have p3 : ∑ e, ∑ s, |side τ e - (1 / 4 + M.x s / 2)| * (1 / 8) * (M.βw v s / 2) = 3 / 32 := by
    rw [sum_comm, ← p2]
    exact sum_congr rfl fun s _ => sum_congr rfl fun e _ => by rw [abs_sub_comm]; ring
  have p4 : ∑ e, ∑ e', |side τ e - side τ e'| * (1 / 8) * (1 / 8) = 3 / 32 + τ / 8 := by
    simp only [← sum_mul]; rw [side_side h0 h1]; ring
  rw [Model.gini]
  simp only [Fintype.sum_sum_type, xl, xr, bl, br, sum_add_distrib]
  rw [p1, p2, p3, p4]; ring

lemma win_half (M : Model ι S) (hM : ∀ g, ∑ s, M.pos g s = 1 / 2) {v : ι → ℝ} (hv : IsBlend v) : M.auroc v = 1 / 2 + M.gini v := by
  have hp : M.prev v = 1 / 2 := by simp only [Model.prev, hM, ← sum_mul, hv.2, one_mul]
  rw [M.auroc_gini hv (by rw [hp]; norm_num) (by rw [hp]; norm_num), hp]; norm_num

/-- **A handicap for `B`.** At outcome rate one half in all groups there are new calibrated scores for which the win of `B` is `(win - τ) / 8` on every blend. -/
theorem handicap (A : Model ι S) (B : Model ι T) (hA : ∀ g, ∑ s, A.pos g s = 1 / 2) (hB : ∀ g, ∑ s, B.pos g s = 1 / 2) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 8) :
    ∃ (A' : Model ι (S ⊕ Fin 4)) (B' : Model ι (T ⊕ Fin 4)), (∀ g, ∑ s, A'.pos g s = 1 / 2) ∧ (∀ g, ∑ s, B'.pos g s = 1 / 2) ∧
      ∀ v, IsBlend v → B'.auroc v - A'.auroc v = (B.auroc v - A.auroc v - τ) / 8 := by
  have z : (0:ℝ) ≤ 0 := le_rfl
  have z1 : (0:ℝ) ≤ 1 / 8 := by norm_num
  refine ⟨diluted A h0 h1, diluted B z z1, diluted_rate A h0 h1 hA, diluted_rate B z z1 hB, fun v hv => ?_⟩
  rw [win_half _ (diluted_rate A h0 h1 hA) hv, win_half _ (diluted_rate B z z1 hB) hv, win_half A hA hv, win_half B hB hv, diluted_gini A h0 h1 hv, diluted_gini B z z1 hv]
  ring

end BlendAudit
