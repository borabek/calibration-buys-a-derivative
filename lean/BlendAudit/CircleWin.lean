import BlendAudit.CircleOrder

/-!
# The win that sparse blends hide, up to a constant

If a sparse blend is close to `w` up to a constant, then `B` does not win on `w` by much more than on that blend. For groups in cyclic order this gives `D + 1 / (6 k²)`.
-/

open Finset MeasureTheory

namespace BlendAudit

section general
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
include hAB

/-- The quantisation identity for what `B` lacks. It holds for every outcome rate of `v`, also for zero and one. -/
theorem lack_at_maximiser {w : ι → ℝ} (hw : IsBlend w) (w0 : 0 < B.prev w) (w1 : B.prev w < 1)
    (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {v : ι → ℝ} (hv : IsBlend v) (hs : ∀ g, w g = 0 → v g = 0) :
    lack A B (B.auroc w - A.auroc w) v = lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - lawDist A.x (mix A.toScore.β v) (mix A.toScore.β w) -
        2 * (B.auroc w - A.auroc w) * (B.prev v - B.prev w) ^ 2 := by
  classical
  set t := B.auroc w - A.auroc w with ht
  obtain ⟨L, hL⟩ := lack_line A B t v w
  have z : lack A B t w = 0 := by rw [lack_eq A B hAB t hw w0 w1, ← ht, sub_self, mul_zero]
  have ne : (univ.filter fun g => w g ≠ 0).Nonempty := by
    by_contra hne
    have : ∀ g, w g = 0 := fun g => by
      by_contra hg; exact hne ⟨g, by simp [hg]⟩
    have := hw.2; simp_all
  obtain ⟨g₀, m0, mn⟩ := exists_min_image _ w ne
  have pos : 0 < w g₀ := lt_of_le_of_ne (hw.1 g₀) (Ne.symm (by simpa using m0))
  have v_le : ∀ g, v g ≤ 1 := fun g => by rw [← hv.2]; exact single_le_sum (fun i _ => hv.1 i) (mem_univ g)
  have w_le : ∀ g, w g ≤ 1 := fun g => by rw [← hw.2]; exact single_le_sum (fun i _ => hw.1 i) (mem_univ g)
  have blend : ∀ s, -(w g₀) ≤ s → s ≤ w g₀ → IsBlend fun g => w g + s * (v g - w g) := fun s s1 s2 => by
    refine ⟨fun g => ?_, by rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hv.2, hw.2]; ring⟩
    by_cases hg : w g = 0
    · simp [hg, hs g hg]
    have k : w g₀ ≤ w g := mn g (by simp [hg])
    have a := hv.1 g; have b := v_le g; have c := w_le g; have d := w_le g₀
    rcases le_total 0 s with n | n
    · nlinarith [mul_nonneg n a, mul_nonneg (sub_nonneg.2 (s2.trans d)) (hw.1 g)]
    · nlinarith [mul_nonneg (neg_nonneg.2 n) (hw.1 g), mul_nonneg (neg_nonneg.2 n) (sub_nonneg.2 b)]
  have L0 := no_linear_term pos fun s s1 s2 => by
    have := lack_nonneg A B hAB H (blend s s1 s2)
    rw [hL s, z, zero_add] at this; exact this
  have one := hL 1
  have ev : (fun g => w g + 1 * (v g - w g)) = v := by funext g; ring
  rw [ev, z, L0] at one
  rw [one]; ring

/-- **Close up to a constant is enough.** Let `w` maximise the win, with outcome rate `1/2`, and let `B` win by at most `D ≥ 0` on `v`. -/
theorem win_le_near {w : ι → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2)
    (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {v : ι → ℝ} (hv : IsBlend v) (hs : ∀ g, w g = 0 → v g = 0) {D : ℝ} (hD : 0 ≤ D) (Hv : 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    {c E : ℝ} (hE : ∫ t in (0:ℝ)..1, (upto B.x (mix B.toScore.β v) t - upto B.x (mix B.toScore.β w) t - c) ^ 2 ≤ E) :
    B.auroc w - A.auroc w ≤ D + 2 * E := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have E0 : 0 ≤ E := (intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _).trans hE
  by_contra hlt
  push Not at hlt
  have tD : D < B.auroc w - A.auroc w := by linarith
  have id := lack_at_maximiser A B hAB hw (by rw [half]; norm_num) (by rw [half]; norm_num) H hv hs
  set t := B.auroc w - A.auroc w with ht
  have nv := nice_upto B.toScore.x (mix B.toScore.β v); have nw := nice_upto B.toScore.x (mix B.toScore.β w)
  have nd := nv.sub nw
  have mean : ∫ t in (0:ℝ)..1, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) = B.prev w - B.prev v := by
    rw [intervalIntegral.integral_sub nv.integrable nw.integrable, mean_upto B hv, mean_upto B hw]; ring
  have ex : ∫ t in (0:ℝ)..1, (upto B.x (mix B.toScore.β v) t - upto B.x (mix B.toScore.β w) t - c) ^ 2 =
      lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) - 2 * c * (B.prev w - B.prev v) + c ^ 2 := by
    have : ∀ t, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t - c) ^ 2 =
        ((upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) * (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t) -
          2 * c * (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t)) + c ^ 2 := fun t => by ring
    show ∫ t in (0:ℝ)..1, (upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t - c) ^ 2 = _
    simp only [this]
    rw [intervalIntegral.integral_add (((nd.mul nd).sub ((Nice.const _).mul nd)).integrable) (Nice.const _).integrable,
      intervalIntegral.integral_sub (nd.mul nd).integrable ((Nice.const _).mul nd).integrable, intervalIntegral.integral_const_mul, mean]
    simp [lawDist]; rfl
  rw [ex] at hE
  have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  have r0 : 0 ≤ B.prev v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (B.rate_nonneg g)
  have r1 : B.prev v ≤ 1 := by
    rw [← sub_nonneg, B.one_sub_prev hv]
    exact sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sum_nonneg fun s _ => B.neg_nonneg g s)
  have low : 2 * (B.prev v * (1 - B.prev v)) * (t - D) ≤ lack A B t v := by
    obtain ⟨a0, a1, a2⟩ := energy_le_rate A hv
    obtain ⟨b0, b1, b2⟩ := energy_le_rate B hv
    rw [hprev] at a1 a2
    rcases r0.eq_or_lt with z | p0
    · rw [lack, ← z]; rw [← z] at a1 b1; linarith
    rcases r1.eq_or_lt with o | p1
    · rw [lack, o]; rw [o] at a2 b2; linarith
    rw [lack_eq A B hAB t hv p0 p1]
    exact mul_le_mul_of_nonneg_left (by linarith [Hv p0 p1]) (by have := mul_pos p0 (sub_pos.2 p1); linarith)
  rw [id] at low
  rw [half] at low hE dA
  nlinarith [sq_nonneg (c - (1 / 2 - B.prev v)), mul_nonneg hD (sq_nonneg (B.prev v - 1 / 2))]

end general

/-- Groups in cyclic order, with a linear function `L` of the blend added. After adding a constant `z g` to the distribution function of each group, they decrease along the list, and in total by at most one. Then some blend of at
most `k` groups is within `1 / (12 k²)` of `w`, up to a constant. Here `x` are the values of a score and `β g` is its law in group `g`. -/
theorem circle_quantise_along {N : ℕ} {S : Type*} [Fintype S] (x : S → ℝ) (β : Fin (N + 1) → S → ℝ) (z : Fin (N + 1) → ℝ)
    (down : ∀ (i : Fin N) t, upto x (β i.succ) t + z i.succ ≤ upto x (β i.castSucc) t + z i.castSucc) (close : ∀ t, upto x (β 0) t + z 0 ≤ upto x (β (Fin.last N)) t + z (Fin.last N) + 1)
    {w : Fin (N + 1) → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) (L : Fin (N + 1) → ℝ) :
    ∃ (v : Fin (N + 1) → ℝ) (c : ℝ), IsBlend v ∧ (supp v).card ≤ k ∧ (∀ g, w g = 0 → v g = 0) ∧ (∫ t in (0:ℝ)..1, (upto x (mix β v) t - upto x (mix β w) t - c) ^ 2) + ∑ i, (v i - w i) * L i ≤ 1 / (12 * k ^ 2) := by
  classical
  let w' : ℕ → ℝ := fun i => if h : i < N + 1 then w ⟨i, h⟩ else 0
  let W : ℕ → ℝ := fun g => ∑ i ∈ range g, w' i
  let Φ : ℕ → ℝ → ℝ := fun g t => if h : g < N + 1 then upto x (β ⟨g, h⟩) t + z ⟨g, h⟩ else 0
  have w0 : ∀ i, 0 ≤ w' i := fun i => by simp only [w']; split_ifs; exacts [hw.1 _, le_rfl]
  have wi : ∀ i : Fin (N + 1), w' i = w i := fun i => dif_pos i.2
  have Φi : ∀ (i : Fin (N + 1)) t, Φ i t = upto x (β i) t + z i := fun i t => dif_pos i.2
  have Wn : W (N + 1) = 1 := by simp only [W]; rw [Finset.sum_range]; simp only [wi]; exact hw.2
  have Wm : Monotone W := fun a b h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => w0 i
  have Ws : ∀ g, W (g + 1) - W g = w' g := fun g => by simp only [W, sum_range_succ]; ring
  have nΦ : ∀ g, Nice (Φ g) := fun g => by
    by_cases h : g < N + 1
    · have : Φ g = fun t => upto x (β ⟨g, h⟩) t + z ⟨g, h⟩ := by funext t; exact dif_pos h
      rw [this]; exact (nice_upto _ _).add (Nice.const _)
    · have : Φ g = fun _ => 0 := by funext t; exact dif_neg h
      rw [this]; exact Nice.const 0
  obtain ⟨U, c, Un, Um, Us, Uc, Ud⟩ := circle_rounding_along N k hk W (by simp [W]) Wn Wm Φ nΦ
    (fun g hg t => by have := down ⟨g, hg⟩ t; have a := Φi (Fin.succ ⟨g, hg⟩) t; have b := Φi (Fin.castSucc ⟨g, hg⟩) t; simp only [Fin.val_succ, Fin.val_castSucc] at a b; rw [a, b]; exact this)
    (fun t => by have a := Φi 0 t; have b := Φi (Fin.last N) t; simp only [Fin.val_zero, Fin.val_last] at a b; rw [a, b]; exact close t) fun g => if h : g < N + 1 then L ⟨g, h⟩ else 0
  let v : Fin (N + 1) → ℝ := fun i => U (i + 1) - U i
  have hv : IsBlend v := ⟨fun i => sub_nonneg.2 (Um i), by
    have := Finset.sum_range (n := N + 1) fun i => U (i + 1) - U i
    rw [sum_range_sub, Un] at this; exact this.symm⟩
  refine ⟨v, c - ∑ i, (v i - w i) * z i, hv, ?_, fun g hg => ?_, ?_⟩
  · refine le_trans (card_le_card_of_injOn (fun i : Fin (N + 1) => (i : ℕ)) (fun i hi => ?_) fun a _ b _ h => Fin.ext h) Uc
    have : v i ≠ 0 := by simpa [supp] using hi
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]; exact ⟨i.2, sub_ne_zero.1 this⟩
  · have : W (g + 1) = W g := by have := Ws g; rw [wi, hg] at this; linarith
    simp only [v, Us _ _ this, sub_self]
  · have diff : ∀ t, upto x (mix β v) t - upto x (mix β w) t - (c - ∑ i, (v i - w i) * z i) = ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t - c := fun t => by
      have : ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * Φ g t = ∑ i, (v i - w i) * upto x (β i) t + ∑ i, (v i - w i) * z i := by
        rw [Finset.sum_range, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Ws, wi, Φi]; ring
      rw [this, upto_mix, upto_mix, ← sum_sub_distrib]
      simp only [sub_mul]; ring
    have lin : ∑ g ∈ range (N + 1), ((U (g + 1) - U g) - (W (g + 1) - W g)) * (if h : g < N + 1 then L ⟨g, h⟩ else 0) = ∑ i, (v i - w i) * L i := by
      rw [Finset.sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [Ws, wi, dif_pos i.2]
    simp only [diff]; rw [← lin]; exact Ud

/-- **Groups in cyclic order.** After adding a constant `z g` to the distribution function of each group, they decrease along the list, and in total by at most one. Then some blend of at
most `k` groups is within `1 / (12 k²)` of `w`, up to a constant. -/
theorem circle_quantise {N : ℕ} {S : Type*} [Fintype S] (x : S → ℝ) (β : Fin (N + 1) → S → ℝ) (z : Fin (N + 1) → ℝ)
    (down : ∀ (i : Fin N) t, upto x (β i.succ) t + z i.succ ≤ upto x (β i.castSucc) t + z i.castSucc) (close : ∀ t, upto x (β 0) t + z 0 ≤ upto x (β (Fin.last N)) t + z (Fin.last N) + 1)
    {w : Fin (N + 1) → ℝ} (hw : IsBlend w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (v : Fin (N + 1) → ℝ) (c : ℝ), IsBlend v ∧ (supp v).card ≤ k ∧ (∀ g, w g = 0 → v g = 0) ∧ ∫ t in (0:ℝ)..1, (upto x (mix β v) t - upto x (mix β w) t - c) ^ 2 ≤ 1 / (12 * k ^ 2) := by
  obtain ⟨v, c, a, b, d, e⟩ := circle_quantise_along x β z down close hw hk fun _ => 0
  exact ⟨v, c, a, b, d, by simpa using e⟩

/-- **The win for ordered groups.** The laws of `B` stand in cyclic order, `w` maximises the win of `B` and has outcome rate `1/2`. If `B` wins by at most `D ≥ 0` on every blend of at most `k`
groups, it wins by at most `D + 1 / (6 k²)` on every blend. -/
theorem circle_order_law {N : ℕ} {S T : Type*} [Fintype S] [Fintype T] (A : Model (Fin (N + 1)) S) (B : Model (Fin (N + 1)) T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (z : Fin (N + 1) → ℝ)
    (down : ∀ (i : Fin N) t, upto B.x (B.toScore.β i.succ) t + z i.succ ≤ upto B.x (B.toScore.β i.castSucc) t + z i.castSucc)
    (close : ∀ t, upto B.x (B.toScore.β 0) t + z 0 ≤ upto B.x (B.toScore.β (Fin.last N)) t + z (Fin.last N) + 1)
    {w : Fin (N + 1) → ℝ} (hw : IsBlend w) (half : B.prev w = 1 / 2) (H : ∀ v, IsBlend v → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ B.auroc w - A.auroc w)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D) (few : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) :
    B.auroc w - A.auroc w ≤ D + 1 / (6 * k ^ 2) := by
  obtain ⟨v, c, hv, hc, hs, hE⟩ := circle_quantise B.x B.toScore.β z down close hw hk
  refine (win_le_near A B hAB hw half H hv hs hD (few v hv hc) hE).trans (le_of_eq ?_)
  have : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp; ring

end BlendAudit
