import BlendAudit.LowerCalibrated
import BlendAudit.Shift
import BlendAudit.SharpLower

/-!
# Scores whose places belong to groups

`K` places are spread evenly over the unit interval. Every place belongs to one group, every group owns `c` places, and the picture is symmetric.
In each group the score is uniform on the places of the group. The AUROC of a blend is then a sum of squares of partial sums of its weights along the places.
A second score with three values turns this into a gap: a blend loses against `w` in proportion to its distance from `w`.
-/

open Finset

namespace BlendAudit

variable {n : ℕ} (K c : ℕ) (own : ℕ → Fin n)

/-- Sum of the weights of the owners of the first `k` places. -/
def run (z : Fin n → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, z (own m)

/-- The mass of a group sits on its own places. -/
noncomputable def owned (g : Fin n) (i : Fin K) : ℝ := if own i = g then 1 / (c:ℝ) else 0

variable {K c own}

lemma low_fin (k : Fin (K + 1)) (f : ℕ → ℝ) : low K k (fun i => f i) = ∑ m ∈ range k, f m := by
  rw [low_apply, Fin.sum_univ_eq_sum_range (fun m => if m < k.val then f m else 0) K, ← sum_filter]
  congr 1
  ext m; simp only [mem_filter, mem_range]; have := k.2; omega

variable (K c own) in
/-- The centred distribution function of a blend behind `k` places. -/
noncomputable def dev (v : Fin n → ℝ) (k : Fin (K + 1)) : ℝ := run own v k / c - 1 / 2

/-- What is assumed of the owners. -/
structure Fair (K c : ℕ) (own : ℕ → Fin n) : Prop where
  pos : 0 < c
  count : ∀ g, ((range K).filter fun m => own m = g).card = c
  mirror : ∀ m < K, own (K - 1 - m) = own m

namespace Fair
variable (H : Fair K c own)
include H

lemma sum_owned (g : Fin n) : ∑ i, owned K c own g i = 1 := by
  have c0 : (c:ℝ) ≠ 0 := by have := H.pos; positivity
  simp only [owned]
  rw [Fin.sum_univ_eq_sum_range (fun m => if own m = g then 1 / (c:ℝ) else 0) K, ← sum_filter, sum_const, H.count, nsmul_eq_mul]
  field_simp

/-- A sum over all places counts every group `c` times. -/
lemma run_all (z : Fin n → ℝ) : run own z K = c * ∑ g, z g := by
  rw [run, ← sum_fiberwise_of_maps_to (g := own) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, H.count, nsmul_eq_mul]

/-- Partial sums from the left and from the right. -/
lemma run_mirror (z : Fin n → ℝ) {k : ℕ} (hk : k ≤ K) : run own z (K - k) = c * ∑ g, z g - run own z k := by
  have e : ∑ m ∈ range k, z (own (K - 1 - m)) = run own z k := sum_congr rfl fun m hm => by rw [H.mirror m (by have := mem_range.1 hm; omega)]
  have s : run own z K = run own z (K - k) + ∑ m ∈ range k, z (own (K - k + m)) := by
    rw [run, run, ← sum_range_add, Nat.sub_add_cancel hk]
  have f : ∑ m ∈ range k, z (own (K - k + m)) = ∑ m ∈ range k, z (own (K - 1 - m)) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun m hm => by congr 2; have := mem_range.1 hm; omega
  rw [f, e, H.run_all] at s
  linarith

/-- The score that is uniform on the places of each group. -/
noncomputable def score : Model (Fin n) (Fin K) :=
  Model.ofMass (grid K) (fun i => by rw [grid]; positivity)
    (fun i => by rw [grid, div_le_one (by positivity)]; have : (i.val:ℝ) ≤ K := by exact_mod_cast i.2.le
                 linarith)
    (owned K c own) (fun g i => by unfold owned; split_ifs <;> positivity) H.sum_owned

lemma score_βw (v : Fin n → ℝ) (i : Fin K) : H.score.βw v i = v (own i) / c := by
  have : ∀ g, H.score.β g i = owned K c own g i := fun g => by
    show grid K i * owned K c own g i + (1 - grid K i) * owned K c own g i = _; ring
  simp only [Model.βw, this, owned, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]; ring

/-- The distribution function of a blend behind `k` places. -/
lemma score_low (v : Fin n → ℝ) (k : Fin (K + 1)) : low K k (H.score.βw v) = run own v k / c := by
  rw [run, sum_div, ← low_fin k fun m => v (own m) / c]
  exact congrArg _ (funext (H.score_βw v))

lemma sum_run (v : Fin n → ℝ) (hv : ∑ g, v g = 1) : ∑ k : Fin (K + 1), run own v k = (K + 1) * c / 2 := by
  have r := Fin.sum_univ_eq_sum_range (fun k => run own v k) (K + 1)
  have t := sum_range_reflect (fun k => run own v k) (K + 1)
  have e : ∑ j ∈ range (K + 1), run own v (K + 1 - 1 - j) = ∑ j ∈ range (K + 1), (c - run own v j) := sum_congr rfl fun j hj => by
    rw [Nat.add_sub_cancel, H.run_mirror v (by have := mem_range.1 hj; omega), hv, mul_one]
  rw [e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at t
  rw [r]; push_cast at t; linarith

lemma sum_dev {v : Fin n → ℝ} (hv : ∑ g, v g = 1) : ∑ k, dev K c own v k = 0 := by
  have c0 : (c:ℝ) ≠ 0 := by have := H.pos; positivity
  simp only [dev, sum_sub_distrib, ← sum_div, H.sum_run v hv]
  simp; field_simp; ring

lemma rate (g : Fin n) : ∑ s, H.score.pos g s = 1 / 2 := by
  have c0 : (c:ℝ) ≠ 0 := by have := H.pos; positivity
  have k0 : (K:ℝ) + 1 ≠ 0 := by positivity
  show ∑ s, grid K s * owned K c own g s = 1 / 2
  rw [mean_grid, H.sum_owned, avg_apply]
  let e : Fin n → ℝ := fun g' => if g' = g then 1 else 0
  have b : (fun i : Fin K => owned K c own g i) = H.score.βw e := by
    funext i; rw [H.score_βw]; simp only [owned, e]; split_ifs <;> simp
  have : ∑ k, low K k (owned K c own g) = (K + 1) / 2 := by
    change ∑ k, low K k (fun i => owned K c own g i) = _
    rw [b]; simp only [H.score_low, ← sum_div]
    rw [H.sum_run e (by simp [e])]; field_simp
  rw [this]; field_simp; norm_num

/-- The AUROC of a blend is one minus twice the mean square of its centred distribution function. -/
lemma auroc_eq {v : Fin n → ℝ} (hv : IsBlend v) : H.score.auroc v = 1 - 2 * ((∑ k, dev K c own v k ^ 2) / (K + 1)) := by
  have k0 : (K:ℝ) + 1 ≠ 0 := by positivity
  have c0 : (c:ℝ) ≠ 0 := by have := H.pos; positivity
  have g : H.score.gini v = ∑ i, ∑ j, |grid K i - grid K j| * H.score.βw v i * H.score.βw v j := rfl
  rw [win_half _ H.rate hv, g, gini_grid, H.score.sum_βw hv]
  have l : ∀ k, low K k (H.score.βw v) = dev K c own v k + 1 / 2 := fun k => by rw [H.score_low, dev]; ring
  have q : ∀ k, (dev K c own v k + 1 / 2) ^ 2 = dev K c own v k ^ 2 + dev K c own v k + 1 / 4 := fun k => by ring
  simp only [l, q, sum_add_distrib, H.sum_dev hv.2]
  simp; field_simp; ring

end Fair

/-- The algebra behind the gap: `A` is linear in the blend and tangent to `B` at `w`. -/
lemma gap_algebra {Q : Type*} [Fintype Q] (F G : Q → ℝ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    let N := (∑ k, G k ^ 2) / q; let L := (∑ k, F k * G k) / q; let V := (∑ k, F k ^ 2) / q; let d := (∑ k, (F k - G k) ^ 2) / q
    d * (1 - N / r ^ 2) ≤ (r ^ 2 - N) - ((r + (L - N) / r) ^ 2 - V) := by
  intro N L V d
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun k => F k - G k) G
  have e1 : ∑ k, (F k - G k) * G k = q * (L - N) := by
    simp only [sub_mul, sum_sub_distrib, L, N]; rw [mul_sub, mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hq.ne']; congr 1; exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, (F k - G k) ^ 2 = q * d := by simp only [d]; rw [mul_div_cancel₀ _ hq.ne']
  have e3 : ∑ k, G k ^ 2 = q * N := by simp only [N]; rw [mul_div_cancel₀ _ hq.ne']
  have e4 : d = V - 2 * L + N := by
    simp only [d, V, L, N]; rw [← mul_div_assoc, ← sub_div, ← add_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun k _ => by ring
  rw [e1, e2, e3] at cs
  have c2 : (L - N) ^ 2 ≤ d * N := by
    have : q ^ 2 * (L - N) ^ 2 ≤ q ^ 2 * (d * N) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have c3 : (L - N) ^ 2 / r ^ 2 ≤ d * N / r ^ 2 := div_le_div_of_nonneg_right c2 (by positivity)
  have c4 : (r + (L - N) / r) ^ 2 = r ^ 2 + 2 * (L - N) + (L - N) ^ 2 / r ^ 2 := by field_simp; ring
  rw [c4, mul_sub, mul_one, ← mul_div_assoc]
  linarith

end BlendAudit
