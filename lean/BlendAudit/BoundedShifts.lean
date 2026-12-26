import BlendAudit.BalancedSigns
import BlendAudit.SharpUpper

/-!
# Bounded shifts

Every group has a weight between a lower and an upper limit. The audit checks the allowed blends in which few groups are strictly between their limits.
* `box_sparse`: a convex function on a box, cut by `J` equations, is not larger at a point than at some point with at most `J` free coordinates.
* `bounded_law`, `bounded_law_equal`: the bound for all blends holds unchanged inside any limits.
* `bounded_width`: the loss is also at most `W² / (12 p (1 - p) m²)`, where `W` is the sum of the lengths of all ranges.
* `bounded_many`: if every range has length at most `η`, two free groups are enough up to `8 η² log₂ N / (p (1 - p))`.
-/

open Finset MeasureTheory

namespace BlendAudit

section box
variable {ι : Type*} [Fintype ι]

/-- The groups that are strictly between their limits. -/
noncomputable def between (lo hi v : ι → ℝ) : Finset ι := univ.filter fun i => v i ≠ lo i ∧ v i ≠ hi i

/-- Move inside the box along `d` until one more coordinate reaches a limit. -/
lemma box_step {lo hi x d : ι → ℝ} (h1 : ∀ i, lo i ≤ x i) (h2 : ∀ i, x i ≤ hi i) (hd : ∀ i, i ∉ between lo hi x → d i = 0) (h0 : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, lo i ≤ x i + t * d i) ∧ (∀ i, x i + t * d i ≤ hi i) ∧ between lo hi (fun i => x i + t * d i) ⊂ between lo hi x := by
  classical
  have fr : ∀ i, d i ≠ 0 → x i ≠ lo i ∧ x i ≠ hi i := fun i hi' => by
    by_contra h; exact hi' (hd i (by simpa [between] using h))
  obtain ⟨t, t0, ht, i, hi', hz⟩ := exists_step (ι := ι ⊕ ι) (Sum.elim (fun i => hi i - x i) fun i => x i - lo i) (Sum.elim (fun i => -d i) d)
    (by rintro (i | i) <;> simp [h1 i, h2 i])
    (by
      rintro (i | i) h <;> simp at h ⊢ <;> by_contra hne
      · exact (fr i hne).2 (by linarith)
      · exact (fr i hne).1 (by linarith))
    (by
      obtain ⟨i, hi'⟩ := Function.ne_iff.1 h0
      rcases lt_or_gt_of_ne hi' with h | h
      · exact ⟨Sum.inr i, by simpa using h⟩
      · exact ⟨Sum.inl i, by simpa using h⟩)
  have sub : between lo hi (fun i => x i + t * d i) ⊆ between lo hi x := fun j hj => by
    by_contra h
    have := hd j h
    simp only [between, mem_filter, mem_univ, true_and, this, mul_zero, add_zero] at hj h
    exact h hj
  refine ⟨t, t0, fun j => ?_, fun j => ?_, (ssubset_iff_of_subset sub).2 ?_⟩
  · have b := ht (Sum.inr j); simp at b; linarith
  · have a := ht (Sum.inl j); simp at a; linarith
  · rcases i with i | i <;> simp at hi' hz
    · have dn : d i ≠ 0 := fun h => hi' (by rw [h] at hz; linarith)
      exact ⟨i, by simpa [between] using fr i dn, by simp only [between, mem_filter, mem_univ, true_and, not_and_or, not_not]; right; linarith⟩
    · have dn : d i ≠ 0 := fun h => hi' (by rw [h] at hz; linarith)
      exact ⟨i, by simpa [between] using fr i dn, by simp only [between, mem_filter, mem_univ, true_and, not_and_or, not_not]; left; linarith⟩

/-- **Few free coordinates.** -/
theorem box_sparse {J : Type*} [Fintype J] (ℓ : J → (ι → ℝ) →ₗ[ℝ] ℝ) (G : (ι → ℝ) → ℝ) (hG : ConvexOn ℝ Set.univ G) {lo hi : ι → ℝ} :
    ∀ w : ι → ℝ, (∀ i, lo i ≤ w i) → (∀ i, w i ≤ hi i) →
    ∃ v : ι → ℝ, (∀ i, lo i ≤ v i) ∧ (∀ i, v i ≤ hi i) ∧ (∀ j, ℓ j v = ℓ j w) ∧ (∀ i, i ∉ between lo hi w → v i = w i) ∧
      (between lo hi v).card ≤ Fintype.card J ∧ G w ≤ G v := by
  classical
  suffices H : ∀ n, ∀ w : ι → ℝ, (between lo hi w).card = n → (∀ i, lo i ≤ w i) → (∀ i, w i ≤ hi i) →
      ∃ v : ι → ℝ, (∀ i, lo i ≤ v i) ∧ (∀ i, v i ≤ hi i) ∧ (∀ j, ℓ j v = ℓ j w) ∧ (∀ i, i ∉ between lo hi w → v i = w i) ∧
        (between lo hi v).card ≤ Fintype.card J ∧ G w ≤ G v from fun w => H _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn h1 h2
    by_cases hc : (between lo hi w).card ≤ Fintype.card J
    · exact ⟨w, h1, h2, fun _ => rfl, fun _ _ => rfl, hc, le_rfl⟩
    push Not at hc
    obtain ⟨d, d0, dz, dℓ⟩ : ∃ d : ι → ℝ, d ≠ 0 ∧ (∀ i, i ∉ between lo hi w → d i = 0) ∧ ∀ j, ℓ j d = 0 := by
      let e : (between lo hi w → ℝ) →ₗ[ℝ] (ι → ℝ) :=
        { toFun := fun c i => if h : i ∈ between lo hi w then c ⟨i, h⟩ else 0
          map_add' := fun a b => by funext i; by_cases h : i ∈ between lo hi w <;> simp [h]
          map_smul' := fun a b => by funext i; by_cases h : i ∈ between lo hi w <;> simp [h] }
      have : ¬ Function.Injective (LinearMap.pi fun j => (ℓ j).comp e : (between lo hi w → ℝ) →ₗ[ℝ] (J → ℝ)) := fun inj => by
        have := LinearMap.finrank_le_finrank_of_injective inj
        simp at this; omega
      rw [injective_iff_map_eq_zero] at this; push Not at this
      obtain ⟨c, hc0, hcn⟩ := this
      refine ⟨e c, fun h => hcn (funext fun i => ?_), fun i hi => by simp [e, hi], fun j => congrFun hc0 j⟩
      have := congrFun h i.1; simpa [e] using this
    have go : ∀ d : ι → ℝ, d ≠ 0 → (∀ i, i ∉ between lo hi w → d i = 0) → (∀ j, ℓ j d = 0) → ∃ t : ℝ, 0 < t ∧
        ∃ v : ι → ℝ, (∀ i, lo i ≤ v i) ∧ (∀ i, v i ≤ hi i) ∧ (∀ j, ℓ j v = ℓ j w) ∧ (∀ i, i ∉ between lo hi w → v i = w i) ∧
          (between lo hi v).card ≤ Fintype.card J ∧ G (w + t • d) ≤ G v := fun d d0 dz dℓ => by
      obtain ⟨t, t0, a, b, c⟩ := box_step h1 h2 dz d0
      have e : (fun i => w i + t * d i) = w + t • d := by funext i; simp
      rw [e] at c
      obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := ih _ (hn ▸ card_lt_card c) (w + t • d) rfl (fun i => by simpa using a i) fun i => by simpa using b i
      exact ⟨t, t0, v, v1, v2, fun j => by rw [v3 j, map_add, map_smul, dℓ j, smul_zero, add_zero], fun i hi' => by rw [v4 i fun h => hi' (c.subset h)]; simp [dz i hi'], v5, v6⟩
    obtain ⟨t, t0, v, v1, v2, v3, v4, v5, v6⟩ := go d d0 dz dℓ
    obtain ⟨s, s0, u, u1, u2, u3, u4, u5, u6⟩ := go (-d) (neg_ne_zero.2 d0) (fun i hi => by simp [dz i hi]) fun j => by rw [map_neg, dℓ j, neg_zero]
    have hts : 0 < t + s := by linarith
    have key := hG.2 (Set.mem_univ (w + t • d)) (Set.mem_univ (w + s • -d)) (div_nonneg s0.le hts.le) (div_nonneg t0.le hts.le) (by field_simp; ring)
    have mid : (s / (t + s)) • (w + t • d) + (t / (t + s)) • (w + s • -d) = w := by
      funext i; simp; field_simp; ring
    rw [mid] at key
    simp only [smul_eq_mul] at key
    by_cases hv : G w ≤ G v
    · exact ⟨v, v1, v2, v3, v4, v5, hv⟩
    · refine ⟨u, u1, u2, u3, u4, u5, ?_⟩
      push Not at hv
      by_contra hu; push Not at hu
      have a : s / (t + s) * G (w + t • d) < s / (t + s) * G w := mul_lt_mul_of_pos_left (by linarith) (div_pos s0 hts)
      have b : t / (t + s) * G (w + s • -d) < t / (t + s) * G w := mul_lt_mul_of_pos_left (by linarith) (div_pos t0 hts)
      have c : s / (t + s) * G w + t / (t + s) * G w = G w := by field_simp; ring
      linarith

end box

section laws
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- `r` rows, the total and the outcome rate: `r + 2` groups between their limits. -/
lemma cheap_bounded (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g)
    (w : ι → ℝ) (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) {r : ℕ} {C : ℝ}
    (h : Cheap A.toScore B.toScore w r C) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ r + 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + C / (2 * (B.prev w * (1 - B.prev w))) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨R, G, hG, g1, g2, -⟩ := h
  let ℓ : (Unit ⊕ Unit) ⊕ Fin r → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (Sum.elim (fun _ => total) fun _ => lin fun g => ∑ s, B.pos g s) fun j => lin (R j)
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ G hG w h1 h2
  have hv : IsBlend v := ⟨fun g => (l0 g).trans (v1 g), by have := v3 (.inl (.inl ())); simpa [ℓ, hw.2] using this⟩
  have hpv : B.prev v = B.prev w := by have := v3 (.inl (.inr ())); simpa [ℓ, Model.prev] using this
  have hrow : ∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g := fun j => by have := v3 (.inr j); simpa [ℓ] using this
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos p0 (by linarith)
  refine ⟨v, hv, v1, v2, v5.trans (by simp; omega), hpv, ?_⟩
  rw [win_energy A B hw (hprev w) rfl p0 p1, win_energy A B hv ((hprev v).trans hpv) hpv p0 p1, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [g2 v hv hrow]) (by linarith)

/-- **Bounded shifts, any outcome rates.** Allowed blends with at most `m + 2` groups strictly between their limits lose at most `1 / (12 p (1 - p) m²)`. -/
theorem bounded_law (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g)
    (w : ι → ℝ) (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ m + 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 1 / (12 * (B.prev w * (1 - B.prev w)) * (m:ℝ) ^ 2) := by
  obtain ⟨v, hv, v1, v2, hc, hp, h⟩ := cheap_bounded A B hAB l0 w hw h1 h2 p0 p1 (shifted_energy A.toScore B.toScore w hw m hm)
  refine ⟨v, hv, v1, v2, hc, hp, h.trans (le_of_eq ?_)⟩
  rw [div_div]; congr 2; ring

/-- **Bounded shifts at outcome rate one half.** Allowed blends with at most `k` groups strictly between their limits lose at most `1 / (3 (k - 1)²)`. -/
theorem bounded_law_equal (A : Model ι S) (B : Model ι T) (hA : ∀ g, ∑ s, A.pos g s = 1 / 2) (hB : ∀ g, ∑ s, B.pos g s = 1 / 2) {lo hi : ι → ℝ}
    (l0 : ∀ g, 0 ≤ lo g) (w : ι → ℝ) (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (k : ℕ) (hk : 2 ≤ k) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ k ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 1 / (3 * ((k:ℝ) - 1) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have rA : ∀ v, IsBlend v → A.prev v = 1 / 2 := fun v hv => by simp only [Model.prev, hA, ← sum_mul, hv.2, one_mul]
  have rB : ∀ v, IsBlend v → B.prev v = 1 / 2 := fun v hv => by simp only [Model.prev, hB, ← sum_mul, hv.2, one_mul]
  obtain ⟨R, G, hG, g1, g2, -⟩ := shifted_energy A.toScore B.toScore w hw m (by omega)
  let ℓ : Unit ⊕ Fin m → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun _ => total) fun j => lin (R j)
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ G hG w h1 h2
  have hv : IsBlend v := ⟨fun g => (l0 g).trans (v1 g), by have := v3 (.inl ()); simpa [ℓ, hw.2] using this⟩
  have hrow : ∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g := fun j => by have := v3 (.inr j); simpa [ℓ] using this
  refine ⟨v, hv, v1, v2, v5.trans (by simp; omega), ?_⟩
  rw [win_energy A B hw (rA w hw) (rB w hw) (by norm_num) (by norm_num), win_energy A B hv (rA v hv) (rB v hv) (by norm_num) (by norm_num)]
  have := g2 v hv hrow
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : 1 / (3 * (((m + 1 : ℕ) : ℝ) - 1) ^ 2) = 1 / (6 * (m:ℝ) ^ 2) / (2 * (1 / 2 * (1 - 1 / 2))) := by push_cast; rw [add_sub_cancel_right]; field_simp; norm_num
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The win in energy plus the squared distance to `x`: only the other score is still quadratic. -/
noncomputable def lifted (A : Score ι S) (B : Score ι T) (x v : ι → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ((upto B.x (mix B.β v) t - upto B.x (mix B.β v) t * upto B.x (mix B.β v) t) - (upto A.x (mix A.β v) t - upto A.x (mix A.β v) t * upto A.x (mix A.β v) t) +
    (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) * (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t))

lemma nice_gap (B : Score ι T) (x v : ι → ℝ) : Nice fun t => (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) * (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) :=
  ((nice_upto _ _).sub (nice_upto _ _)).mul ((nice_upto _ _).sub (nice_upto _ _))

lemma nice_lifted (A : Score ι S) (B : Score ι T) (x v : ι → ℝ) : Nice fun t => ((upto B.x (mix B.β v) t - upto B.x (mix B.β v) t * upto B.x (mix B.β v) t) -
    (upto A.x (mix A.β v) t - upto A.x (mix A.β v) t * upto A.x (mix A.β v) t) + (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) * (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t)) := by
  have := ((nice_energy B.x (mix B.β v)).sub (nice_energy A.x (mix A.β v))).sub ((Nice.const (-1)).mul (nice_gap B x v))
  convert this using 2; ring

lemma lifted_eq (A : Score ι S) (B : Score ι T) (x v : ι → ℝ) : lifted A B x v = energy B.x (mix B.β v) - energy A.x (mix A.β v) +
    ∫ t in (0:ℝ)..1, (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) * (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) := by
  rw [energy_sub, ← intervalIntegral.integral_add ((nice_energy _ _).sub (nice_energy _ _)).integrable (nice_gap B x v).integrable]; rfl

lemma lifted_convex (A : Score ι S) (B : Score ι T) (x : ι → ℝ) : ConvexOn ℝ Set.univ (lifted A B x) := by
  refine ⟨convex_univ, fun v _ z _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, lifted]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((Nice.const a).mul (nice_lifted A B x v)).integrable ((Nice.const b).mul (nice_lifted A B x z)).integrable]
  refine intervalIntegral.integral_mono_on zero_le_one (nice_lifted A B x _).integrable
    (((Nice.const a).mul (nice_lifted A B x v)).add ((Nice.const b).mul (nice_lifted A B x z))).integrable fun t _ => ?_
  rw [upto_comb, upto_comb]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_self_nonneg (upto A.x (mix A.β v) t - upto A.x (mix A.β z) t))]

/-- Rows that control a change of the weights by its room `ω`: with `m` rows the signed distribution function has squared norm at most `W² / (6 m²)`, where `W = ∑ ω`. -/
lemma width_rows (B : Score ι T) {ω : ι → ℝ} (ω0 : ∀ g, 0 ≤ ω g) (W0 : 0 < ∑ g, ω g) (m : ℕ) (hm : 1 ≤ m) :
    ∃ R : Fin m → ι → ℝ, ∀ y : ι → ℝ, (∀ g, |y g| ≤ ω g) → ∑ g, y g = 0 → (∀ j, ∑ g, y g * R j g = 0) →
      ∫ t in (0:ℝ)..1, upto B.x (mix B.β y) t * upto B.x (mix B.β y) t ≤ (∑ g, ω g) ^ 2 / (6 * (m:ℝ) ^ 2) := by
  set W := ∑ g, ω g with hW
  let ρ : ι → ℝ := fun g => ω g / W
  have hρ : IsBlend ρ := ⟨fun g => div_nonneg (ω0 g) W0.le, by simp only [ρ]; rw [← sum_div, ← hW, div_self W0.ne']⟩
  have := B.nonempty hρ
  have hb := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg B.β_nonneg hv.1
  obtain ⟨ϑ, t0, t1, hϑ⟩ := exists_shift (f := fun t => m * upto B.x (mix B.β ρ) t) (measurable_const.mul (nice_upto B.x (mix B.β ρ)).1)
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := B.x) (n := m) (hb hρ) (shl m ϑ) (fun j _ => shl_nonneg j) (fun j _ => by rw [B.sum_β hρ]; exact shl_le_one j)
  have cell : ∀ v, IsBlend v → Reach B.x (mix B.β v) τ θ (shl m ϑ) → ∀ t, shl m ϑ (idx τ t) ≤ upto B.x (mix B.β v) t ∧ upto B.x (mix B.β v) t ≤ shl m ϑ (idx τ t + 1) := fun v hv h t =>
    (h.cell hθ (hb hv) (fun i j hij _ => shl_mono i j hij) (shl_zero t1) ((B.sum_β hv).trans (shl_top hm t0).symm) t).1
  refine ⟨fun j g => split B.x (B.β g) (τ j) (θ j), fun y hy hs hrow => ?_⟩
  -- the room plus and minus the change are blends too, and all three sit in one cell
  have twin : ∀ c : ℝ, (c = 1 ∨ c = -1) → IsBlend (fun g => ρ g + c * (y g / W)) ∧ Reach B.x (mix B.β fun g => ρ g + c * (y g / W)) τ θ (shl m ϑ) := fun c hc => by
    refine ⟨⟨fun g => ?_, ?_⟩, fun j => ?_⟩
    · have := abs_le.1 (hy g)
      have e : ρ g + c * (y g / W) = (ω g + c * y g) / W := by simp only [ρ]; ring
      show 0 ≤ ρ g + c * (y g / W)
      rw [e]; refine div_nonneg ?_ W0.le
      rcases hc with rfl | rfl <;> linarith
    · rw [sum_add_distrib, hρ.2, ← mul_sum, ← sum_div, hs]; simp
    · rw [← hR j, split_mix, split_mix]
      have : ∑ g, (y g / W) * split B.x (B.β g) (τ j) (θ j) = 0 := by
        have := hrow j
        rw [← zero_div W, ← this, sum_div]; exact sum_congr rfl fun g _ => by ring
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at this ⊢
      rw [this]; simp
  have val : ∀ c t, upto B.x (mix B.β fun g => ρ g + c * (y g / W)) t = upto B.x (mix B.β ρ) t + c * (upto B.x (mix B.β y) t / W) := fun c t => by
    simp only [upto_mix, add_mul, sum_add_distrib, sum_div, mul_sum]
    congr 1; exact sum_congr rfl fun g _ => by ring
  have nh : Nice fun t => W ^ 2 * (hump (m * upto B.x (mix B.β ρ) t - ϑ) / (m:ℝ) ^ 2) := by
    have : Nice fun t => hump (m * upto B.x (mix B.β ρ) t - ϑ) :=
      ⟨measurable_hump.comp ((measurable_const.mul (nice_upto B.x (mix B.β ρ)).1).sub_const _),
        1, fun t => abs_le.mpr ⟨le_trans (by norm_num) (hump_bounds _).1, (hump_bounds _).2⟩⟩
    simpa [div_eq_mul_inv] using (Nice.const (W ^ 2)).mul (this.mul (Nice.const ((m:ℝ) ^ 2)⁻¹))
  refine (intervalIntegral.integral_mono_on zero_le_one ((nice_upto _ _).mul (nice_upto _ _)).integrable nh.integrable fun t _ => ?_).trans ?_
  · have a := cell _ hρ hR t
    have b := cell _ (twin 1 (.inl rfl)).1 (twin 1 (.inl rfl)).2 t
    have c := cell _ (twin (-1) (.inr rfl)).1 (twin (-1) (.inr rfl)).2 t
    rw [val] at b c
    have h := shl_cell hm (idx τ t) (upto_nonneg (hb hρ) t) ((upto_le (hb hρ) t).trans (B.sum_β hρ).le) a.1 a.2
    set z := upto B.x (mix B.β y) t / W with hz
    have e : upto B.x (mix B.β y) t = W * z := by rw [hz]; field_simp
    have sq : z * z ≤ (upto B.x (mix B.β ρ) t - shl m ϑ (idx τ t)) * (shl m ϑ (idx τ t + 1) - upto B.x (mix B.β ρ) t) := by
      rcases le_total 0 z with h0 | h0
      · exact mul_le_mul (by linarith) (by linarith) h0 (by linarith)
      · have := mul_le_mul (a := -z) (c := -z) (by linarith : -z ≤ upto B.x (mix B.β ρ) t - shl m ϑ (idx τ t)) (by linarith : -z ≤ shl m ϑ (idx τ t + 1) - upto B.x (mix B.β ρ) t) (by linarith) (by linarith)
        linarith
    rw [e]
    calc W * z * (W * z) = W ^ 2 * (z * z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq.trans h) (sq_nonneg W)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    have m0 : (0:ℝ) < m := by exact_mod_cast hm
    calc _ ≤ W ^ 2 * (1 / 6 / (m:ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp

/-- **The law of small shifts.** Let `W` be the sum of the lengths of all ranges. Some allowed blend with at most `m + 2` groups strictly between their limits
and the same outcome rate `p` loses at most `W² / (12 p (1 - p) m²)`. -/
theorem bounded_width (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g)
    (W0 : 0 < ∑ g, (hi g - lo g)) (w : ι → ℝ) (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ m + 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + (∑ g, (hi g - lo g)) ^ 2 / (12 * (B.prev w * (1 - B.prev w)) * (m:ℝ) ^ 2) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨R, hR⟩ := width_rows B.toScore (ω := fun g => hi g - lo g) (fun g => by linarith [h1 g, h2 g]) W0 m hm
  let ℓ : (Unit ⊕ Unit) ⊕ Fin m → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (Sum.elim (fun _ => total) fun _ => lin fun g => ∑ s, B.pos g s) fun j => lin (R j)
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ (lifted A.toScore B.toScore w) (lifted_convex A.toScore B.toScore w) w h1 h2
  have hs : ∑ g, v g = ∑ g, w g := by have := v3 (.inl (.inl ())); simpa [ℓ] using this
  have hv : IsBlend v := ⟨fun g => (l0 g).trans (v1 g), hs.trans hw.2⟩
  have hpv : B.prev v = B.prev w := by have := v3 (.inl (.inr ())); simpa [ℓ, Model.prev] using this
  have cost := hR (v - w) (fun g => abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith [v1 g, h2 g], by simp only [Pi.sub_apply]; linarith [v2 g, h1 g]⟩)
    (by simp [sum_sub_distrib, hs]) fun j => by
      have : ∑ g, v g * R j g = ∑ g, w g * R j g := by have := v3 (.inr j); simpa [ℓ] using this
      simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, this, sub_self]
  have e : ∀ t, upto B.toScore.x (mix B.toScore.β (v - w)) t = upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t := fun t => by
    simp only [upto_mix, Pi.sub_apply, sub_mul, sum_sub_distrib]
  simp only [e] at cost
  have start : lifted A.toScore B.toScore w w = energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) := by rw [lifted_eq]; simp
  rw [start, lifted_eq] at v6
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos p0 (by linarith)
  refine ⟨v, hv, v1, v2, v5.trans (by simp; omega), hpv, ?_⟩
  have f : (∑ g, (hi g - lo g)) ^ 2 / (12 * (B.prev w * (1 - B.prev w)) * (m:ℝ) ^ 2) = (∑ g, (hi g - lo g)) ^ 2 / (6 * (m:ℝ) ^ 2) / (2 * (B.prev w * (1 - B.prev w))) := by
    rw [div_div]; congr 1; ring
  rw [win_energy A B hw (hprev w) rfl p0 p1, win_energy A B hv ((hprev v).trans hpv) hpv p0 p1, f, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **The law of small shifts at outcome rate one half.** Allowed blends with at most `k` groups strictly between their limits lose at most `W² / (3 (k - 1)²)`. -/
theorem bounded_width_equal (A : Model ι S) (B : Model ι T) (hA : ∀ g, ∑ s, A.pos g s = 1 / 2) (hB : ∀ g, ∑ s, B.pos g s = 1 / 2) {lo hi : ι → ℝ}
    (l0 : ∀ g, 0 ≤ lo g) (W0 : 0 < ∑ g, (hi g - lo g)) (w : ι → ℝ) (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (k : ℕ) (hk : 2 ≤ k) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ k ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + (∑ g, (hi g - lo g)) ^ 2 / (3 * ((k:ℝ) - 1) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have rA : ∀ v, IsBlend v → A.prev v = 1 / 2 := fun v hv => by simp only [Model.prev, hA, ← sum_mul, hv.2, one_mul]
  have rB : ∀ v, IsBlend v → B.prev v = 1 / 2 := fun v hv => by simp only [Model.prev, hB, ← sum_mul, hv.2, one_mul]
  obtain ⟨R, hR⟩ := width_rows B.toScore (ω := fun g => hi g - lo g) (fun g => by linarith [h1 g, h2 g]) W0 m (by omega)
  let ℓ : Unit ⊕ Fin m → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun _ => total) fun j => lin (R j)
  obtain ⟨v, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ (lifted A.toScore B.toScore w) (lifted_convex A.toScore B.toScore w) w h1 h2
  have hs : ∑ g, v g = ∑ g, w g := by have := v3 (.inl ()); simpa [ℓ] using this
  have hv : IsBlend v := ⟨fun g => (l0 g).trans (v1 g), hs.trans hw.2⟩
  have cost := hR (v - w) (fun g => abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith [v1 g, h2 g], by simp only [Pi.sub_apply]; linarith [v2 g, h1 g]⟩)
    (by simp [sum_sub_distrib, hs]) fun j => by
      have : ∑ g, v g * R j g = ∑ g, w g * R j g := by have := v3 (.inr j); simpa [ℓ] using this
      simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, this, sub_self]
  have e : ∀ t, upto B.toScore.x (mix B.toScore.β (v - w)) t = upto B.toScore.x (mix B.toScore.β v) t - upto B.toScore.x (mix B.toScore.β w) t := fun t => by
    simp only [upto_mix, Pi.sub_apply, sub_mul, sum_sub_distrib]
  simp only [e] at cost
  have start : lifted A.toScore B.toScore w w = energy B.toScore.x (mix B.toScore.β w) - energy A.toScore.x (mix A.toScore.β w) := by rw [lifted_eq]; simp
  rw [start, lifted_eq] at v6
  refine ⟨v, hv, v1, v2, v5.trans (by simp; omega), ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have f : (∑ g, (hi g - lo g)) ^ 2 / (3 * (((m + 1 : ℕ) : ℝ) - 1) ^ 2) = (∑ g, (hi g - lo g)) ^ 2 / (6 * (m:ℝ) ^ 2) / (2 * (1 / 2 * (1 - 1 / 2))) := by
    push_cast; rw [add_sub_cancel_right, div_div]; congr 1; ring
  rw [win_energy A B hw (rA w hw) (rB w hw) (by norm_num) (by norm_num), win_energy A B hv (rA v hv) (rB v hv) (by norm_num) (by norm_num), f, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- One round: three quarters of the free groups reach a limit, for a loss of `16 η²`. -/
lemma bounded_round (A : Score ι S) (B : Score ι T) (P : ι → ℝ) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g) {η : ℝ} (η0 : 0 < η) (hη : ∀ g, hi g - lo g ≤ η)
    (x : ι → ℝ) (hx : IsBlend x) (h1 : ∀ g, lo g ≤ x g) (h2 : ∀ g, x g ≤ hi g) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ (between lo hi x).card / 4 + 2 ∧ ∑ g, v g * P g = ∑ g, x g * P g ∧
      energy B.x (mix B.β x) - energy A.x (mix A.β x) ≤ energy B.x (mix B.β v) - energy A.x (mix A.β v) + 16 * η ^ 2 := by
  obtain ⟨ℓ, hℓ⟩ := cells_bound B.x B.x_le_one B.β B.β_nonneg (fun g => B.mass g) (between lo hi x)
  let L : Fin ((between lo hi x).card / 4 + 1) ⊕ Unit → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim ℓ fun _ => lin P
  obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := box_sparse L (lifted A B x) (lifted_convex A B x) x h1 h2
  have hy := hℓ ((2 / η) • (v - x)) (fun i hi' => by simp [v4 i hi'])
    (fun i => by
      have a : |v i - x i| ≤ η := abs_le.2 ⟨by linarith [v1 i, h2 i, hη i], by linarith [v2 i, h1 i, hη i]⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos two_pos η0)]
      calc 2 / η * |v i - x i| ≤ 2 / η * η := mul_le_mul_of_nonneg_left a (div_pos two_pos η0).le
        _ = 2 := by field_simp)
    (fun j => by have := v3 (.inl j); rw [map_smul, map_sub]; simp only [L, Sum.elim_inl] at this; rw [this, sub_self, smul_zero])
  have hsum : ∑ i, v i = ∑ i, x i := by
    have a := hy.1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib] at a
    have : (2 / η) ≠ 0 := (div_pos two_pos η0).ne'
    linarith [(mul_eq_zero.1 a).resolve_left this]
  have hv : IsBlend v := ⟨fun g => (l0 g).trans (v1 g), hsum.trans hx.2⟩
  have near : ∀ t, |upto B.x (mix B.β v) t - upto B.x (mix B.β x) t| ≤ 4 * η := fun t => by
    have a := hy.2 t
    have e : signedAt B.x B.β t ((2 / η) • (v - x)) = 2 / η * (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) := by
      rw [map_smul, map_sub, smul_eq_mul, upto_mix, upto_mix]; rfl
    rw [e, abs_mul, abs_of_pos (div_pos two_pos η0), div_mul_eq_mul_div, div_le_iff₀ η0] at a
    linarith
  have cost : ∫ t in (0:ℝ)..1, (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) * (upto B.x (mix B.β v) t - upto B.x (mix B.β x) t) ≤ 16 * η ^ 2 := by
    calc _ ≤ ∫ _t in (0:ℝ)..1, 16 * η ^ 2 := intervalIntegral.integral_mono_on zero_le_one (nice_gap B x v).integrable (by simp) fun t _ => by
          have := abs_le.1 (near t); nlinarith
      _ = 16 * η ^ 2 := by simp
  have start : lifted A B x x = energy B.x (mix B.β x) - energy A.x (mix A.β x) := by rw [lifted_eq]; simp
  refine ⟨v, hv, v1, v2, v5.trans (by simp), by have := v3 (.inr ()); simpa [L] using this, ?_⟩
  rw [start, lifted_eq] at v6; linarith

/-- All rounds: two free groups are left, for a loss of `16 η² log₂` of the number of free groups at the start. -/
lemma bounded_rounds (A : Score ι S) (B : Score ι T) (P : ι → ℝ) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g) {η : ℝ} (η0 : 0 < η) (hη : ∀ g, hi g - lo g ≤ η) :
    ∀ x : ι → ℝ, IsBlend x → (∀ g, lo g ≤ x g) → (∀ g, x g ≤ hi g) →
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ 2 ∧ ∑ g, v g * P g = ∑ g, x g * P g ∧
      energy B.x (mix B.β x) - energy A.x (mix A.β x) ≤ energy B.x (mix B.β v) - energy A.x (mix A.β v) + 16 * η ^ 2 * Nat.log 2 (between lo hi x).card := by
  suffices H : ∀ n, ∀ x : ι → ℝ, (between lo hi x).card = n → IsBlend x → (∀ g, lo g ≤ x g) → (∀ g, x g ≤ hi g) →
      ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ 2 ∧ ∑ g, v g * P g = ∑ g, x g * P g ∧
        energy B.x (mix B.β x) - energy A.x (mix A.β x) ≤ energy B.x (mix B.β v) - energy A.x (mix A.β v) + 16 * η ^ 2 * Nat.log 2 n from fun x => H _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx h1 h2
    have c0 : 0 ≤ 16 * η ^ 2 := by positivity
    by_cases hc : n ≤ 2
    · exact ⟨x, hx, h1, h2, hn ▸ hc, rfl, le_add_of_nonneg_right (mul_nonneg c0 (Nat.cast_nonneg _))⟩
    push Not at hc
    obtain ⟨u, hu, u1, u2, u3, u4, u5⟩ := bounded_round A B P l0 η0 hη x hx h1 h2
    rw [hn] at u3
    have pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
    by_cases hs : (between lo hi u).card ≤ 2
    · refine ⟨u, hu, u1, u2, hs, u4, u5.trans ?_⟩
      have : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast pos
      nlinarith [mul_le_mul_of_nonneg_left this c0]
    push Not at hs
    obtain ⟨v, hv, v1, v2, v3, v4, v5⟩ := ih _ (by omega) u rfl hu u1 u2
    refine ⟨v, hv, v1, v2, v3, v4.trans u4, ?_⟩
    have lg : Nat.log 2 (between lo hi u).card + 1 ≤ Nat.log 2 n := by
      by_cases h8 : n < 8
      · have a : (between lo hi u).card = 3 := by omega
        have b : Nat.log 2 4 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        have c : Nat.log 2 4 = 2 := by norm_num
        have d : Nat.log 2 3 = 1 := by norm_num
        rw [a, d]; omega
      · have a : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by rw [Nat.log_div_base]; omega
        rw [a]; exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have lg' : ((Nat.log 2 (between lo hi u).card : ℕ) : ℝ) + 1 ≤ Nat.log 2 n := by exact_mod_cast lg
    nlinarith [mul_le_mul_of_nonneg_left lg' c0]

/-- **Many groups, small ranges.** If every weight may move in a range of length at most `η`, some allowed blend with at most two groups strictly between
their limits and the same outcome rate `p` loses at most `8 η² log₂ N / (p (1 - p))`. -/
theorem bounded_many (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {lo hi : ι → ℝ} (l0 : ∀ g, 0 ≤ lo g)
    {η : ℝ} (η0 : 0 < η) (hη : ∀ g, hi g - lo g ≤ η)
    (w : ι → ℝ) (hw : IsBlend w) (h1 : ∀ g, lo g ≤ w g) (h2 : ∀ g, w g ≤ hi g) (p0 : 0 < B.prev w) (p1 : B.prev w < 1) :
    ∃ v, IsBlend v ∧ (∀ g, lo g ≤ v g) ∧ (∀ g, v g ≤ hi g) ∧ (between lo hi v).card ≤ 2 ∧ B.prev v = B.prev w ∧
      B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + 8 * η ^ 2 * Nat.log 2 (Fintype.card ι) / (B.prev w * (1 - B.prev w)) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨v, hv, v1, v2, v3, v4, v5⟩ := bounded_rounds A.toScore B.toScore (fun g => ∑ s, B.pos g s) l0 η0 hη w hw h1 h2
  have hpv : B.prev v = B.prev w := v4
  have hP : 0 < B.prev w * (1 - B.prev w) := mul_pos p0 (by linarith)
  refine ⟨v, hv, v1, v2, v3, hpv, ?_⟩
  have lg : ((Nat.log 2 (between lo hi w).card : ℕ) : ℝ) ≤ Nat.log 2 (Fintype.card ι) := by
    exact_mod_cast Nat.log_mono_right (card_le_univ _)
  have c0 : 0 ≤ 16 * η ^ 2 := by positivity
  have e : 8 * η ^ 2 * Nat.log 2 (Fintype.card ι) / (B.prev w * (1 - B.prev w)) = 16 * η ^ 2 * Nat.log 2 (Fintype.card ι) / (2 * (B.prev w * (1 - B.prev w))) := by
    field_simp; ring
  rw [win_energy A B hw (hprev w) rfl p0 p1, win_energy A B hv ((hprev v).trans hpv) hpv p0 p1, e, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left lg c0]) (by linarith)

end laws
end BlendAudit
