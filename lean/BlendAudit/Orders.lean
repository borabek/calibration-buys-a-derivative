import BlendAudit.AveragePrecision
import BlendAudit.TiedPrecision
import BlendAudit.RandomTies
import BlendAudit.DiscountedGain

/-!
# The laws of the metrics in terms of the number of groups

The laws with explicit cells, for an audit of all blends of at most `k` groups.
-/

open Finset

namespace BlendAudit

variable {ι : Type*} [Fintype ι] {n n' : ℕ}

lemma cells_twelve {k : ℕ} (hk : 16 ≤ k) : ∃ m : ℕ, 1 ≤ m ∧ 12 * m + 4 ≤ k ∧ (k:ℝ) ≤ 27 * m := by
  refine ⟨(k - 4) / 12, by omega, by omega, ?_⟩
  have : k ≤ 27 * ((k - 4) / 12) := by omega
  exact_mod_cast this

lemma cells_eight {k : ℕ} (hk : 12 ≤ k) : ∃ m : ℕ, 1 ≤ m ∧ 8 * m + 4 ≤ k ∧ (k:ℝ) ≤ 19 * m := by
  refine ⟨(k - 4) / 8, by omega, by omega, ?_⟩
  have : k ≤ 19 * ((k - 4) / 8) := by omega
  exact_mod_cast this

/-- **Average precision, upper bound.** Every win on a blend shows on a blend of at most `k` groups, up to `10206 / (p k²)`. -/
theorem average_precision_order (A : Model ι (Fin n)) (B : Model ι (Fin n')) (hA : StrictAnti A.x) (hB : StrictAnti B.x) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (w : ι → ℝ) (hw : IsBlend w) (hp : 0 < B.prev w) (k : ℕ) (hk : 16 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ B.prev v = B.prev w ∧ B.ap w - A.ap w ≤ B.ap v - A.ap v + 10206 / (B.prev w * (k:ℝ) ^ 2) := by
  obtain ⟨m, m1, mk, km⟩ := cells_twelve hk
  obtain ⟨v, hv, c, p, h, -⟩ := average_precision_law A B hA hB hAB w hw hp m m1
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have : 14 / (B.prev w * (m:ℝ) ^ 2) ≤ 10206 / (B.prev w * (k:ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ k0.le km 2
    nlinarith [mul_le_mul_of_nonneg_left this hp.le]
  exact ⟨v, hv, c.trans mk, p, by linarith⟩

/-- **Discounted gain, upper bound.** -/
theorem discounted_gain_order (A : Model ι (Fin n)) (B : Model ι (Fin n')) (hA : StrictAnti A.x) (hB : StrictAnti B.x) (w : ι → ℝ) (hw : IsBlend w) (k : ℕ) (hk : 16 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ B.prev v = B.prev w ∧ ∀ D : ℝ → ℝ, AntitoneOn D (Set.Icc 0 1) →
      B.dg D w - A.dg D w ≤ B.dg D v - A.dg D v + 4374 * (D 0 - D 1) / (k:ℝ) ^ 2 := by
  obtain ⟨m, m1, mk, km⟩ := cells_twelve hk
  obtain ⟨v, hv, c, p, h⟩ := discounted_gain_law A B hA hB w hw m m1
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨v, hv, c.trans mk, p, fun D hD => ?_⟩
  have d0 : 0 ≤ D 0 - D 1 := sub_nonneg.2 (hD ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  have : 6 * (D 0 - D 1) / (m:ℝ) ^ 2 ≤ 4374 * (D 0 - D 1) / (k:ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ k0.le km 2
    nlinarith [mul_le_mul_of_nonneg_left this d0]
  linarith [h D hD]

/-- **Average precision without calibration, upper bound.** Tied people are flagged together. -/
theorem tied_precision_order (A : Coarse ι n) (B : Coarse ι n') (h : Paired A B) (hone : ∀ g, ∑ i, B.pos g i + ∑ i, B.neg g i = 1) (w : ι → ℝ) (hw : IsBlend w) (k : ℕ) (hk : 12 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ B.Ptot v = B.Ptot w ∧ B.tap w - A.tap w ≤ B.tap v - A.tap v + 304 / (B.Ptot w * k) := by
  obtain ⟨m, m1, mk, km⟩ := cells_eight hk
  obtain ⟨v, hv, c, p, H⟩ := tied_precision_law A B h hone w hw m m1
  have hp := (h.hp w hw.1 fun h => by simpa [h] using hw.2).1
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have : 16 / (B.Ptot w * m) ≤ 304 / (B.Ptot w * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left km hp.le]
  exact ⟨v, hv, c.trans mk, p, by linarith⟩

/-- **The same with ties broken at random.** -/
theorem random_ties_order (A : Coarse ι n) (B : Coarse ι n') (h : Paired A B) (hone : ∀ g, ∑ i, B.pos g i + ∑ i, B.neg g i = 1) (w : ι → ℝ) (hw : IsBlend w) (k : ℕ) (hk : 12 ≤ k) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ B.Ptot v = B.Ptot w ∧ B.rap w - A.rap w ≤ B.rap v - A.rap v + 304 / (B.Ptot w * k) := by
  obtain ⟨m, m1, mk, km⟩ := cells_eight hk
  obtain ⟨v, hv, c, p, H⟩ := random_ties_law A B h hone w hw m m1
  have hp := (h.hp w hw.1 fun h => by simpa [h] using hw.2).1
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have : 16 / (B.Ptot w * m) ≤ 304 / (B.Ptot w * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left km hp.le]
  exact ⟨v, hv, c.trans mk, p, by linarith⟩

end BlendAudit
