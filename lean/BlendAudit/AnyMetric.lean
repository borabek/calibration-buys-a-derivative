import BlendAudit.AveragePrecision

/-!
# Every metric that depends smoothly on the gain curve

If a metric is a function of the gain curve that changes by at most `L` times the largest change of the curve, at a fixed outcome rate, then blends of `k` groups lose at most a constant times `L / k²`.
-/

open Finset

namespace BlendAudit

variable {ι : Type*} [Fintype ι] {n n' : ℕ}

lemma gain_end (M : Model ι (Fin n)) {v : ι → ℝ} (hv : IsBlend v) : gain M.x (M.βw v) 1 = M.prev v := by
  rw [gain_top (M.βw_nonneg hv.1) (M.sum_βw hv), M.prev_eq]

/-- **The square law for every smooth function of the gain curve.** Let `Φ` be a function of curves with `|Φ f - Φ f'| ≤ L δ` whenever two continuous curves end at the outcome rate of `w` and differ by at most `δ` at every depth. Then some blend of at most `12 m + 4` groups
has the outcome rate of `w` and loses at most `6 L / m²`. The blend does not depend on `Φ`. -/
theorem any_metric_law (A : Model ι (Fin n)) (B : Model ι (Fin n')) (hA : StrictAnti A.x) (hB : StrictAnti B.x) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (w : ι → ℝ) (hw : IsBlend w) (hp : 0 < B.prev w) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 12 * m + 4 ∧ B.prev v = B.prev w ∧
      ∀ (Φ : (ℝ → ℝ) → ℝ) (L : ℝ), (∀ f f' δ, Continuous f → Continuous f' → f 1 = B.prev w → f' 1 = B.prev w → (∀ u, 0 ≤ u → u ≤ 1 → |f u - f' u| ≤ δ) → |Φ f - Φ f'| ≤ L * δ) →
        Φ (gain B.x (B.βw w)) - Φ (gain A.x (A.βw w)) - 6 * L / (m:ℝ) ^ 2 ≤ Φ (gain B.x (B.βw v)) - Φ (gain A.x (A.βw v)) := by
  obtain ⟨v, hv, card, e, -, near⟩ := average_precision_law A B hA hB hAB w hw hp m hm
  refine ⟨v, hv, card, e, fun Φ L h => ?_⟩
  have eA : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have a := abs_le.1 (h _ _ _ continuous_gain continuous_gain ((gain_end A hv).trans ((eA v).trans e)) ((gain_end A hw).trans (eA w)) fun u h0 h1 => (near u h0 h1).1)
  have b := abs_le.1 (h _ _ _ continuous_gain continuous_gain ((gain_end B hv).trans e) (gain_end B hw) fun u h0 h1 => (near u h0 h1).2)
  have : 6 * L / (m:ℝ) ^ 2 = L * (3 / (m:ℝ) ^ 2) + L * (3 / (m:ℝ) ^ 2) := by ring
  linarith [a.2, b.1]

/-- **Precision and recall at a fixed capacity.** If the top share `u₀` of the people is selected, both the share of positives among them and the share of the positives that is found obey the law, with constants `6 / u₀` and `6 / p`. -/
theorem capacity_law (A : Model ι (Fin n)) (B : Model ι (Fin n')) (hA : StrictAnti A.x) (hB : StrictAnti B.x) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    (w : ι → ℝ) (hw : IsBlend w) (hp : 0 < B.prev w) (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ 12 * m + 4 ∧ B.prev v = B.prev w ∧ ∀ u₀, 0 < u₀ → u₀ ≤ 1 →
      gain B.x (B.βw w) u₀ / u₀ - gain A.x (A.βw w) u₀ / u₀ - 6 / (u₀ * (m:ℝ) ^ 2) ≤ gain B.x (B.βw v) u₀ / u₀ - gain A.x (A.βw v) u₀ / u₀ ∧
      gain B.x (B.βw w) u₀ / B.prev w - gain A.x (A.βw w) u₀ / A.prev w - 6 / (B.prev w * (m:ℝ) ^ 2) ≤ gain B.x (B.βw v) u₀ / B.prev v - gain A.x (A.βw v) u₀ / A.prev v := by
  obtain ⟨v, hv, card, e, law⟩ := any_metric_law A B hA hB hAB w hw hp m hm
  have eA : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have rule : ∀ c : ℝ, 0 < c → ∀ u₀, 0 < u₀ → u₀ ≤ 1 → gain B.x (B.βw w) u₀ / c - gain A.x (A.βw w) u₀ / c - 6 / (c * (m:ℝ) ^ 2) ≤ gain B.x (B.βw v) u₀ / c - gain A.x (A.βw v) u₀ / c := fun c hc u₀ h0 h1 => by
    have := law (fun f => f u₀ / c) (1 / c) fun f f' δ _ _ _ _ h => by
      rw [← sub_div, abs_div, abs_of_pos hc, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (h u₀ h0.le h1) hc.le
    rwa [show 6 * (1 / c) / (m:ℝ) ^ 2 = 6 / (c * (m:ℝ) ^ 2) by rw [mul_one_div, div_div]] at this
  refine ⟨v, hv, card, e, fun u₀ h0 h1 => ⟨rule u₀ h0 u₀ h0 h1, ?_⟩⟩
  rw [eA, eA, e]; exact rule _ hp u₀ h0 h1

end BlendAudit
