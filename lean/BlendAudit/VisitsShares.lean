import BlendAudit.VisitsSharp

/-!
# Any shares at the visits

If the share `m j` of the people is seen at visit `j`, visits with a large share get equations in proportion to their share, and the others get none. The bound depends on the shares only through
`(∑_O m)² + k ∑_{not O} m²` for a set `O` of visits.
-/

open Finset MeasureTheory Module
open scoped InnerProductSpace

namespace BlendAudit

variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- **Any shares.** Let the share `m j` of the people be seen at visit `j`, the same in all groups. For every set `O` of visits the hidden win is at most
`131072 ((∑_O m)² + k ∑_{not O} m²) / (ρ (1 - ρ) k² ∑ m²)`. The best choice of `O` gives the effective number of visits. -/
theorem visits_shares {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (hm : ∃ j, m j ≠ 0) (O : Finset (Fin J)) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    (k : ℕ) (hk : 1 ≤ k) {D ρ : ℝ} (hD : -(1 / 2) ≤ D) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, ρ ≤ (B j).prev w ∧ (B j).prev w ≤ 1 - ρ) :
    pooled m B w - pooled m A w ≤ D + 131072 * (((∑ j ∈ O, m j) ^ 2 + k * ∑ j ∈ Oᶜ, m j ^ 2) / ∑ j, m j ^ 2) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) := by
  classical
  have hm' := hm
  obtain ⟨j₀, hj₀⟩ := hm
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s0 : 0 < ρ * (1 - ρ) := mul_pos ρ0 (sub_pos.2 ρ1)
  set Q := ∑ j, m j ^ 2 with hQ
  have Q0 : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j₀, mem_univ _, by positivity⟩
  let c : ℕ → ℝ := fun n => 512 * ((∑ j ∈ O, m j) ^ 2 + n * ∑ j ∈ Oᶜ, m j ^ 2)
  have R0 : 0 ≤ ∑ j ∈ Oᶜ, m j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  set R := ∑ j ∈ Oᶜ, m j ^ 2 with hR
  set P := (∑ j ∈ O, m j) ^ 2 with hP
  have P0 : 0 ≤ P := sq_nonneg _
  by_cases h7 : 7 ≤ k
  · have hpairs : ∀ j v, (A j).pairs v = (B j).pairs v := fun j v => by
      have : (A j).prev v = (B j).prev v := sum_congr rfl fun g _ => by rw [hAB j g]
      rw [Model.pairs, Model.pairs, this]
    obtain ⟨v, hv, hc, le⟩ := merge_rounds (surplus_touches (fun j => m j ^ 2) (fun j => sq_nonneg _) A B hD) (c := c) (fun n => by simp only [c]; positivity)
      (fun a b h => by
        have : (a:ℝ) ≤ b := by exact_mod_cast h
        simp only [c]; gcongr)
      (fun L hL => by
        obtain ⟨U, dimU, hU⟩ := half_shares (ι := L) (by rwa [Fintype.card_coe]) (fun j => (B j).toScore.x) (fun j => (B j).toScore.x_le_one) (fun j i => (B j).toScore.β i)
          (fun j i s => (B j).toScore.β_nonneg i s) (fun j i => (B j).toScore.mass i) m m0 hm' O
        rw [Fintype.card_coe] at dimU hU
        exact ⟨U, dimU, fun y y0 yU => ⟨(hU _ yU).1, by simpa only [visitCost, signedSq_on _ _ L y0] using (hU _ yU).2⟩⟩) h7 (fun n hkn => by
        have : (k:ℝ) ≤ n := by exact_mod_cast hkn
        simp only [c]; nlinarith [mul_le_mul_of_nonneg_left this P0]) w hw
    have form : ∀ u, IsBlend u → surplus (fun j => m j ^ 2) A B D u = 2 * (∑ j, m j ^ 2 * (B j).won u - ∑ j, m j ^ 2 * (A j).won u) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs u := fun u hu => by
      simp only [surplus, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← won_energy (A j) (B j) (hAB j) hu, hpairs]; ring
    have zero := form v hv ▸ pooled_nonpos m A B hAB hv (H v hv hc)
    have N : ρ * (1 - ρ) * Q ≤ ∑ j, m j ^ 2 * (B j).pairs w := by
      rw [hQ, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((B j).pairs_ge (rate j).1 (rate j).2) (sq_nonneg _)
    have N0 := (mul_pos s0 Q0).trans_le N
    rw [form w hw] at le
    rw [pooled_diff m A B hAB, div_le_iff₀ N0]
    have e : 512 * (c k / (k:ℝ) ^ 2) ≤ 2 * (131072 * ((P + k * R) / Q) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) * ∑ j, m j ^ 2 * (B j).pairs w) := by
      calc _ = 2 * (131072 * ((P + k * R) / Q) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) * (ρ * (1 - ρ) * Q)) := by simp only [c]; field_simp; norm_num; rfl
        _ ≤ _ := by gcongr
    linarith
  · have a := (pooled_mem m B hw).2
    have b := (pooled_mem m A hw).1
    have one : 1 ≤ (P + k * R) / Q := by
      rw [one_le_div Q0, hQ, ← sum_add_sum_compl O, ← hR]
      have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have : ∑ j ∈ O, m j ^ 2 ≤ P := sum_sq_le_sq_sum_of_nonneg fun j _ => m0 j
      nlinarith [mul_le_mul_of_nonneg_right k1 R0]
    have k7 : (k:ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
    have big : (3 / 2 : ℝ) ≤ 131072 * ((P + k * R) / Q) / (ρ * (1 - ρ) * (k:ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have r : ρ * (1 - ρ) ≤ 1 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
      have k2 : (k:ℝ) ^ 2 ≤ 36 := by nlinarith
      nlinarith [mul_le_mul r k2 (by positivity) zero_le_one]
    linarith

end BlendAudit
