import BlendAudit.HardMap

/-!
# Cliques

`B` wins on some blend exactly when the graph has a clique of `k` vertices, with a gap on both sides.
-/

open Finset

namespace BlendAudit

section graph
variable {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]

/-- The form of the adjacency matrix. -/
noncomputable def gform (v : Fin K → ℝ) : ℝ := ∑ x, ∑ y, v x * (if G.Adj x y then 1 else 0) * v y

/-- Moving weight between two vertices that are not joined changes the form linearly. -/
lemma gform_move (v : Fin K → ℝ) (i j : Fin K) (hij : ¬ G.Adj i j) (t : ℝ) :
    gform G (fun x => v x + t * ((if x = i then 1 else 0) - if x = j then 1 else 0)) =
      gform G v + 2 * t * (∑ y, (if G.Adj i y then 1 else 0) * v y -
        ∑ y, (if G.Adj j y then 1 else 0) * v y) := by
  have hji : ¬ G.Adj j i := fun h => hij h.symm
  let a : Fin K → Fin K → ℝ := fun x y => if G.Adj x y then 1 else 0
  let d : Fin K → ℝ := fun x => (if x = i then 1 else 0) - if x = j then 1 else 0
  have ha : ∀ x y, a x y = a y x := fun x y => by simp only [a, G.adj_comm]
  have hd : ∀ f : Fin K → ℝ, ∑ x, d x * f x = f i - f j := fun f => by
    simp [d, sub_mul, sum_sub_distrib]
  have e : gform G (fun x => v x + t * d x) = gform G v + t * ∑ x, d x * ∑ y, a x y * v y +
      t * ∑ y, d y * ∑ x, a x y * v x + t ^ 2 * ∑ x, d x * ∑ y, d y * a x y := by
    have c : ∑ y, d y * ∑ x, a x y * v x = ∑ x, ∑ y, d y * (a x y * v x) := by
      simp only [mul_sum]; rw [sum_comm]
    rw [c]
    simp only [gform, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [a]; ring
  have s : ∀ y, ∑ x, a x y * v x = ∑ x, a y x * v x := fun y =>
    sum_congr rfl fun x _ => by rw [ha]
  show gform G (fun x => v x + t * d x) = _
  rw [e, hd]
  simp only [s, hd]
  simp only [a, hij, hji, SimpleGraph.irrefl, ite_false]
  ring

/-- **Motzkin and Straus.** Without a clique of `k` vertices the form is at most `1 - 1/(k-1)`. -/
theorem motzkin_straus {k : ℕ} (hk : 2 ≤ k) (h : ¬ ∃ s, G.IsNClique k s) :
    ∀ v : Fin K → ℝ, IsBlend v → gform G v ≤ 1 - 1 / ((k:ℝ) - 1) := by
  suffices ∀ n, ∀ v : Fin K → ℝ, (supp v).card = n → IsBlend v →
      gform G v ≤ 1 - 1 / ((k:ℝ) - 1) from fun v hv => this _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hv
    have hk0 : (0:ℝ) < (k:ℝ) - 1 := by
      have : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    by_cases hc : G.IsClique (supp v : Set (Fin K))
    · -- the support is a clique
      have card : (supp v).card ≤ k - 1 := by
        by_contra hlt
        obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq (by omega : k ≤ (supp v).card)
        exact h ⟨s, (SimpleGraph.isNClique_iff G).mpr ⟨hc.subset (by exact_mod_cast hs), hsc⟩⟩
      have e : gform G v = 1 - ∑ x, v x ^ 2 := by
        have : ∀ x y, v x * (if G.Adj x y then 1 else 0) * v y =
            v x * v y - if x = y then v x * v y else 0 := fun x y => by
          by_cases hxy : x = y
          · subst hxy; simp
          rw [ite_eq_right (c := x = y) hxy, sub_zero]
          by_cases hx : v x = 0
          · simp [hx]
          by_cases hy : v y = 0
          · simp [hy]
          have : G.Adj x y := hc (by simp [supp, hx]) (by simp [supp, hy]) hxy
          simp [this]
        simp only [gform, this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hv.2,
          mul_one]
        congr 1
        exact sum_congr rfl fun x _ => by ring
      have h1 := one_le_card_mul_sq v hv
      have h2 : ((supp v).card : ℝ) ≤ (k:ℝ) - 1 := by
        have : ((supp v).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast card
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have h3 : 1 / ((k:ℝ) - 1) ≤ ∑ x, v x ^ 2 := by
        rw [div_le_iff₀ hk0]
        nlinarith [sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (v x)]
      rw [e]; linarith
    · -- two vertices of the support are not joined: move the weight of one to the other
      have : ∃ i j, v i ≠ 0 ∧ v j ≠ 0 ∧ i ≠ j ∧ ¬ G.Adj i j := by
        by_contra hne
        push Not at hne
        exact hc fun i hi j hj hij => hne i j (by simpa [supp] using hi) (by simpa [supp] using hj) hij
      have main : ∀ i j, v i ≠ 0 → v j ≠ 0 → i ≠ j → ¬ G.Adj i j →
          ∑ y, (if G.Adj j y then (1:ℝ) else 0) * v y ≤ ∑ y, (if G.Adj i y then (1:ℝ) else 0) * v y →
          gform G v ≤ 1 - 1 / ((k:ℝ) - 1) := fun i j hi hj hij hadj hle => by
        set u : Fin K → ℝ := fun x =>
          v x + v j * ((if x = i then 1 else 0) - if x = j then 1 else 0) with hu
        have ub : IsBlend u := by
          refine ⟨fun x => ?_, ?_⟩
          · simp only [hu]
            have := hv.1 x; have := hv.1 j
            by_cases h1 : x = i
            · rw [ite_eq_left h1, ite_eq_right (by rw [h1]; exact hij)]; linarith
            by_cases h2 : x = j
            · rw [ite_eq_right h1, ite_eq_left h2, h2]; linarith
            · rw [ite_eq_right h1, ite_eq_right h2]; linarith
          · simp only [hu, sum_add_distrib, hv.2, ← mul_sum, sum_sub_distrib]
            simp
        have us : supp u ⊂ supp v := by
          refine (ssubset_iff_of_subset fun x hx => ?_).mpr ⟨j, by simp [supp, hj], ?_⟩
          · simp only [supp, mem_filter, mem_univ, true_and] at hx ⊢
            intro h0
            apply hx
            have h1 : x ≠ i := fun h => hi (h ▸ h0)
            have h2 : x ≠ j := fun h => hj (h ▸ h0)
            simp [hu, h0, h1, h2]
          · simp [supp, hu, hij.symm]
        have := ih _ (hn ▸ card_lt_card us) u rfl ub
        rw [hu, gform_move G v i j hadj] at this
        have := mul_nonneg (hv.1 j) (sub_nonneg.mpr hle)
        linarith
      obtain ⟨i, j, hi, hj, hij, hadj⟩ := this
      rcases le_total (∑ y, (if G.Adj j y then (1:ℝ) else 0) * v y)
        (∑ y, (if G.Adj i y then (1:ℝ) else 0) * v y) with hle | hle
      · exact main i j hi hj hij hadj hle
      · exact main j i hj hi hij.symm (fun h => hadj h.symm) hle

/-- The matrix of a graph: adjacency minus the constant `(2k-3)/(2k-1)`. -/
def cliqueMatrix (k : ℕ) (g i : Fin K) : ℚ :=
  (if G.Adj g i then 1 else 0) - (2 * k - 3) / (2 * k - 1)

variable {k : ℕ}

lemma cliqueMatrix_le (hk : 2 ≤ k) (g i : Fin K) : |cliqueMatrix G k g i| ≤ 1 := by
  have h2 : (2:ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℚ) < 2 * k - 1 := by linarith
  have a : 0 ≤ (2 * (k:ℚ) - 3) / (2 * k - 1) := div_nonneg (by linarith) h0.le
  have b : (2 * (k:ℚ) - 3) / (2 * k - 1) ≤ 1 := by rw [div_le_one h0]; linarith
  rw [cliqueMatrix, abs_le]
  split_ifs <;> constructor <;> linarith

/-- The two scores of a graph. -/
noncomputable def cliqueA (hK : 1 ≤ K) (hk : 2 ≤ k) : Model (Fin K) (Fin (4 * K + 1)) :=
  matrixA hK (cliqueMatrix G k) 1 (cliqueMatrix_le G hk)
noncomputable def cliqueB (hK : 1 ≤ K) (hk : 2 ≤ k) : Model (Fin K) (Fin (4 * K + 1)) :=
  matrixB hK (cliqueMatrix G k) 1 (cliqueMatrix_le G hk)

lemma clique_diff (hK : 1 ≤ K) (hk : 2 ≤ k) {v : Fin K → ℝ} (hv : IsBlend v) :
    (cliqueB G hK hk).auroc v - (cliqueA G hK hk).auroc v =
      (gform G v - (2 * k - 3) / (2 * k - 1)) / (32 * (K:ℝ) ^ 3) := by
  rw [cliqueA, cliqueB, (matrix_law hK _ 1 (cliqueMatrix_le G hk)).2.2 v hv]
  have : quad (cliqueMatrix G k) v = gform G v - (2 * k - 3) / (2 * k - 1) := by
    have e : ∀ g i, v g * ((cliqueMatrix G k g i : ℚ) : ℝ) * v i =
        v g * (if G.Adj g i then 1 else 0) * v i - v g * ((2 * k - 3) / (2 * k - 1)) * v i :=
      fun g i => by rw [cliqueMatrix]; push_cast; split_ifs <;> push_cast <;> ring
    simp only [quad, e, sum_sub_distrib, gform, ← mul_sum, hv.2, mul_one, ← sum_mul, one_mul]
  rw [this]; push_cast; congr 1; ring

lemma level_eq {κ : ℝ} (h : 2 * κ - 1 ≠ 0) : (2 * κ - 3) / (2 * κ - 1) = 1 - 2 / (2 * κ - 1) := by
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h]; ring

/-- **Yes.** On a clique of `k` vertices `B` wins by `1 / (32 K³ k (2k-1))`. -/
theorem clique_yes (hK : 1 ≤ K) (hk : 2 ≤ k) (h : ∃ s, G.IsNClique k s) :
    ∃ v, IsBlend v ∧ (cliqueB G hK hk).auroc v - (cliqueA G hK hk).auroc v =
      1 / (32 * (K:ℝ) ^ 3 * k * (2 * k - 1)) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨hc, hcard⟩ := (SimpleGraph.isNClique_iff G).mp hs
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℝ) ≠ 0 := by linarith
  have hk1 : 2 * (k:ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (K:ℝ) ≠ 0 := by have : (1:ℝ) ≤ K := by exact_mod_cast hK
                             linarith
  let v : Fin K → ℝ := fun x => if x ∈ s then 1 / (k:ℝ) else 0
  have hv : IsBlend v := by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [v]; split_ifs <;> positivity
    · simp [v, sum_ite_mem, hcard, hk0]
  refine ⟨v, hv, ?_⟩
  have e : gform G v = 1 - 1 / k := by
    have : ∀ x y, v x * (if G.Adj x y then 1 else 0) * v y =
        v x * v y - if x = y then v x * v y else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp
      rw [ite_eq_right (c := x = y) hxy, sub_zero]
      by_cases hx : x ∈ s
      · by_cases hy : y ∈ s
        · simp [hc hx hy hxy]
        · simp [v, hy]
      · simp [v, hx]
    have sq : ∑ x, v x * v x = 1 / k := by
      have : ∀ x, v x * v x = if x ∈ s then 1 / (k:ℝ) * (1 / k) else 0 := fun x => by
        simp only [v]; split_ifs <;> ring
      simp only [this, sum_ite_mem, univ_inter, sum_const, hcard, nsmul_eq_mul]
      field_simp
    simp only [gform, this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hv.2,
      mul_one, sq]
  rw [clique_diff G hK hk hv, e, level_eq hk1]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (k:ℝ) - 1 := ⟨_, rfl⟩
  rw [← hD] at hk1 ⊢
  field_simp
  rw [hD]; ring

/-- **No.** Without such a clique `B` loses on every blend, by `1 / (32 K³ (k-1) (2k-1))`. -/
theorem clique_no (hK : 1 ≤ K) (hk : 2 ≤ k) (h : ¬ ∃ s, G.IsNClique k s) (v : Fin K → ℝ)
    (hv : IsBlend v) : (cliqueB G hK hk).auroc v +
      1 / (32 * (K:ℝ) ^ 3 * (k - 1) * (2 * k - 1)) ≤ (cliqueA G hK hk).auroc v := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < k - 1 := by linarith
  have hk3 : (0:ℝ) < 2 * k - 1 := by linarith
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have d := clique_diff G hK hk hv
  have m := motzkin_straus G hk h v hv
  have : (gform G v - (2 * k - 3) / (2 * k - 1)) / (32 * (K:ℝ) ^ 3) ≤
      (1 - 1 / ((k:ℝ) - 1) - (2 * k - 3) / (2 * k - 1)) / (32 * (K:ℝ) ^ 3) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e : (1 - 1 / ((k:ℝ) - 1) - (2 * k - 3) / (2 * k - 1)) / (32 * (K:ℝ) ^ 3) =
      -(1 / (32 * (K:ℝ) ^ 3 * (k - 1) * (2 * k - 1))) := by
    rw [level_eq hk3.ne']
    obtain ⟨D, hD⟩ : ∃ D, D = 2 * (k:ℝ) - 1 := ⟨_, rfl⟩
    rw [← hD] at hk3 ⊢
    field_simp
    rw [hD]; ring
  linarith

/-- **The reduction.** `B` wins on some blend exactly when there is a clique of `k` vertices. -/
theorem clique_reduction (hK : 1 ≤ K) (hk : 2 ≤ k) :
    (∃ v, IsBlend v ∧ (cliqueA G hK hk).auroc v < (cliqueB G hK hk).auroc v) ↔
      ∃ s, G.IsNClique k s := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < k - 1 := by linarith
  have hk3 : (0:ℝ) < 2 * k - 1 := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  constructor
  · rintro ⟨v, hv, hlt⟩
    by_contra h
    have := clique_no G hK hk h v hv
    have : 0 < 1 / (32 * (K:ℝ) ^ 3 * (k - 1) * (2 * k - 1)) := by positivity
    linarith
  · intro h
    obtain ⟨v, hv, e⟩ := clique_yes G hK hk h
    have : 0 < 1 / (32 * (K:ℝ) ^ 3 * k * (2 * k - 1)) := by positivity
    exact ⟨v, hv, by linarith⟩

/-! ### The tables are small -/

/-- The table of masses, a computable function in exact fractions; `σ = 1` for `A`, `-1` for `B`. -/
def cliqueTable (k : ℕ) (σ : ℤ) (g : Fin K) (s : Fin (4 * K + 1)) : ℚ :=
  jump (4 * K) (level (cliqueMatrix G k) 1 σ g) s

lemma cliqueA_table (hK : 1 ≤ K) (hk : 2 ≤ k) (g : Fin K) (s : Fin (4 * K + 1)) :
    (cliqueA G hK hk).x s = (s:ℝ) / (4 * K : ℕ) ∧
    (cliqueA G hK hk).pos g s = (s:ℝ) / (4 * K : ℕ) * cliqueTable G k 1 g s ∧
    (cliqueA G hK hk).neg g s = (1 - (s:ℝ) / (4 * K : ℕ)) * cliqueTable G k 1 g s := by
  rw [cliqueTable, Int.cast_one]; exact ⟨rfl, rfl, rfl⟩

lemma cliqueB_table (hK : 1 ≤ K) (hk : 2 ≤ k) (g : Fin K) (s : Fin (4 * K + 1)) :
    (cliqueB G hK hk).x s = (s:ℝ) / (4 * K : ℕ) ∧
    (cliqueB G hK hk).pos g s = (s:ℝ) / (4 * K : ℕ) * cliqueTable G k (-1) g s ∧
    (cliqueB G hK hk).neg g s = (1 - (s:ℝ) / (4 * K : ℕ)) * cliqueTable G k (-1) g s := by
  rw [cliqueTable, Int.cast_neg, Int.cast_one]; exact ⟨rfl, rfl, rfl⟩

/-- All masses are multiples of `1 / (16 K (2k-1))`, so the tables have polynomial size. -/
theorem cliqueTable_denominator (hK : 1 ≤ K) (hk : 2 ≤ k) (σ : ℤ) (g : Fin K)
    (s : Fin (4 * K + 1)) : ∃ z : ℤ, cliqueTable G k σ g s = z / (16 * K * (2 * k - 1)) := by
  have hK0 : (K:ℚ) ≠ 0 := by positivity
  have hk2 : (2:ℚ) ≤ k := by exact_mod_cast hk
  have hk1 : 2 * (k:ℚ) - 1 ≠ 0 := by linarith
  have lev : ∀ j, ∃ z : ℤ, level (cliqueMatrix G k) 1 σ g j = z / (16 * K * (2 * k - 1)) := fun j => by
    rw [level, bump]
    split_ifs with h h'
    · by_cases ha : G.Adj g ⟨j / 4, h⟩
      · refine ⟨(2 * j + 1) * 2 * (2 * k - 1) + (2 + σ * (2 * k - 1)) * pat (j % 4), ?_⟩
        rw [cliqueMatrix, ite_eq_left ha]; push_cast; field_simp; ring
      · refine ⟨(2 * j + 1) * 2 * (2 * k - 1) + (-(2 * k - 3) + σ * (2 * k - 1)) * pat (j % 4), ?_⟩
        rw [cliqueMatrix, ite_eq_right ha]; push_cast; field_simp; ring
    · by_cases ha : G.Adj g ⟨j / 4, h⟩
      · refine ⟨(2 * j + 1) * 2 * (2 * k - 1) + 2 * pat (j % 4), ?_⟩
        rw [cliqueMatrix, ite_eq_left ha]; push_cast; field_simp; ring
      · refine ⟨(2 * j + 1) * 2 * (2 * k - 1) - (2 * k - 3) * pat (j % 4), ?_⟩
        rw [cliqueMatrix, ite_eq_right ha]; push_cast; field_simp; ring
    · refine ⟨(2 * j + 1) * 2 * (2 * k - 1), ?_⟩
      push_cast; field_simp; ring
  have edg : ∀ j, ∃ z : ℤ, edge (4 * K) (level (cliqueMatrix G k) 1 σ g) j =
      z / (16 * K * (2 * k - 1)) := fun j => by
    rw [edge]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact lev _
    · exact ⟨16 * K * (2 * k - 1), by push_cast; field_simp⟩
  obtain ⟨a, ha⟩ := edg (s + 1)
  obtain ⟨b, hb⟩ := edg s
  exact ⟨a - b, by rw [cliqueTable, jump, ha, hb]; push_cast; ring⟩

end graph
end BlendAudit
