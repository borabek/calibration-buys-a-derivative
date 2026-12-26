import BlendAudit.SampleSize

/-!
# Pair averages with groups of different sizes

Group `g` has `n g` people. The average of a symmetric pair function over pairs of different people is
unbiased, and it is close to its mean for all pairs of groups at once.
-/

open Finset

namespace BlendAudit

section unequal
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] {n : ι → ℕ}

/-- The number of ordered pairs of different people from groups `g` and `h`. -/
def couples (n : ι → ℕ) (g h : ι) : ℚ := n g * n h - if g = h then (n g : ℚ) else 0

/-- Sum of the squared influences of all people on the average for groups `g` and `h`. -/
def noise (n : ι → ℕ) (g h : ι) : ℚ := 4 / n g + 4 / n h + if g = h then 8 / (n g : ℚ) else 0

/-- Average of a pair function over pairs of different people. -/
noncomputable def average (k : Z × Bool → Z × Bool → ℝ) (g h : ι)
    (X : (Σ g, Fin (n g)) → Z × Bool) : ℝ :=
  (∑ i, ∑ j, k (X ⟨g, i⟩) (X ⟨h, j⟩)) / (couples n g h : ℝ)

omit [Fintype ι] in
lemma couples_cast (n : ι → ℕ) (g h : ι) :
    (couples n g h : ℝ) = n g * n h - if g = h then (n g : ℝ) else 0 := by
  rw [couples]; split_ifs <;> push_cast <;> rfl

omit [Fintype ι] in
lemma noise_cast (n : ι → ℕ) (g h : ι) :
    (noise n g h : ℝ) = 4 / n g + 4 / n h + if g = h then 8 / (n g : ℝ) else 0 := by
  rw [noise]; split_ifs <;> push_cast <;> rfl

omit [Fintype ι] in
lemma couples_pos (hn : ∀ g, 2 ≤ n g) (g h : ι) : (0:ℝ) < couples n g h := by
  have a : (2:ℝ) ≤ n g := by exact_mod_cast hn g
  have b : (2:ℝ) ≤ n h := by exact_mod_cast hn h
  rw [couples_cast]
  by_cases e : g = h
  · subst e; simp only [ite_true]; nlinarith
  · simp only [e, ite_false]; nlinarith

omit [Fintype ι] in
lemma noise_pos (hn : ∀ g, 2 ≤ n g) (g h : ι) : (0:ℝ) < noise n g h := by
  have a : (2:ℝ) ≤ n g := by exact_mod_cast hn g
  have b : (2:ℝ) ≤ n h := by exact_mod_cast hn h
  have c : (0:ℝ) < 4 / n g := by positivity
  have d : (0:ℝ) < 4 / n h := by positivity
  rw [noise_cast]
  split_ifs
  · have : (0:ℝ) < 8 / n g := by positivity
    linarith
  · linarith

lemma average_mean (M : Score ι Z) (hn : ∀ g, 2 ≤ n g) {k : Z × Bool → Z × Bool → ℝ}
    (hk : ∀ v, k v v = 0) (g h : ι) :
    mean (fun a : Σ g, Fin (n g) => M.law a.1) (average k g h) = M.cross k g h := by
  classical
  have hp : ∀ a : Σ g, Fin (n g), IsBlend (M.law a.1) := fun a => M.law_blend a.1
  have hc := (couples_pos hn g h).ne'
  have e : ∀ X : (Σ g, Fin (n g)) → Z × Bool, average k g h X =
      (1 / (couples n g h : ℝ)) * ∑ i, ∑ j, k (X ⟨g, i⟩) (X ⟨h, j⟩) := fun X => by
    rw [average]; ring
  rw [funext e]
  simp only [mean_mul, mean_sum]
  rw [one_div, inv_mul_eq_div, div_eq_iff hc]
  by_cases hg : g = h
  · subst hg
    have t : ∀ i j : Fin (n g), mean (fun a : Σ g, Fin (n g) => M.law a.1)
        (fun X => k (X ⟨g, i⟩) (X ⟨g, j⟩)) = M.cross k g g - if i = j then M.cross k g g else 0 :=
      fun i j => by
        by_cases hij : i = j
        · subst hij; simp [hk, mean_const hp]
        · rw [ite_eq_right hij, mean_two hp fun h' => hij (by simpa using h')]
          simp [Score.cross]
    simp only [t, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq,
      mem_univ, ite_true]
    rw [couples_cast]; simp only [ite_true]; ring
  · have t : ∀ (i : Fin (n g)) (j : Fin (n h)), mean (fun a : Σ g, Fin (n g) => M.law a.1)
        (fun X => k (X ⟨g, i⟩) (X ⟨h, j⟩)) = M.cross k g h := fun i j => by
      rw [mean_two hp fun h' => hg (congrArg Sigma.fst h')]
      rfl
    simp only [t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [couples_cast]; simp only [hg, ite_false]; ring

/-- Influence of one person. -/
noncomputable def influence (n : ι → ℕ) (g h a : ι) : ℝ :=
  (if a = g then 2 / (n g : ℝ) else 0) + if a = h then 2 / (n h : ℝ) else 0

omit [Fintype ι] [Fintype Z] in
lemma average_moves (hn : ∀ g, 2 ≤ n g) {k : Z × Bool → Z × Bool → ℝ} (hk : ∀ v, k v v = 0)
    (hr : ∀ u v u' v', k u v - k u' v' ≤ 2) (g h : ι) :
    Moves (average (n := n) k g h) fun a => influence n g h a.1 := by
  rintro ⟨g₀, i₀⟩ X Y hXY
  have hc := couples_pos hn g h
  have hg0 : (2:ℝ) ≤ n g := by exact_mod_cast hn g
  have hh0 : (2:ℝ) ≤ n h := by exact_mod_cast hn h
  have other : ∀ (g' : ι) (i : Fin (n g')), g' ≠ g₀ → X ⟨g', i⟩ = Y ⟨g', i⟩ := fun g' i hg =>
    hXY _ fun e => hg (congrArg Sigma.fst e)
  have same : ∀ i, i ≠ i₀ → X ⟨g₀, i⟩ = Y ⟨g₀, i⟩ := fun i hi =>
    hXY _ fun e => hi (by simpa using e)
  show _ ≤ influence n g h g₀
  rw [average, average, ← sub_div, div_le_iff₀ hc, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  by_cases h1 : g₀ = g
  · subst h1
    by_cases h2 : g₀ = h
    · subst h2
      rw [sum_cross_shape _ i₀ (fun i j hi hj => by rw [same i hi, same j hj, sub_self])
        (by rw [hk, hk, sub_self]), ← add_sum_erase univ _ (mem_univ i₀)]
      have b : ∑ j ∈ univ.erase i₀, ((k (X ⟨g₀, i₀⟩) (X ⟨g₀, j⟩) - k (Y ⟨g₀, i₀⟩) (Y ⟨g₀, j⟩)) +
          (k (X ⟨g₀, j⟩) (X ⟨g₀, i₀⟩) - k (Y ⟨g₀, j⟩) (Y ⟨g₀, i₀⟩))) ≤
            ∑ _j ∈ univ.erase i₀, (4:ℝ) := sum_le_sum fun j _ => by
        linarith [hr (X ⟨g₀, i₀⟩) (X ⟨g₀, j⟩) (Y ⟨g₀, i₀⟩) (Y ⟨g₀, j⟩),
          hr (X ⟨g₀, j⟩) (X ⟨g₀, i₀⟩) (Y ⟨g₀, j⟩) (Y ⟨g₀, i₀⟩)]
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by linarith [hn g₀])] at b
      have r : influence n g₀ g₀ g₀ * (couples n g₀ g₀ : ℝ) = ((n g₀ : ℝ) - 1) * 4 := by
        rw [influence, couples_cast]; simp only [ite_true]; field_simp; ring
      rw [r]
      simp only [hk, sub_self, add_zero, zero_add]
      push_cast at b
      exact b
    · have b : ∑ i, ∑ j, (k (X ⟨g₀, i⟩) (X ⟨h, j⟩) - k (Y ⟨g₀, i⟩) (Y ⟨h, j⟩)) ≤ n h * 2 := by
        rw [sum_eq_single i₀ (fun i _ hi => sum_eq_zero fun j _ => by
          rw [same i hi, other h j (Ne.symm h2), sub_self]) fun hk => absurd (mem_univ _) hk]
        refine (sum_le_sum fun j _ => hr _ _ _ _).trans ?_
        simp
      refine b.trans (le_of_eq ?_)
      rw [influence, couples_cast]; simp only [h2, ite_true, ite_false]; field_simp; ring
  · by_cases h2 : g₀ = h
    · subst h2
      have b : ∑ i, ∑ j, (k (X ⟨g, i⟩) (X ⟨g₀, j⟩) - k (Y ⟨g, i⟩) (Y ⟨g₀, j⟩)) ≤ n g * 2 := by
        rw [sum_comm, sum_eq_single i₀ (fun j _ hj => sum_eq_zero fun i _ => by
          rw [same j hj, other g i (Ne.symm h1), sub_self]) fun hk => absurd (mem_univ _) hk]
        refine (sum_le_sum fun j _ => hr _ _ _ _).trans ?_
        simp
      refine b.trans (le_of_eq ?_)
      rw [influence, couples_cast]
      simp only [h1, Ne.symm h1, ite_true, ite_false]; field_simp; ring
    · refine le_of_eq ?_
      rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
        rw [other g i (Ne.symm h1), other h j (Ne.symm h2), sub_self], influence]
      simp [h1, h2]

lemma influence_sq (hn : ∀ g, 2 ≤ n g) (g h : ι) :
    ∑ a : Σ g, Fin (n g), influence n g h a.1 ^ 2 = noise n g h := by
  have hg0 : (2:ℝ) ≤ n g := by exact_mod_cast hn g
  have hh0 : (2:ℝ) ≤ n h := by exact_mod_cast hn h
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [noise_cast]
  by_cases e : g = h
  · subst e
    rw [Fintype.sum_eq_single g fun a ha => by simp [influence, ha]]
    simp only [influence, ite_true]; field_simp; ring
  · rw [Fintype.sum_eq_add g h e fun a ha => by simp [influence, ha.1, ha.2]]
    simp only [influence, e, Ne.symm e, ite_true, ite_false]; field_simp; ring

/-- One pair of groups. -/
lemma average_tail (M : Score ι Z) (hn : ∀ g, 2 ≤ n g) {k : Z × Bool → Z × Bool → ℝ}
    (hk : ∀ v, k v v = 0) (hr : ∀ u v u' v', k u v - k u' v' ≤ 2) (g h : ι) {l : ℝ} (hl : 0 ≤ l) :
    prob (fun a : Σ g, Fin (n g) => M.law a.1) (fun X =>
      √((noise n g h : ℝ) * l / 2) ≤ M.cross k g h - average k g h X) ≤ Real.exp (-l) := by
  have hp : ∀ a : Σ g, Fin (n g), IsBlend (M.law a.1) := fun a => M.law_blend a.1
  have hc := noise_pos hn g h
  have mv : Moves (fun X => (-1) * average (n := n) k g h X) fun a => influence n g h a.1 :=
    fun i x x' hx => by
      have := average_moves hn hk hr g h i x' x fun j hj => (hx j hj).symm
      linarith
  have := mcdiarmid hp mv (influence_sq hn g h).le hc (Real.sqrt_nonneg ((noise n g h : ℝ) * l / 2))
  rw [mean_mul, average_mean M hn hk, Real.sq_sqrt (by positivity)] at this
  have e : 2 * ((noise n g h : ℝ) * l / 2) / noise n g h = l := by field_simp
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; funext X
  rw [show (-1) * average k g h X - (-1) * M.cross k g h = M.cross k g h - average k g h X by ring]

end unequal
end BlendAudit
