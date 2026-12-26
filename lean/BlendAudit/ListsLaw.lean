import BlendAudit.SeveralLists

/-!
# The hidden win for groups in several lists

A blend of any groups that are split into `M` lists has a neighbour with `k + (3 L + 4) M` groups whose squared distance is at most `(1 + 3 / L²) / (12 k²)` times the sum of the squared variations
along the lists. If the mean laws of the lists lie in an affine space of dimension `r`, the number of lists plays no role, and `r + 1` takes its place. For calibrated scores this bounds the hidden
win at every outcome rate, and no maximiser is needed.
-/

open Finset MeasureTheory

namespace BlendAudit

section lists
variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {S T : Type*} [Fintype S] [Fintype T]

/-- A blend as weights of the lists and weights inside the lists. -/
lemma split_lists {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w) : ∃ u : ∀ c, Fin (n c + 1) → ℝ, IsBlend (fun c => ∑ g, w ⟨c, g⟩) ∧ (∀ c, IsBlend (u c)) ∧
    (∀ c g, w ⟨c, g⟩ = (∑ g, w ⟨c, g⟩) * u c g) ∧ ∀ c g, w ⟨c, g⟩ = 0 → (∑ g, w ⟨c, g⟩) = 0 ∨ u c g = 0 := by
  classical
  have ω0 : ∀ c, 0 ≤ ∑ g, w ⟨c, g⟩ := fun c => sum_nonneg fun g _ => hw.1 _
  refine ⟨fun c g => if ∑ g, w ⟨c, g⟩ = 0 then (if g = 0 then 1 else 0) else w ⟨c, g⟩ / ∑ g, w ⟨c, g⟩, ⟨ω0, by rw [← hw.2, Fintype.sum_sigma]⟩, fun c => ?_, fun c g => ?_, fun c g h => ?_⟩
  · by_cases z : ∑ g, w ⟨c, g⟩ = 0
    · simp only [z, if_true]; exact ⟨fun g => by beta_reduce; split_ifs <;> norm_num, by simp⟩
    · simp only [z, if_false]; exact ⟨fun g => div_nonneg (hw.1 _) (ω0 c), by rw [← sum_div, div_self z]⟩
  · by_cases z : ∑ g, w ⟨c, g⟩ = 0
    · rw [z, zero_mul]; exact (sum_eq_zero_iff_of_nonneg fun g _ => hw.1 _).1 z g (mem_univ g)
    · simp only [z, if_false]; field_simp
  · by_cases z : ∑ g, w ⟨c, g⟩ = 0
    · exact Or.inl z
    · right; simp only [z, if_false, h, zero_div]

lemma join_lists {ω : κ → ℝ} (hω : IsBlend ω) {v : ∀ c, Fin (n c + 1) → ℝ} (hv : ∀ c, IsBlend (v c)) : IsBlend fun i : Σ c, Fin (n c + 1) => ω i.1 * v i.1 i.2 :=
  ⟨fun i => mul_nonneg (hω.1 _) ((hv _).1 _), by rw [Fintype.sum_sigma]; simp only [← mul_sum, (hv _).2, mul_one]; exact hω.2⟩

lemma supp_join {ω : κ → ℝ} {v : ∀ c, Fin (n c + 1) → ℝ} {s : Finset κ} (hs : ∀ c, c ∉ s → ω c = 0) :
    (supp fun i : Σ c, Fin (n c + 1) => ω i.1 * v i.1 i.2).card ≤ ∑ c ∈ s, (supp (v c)).card := by
  classical
  rw [← card_sigma]
  refine card_le_card fun i hi => ?_
  have : ω i.1 * v i.1 i.2 ≠ 0 := by simpa [supp] using hi
  refine mem_sigma.2 ⟨?_, by simpa [supp] using right_ne_zero_of_mul this⟩
  by_contra h
  exact left_ne_zero_of_mul this (hs _ h)

/-- Two blends with the same law inside each list up to the weights: the distance in terms of the lists. -/
lemma dist_lists (x : S → ℝ) (β : (Σ c, Fin (n c + 1)) → S → ℝ) {w : (Σ c, Fin (n c + 1)) → ℝ} {ω : κ → ℝ} (u v : ∀ c, Fin (n c + 1) → ℝ)
    (hw : ∀ t, upto x (mix β w) t = ∑ c, ω c * ∑ g, u c g * upto x (β ⟨c, g⟩) t) :
    lawDist x (mix β fun i => ω i.1 * v i.1 i.2) (mix β w) = ∫ t in (0:ℝ)..1, (∑ c, ω c * ∑ g, (v c g - u c g) * upto x (β ⟨c, g⟩) t) ^ 2 := by
  rw [lawDist]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : upto x (mix β fun i => ω i.1 * v i.1 i.2) t - upto x (mix β w) t = ∑ c, ω c * ∑ g, (v c g - u c g) * upto x (β ⟨c, g⟩) t := by
    rw [hw, upto_mix, Fintype.sum_sigma, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [sub_mul, sum_sub_distrib, mul_sub, mul_sum, mul_assoc]
  simp only [this, sq]

/-- Several lists, with a linear function `l` of the blend added. -/
theorem several_lists_along (x : S → ℝ) (β : (Σ c, Fin (n c + 1)) → S → ℝ) (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w) (l : (Σ c, Fin (n c + 1)) → ℝ) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k + (3 * L + 4) * Fintype.card κ ∧ (∀ i, w i = 0 → v i = 0) ∧
      lawDist x (mix β v) (mix β w) + ∑ i, (v i - w i) * l i ≤ (1 + 3 / L ^ 2) / (12 * k ^ 2) * ∑ c, spanSq (fun i => upto x (β i)) c := by
  classical
  obtain ⟨u, hω, hu, e, z⟩ := split_lists hw
  set ω : κ → ℝ := fun c => ∑ g, w ⟨c, g⟩ with hωd
  obtain ⟨v, v1, v2, v3, v4⟩ := lists_core (fun i => upto x (β i)) (fun i => nice_upto _ _) L k hL hk hω univ (fun c h => absurd (mem_univ c) h) u hu l
  refine ⟨fun i => ω i.1 * v i.1 i.2, join_lists hω v1, (supp_join fun c h => absurd (mem_univ c) h).trans v3, fun i h => ?_, ?_⟩
  · rcases z i.1 i.2 h with a | a
    · show ω i.1 * _ = 0; rw [show ω i.1 = 0 from a, zero_mul]
    · simp only [v2 _ _ a, mul_zero]
  · have a := dist_lists x β (w := w) (ω := ω) u v fun t => by
      rw [upto_mix, Fintype.sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by rw [← mul_assoc, ← e]
    have b : ∑ i : Σ c, Fin (n c + 1), (ω i.1 * v i.1 i.2 - w i) * l i = ∑ c, ω c * ∑ g, (v c g - u c g) * l ⟨c, g⟩ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun g _ => ?_
      have := e c g
      linear_combination (-(l ⟨c, g⟩)) * this
    rw [a, b]; exact v4

/-- **Several lists.** The groups are split into lists, in any way and with any overlaps. -/
theorem several_lists (x : S → ℝ) (β : (Σ c, Fin (n c + 1)) → S → ℝ) (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k + (3 * L + 4) * Fintype.card κ ∧ (∀ i, w i = 0 → v i = 0) ∧
      lawDist x (mix β v) (mix β w) ≤ (1 + 3 / L ^ 2) / (12 * k ^ 2) * ∑ c, spanSq (fun i => upto x (β i)) c := by
  obtain ⟨v, a, b, c, d⟩ := several_lists_along x β L k hL hk hw fun _ => 0
  exact ⟨v, a, b, c, by simpa using d⟩

/-- Lists whose mean laws lie in an affine space of dimension `r`, with a linear function `l` of the blend added. -/
theorem flat_lists_along (x : S → ℝ) (β : (Σ c, Fin (n c + 1)) → S → ℝ) (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w)
    {r : ℕ} (y : κ → Fin r → ℝ) (H₀ : ℝ → ℝ) (H : Fin r → ℝ → ℝ)
    (flat : ∀ c t, ∑ g, w ⟨c, g⟩ * upto x (β ⟨c, g⟩) t = (∑ g, w ⟨c, g⟩) * (H₀ t + ∑ j, y c j * H j t))
    {E : ℝ} (hE : ∀ c, spanSq (fun i => upto x (β i)) c ≤ E) (l : (Σ c, Fin (n c + 1)) → ℝ) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k + (3 * L + 4) * (r + 1) ∧ (∀ i, w i = 0 → v i = 0) ∧
      lawDist x (mix β v) (mix β w) + ∑ i, (v i - w i) * l i ≤ (1 + 3 / L ^ 2) / (12 * k ^ 2) * ((r + 1) * E) := by
  classical
  obtain ⟨u, hω, hu, e, z⟩ := split_lists hw
  set ω : κ → ℝ := fun c => ∑ g, w ⟨c, g⟩ with hωd
  let K := {c // ω c ≠ 0}
  have restrict : ∀ (a f : κ → ℝ), (∀ c, ω c = 0 → a c = 0) → ∑ c, a c * f c = ∑ c : K, a c * f c := fun a f h => by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c => ω c ≠ 0) fun c => a c * f c]
    have : ∑ c : {c // ¬ ω c ≠ 0}, a c * f c = 0 := sum_eq_zero fun c _ => by rw [h c (not_not.1 c.2), zero_mul]
    rw [this, add_zero]
  have hK : IsBlend fun c : K => ω c := ⟨fun c => hω.1 c, by
    have := restrict ω (fun _ => 1) fun _ h => h
    simp only [mul_one] at this; rw [← this]; exact hω.2⟩
  let lam : κ → ℝ := fun c => ∑ g, u c g * l ⟨c, g⟩
  have cvx : ConvexOn ℝ Set.univ fun a : K → ℝ => -∑ c, a c * lam c := by
    refine ⟨convex_univ, fun a _ b _ p q _ _ _ => le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_neg, mul_sum, mul_assoc, neg_add]
  obtain ⟨a, ha, ac, ar, al⟩ := exists_sparse_rows' (fun j (c : K) => y c j) _ cvx (fun c : K => ω c) hK
  let a' : κ → ℝ := fun c => if h : ω c ≠ 0 then a ⟨c, h⟩ else 0
  have a'K : ∀ c : K, a' c = a c := fun c => dif_pos c.2
  have a'0 : ∀ c, ω c = 0 → a' c = 0 := fun c h => dif_neg (not_not.2 h)
  have ha' : IsBlend a' := ⟨fun c => by simp only [a']; split_ifs; exacts [ha.1 _, le_rfl], by
    have := restrict a' (fun _ => 1) a'0
    simp only [mul_one, a'K] at this; rw [this]; exact ha.2⟩
  have sc : (supp a').card ≤ r + 1 := by
    have : (supp a').card ≤ (supp a).card := by
      have sub : supp a' ⊆ (supp a).map (Function.Embedding.subtype _) := fun c hc => by
        have h : a' c ≠ 0 := by simpa [supp] using hc
        have h' : ω c ≠ 0 := fun q => h (a'0 c q)
        refine mem_map.2 ⟨⟨c, h'⟩, ?_, rfl⟩
        have := a'K ⟨c, h'⟩
        simp only [supp, mem_filter, mem_univ, true_and]; rw [← this]; exact h
      exact (card_le_card sub).trans (card_map _).le
    exact this.trans (by simpa using ac)
  obtain ⟨v, v1, v2, v3, v4⟩ := lists_core (fun i => upto x (β i)) (fun i => nice_upto _ _) L k hL hk ha' (supp a') (fun c h => by simpa [supp] using h) u hu l
  have inner : ∀ c, ω c ≠ 0 → ∀ t, ∑ g, u c g * upto x (β ⟨c, g⟩) t = H₀ t + ∑ j, y c j * H j t := fun c h t => by
    have f := flat c t
    have : ∑ g, w ⟨c, g⟩ * upto x (β ⟨c, g⟩) t = ω c * ∑ g, u c g * upto x (β ⟨c, g⟩) t := by
      rw [mul_sum]; exact sum_congr rfl fun g _ => by rw [← mul_assoc, ← e]
    rw [this] at f; exact mul_left_cancel₀ h f
  have value : ∀ b : κ → ℝ, IsBlend b → (∀ c, ω c = 0 → b c = 0) → ∀ t, ∑ c, b c * ∑ g, u c g * upto x (β ⟨c, g⟩) t = H₀ t + ∑ j, (∑ c : K, b c * y c j) * H j t := fun b hb h0 t => by
    have one : ∑ c : K, b c = 1 := by
      have := restrict b (fun _ => 1) h0
      simp only [mul_one] at this; rw [← this]; exact hb.2
    rw [restrict b _ h0]
    have : ∀ c : K, b c * ∑ g, u c g * upto x (β ⟨c, g⟩) t = b c * H₀ t + ∑ j, b c * y c j * H j t := fun c => by
      rw [inner c c.2, mul_add, mul_sum]; exact congrArg _ (sum_congr rfl fun j _ => by ring)
    simp only [this]
    rw [sum_add_distrib, ← sum_mul, one, one_mul, sum_comm]
    simp only [sum_mul]
  have law : ∀ t, upto x (mix β w) t = ∑ c, a' c * ∑ g, u c g * upto x (β ⟨c, g⟩) t := fun t => by
    have s1 : upto x (mix β w) t = ∑ c, ω c * ∑ g, u c g * upto x (β ⟨c, g⟩) t := by
      rw [upto_mix, Fintype.sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun g _ => by rw [← mul_assoc, ← e]
    rw [s1, value ω hω (fun _ h => h) t, value a' ha' a'0 t]
    simp only [a'K, ar]
  refine ⟨fun i => a' i.1 * v i.1 i.2, join_lists ha' v1, ?_, fun i h => ?_, ?_⟩
  · refine (supp_join (s := supp a') fun c h => by simpa [supp] using h).trans (v3.trans ?_)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ sc) _
  · rcases z i.1 i.2 h with q | q
    · simp only [a'0 _ q, zero_mul]
    · simp only [v2 _ _ q, mul_zero]
  · rw [dist_lists x β u v law]
    have lin : ∑ i : Σ c, Fin (n c + 1), (a' i.1 * v i.1 i.2 - w i) * l i ≤ ∑ c, a' c * ∑ g, (v c g - u c g) * l ⟨c, g⟩ := by
      have p1 : ∑ i : Σ c, Fin (n c + 1), (a' i.1 * v i.1 i.2 - w i) * l i = ∑ c, a' c * ∑ g, v c g * l ⟨c, g⟩ - ∑ c, ω c * lam c := by
        rw [Fintype.sum_sigma, ← sum_sub_distrib]
        refine sum_congr rfl fun c _ => ?_
        simp only [lam, mul_sum]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun g _ => ?_
        have := e c g
        linear_combination (-(l ⟨c, g⟩)) * this
      have p2 : ∑ c, a' c * ∑ g, (v c g - u c g) * l ⟨c, g⟩ = ∑ c, a' c * ∑ g, v c g * l ⟨c, g⟩ - ∑ c, a' c * lam c := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun c _ => ?_
        simp only [lam, sub_mul, sum_sub_distrib, mul_sub]
      have p3 : ∑ c, a' c * lam c ≤ ∑ c, ω c * lam c := by
        rw [restrict a' lam a'0, restrict ω lam fun _ h => h]
        simp only [a'K]; linarith
      rw [p1, p2]; linarith
    refine (add_le_add_right lin _).trans (v4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have E0 : 0 ≤ E := by
      by_contra h
      push Not at h
      have no : ∀ c : κ, False := fun c => by linarith [hE c, spanSq_nonneg (fun i => upto x (β i)) c]
      have := hω.2
      rw [sum_eq_zero fun c _ => (no c).elim] at this
      norm_num at this
    calc _ ≤ ∑ _c ∈ supp a', E := sum_le_sum fun c _ => hE c
      _ = (supp a').card * E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r + 1) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast sc) E0

/-- **Many lists with few mean laws.** The mean laws of the lists lie in an affine space of dimension `r`. Then `r + 1` takes the place of the number of lists. -/
theorem flat_lists (x : S → ℝ) (β : (Σ c, Fin (n c + 1)) → S → ℝ) (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w)
    {r : ℕ} (y : κ → Fin r → ℝ) (H₀ : ℝ → ℝ) (H : Fin r → ℝ → ℝ)
    (flat : ∀ c t, ∑ g, w ⟨c, g⟩ * upto x (β ⟨c, g⟩) t = (∑ g, w ⟨c, g⟩) * (H₀ t + ∑ j, y c j * H j t))
    {E : ℝ} (hE : ∀ c, spanSq (fun i => upto x (β i)) c ≤ E) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k + (3 * L + 4) * (r + 1) ∧ (∀ i, w i = 0 → v i = 0) ∧
      lawDist x (mix β v) (mix β w) ≤ (1 + 3 / L ^ 2) / (12 * k ^ 2) * ((r + 1) * E) := by
  obtain ⟨v, a, b, c, d⟩ := flat_lists_along x β L k hL hk hw y H₀ H flat hE fun _ => 0
  exact ⟨v, a, b, c, by simpa using d⟩

end lists

/-- **From distances to wins, at any outcome rate.** If for every linear function of the blend some blend `v` of few groups is close to `w` and does not gain in that function, then `w` hides little. -/
theorem win_of_along {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T] (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
    {w : ι → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) {K : ℕ} {E D : ℝ} (hD : -(1 / 2) ≤ D)
    (near : ∀ l : ι → ℝ, ∃ v, IsBlend v ∧ (supp v).card ≤ K ∧ lawDist B.x (mix B.toScore.β v) (mix B.toScore.β w) + ∑ i, (v i - w i) * l i ≤ E)
    (few : ∀ v, IsBlend v → (supp v).card ≤ K → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) :
    B.auroc w - A.auroc w ≤ D + E / (2 * (B.prev w * (1 - B.prev w))) := by
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  obtain ⟨L, hL⟩ := lack_expand A B D w
  obtain ⟨v, hv, hc, hE⟩ := near L
  have low := lack_nonneg_at A B hAB hv (few v hv hc)
  rw [hL v, lack_eq A B hAB D hw h0 h1] at low
  have dA := rate_le_dist A hv hw
  rw [hprev, hprev] at dA
  have P : 0 < B.prev w * (1 - B.prev w) := mul_pos h0 (sub_pos.2 h1)
  have : B.auroc w - A.auroc w - D ≤ E / (2 * (B.prev w * (1 - B.prev w))) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * D) (sq_nonneg (B.prev v - B.prev w))]
  linarith

section laws
variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {S T : Type*} [Fintype S] [Fintype T]
  (A : Model (Σ c, Fin (n c + 1)) S) (B : Model (Σ c, Fin (n c + 1)) T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s)
include hAB

/-- **The hidden win for several lists.** At outcome rate `1 / 2` and with `∑ D_c ≤ 1` the bound is `D + (1 + 3 / L²) / (6 k²)`. -/
theorem several_lists_law (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {D : ℝ} (hD : -(1 / 2) ≤ D)
    (few : ∀ v, IsBlend v → (supp v).card ≤ k + (3 * L + 4) * Fintype.card κ → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) :
    B.auroc w - A.auroc w ≤ D + (1 + 3 / L ^ 2) / (12 * k ^ 2) * (∑ c, spanSq (fun i => upto B.x (B.toScore.β i)) c) / (2 * (B.prev w * (1 - B.prev w))) :=
  win_of_along A B hAB hw h0 h1 hD (fun l => by
    obtain ⟨v, a, b, -, d⟩ := several_lists_along B.x B.toScore.β L k hL hk hw l
    exact ⟨v, a, b, d⟩) few

/-- **The hidden win for many lists with few mean laws.** At outcome rate `1 / 2` and with `(r + 1) E ≤ 1` the bound is `D + (1 + 3 / L²) / (6 k²)`. -/
theorem flat_lists_law (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {D : ℝ} (hD : -(1 / 2) ≤ D) {r : ℕ}
    (few : ∀ v, IsBlend v → (supp v).card ≤ k + (3 * L + 4) * (r + 1) → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    {w : (Σ c, Fin (n c + 1)) → ℝ} (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) (y : κ → Fin r → ℝ) (H₀ : ℝ → ℝ) (H : Fin r → ℝ → ℝ)
    (flat : ∀ c t, ∑ g, w ⟨c, g⟩ * upto B.x (B.toScore.β ⟨c, g⟩) t = (∑ g, w ⟨c, g⟩) * (H₀ t + ∑ j, y c j * H j t))
    {E : ℝ} (hE : ∀ c, spanSq (fun i => upto B.x (B.toScore.β i)) c ≤ E) :
    B.auroc w - A.auroc w ≤ D + (1 + 3 / L ^ 2) / (12 * k ^ 2) * ((r + 1) * E) / (2 * (B.prev w * (1 - B.prev w))) :=
  win_of_along A B hAB hw h0 h1 hD (fun l => by
    obtain ⟨v, a, b, -, d⟩ := flat_lists_along B.x B.toScore.β L k hL hk hw y H₀ H flat hE l
    exact ⟨v, a, b, d⟩) few

end laws

end BlendAudit
