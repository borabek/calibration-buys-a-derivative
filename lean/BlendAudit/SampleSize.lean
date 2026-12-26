import BlendAudit.CalibrationError
import BlendAudit.Concentration

/-!
# People per group: enough for every blend at once

Draw `n` labelled people from each group. The AUROC difference of two scores on a blend is a
quadratic form in the weights whose entries are averages over pairs of groups. McDiarmid's inequality
controls these entries, and then every blend is controlled at once. The number of score values does
not enter.
-/

open Finset

namespace BlendAudit

section sample
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- Credit of a pair of people: the first must be a positive, the second a negative. -/
noncomputable def ker (x : Z → ℝ) (u v : Z × Bool) : ℝ :=
  if u.2 = true ∧ v.2 = false then credit (x u.1) (x v.1) else 0

/-- One for a positive followed by a negative. -/
def mark (u v : Z × Bool) : ℝ := if u.2 = true ∧ v.2 = false then 1 else 0

/-- Share of the kind `v` among the people drawn from group `g`. -/
noncomputable def share (X : ι × Fin n → Z × Bool) (g : ι) (v : Z × Bool) : ℝ :=
  (∑ i, if X (g, i) = v then 1 else 0) / n

omit [Fintype ι] [DecidableEq ι] in
lemma sum_share (X : ι × Fin n → Z × Bool) (g : ι) (F : Z × Bool → ℝ) :
    ∑ v, share X g v * F v = (∑ i, F (X (g, i))) / n := by
  have : ∀ v, share X g v * F v = (∑ i, if X (g, i) = v then F v else 0) / n := fun v => by
    rw [share, div_mul_eq_mul_div, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [this, ← sum_div]
  rw [sum_comm]; simp

namespace Score

/-- The law of one labelled person from group `g`: the kind and the outcome. -/
def law (M : Score ι Z) (g : ι) (v : Z × Bool) : ℝ := if v.2 then M.pos g v.1 else M.neg g v.1

omit [Fintype ι] [DecidableEq ι] [DecidableEq Z] in
lemma sum_law (M : Score ι Z) (g : ι) (F : Z × Bool → ℝ) : ∑ v, M.law g v * F v =
    ∑ z, (M.pos g z * F (z, true) + M.neg g z * F (z, false)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ => by simp [law]

omit [Fintype ι] [DecidableEq ι] [DecidableEq Z] in
lemma law_blend (M : Score ι Z) (g : ι) : IsBlend (M.law g) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [law]; split_ifs
    · exact M.pos_nonneg _ _
    · exact M.neg_nonneg _ _
  · have := M.sum_law g fun _ => 1
    simpa [M.mass g] using this

/-- The score on the people drawn: the plug-in version of `M`. -/
noncomputable def empirical (M : Score ι Z) (hn : 1 ≤ n) (X : ι × Fin n → Z × Bool) : Score ι Z where
  x := M.x
  pos g z := share X g (z, true)
  neg g z := share X g (z, false)
  x_nonneg := M.x_nonneg
  x_le_one := M.x_le_one
  pos_nonneg g z := div_nonneg (sum_nonneg fun i _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  neg_nonneg g z := div_nonneg (sum_nonneg fun i _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  mass g := by
    have h := sum_share X g fun _ => 1
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type] at h
    simpa [hn0] using h

omit [Fintype ι] [DecidableEq ι] in
lemma empirical_law (M : Score ι Z) (hn : 1 ≤ n) (X : ι × Fin n → Z × Bool) :
    (M.empirical hn X).law = share X := by
  funext g v
  obtain ⟨z, b⟩ := v
  cases b <;> rfl

/-- The average of a pair function over two groups. -/
def cross (M : Score ι Z) (f : Z × Bool → Z × Bool → ℝ) (g h : ι) : ℝ :=
  ∑ u, M.law g u * ∑ v, M.law h v * f u v

/-- The form of a pair function on a blend. -/
def form (M : Score ι Z) (f : Z × Bool → Z × Bool → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ g, ∑ h, w g * w h * M.cross f g h

omit [DecidableEq ι] [DecidableEq Z] in
lemma form_eq (M : Score ι Z) (c : Z → Z → ℝ) (w : ι → ℝ) :
    M.form (fun u v => if u.2 = true ∧ v.2 = false then c u.1 v.1 else 0) w =
      ∑ s, ∑ t, (∑ g, w g * M.pos g s) * (∑ g, w g * M.neg g t) * c s t := by
  have e : ∀ g h, M.cross (fun u v => if u.2 = true ∧ v.2 = false then c u.1 v.1 else 0) g h =
      ∑ s, ∑ t, M.pos g s * (M.neg h t * c s t) := fun g h => by
    rw [cross, sum_law]
    simp only [sum_law]
    simp [mul_sum]
  simp only [form, e]
  calc ∑ g, ∑ h, w g * w h * ∑ s, ∑ t, M.pos g s * (M.neg h t * c s t)
      = ∑ g, ∑ s, ∑ t, ∑ h, w g * w h * (M.pos g s * (M.neg h t * c s t)) := by
        refine sum_congr rfl fun g _ => ?_
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun s _ => sum_comm
    _ = ∑ s, ∑ t, ∑ g, ∑ h, w g * w h * (M.pos g s * (M.neg h t * c s t)) := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun g _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun h _ => by ring

omit [DecidableEq ι] [DecidableEq Z] in
lemma auroc_form (M : Score ι Z) (w : ι → ℝ) :
    M.auroc w = M.form (ker M.x) w / (M.prev w * (1 - M.prev w)) := by
  rw [auroc]; congr 1; exact (M.form_eq (fun s t => credit (M.x s) (M.x t)) w).symm

omit [DecidableEq ι] [DecidableEq Z] in
lemma form_mark (M : Score ι Z) {w : ι → ℝ} (hw : IsBlend w) :
    M.form mark w = M.prev w * (1 - M.prev w) := by
  have h := M.form_eq (fun _ _ => 1) w
  have h1 : ∑ s, ∑ g, w g * M.pos g s = M.prev w := M.sum_pos w
  have h2 : ∑ s, ∑ g, w g * M.neg g s = 1 - M.prev w := M.sum_neg hw
  simp only [mul_one, ← sum_mul_sum, h1, h2] at h
  exact h

omit [Fintype ι] [DecidableEq ι] [DecidableEq Z] in
lemma cross_le (M : Score ι Z) {f f' : Z × Bool → Z × Bool → ℝ} (h : ∀ u v, |f u v| ≤ f' u v)
    (g g' : ι) : |M.cross f g g'| ≤ M.cross f' g g' := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg ((M.law_blend g).1 u)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
    ((M.law_blend g).1 u)
  rw [abs_mul, abs_of_nonneg ((M.law_blend g').1 v)]
  exact mul_le_mul_of_nonneg_left (h u v) ((M.law_blend g').1 v)

omit [DecidableEq ι] [DecidableEq Z] in
lemma form_le (M : Score ι Z) {f : Z × Bool → Z × Bool → ℝ} (h : ∀ u v, |f u v| ≤ mark u v)
    {w : ι → ℝ} (hw : IsBlend w) : |M.form f w| ≤ M.prev w * (1 - M.prev w) := by
  rw [← M.form_mark hw]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun g' _ => ?_))
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hw.1 g) (hw.1 g'))]
  exact mul_le_mul_of_nonneg_left (M.cross_le h g g') (mul_nonneg (hw.1 g) (hw.1 g'))

omit [DecidableEq ι] [DecidableEq Z] in
/-- The outcome rate as an average over people. -/
lemma prev_law (M : Score ι Z) (w : ι → ℝ) :
    M.prev w = ∑ g, w g * ∑ v, M.law g v * if v.2 then 1 else 0 := by
  refine sum_congr rfl fun g _ => ?_
  rw [sum_law]; simp

omit [DecidableEq ι] [DecidableEq Z] in
lemma prev_mem (M : Score ι Z) {w : ι → ℝ} (hw : IsBlend w) : 0 ≤ M.prev w ∧ M.prev w ≤ 1 := by
  have h1 : 0 ≤ 1 - M.prev w := by
    rw [← M.sum_neg hw]
    exact sum_nonneg fun s _ => sum_nonneg fun g _ => mul_nonneg (hw.1 g) (M.neg_nonneg g s)
  exact ⟨sum_nonneg fun g _ => mul_nonneg (hw.1 g) (sum_nonneg fun s _ => M.pos_nonneg g s),
    by linarith⟩

end Score

/-! ### Means -/

section means
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] {p : I → V → ℝ}

omit [DecidableEq V] in
lemma mean_one (hp : ∀ i, IsBlend (p i)) (a : I) (F : V → ℝ) :
    mean p (fun x => F (x a)) = ∑ v, p a v * F v := by
  have h := mean_prod p fun i v => if i = a then F v else 1
  have e : ∀ x : I → V, (∏ i, if i = a then F (x i) else 1) = F (x a) := fun x => by
    rw [prod_ite_eq' univ a]; simp
  simp only [e] at h
  rw [h, Fintype.prod_eq_single a fun i hi => by simp [hi, (hp i).2]]
  simp

lemma mean_two (hp : ∀ i, IsBlend (p i)) {a b : I} (hab : a ≠ b) (f : V → V → ℝ) :
    mean p (fun x => f (x a) (x b)) = ∑ u, p a u * ∑ v, p b v * f u v := by
  have e : ∀ x : I → V, f (x a) (x b) =
      ∑ u, ∑ v, f u v * ((if x a = u then 1 else 0) * if x b = v then 1 else 0) := fun x => by
    simp
  have m : ∀ u v, mean p (fun x => (if x a = u then (1:ℝ) else 0) * if x b = v then 1 else 0) =
      p a u * p b v := fun u v => by
    have h := mean_prod p fun i z =>
      if i = a then (if z = u then 1 else 0) else if i = b then (if z = v then 1 else 0) else 1
    have e2 : ∀ x : I → V, (∏ i, if i = a then (if x i = u then (1:ℝ) else 0) else
        if i = b then (if x i = v then 1 else 0) else 1) =
          (if x a = u then 1 else 0) * if x b = v then 1 else 0 := fun x => by
      rw [Fintype.prod_eq_mul a b hab fun i hi => by simp [hi.1, hi.2]]
      simp [hab.symm]
    simp only [e2] at h
    rw [h, Fintype.prod_eq_mul a b hab fun i hi => by simp [hi.1, hi.2, (hp i).2]]
    simp [hab.symm]
  simp only [e, mean_sum, mean_mul, m]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

end means

/-- The plug-in average of a pair function over two groups. -/
noncomputable def pairs (f : Z × Bool → Z × Bool → ℝ) (g h : ι) (X : ι × Fin n → Z × Bool) : ℝ :=
  (∑ i, ∑ j, f (X (g, i)) (X (h, j))) / (n:ℝ) ^ 2

omit [Fintype ι] [DecidableEq ι] in
lemma empirical_cross (M : Score ι Z) (hn : 1 ≤ n) (X : ι × Fin n → Z × Bool)
    (f : Z × Bool → Z × Bool → ℝ) (g h : ι) : (M.empirical hn X).cross f g h = pairs f g h X := by
  rw [Score.cross, Score.empirical_law]
  simp only [sum_share]
  rw [pairs, ← sum_div, div_div, sq]

lemma pairs_mean (M : Score ι Z) (hn : 1 ≤ n) (f : Z × Bool → Z × Bool → ℝ) (hf : ∀ v, f v v = 0)
    (g h : ι) : mean (fun a : ι × Fin n => M.law a.1) (pairs f g h) =
      M.cross f g h - if g = h then M.cross f g h / n else 0 := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hp : ∀ a : ι × Fin n, IsBlend (M.law a.1) := fun a => M.law_blend a.1
  have e : ∀ X : ι × Fin n → Z × Bool, pairs f g h X =
      (1 / (n:ℝ) ^ 2) * ∑ i, ∑ j, f (X (g, i)) (X (h, j)) := fun X => by rw [pairs]; ring
  rw [funext e]
  simp only [mean_mul, mean_sum]
  have t : ∀ i j : Fin n, mean (fun a : ι × Fin n => M.law a.1)
      (fun X => f (X (g, i)) (X (h, j))) =
        M.cross f g h - if g = h ∧ i = j then M.cross f g h else 0 := fun i j => by
    by_cases hc : g = h ∧ i = j
    · rw [ite_eq_left hc, hc.1, hc.2]
      simp [hf, mean_const hp]
    · rw [ite_eq_right hc, mean_two hp fun h' => hc (by simpa using h')]
      simp [Score.cross]
  simp only [t, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hg : g = h
  · simp [hg]; field_simp
  · simp [hg]; field_simp

/-! ### Changing one person -/

lemma sum_cross_shape (D : Fin n → Fin n → ℝ) (k : Fin n) (h : ∀ i j, i ≠ k → j ≠ k → D i j = 0)
    (h0 : D k k = 0) : ∑ i, ∑ j, D i j = ∑ j, (D k j + D j k) := by
  rw [sum_add_distrib, ← add_sum_erase univ (fun i => ∑ j, D i j) (mem_univ k),
    ← add_sum_erase univ (fun j => D j k) (mem_univ k), h0, zero_add]
  congr 1
  exact sum_congr rfl fun i hi => sum_eq_single k (fun j _ hj => h i j (ne_of_mem_erase hi) hj)
    fun hk => absurd (mem_univ k) hk

omit [Fintype ι] [Fintype Z] [DecidableEq Z] in
lemma pairs_moves (hn : 1 ≤ n) {f : Z × Bool → Z × Bool → ℝ} (hf : ∀ u v, |f u v| ≤ mark u v)
    (g h : ι) : Moves (pairs (n := n) f g h) fun a => if a.1 = g ∨ a.1 = h then 2 / (n:ℝ) else 0 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have one : ∀ u v, |f u v| ≤ 1 := fun u v => (hf u v).trans (by rw [mark]; split_ifs <;> norm_num)
  have two : ∀ u v, |f u v + f v u| ≤ 1 := fun u v => by
    have h1 := hf u v
    have h2 := hf v u
    obtain ⟨z, b⟩ := u
    obtain ⟨z', b'⟩ := v
    refine (abs_add_le _ _).trans ?_
    cases b <;> cases b' <;> simp [mark] at h1 h2 ⊢ <;> simp [h1, h2]
  have diag : ∀ v, f v v = 0 := fun v => abs_nonpos_iff.mp ((hf v v).trans (by
    obtain ⟨z, b⟩ := v
    cases b <;> simp [mark]))
  rintro ⟨g₀, k⟩ X Y hXY
  have other : ∀ g i, g ≠ g₀ → X (g, i) = Y (g, i) := fun g i hg =>
    hXY _ fun e => hg (congrArg Prod.fst e)
  have same : ∀ i, i ≠ k → X (g₀, i) = Y (g₀, i) := fun i hi =>
    hXY _ fun e => hi (congrArg Prod.snd e)
  have fin : ∀ s : ℝ, s ≤ n * 2 → s / (n:ℝ) ^ 2 ≤ 2 / n := fun s hs => by
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have cnt : ∀ F : Fin n → ℝ, (∀ i, F i ≤ 2) → ∑ i, F i ≤ n * 2 := fun F hF => by
    have := sum_le_sum fun i (_ : i ∈ univ) => hF i
    simpa using this
  rw [pairs, pairs, ← sub_div, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  by_cases h1 : g = g₀ <;> by_cases h2 : h = g₀
  · -- both groups change
    subst h1; subst h2
    rw [ite_eq_left (Or.inl rfl)]
    refine fin _ ?_
    rw [sum_cross_shape _ k (fun i j hi hj => by rw [same i hi, same j hj, sub_self])
      (by rw [diag, diag, sub_self])]
    refine cnt _ fun j => ?_
    have a := abs_le.mp (two (X (h, k)) (X (h, j)))
    have b := abs_le.mp (two (Y (h, k)) (Y (h, j)))
    linarith
  · subst h1
    rw [ite_eq_left (Or.inl rfl)]
    refine fin _ ?_
    rw [sum_eq_single k (fun i _ hi => sum_eq_zero fun j _ => by
      rw [same i hi, other h j h2, sub_self]) fun hk => absurd (mem_univ k) hk]
    refine cnt _ fun j => ?_
    have a := abs_le.mp (one (X (g, k)) (X (h, j)))
    have b := abs_le.mp (one (Y (g, k)) (Y (h, j)))
    linarith
  · subst h2
    rw [ite_eq_left (Or.inr rfl)]
    refine fin _ ?_
    rw [sum_comm, sum_eq_single k (fun j _ hj => sum_eq_zero fun i _ => by
      rw [same j hj, other g i h1, sub_self]) fun hk => absurd (mem_univ k) hk]
    refine cnt _ fun i => ?_
    have a := abs_le.mp (one (X (g, i)) (X (h, k)))
    have b := abs_le.mp (one (Y (g, i)) (Y (h, k)))
    linarith
  · rw [ite_eq_right (by rintro (h' | h'); exacts [h1 h'.symm, h2 h'.symm])]
    refine le_of_eq ?_
    rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      rw [other g i h1, other h j h2, sub_self], zero_div]

omit [DecidableEq Z] in
lemma pairs_tail (M : Score ι Z) (hn : 1 ≤ n) {f : Z × Bool → Z × Bool → ℝ}
    (hf : ∀ u v, |f u v| ≤ mark u v) (g h : ι) {ε : ℝ} (hε : 0 ≤ ε) :
    prob (fun a : ι × Fin n => M.law a.1) (fun X => ε ≤ |pairs f g h X -
      mean (fun a : ι × Fin n => M.law a.1) (pairs f g h)|) ≤ 2 * Real.exp (-(n * ε ^ 2 / 4)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hC : ∑ a : ι × Fin n, (if a.1 = g ∨ a.1 = h then 2 / (n:ℝ) else 0) ^ 2 ≤ 8 / n := by
    rw [Fintype.sum_prod_type]
    have : ∀ x : ι, (n:ℝ) * (if x = g ∨ x = h then 2 / (n:ℝ) else 0) ^ 2 ≤
        (if x = g then 4 / (n:ℝ) else 0) + if x = h then 4 / (n:ℝ) else 0 := fun x => by
      have e : (n:ℝ) * (2 / n) ^ 2 = 4 / n := by field_simp; norm_num
      have p : 0 < 4 / (n:ℝ) := by positivity
      by_cases h1 : x = g
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, e]
        have : 0 ≤ if x = h then 4 / (n:ℝ) else 0 := by split_ifs <;> positivity
        linarith
      by_cases h2 : x = h
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, e, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]; simp
    refine (sum_le_sum fun x _ => (le_of_eq (by simp)).trans (this x)).trans (le_of_eq ?_)
    rw [sum_add_distrib]; simp; ring
  have := mcdiarmid_abs (fun a : ι × Fin n => M.law_blend a.1) (pairs_moves hn hf g h) hC
    (by positivity) hε
  refine this.trans (le_of_eq ?_)
  have e : 2 * ε ^ 2 / (8 / (n:ℝ)) = n * ε ^ 2 / 4 := by rw [div_div_eq_mul_div]; ring
  rw [e]

/-- Share of positives among the people drawn from a group. -/
noncomputable def rateHat (g : ι) (X : ι × Fin n → Z × Bool) : ℝ :=
  (∑ i, if (X (g, i)).2 then 1 else 0) / n

omit [DecidableEq Z] in
lemma rate_tail (M : Score ι Z) (hn : 1 ≤ n) (g : ι) {ε : ℝ} (hε : 0 ≤ ε) :
    prob (fun a : ι × Fin n => M.law a.1) (fun X => ε ≤ |rateHat g X -
      ∑ v, M.law g v * if v.2 then 1 else 0|) ≤ 2 * Real.exp (-(2 * n * ε ^ 2)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ι × Fin n, IsBlend (M.law a.1) := fun a => M.law_blend a.1
  have hm : mean (fun a : ι × Fin n => M.law a.1) (rateHat g) =
      ∑ v, M.law g v * if v.2 then 1 else 0 := by
    have e : ∀ X : ι × Fin n → Z × Bool, rateHat g X =
        (1 / (n:ℝ)) * ∑ i, if (X (g, i)).2 then 1 else 0 := fun X => by rw [rateHat]; ring
    rw [funext e]
    simp only [mean_mul, mean_sum]
    have : ∀ i : Fin n, mean (fun a : ι × Fin n => M.law a.1)
        (fun X => if (X (g, i)).2 then (1:ℝ) else 0) = ∑ v, M.law g v * if v.2 then 1 else 0 :=
      fun i => mean_one hp (g, i) fun v => if v.2 then 1 else 0
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hf : Moves (rateHat (n := n) (Z := Z) g) fun a => if a.1 = g then 1 / (n:ℝ) else 0 := by
    rintro ⟨g₀, k⟩ X Y hXY
    rw [rateHat, rateHat, ← sub_div, ← sum_sub_distrib]
    show _ ≤ if g₀ = g then 1 / (n:ℝ) else 0
    by_cases h1 : g₀ = g
    · subst h1
      rw [ite_eq_left rfl]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      rw [sum_eq_single k (fun i _ hi => by
        rw [hXY (g₀, i) fun e => hi (congrArg Prod.snd e), sub_self]) fun hk => absurd (mem_univ k) hk]
      split_ifs <;> norm_num
    · rw [ite_eq_right h1, sum_eq_zero fun i _ => by
        rw [hXY (g, i) fun e => h1 (congrArg Prod.fst e).symm, sub_self], zero_div]
  have hC : ∑ a : ι × Fin n, (if a.1 = g then 1 / (n:ℝ) else 0) ^ 2 ≤ 1 / n := by
    rw [Fintype.sum_prod_type]
    have : ∀ x : ι, ∑ _i : Fin n, (if x = g then 1 / (n:ℝ) else 0) ^ 2 = if x = g then 1 / (n:ℝ) else 0 :=
      fun x => by split_ifs <;> simp; field_simp
    refine le_of_eq ((sum_congr rfl fun x _ => this x).trans ?_)
    simp
  have := mcdiarmid_abs hp hf hC (by positivity) hε
  rw [hm] at this
  refine this.trans (le_of_eq ?_)
  have e : 2 * ε ^ 2 / (1 / (n:ℝ)) = 2 * n * ε ^ 2 := by rw [div_div_eq_mul_div]; ring
  rw [e]

/-! ### The theorem -/

/-- If all entries are close, all blends are close. -/
lemma blends_close {ι Z : Type*} [Fintype ι] [Fintype Z] (M N : Score ι Z)
    {f : Z × Bool → Z × Bool → ℝ} (hf : ∀ u v, |f u v| ≤ mark u v) {a b : ℝ}
    (h1 : ∀ g h, |N.cross f g h - M.cross f g h| ≤ a)
    (h2 : ∀ g, |(∑ v, N.law g v * if v.2 then 1 else 0) - ∑ v, M.law g v * if v.2 then 1 else 0| ≤ b)
    {w : ι → ℝ} (hw : IsBlend w) (h0 : 0 < M.prev w * (1 - M.prev w)) :
    |N.form f w / (N.prev w * (1 - N.prev w)) - M.form f w / (M.prev w * (1 - M.prev w))| ≤
      (a + b) / (M.prev w * (1 - M.prev w)) := by
  have hform : |N.form f w - M.form f w| ≤ a := by
    have e : N.form f w - M.form f w =
        ∑ g, ∑ h, w g * w h * (N.cross f g h - M.cross f g h) := by
      simp only [Score.form, ← sum_sub_distrib, ← mul_sub]
    have t : ∑ g, ∑ h, w g * w h * a = a := by
      simp only [← sum_mul, ← mul_sum, hw.2, mul_one, one_mul]
    rw [e, ← t]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun h _ => ?_))
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hw.1 g) (hw.1 h))]
    exact mul_le_mul_of_nonneg_left (h1 g h) (mul_nonneg (hw.1 g) (hw.1 h))
  have hprev : |N.prev w - M.prev w| ≤ b := by
    rw [N.prev_law, M.prev_law, ← sum_sub_distrib]
    have t : ∑ g, w g * b = b := by rw [← sum_mul, hw.2, one_mul]
    rw [← t]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 g)]
    exact mul_le_mul_of_nonneg_left (h2 g) (hw.1 g)
  have hN := N.form_le hf hw
  obtain ⟨n0, n1⟩ := N.prev_mem hw
  obtain ⟨m0, m1⟩ := M.prev_mem hw
  set D := M.prev w * (1 - M.prev w) with hD
  set D' := N.prev w * (1 - N.prev w) with hD'
  have hDD : |D - D'| ≤ b := by
    have : D - D' = -((N.prev w - M.prev w) * (1 - M.prev w - N.prev w)) := by rw [hD, hD']; ring
    rw [this, abs_neg, abs_mul]
    have : |1 - M.prev w - N.prev w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ |N.prev w - M.prev w| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ b := by rw [mul_one]; exact hprev
  -- the plug-in difference is at most one
  set q := N.form f w / D' with hq
  have hq1 : |q| ≤ 1 := by
    rw [hq, abs_div]
    exact div_le_one_of_le₀ (hN.trans (le_abs_self _)) (abs_nonneg _)
  have hq2 : N.form f w = q * D' := by
    by_cases h : D' = 0
    · rw [h] at hN
      rw [h, mul_zero]; exact abs_nonpos_iff.mp hN
    · rw [hq]; field_simp
  have e : q - M.form f w / D = ((N.form f w - M.form f w) + q * (D - D')) / D := by
    rw [hq2]; field_simp; ring
  rw [e, abs_div, abs_of_pos h0]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hform ?_)) h0.le
  rw [abs_mul]
  calc _ ≤ 1 * |D - D'| := mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
    _ ≤ b := by rw [one_mul]; exact hDD

/-- **All entries at once.** With probability at least `1 - δ` the averages over all pairs of groups are within `9/4 · √(log (4 K² / δ) / n)` of the truth, and the outcome rates of all
groups within `3/4` of the same root. -/
theorem sample_entries (A B : Score ι Z) [Nonempty ι] (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ prob (fun a : ι × Fin n => A.law a.1) fun X =>
      (∀ g h, |(A.empirical hn X).cross (fun u v => ker B.x u v - ker A.x u v) g h - A.cross (fun u v => ker B.x u v - ker A.x u v) g h| ≤
        9 / 4 * √(Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / n)) ∧
      ∀ g, |(∑ v, (A.empirical hn X).law g v * if v.2 then 1 else 0) - ∑ v, A.law g v * if v.2 then 1 else 0| ≤
        3 / 4 * √(Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / n) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ι × Fin n, IsBlend (A.law a.1) := fun a => A.law_blend a.1
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Fintype.card_pos
  set L := Real.log (4 * K ^ 2 / δ) with hL
  have hq : 4 ≤ 4 * K ^ 2 / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (-L) = δ / (4 * K ^ 2) := by
    rw [Real.exp_neg, hL, Real.exp_log (by linarith), inv_div]
  set r := √(L / n) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = L / n := Real.sq_sqrt (by positivity)
  let f : Z × Bool → Z × Bool → ℝ := fun u v => ker B.x u v - ker A.x u v
  have cr : ∀ a b : ℝ, 0 ≤ credit a b ∧ credit a b ≤ 1 := fun a b => by
    rw [credit]; split_ifs <;> norm_num
  have hf : ∀ u v, |f u v| ≤ mark u v := fun u v => by
    simp only [f, ker, mark]
    split_ifs
    · have h1 := cr (B.x u.1) (B.x v.1)
      have h2 := cr (A.x u.1) (A.x v.1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp
  have hf0 : ∀ v, f v v = 0 := fun v => abs_nonpos_iff.mp ((hf v v).trans (by
    obtain ⟨z, b⟩ := v
    cases b <;> simp [mark]))
  -- the two kinds of bad events
  let E₁ : ι × ι → (ι × Fin n → Z × Bool) → Prop := fun q X => 2 * r ≤ |pairs f q.1 q.2 X -
    mean (fun a : ι × Fin n => A.law a.1) (pairs f q.1 q.2)|
  let E₂ : ι → (ι × Fin n → Z × Bool) → Prop := fun g X => 3 / 4 * r ≤ |rateHat g X -
    ∑ v, A.law g v * if v.2 then 1 else 0|
  have b1 : prob (fun a : ι × Fin n => A.law a.1) (fun X => ∃ q, E₁ q X) ≤ δ / 2 := by
    refine (prob_exists hp E₁).trans ?_
    have : ∀ q ∈ (univ : Finset (ι × ι)), prob (fun a : ι × Fin n => A.law a.1) (E₁ q) ≤
        2 * (δ / (4 * K ^ 2)) := fun q _ => by
      refine (pairs_tail A hn hf q.1 q.2 (by positivity)).trans (le_of_eq ?_)
      rw [← hexp]; congr 2
      rw [mul_pow, hr2]; field_simp; norm_num
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← hK]
    field_simp; norm_num
  have b2 : prob (fun a : ι × Fin n => A.law a.1) (fun X => ∃ g, E₂ g X) ≤ δ / 2 := by
    refine (prob_exists hp E₂).trans ?_
    have : ∀ g ∈ (univ : Finset ι), prob (fun a : ι × Fin n => A.law a.1) (E₂ g) ≤
        2 * (δ / (4 * K ^ 2)) := fun g _ => by
      refine (rate_tail A hn g (by positivity)).trans ?_
      rw [← hexp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have : 2 * (n:ℝ) * (3 / 4 * r) ^ 2 = 9 / 8 * L := by
        rw [mul_pow, hr2]; field_simp; norm_num
      rw [this]; linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← hK]
    have e : K * (2 * (δ / (4 * K ^ 2))) = δ / 2 / K := by field_simp; norm_num
    rw [e]
    exact div_le_self (by linarith) hK1
  have bad : prob (fun a : ι × Fin n => A.law a.1) (fun X => (∃ q, E₁ q X) ∨ ∃ g, E₂ g X) ≤ δ :=
    (prob_or hp _ _).trans (by linarith)
  have good := prob_not hp fun X => (∃ q, E₁ q X) ∨ ∃ g, E₂ g X
  refine le_trans (by rw [good]; linarith) (prob_mono hp fun X hX => ?_)
  push Not at hX
  obtain ⟨g1, g2⟩ := hX
  have quarter : ∀ g, |A.cross f g g| ≤ 1 / 4 := fun g => by
    refine (A.cross_le hf g g).trans ?_
    have hs : IsBlend (fun i => if i = g then (1:ℝ) else 0) :=
      ⟨fun i => by show (0:ℝ) ≤ if i = g then 1 else 0; split_ifs <;> norm_num, by simp⟩
    have h := A.form_mark hs
    have e : A.form mark (fun i => if i = g then (1:ℝ) else 0) = A.cross mark g g := by
      simp [Score.form]
    rw [e] at h
    rw [h]
    nlinarith [sq_nonneg (A.prev (fun i => if i = g then (1:ℝ) else 0) - 1 / 2)]
  have small : 1 / (4 * (n:ℝ)) ≤ 1 / 4 * r := by
    have h3 : 1 / (n:ℝ) ≤ r := by
      rw [hr]
      refine Real.le_sqrt_of_sq_le ?_
      have h4 : (1 / (n:ℝ)) ^ 2 ≤ 1 / n := by
        rw [div_pow, one_pow]
        exact one_div_le_one_div_of_le hn0 (by nlinarith [(by exact_mod_cast hn : (1:ℝ) ≤ n)])
      exact h4.trans (div_le_div_of_nonneg_right hL1 hn0.le)
    have : 1 / (4 * (n:ℝ)) = 1 / 4 * (1 / n) := by field_simp
    rw [this]; linarith
  have c1 : ∀ g h, |(A.empirical hn X).cross f g h - A.cross f g h| ≤ 9 / 4 * r := fun g h => by
    have h5 : |pairs f g h X - mean (fun a : ι × Fin n => A.law a.1) (pairs f g h)| ≤ 2 * r :=
      (not_le.mp (g1 (g, h))).le
    rw [pairs_mean A hn f hf0] at h5
    rw [empirical_cross]
    by_cases hg : g = h
    · subst hg
      rw [ite_eq_left rfl] at h5
      have h6 : |A.cross f g g / n| ≤ 1 / (4 * n) := by
        rw [abs_div, abs_of_pos hn0, ← div_div]
        exact div_le_div_of_nonneg_right (quarter g) hn0.le
      have h7 := abs_le.mp h5
      have h8 := abs_le.mp h6
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hg, sub_zero] at h5
      linarith
  have c2 : ∀ g, |(∑ v, (A.empirical hn X).law g v * if v.2 then 1 else 0) -
      ∑ v, A.law g v * if v.2 then 1 else 0| ≤ 3 / 4 * r := fun g => by
    rw [Score.empirical_law, sum_share]
    exact (not_le.mp (g2 g)).le
  exact ⟨c1, c2⟩

/-- **Enough people for every blend.** `A` and `B` score the same people. With `n` people from each
of `K` groups, with probability at least `1 - δ` the plug-in AUROC difference is within
`3 / (p (1 - p)) · √(log (4 K² / δ) / n)` of the truth on all blends at once. -/
theorem sample_size_upper (A B : Score ι Z) (hpos : A.pos = B.pos) (hneg : A.neg = B.neg)
    [Nonempty ι] (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ prob (fun a : ι × Fin n => A.law a.1) fun X => ∀ w, IsBlend w → 0 < A.prev w →
      A.prev w < 1 →
        |((B.empirical hn X).auroc w - (A.empirical hn X).auroc w) - (B.auroc w - A.auroc w)| ≤
          3 / (A.prev w * (1 - A.prev w)) *
            √(Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / n) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : ∀ a : ι × Fin n, IsBlend (A.law a.1) := fun a => A.law_blend a.1
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Fintype.card_pos
  set r := √(Real.log (4 * K ^ 2 / δ) / n) with hr
  let f : Z × Bool → Z × Bool → ℝ := fun u v => ker B.x u v - ker A.x u v
  have cr : ∀ a b : ℝ, 0 ≤ credit a b ∧ credit a b ≤ 1 := fun a b => by
    rw [credit]; split_ifs <;> norm_num
  have hf : ∀ u v, |f u v| ≤ mark u v := fun u v => by
    simp only [f, ker, mark]
    split_ifs
    · have h1 := cr (B.x u.1) (B.x v.1)
      have h2 := cr (A.x u.1) (A.x v.1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp
  -- the difference of two scores of the same people as one form
  have diff : ∀ (M N : Score ι Z), M.pos = N.pos → M.neg = N.neg → ∀ w, N.auroc w - M.auroc w =
      M.form (fun u v => ker N.x u v - ker M.x u v) w / (M.prev w * (1 - M.prev w)) := by
    intro M N h1 h2 w
    have hl : N.law = M.law := by funext g v; rw [Score.law, Score.law, h1, h2]
    have hpv : N.prev w = M.prev w := by rw [Score.prev, Score.prev, h1]
    rw [N.auroc_form, M.auroc_form, hpv, ← sub_div]
    congr 1
    simp only [Score.form, Score.cross, hl, ← sum_sub_distrib, ← mul_sub]
  refine (sample_entries A B hn hδ hδ1).trans (prob_mono hp fun X hX w hw h0 h1 => ?_)
  obtain ⟨c1, c2⟩ := hX
  have hP : 0 < A.prev w * (1 - A.prev w) := mul_pos h0 (by linarith)
  rw [diff A B hpos hneg w]
  have d := diff (A.empirical hn X) (B.empirical hn X) rfl rfl w
  rw [d]
  have := blends_close A (A.empirical hn X) hf c1 c2 hw hP
  refine this.trans (le_of_eq ?_)
  field_simp; ring

/-- **Labels.** With the same people and the same event, the numerator `p (1 - p) Δ` changes from one blend to another as it does in the sample, up to an error that is
proportional to the distance of the two blends. -/
theorem sample_shift (A B : Score ι Z) [Nonempty ι] (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ prob (fun a : ι × Fin n => A.law a.1) fun X => ∀ v w, IsBlend v → IsBlend w →
      |((A.empirical hn X).form (fun u v => ker B.x u v - ker A.x u v) v - A.form (fun u v => ker B.x u v - ker A.x u v) v) -
        ((A.empirical hn X).form (fun u v => ker B.x u v - ker A.x u v) w - A.form (fun u v => ker B.x u v - ker A.x u v) w)| ≤
        9 / 2 * (∑ g, |v g - w g|) * √(Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / n) := by
  refine (sample_entries A B hn hδ hδ1).trans (prob_mono (fun a : ι × Fin n => A.law_blend a.1) fun X hX v w hv hw => ?_)
  set r := √(Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / n)
  set f : Z × Bool → Z × Bool → ℝ := fun u v => ker B.x u v - ker A.x u v
  let e : ι → ι → ℝ := fun g h => (A.empirical hn X).cross f g h - A.cross f g h
  have he : ∀ g h, |e g h| ≤ 9 / 4 * r := hX.1
  have r0 : 0 ≤ 9 / 4 * r := by positivity
  have E : ∀ u : ι → ℝ, (A.empirical hn X).form f u - A.form f u = ∑ g, ∑ h, u g * u h * e g h := fun u => by
    simp only [Score.form, ← sum_sub_distrib, ← mul_sub, e]
  have one : (∑ g, ∑ h, v g * v h * e g h) - ∑ g, ∑ h, w g * w h * e g h = (∑ g, (v g - w g) * ∑ h, v h * e g h) + ∑ h, (v h - w h) * ∑ g, w g * e g h := by
    have a : ∑ h, (v h - w h) * ∑ g, w g * e g h = ∑ g, ∑ h, (v h - w h) * (w g * e g h) := by simp only [mul_sum]; exact sum_comm
    rw [a]; simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  have side : ∀ (u : ι → ℝ) (c : ι → ℝ), IsBlend u → (∀ g, |c g| ≤ 9 / 4 * r) → |∑ g, u g * c g| ≤ 9 / 4 * r := fun u c hu hc => by
    calc _ ≤ ∑ g, |u g * c g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ g, u g * (9 / 4 * r) := sum_le_sum fun g _ => by rw [abs_mul, abs_of_nonneg (hu.1 g)]; exact mul_le_mul_of_nonneg_left (hc g) (hu.1 g)
      _ = _ := by rw [← sum_mul, hu.2, one_mul]
  have half : ∀ c : ι → ℝ, (∀ g, |c g| ≤ 9 / 4 * r) → |∑ g, (v g - w g) * c g| ≤ (∑ g, |v g - w g|) * (9 / 4 * r) := fun c hc => by
    rw [sum_mul]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc g) (abs_nonneg _)
  rw [E, E, one]
  have a := half _ fun g => side v (fun h => e g h) hv fun h => he g h
  have b := half _ fun h => side w (fun g => e g h) hw fun g => he g h
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add a b
    _ = _ := by ring

/-- The number of people that gives accuracy `η` on all blends with `p (1 - p) ≥ q`. -/
theorem sample_size_enough (A B : Score ι Z) (hpos : A.pos = B.pos) (hneg : A.neg = B.neg)
    [Nonempty ι] (hn : 1 ≤ n) {δ q η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hq : 0 < q) (hη : 0 < η)
    (h : 9 * Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / (q * η) ^ 2 ≤ n) :
    1 - δ ≤ prob (fun a : ι × Fin n => A.law a.1) fun X => ∀ w, IsBlend w →
      q ≤ A.prev w * (1 - A.prev w) →
        |((B.empirical hn X).auroc w - (A.empirical hn X).auroc w) - (B.auroc w - A.auroc w)| ≤ η := by
  have main := sample_size_upper A B hpos hneg hn hδ hδ1
  refine main.trans ?_
  refine prob_mono (fun a : ι × Fin n => A.law_blend a.1) fun X hX w hw hqw => ?_
  obtain ⟨m0, m1⟩ := A.prev_mem hw
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : A.prev w ≠ 0 := fun e => by rw [e] at hqw; linarith
  have h1 : A.prev w ≠ 1 := fun e => by rw [e] at hqw; linarith
  refine (hX w hw (lt_of_le_of_ne m0 h0.symm) (lt_of_le_of_ne m1 h1)).trans ?_
  have s : √(Real.log (4 * (Fintype.card ι : ℝ) ^ 2 / δ) / n) ≤ q * η / 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hn0]
    nlinarith
  calc _ ≤ 3 / q * (q * η / 3) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hq hqw) s (Real.sqrt_nonneg _)
          (by positivity)
    _ = η := by field_simp

end sample
end BlendAudit
