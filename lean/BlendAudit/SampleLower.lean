import BlendAudit.SampleSize

/-!
# People per group: fewer are not enough

`A` is constant and `B` takes three values. Either all groups are alike, or one unknown group is
better for `B` by `η`. With at most `log K / (512 η²)` people per group no test tells the two cases
apart, although both scores are calibrated in every group.
-/

open Finset

namespace BlendAudit

section lower
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Values `1/4, 1/2, 3/4`. -/
noncomputable def triX : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
/-- Masses `r, 1 - 2 r, r`. -/
noncomputable def triM (r : ℝ) : Fin 3 → ℝ := ![r, 1 - 2 * r, r]

/-- The calibrated score with share `r g` at each of the outer values in group `g`. -/
noncomputable def tri (r : ι → ℝ) (h0 : ∀ g, 0 ≤ r g) (h1 : ∀ g, r g ≤ 1 / 2) : Model ι (Fin 3) :=
  calibratedModel triX (fun g => triM (r g))
    (fun s => by fin_cases s <;> norm_num [triX])
    (fun s => by fin_cases s <;> norm_num [triX])
    (fun g s => by
      have := h0 g; have := h1 g
      fin_cases s <;> simp [triM] <;> linarith)
    (fun g => by simp [Fin.sum_univ_three, triM]; ring)

/-- The constant score `1/2` for the same groups. -/
noncomputable def flat (ι : Type*) : Model ι (Fin 1) :=
  calibratedModel (fun _ => 1 / 2) (fun _ _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ _ => zero_le_one) (fun _ => by simp)

omit [DecidableEq ι] in
lemma flat_auroc {w : ι → ℝ} (hw : IsBlend w) : (flat ι).auroc w = 1 / 2 := by
  have h1 : ∀ s, ∑ g, w g * (flat ι).pos g s = 1 / 2 := fun s => by
    show ∑ g, w g * (1 / 2 * 1) = _
    rw [← sum_mul, hw.2]; norm_num
  have h2 : ∀ s, ∑ g, w g * (flat ι).neg g s = 1 / 2 := fun s => by
    show ∑ g, w g * ((1 - 1 / 2) * 1) = _
    rw [← sum_mul, hw.2]; norm_num
  have h3 : (flat ι).prev w = 1 / 2 := by
    rw [Model.prev]
    simpa using h1 0
  rw [Model.auroc, h3]
  simp only [h1, h2]
  simp [credit]; norm_num

omit [DecidableEq ι] in
lemma tri_auroc (r : ι → ℝ) (h0 h1) {w : ι → ℝ} (hw : IsBlend w) :
    (tri r h0 h1).auroc w = 1 / 2 + ∑ g, w g * r g - (∑ g, w g * r g) ^ 2 := by
  set R := ∑ g, w g * r g with hR
  have mixm : ∀ s, ∑ g, w g * triM (r g) s = triM R s := fun s => by
    fin_cases s
    · simp [triM, hR]
    · simp only [triM, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_sub, mul_one,
        sum_sub_distrib, hw.2]
      rw [hR, mul_sum]
      congr 1
      exact sum_congr rfl fun g _ => by ring
    · simp [triM, hR]
  have p1 : ∀ s, ∑ g, w g * (tri r h0 h1).pos g s = triX s * triM R s := fun s => by
    rw [← mixm, mul_sum]
    exact sum_congr rfl fun g _ => by show w g * (triX s * triM (r g) s) = _; ring
  have p2 : ∀ s, ∑ g, w g * (tri r h0 h1).neg g s = (1 - triX s) * triM R s := fun s => by
    rw [← mixm, mul_sum]
    exact sum_congr rfl fun g _ => by show w g * ((1 - triX s) * triM (r g) s) = _; ring
  have p3 : (tri r h0 h1).prev w = 1 / 2 := by
    have : (tri r h0 h1).prev w = ∑ s, ∑ g, w g * (tri r h0 h1).pos g s := by
      rw [Model.prev, sum_comm]
      exact sum_congr rfl fun g _ => mul_sum _ _ _
    rw [this]
    simp only [p1]
    simp [Fin.sum_univ_three, triX, triM]; ring
  rw [Model.auroc, p3]
  simp only [p1, p2]
  have x : (tri r h0 h1).x = triX := rfl
  rw [x]
  simp only [Fin.sum_univ_three, triX, triM, credit]
  norm_num
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- All outcome rates are one half. -/
lemma tri_rate (r : ι → ℝ) (h0 h1) (g : ι) : ∑ s, (tri r h0 h1).pos g s = 1 / 2 := by
  show ∑ s, triX s * triM (r g) s = 1 / 2
  simp [Fin.sum_univ_three, triX, triM]; ring

/-- Group `h` is different. -/
noncomputable def oddOne (η : ℝ) (h g : ι) : ℝ := if g = h then 1 / 4 + 4 * η else 1 / 4

/-- The case where all groups are alike. -/
noncomputable def nullB (ι : Type*) : Model ι (Fin 3) :=
  tri (fun _ => 1 / 4) (fun _ => by norm_num) (fun _ => by norm_num)

/-- The case where `B` is better in group `h`. -/
noncomputable def altB {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 32) (h : ι) : Model ι (Fin 3) :=
  tri (oddOne η h) (fun g => by rw [oddOne]; split_ifs <;> linarith)
    (fun g => by rw [oddOne]; split_ifs <;> linarith)

/-- Likelihood ratio of one person. -/
noncomputable def ratio (η : ℝ) (v : Fin 3 × Bool) : ℝ := if v.1 = 1 then 1 - 16 * η else 1 + 16 * η

omit [Fintype ι] in
lemma alt_law {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 32) (h g : ι) (v : Fin 3 × Bool) :
    (altB h0 h1 h).toScore.law g v =
      (nullB ι).toScore.law g v * if g = h then ratio η v else 1 := by
  obtain ⟨s, b⟩ := v
  have e : ∀ c : ℝ, c * triM (oddOne η h g) s =
      c * triM (1 / 4) s * if g = h then ratio η (s, b) else 1 := fun c => by
    rw [oddOne]
    split_ifs
    · fin_cases s <;> simp [triM, ratio] <;> ring
    · ring
  cases b
  · exact e (1 - triX s)
  · exact e (triX s)

omit [Fintype ι] [DecidableEq ι] in
lemma null_mean (g : ι) (F : Fin 3 × Bool → ℝ) (a b : ℝ) (h0 : ∀ y, F (0, y) = a)
    (h1 : ∀ y, F (1, y) = b) (h2 : ∀ y, F (2, y) = a) :
    ∑ v, (nullB ι).toScore.law g v * F v = (a + b) / 2 := by
  rw [Score.sum_law]
  show ∑ s, (triX s * triM (1 / 4) s * F (s, true) + (1 - triX s) * triM (1 / 4) s * F (s, false)) = _
  simp only [Fin.sum_univ_three, h0, h1, h2]
  simp [triX, triM]; ring

/-- Likelihood ratio of the whole sample. -/
noncomputable def lik (η : ℝ) (h : ι) (X : ι × Fin n → Fin 3 × Bool) : ℝ :=
  ∏ a, if a.1 = h then ratio η (X a) else 1

lemma mean_alt {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 32) (h : ι)
    (F : (ι × Fin n → Fin 3 × Bool) → ℝ) :
    mean (fun a : ι × Fin n => (altB h0 h1 h).toScore.law a.1) F =
      mean (fun a : ι × Fin n => (nullB ι).toScore.law a.1) fun X => lik η h X * F X := by
  refine sum_congr rfl fun X _ => ?_
  simp only [alt_law, prod_mul_distrib, lik]
  ring

lemma mean_lik (η : ℝ) (h : ι) :
    mean (fun a : ι × Fin n => (nullB ι).toScore.law a.1) (lik η h) = 1 := by
  have := mean_prod (fun a : ι × Fin n => (nullB ι).toScore.law a.1)
    fun a v => if a.1 = h then ratio η v else 1
  refine this.trans (prod_eq_one fun a _ => ?_)
  rw [null_mean a.1 _ (if a.1 = h then 1 + 16 * η else 1) (if a.1 = h then 1 - 16 * η else 1)
    (fun y => by simp [ratio]) (fun y => by simp [ratio]) (fun y => by simp [ratio])]
  split_ifs <;> ring

lemma mean_lik_mul (η : ℝ) (h h' : ι) :
    mean (fun a : ι × Fin n => (nullB ι).toScore.law a.1) (fun X => lik η h X * lik η h' X) =
      if h = h' then (1 + 256 * η ^ 2) ^ n else 1 := by
  have := mean_prod (fun a : ι × Fin n => (nullB ι).toScore.law a.1)
    fun a v => (if a.1 = h then ratio η v else 1) * if a.1 = h' then ratio η v else 1
  simp only [prod_mul_distrib] at this
  refine this.trans ?_
  have e : ∀ a : ι × Fin n, ∑ v, (nullB ι).toScore.law a.1 v *
      ((if a.1 = h then ratio η v else 1) * if a.1 = h' then ratio η v else 1) =
        if a.1 = h then (if h = h' then 1 + 256 * η ^ 2 else 1) else 1 := fun a => by
    rw [null_mean a.1 _
      ((if a.1 = h then 1 + 16 * η else 1) * if a.1 = h' then 1 + 16 * η else 1)
      ((if a.1 = h then 1 - 16 * η else 1) * if a.1 = h' then 1 - 16 * η else 1)
      (fun y => by simp [ratio]) (fun y => by simp [ratio]) (fun y => by simp [ratio])]
    by_cases c1 : a.1 = h
    · subst c1
      by_cases c2 : a.1 = h'
      · simp only [c2, ite_true]; ring
      · simp only [c2, ite_true, ite_false]; ring
    · by_cases c2 : a.1 = h'
      · subst c2
        simp only [c1, ite_true, ite_false]; ring
      · simp only [c1, c2, ite_false]; ring
  simp only [e]
  rw [Fintype.prod_prod_type]
  have c : ∀ g : ι, ∏ _i : Fin n, (if g = h then (if h = h' then 1 + 256 * η ^ 2 else 1) else 1) =
      (if g = h then (if h = h' then 1 + 256 * η ^ 2 else 1) else 1) ^ n := fun g => by simp
  refine (prod_congr rfl fun g _ => c g).trans ?_
  rw [Fintype.prod_eq_single h fun g hg => by simp [hg], ite_eq_left rfl]
  split_ifs <;> simp

/-- **Fewer people are not enough.** `B` beats the constant score by `3/16` on every blend, or by
`η` more in one group. With `n ≤ log K / (512 η²)` people from each of `K` groups, every test `φ`
has for some group a total error of at least `1 - K^(-1/4) / 2`. -/
theorem sample_size_lower [Nonempty ι] {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 32)
    (hn : (n:ℝ) ≤ Real.log (Fintype.card ι) / (512 * η ^ 2)) :
    (∀ w : ι → ℝ, IsBlend w → (nullB ι).auroc w - (flat ι).auroc w = 3 / 16) ∧
    (∀ h : ι, 3 / 16 + η ≤ (altB h0.le h1 h).auroc (fun g => if g = h then 1 else 0) -
      (flat ι).auroc fun g => if g = h then 1 else 0) ∧
    ∀ φ : (ι × Fin n → Fin 3 × Bool) → ℝ, (∀ X, 0 ≤ φ X) → (∀ X, φ X ≤ 1) →
      ∃ h, 1 - (Fintype.card ι : ℝ) ^ (-(1 / 4) : ℝ) / 2 ≤
        mean (fun a : ι × Fin n => (nullB ι).toScore.law a.1) φ +
          mean (fun a : ι × Fin n => (altB h0.le h1 h).toScore.law a.1) fun X => 1 - φ X := by
  refine ⟨fun w hw => ?_, fun h => ?_, fun φ p0 p1 => ?_⟩
  · rw [nullB, tri_auroc _ _ _ hw, flat_auroc hw, ← sum_mul, hw.2]; norm_num
  · have hs : IsBlend (fun g => if g = h then (1:ℝ) else 0) :=
      ⟨fun g => by show (0:ℝ) ≤ if g = h then 1 else 0; split_ifs <;> norm_num, by simp⟩
    rw [altB, tri_auroc _ _ _ hs, flat_auroc hs]
    have : ∑ g, (if g = h then (1:ℝ) else 0) * oddOne η h g = 1 / 4 + 4 * η := by
      rw [Fintype.sum_eq_single h fun g hg => by simp [hg]]
      simp [oddOne]
    rw [this]; nlinarith
  set p := fun a : ι × Fin n => (nullB ι).toScore.law a.1 with hpdef
  have hp : ∀ a, IsBlend (p a) := fun a => Score.law_blend _ a.1
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Fintype.card_pos
  have hK0 : 0 < K := by linarith
  set s := K ^ (-(1 / 4) : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hK0 _
  -- the averaged likelihood ratio minus one
  let Y : (ι × Fin n → Fin 3 × Bool) → ℝ := fun X => (∑ h, lik η h X) / K - 1
  have eY : mean p Y = 0 := by
    have : ∀ X, Y X = 1 / K * ∑ h, lik η h X - 1 := fun X => by simp only [Y]; ring
    rw [funext this]
    rw [mean_sub, mean_mul, mean_sum, mean_const hp]
    have m : ∀ h : ι, mean p (lik η h) = 1 := mean_lik η
    rw [sum_congr rfl fun h _ => m h, sum_const, card_univ, nsmul_eq_mul, ← hK]
    field_simp; ring
  have eY2 : mean p (fun X => Y X ^ 2) = ((1 + 256 * η ^ 2) ^ n - 1) / K := by
    have : ∀ X, Y X ^ 2 = 1 / K ^ 2 * (∑ h, ∑ h', lik η h X * lik η h' X) - 2 * Y X - 1 := fun X => by
      rw [← sum_mul_sum]; simp only [Y]; field_simp; ring
    simp only [this]
    rw [mean_sub, mean_sub, mean_mul, mean_mul, eY, mean_const hp, mean_sum]
    simp only [mean_sum]
    have m : ∀ h h' : ι, mean p (fun X => lik η h X * lik η h' X) =
        1 + if h = h' then (1 + 256 * η ^ 2) ^ n - 1 else 0 := fun h h' => by
      rw [hpdef, mean_lik_mul]; split_ifs <;> ring
    simp only [m, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul, ← hK]
    field_simp; ring
  have s2 : s ^ 2 = K ^ (-(1 / 2) : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; norm_num
  have bound : mean p (fun X => Y X ^ 2) ≤ s ^ 2 := by
    rw [eY2, s2, div_le_iff₀ hK0]
    have e1 : (1 + 256 * η ^ 2) ^ n ≤ Real.exp (1 / 2 * Real.log K) := by
      calc (1 + 256 * η ^ 2) ^ n ≤ Real.exp (256 * η ^ 2) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (256 * η ^ 2)]) n
        _ = Real.exp (n * (256 * η ^ 2)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ _ := by
            refine Real.exp_le_exp.mpr ?_
            rw [le_div_iff₀ (by positivity)] at hn
            linarith
    have e2 : Real.exp (1 / 2 * Real.log K) = K ^ (-(1 / 2) : ℝ) * K := by
      rw [← Real.rpow_add_one hK0.ne', Real.rpow_def_of_pos hK0]; congr 1; ring
    linarith
  -- a test gains little
  have gain : mean p (fun X => φ X * Y X) ≤ s / 2 := by
    have pt : ∀ X, φ X * Y X ≤ 1 / 2 * Y X + (1 / (4 * s) * Y X ^ 2 + s / 4) := fun X => by
      have a1 : (φ X - 1 / 2) * Y X ≤ 1 / 2 * |Y X| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [p0 X], by linarith [p1 X]⟩)
          (abs_nonneg _)
      have a2 : 1 / 2 * |Y X| ≤ 1 / (4 * s) * Y X ^ 2 + s / 4 := by
        have : 1 / (4 * s) * Y X ^ 2 + s / 4 - 1 / 2 * |Y X| = (|Y X| - s) ^ 2 / (4 * s) := by
          rw [← sq_abs (Y X)]; field_simp; ring
        have : 0 ≤ (|Y X| - s) ^ 2 / (4 * s) := by positivity
        linarith
      linarith
    refine (mean_mono hp pt).trans ?_
    rw [mean_add, mean_add, mean_mul, mean_mul, eY, mean_const hp]
    have := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 1 / (4 * s))
    have e : 1 / (4 * s) * s ^ 2 = s / 4 := by field_simp
    linarith
  -- average over the groups
  by_contra hcon
  push Not at hcon
  have tot := sum_lt_sum_of_nonempty (univ_nonempty (α := ι)) fun h _ => hcon h
  have avg : ∑ h : ι, (mean p φ + mean (fun a : ι × Fin n => (altB h0.le h1 h).toScore.law a.1)
      fun X => 1 - φ X) = K * (1 - mean p (fun X => φ X * Y X)) := by
    simp only [mean_alt]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hK, ← mean_sum, ← mean_mul]
    have e : ∀ X, ∑ h, lik η h X * (1 - φ X) = K * (1 + (Y X - φ X * Y X) - φ X) := fun X => by
      rw [← sum_mul]; simp only [Y]; field_simp; ring
    simp only [e]
    rw [mean_mul, mean_mul, mean_sub, mean_add, mean_sub, eY, mean_const hp]
    ring
  rw [avg, sum_const, card_univ, nsmul_eq_mul, ← hK] at tot
  have := lt_of_mul_lt_mul_left tot hK0.le
  linarith

end lower
end BlendAudit
