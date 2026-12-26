import BlendAudit.RatesZones

/-!
# One common zone balances all visits

The losing score is tangent to the winning one at the uniform blend: its levels in the common zone take up the linear part of the forms of all visits at once.
What is left is a multiple of the form at the difference of two blends. If this is large for all blends of few groups, there is a reversal.
-/

open Finset

namespace BlendAudit

variable {G : Type*} [Fintype G]

/-- The value of a kernel on two vectors of weights. -/
def formOf (M : G → G → ℝ) (u v : G → ℝ) : ℝ := ∑ g, ∑ h, u g * v h * M g h

lemma formOf_add (M : G → G → ℝ) (sy : ∀ g h, M g h = M h g) (u v : G → ℝ) (t : ℝ) :
    formOf M (fun g => u g + t * v g) (fun g => u g + t * v g) = formOf M v v * (t * t) + 2 * formOf M u v * t + formOf M u u := by
  have c : formOf M v u = formOf M u v := by
    rw [formOf, sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [sy h g]; ring
  have e : formOf M (fun g => u g + t * v g) (fun g => u g + t * v g) = formOf M v v * (t * t) + formOf M u v * t + formOf M v u * t + formOf M u u := by
    simp only [formOf, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  rw [e, c]; ring

/-- The Cauchy-Schwarz inequality for a form without negative values. -/
lemma formOf_cs (M : G → G → ℝ) (sy : ∀ g h, M g h = M h g) (psd : ∀ z, 0 ≤ formOf M z z) (u v : G → ℝ) : formOf M u v ^ 2 ≤ formOf M u u * formOf M v v := by
  have := discrim_le_zero (a := formOf M v v) (b := 2 * formOf M u v) (c := formOf M u u) fun t => by rw [← formOf_add M sy]; exact psd _
  rw [discrim] at this; nlinarith

/-- **The levels.** One group of levels `a` makes the whole expression tangent at `w`. -/
lemma tangent (M : G → G → ℝ) (sy : ∀ g h, M g h = M h g) (psd : ∀ z, 0 ≤ formOf M z z) {w : G → ℝ} (hw : IsBlend w) {l θ : ℝ} (l0 : 0 < l) (θ0 : 0 ≤ θ) (θ1 : θ ≤ l / 16)
    (row0 : ∀ g, 0 ≤ ∑ h, w h * M g h) (row : ∀ g, ∑ h, w h * M g h ≤ l / 16) :
    ∃ (a : G → ℝ) (e : ℝ), (∀ g, 0 ≤ a g ∧ a g ≤ 1 / 2) ∧ 0 ≤ e ∧ e ≤ 1 / 2 ∧ 2 * l * ((∑ g, w g * a g) ^ 2 - e ^ 2) - formOf M w w = θ ∧
      ∀ v, IsBlend v → 2 * θ ≤ formOf M (fun g => v g - w g) (fun g => v g - w g) → 2 * l * ((∑ g, v g * a g) ^ 2 - e ^ 2) - formOf M v v ≤ 0 := by
  set N := formOf M w w with hN
  let p : G → ℝ := fun g => ∑ h, w h * M g h
  have fp : ∀ v, ∑ g, v g * p g = formOf M v w := fun v => sum_congr rfl fun g _ => by simp only [p, mul_sum]; exact sum_congr rfl fun h _ => by ring
  have N0 : 0 ≤ N := psd w
  have N1 : N ≤ l / 16 := by
    rw [hN, ← fp]
    calc _ ≤ ∑ g, w g * (l / 16) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (row g) (hw.1 g)
      _ = _ := by rw [← sum_mul, hw.2, one_mul]
  let a : G → ℝ := fun g => 1 / 4 + (p g - N) / (2 * l) * 4
  have av : ∀ v, IsBlend v → ∑ g, v g * a g = 1 / 4 + (formOf M v w - N) / (2 * l) * 4 := fun v hv => by
    have : ∀ g, v g * a g = v g * (1 / 4 - N / (2 * l) * 4) + v g * p g * (4 / (2 * l)) := fun g => by simp only [a]; ring
    rw [sum_congr rfl fun g _ => this g, sum_add_distrib, ← sum_mul, ← sum_mul, hv.2, fp]; ring
  have L0 : 0 < 2 * l := by linarith
  set q := 1 / 16 - N / (2 * l) - θ / (2 * l) with hq
  have b1 : N / (2 * l) ≤ 1 / 32 := by rw [div_le_iff₀ L0]; linarith
  have b2 : θ / (2 * l) ≤ 1 / 32 := by rw [div_le_iff₀ L0]; linarith
  have b3 : 0 ≤ N / (2 * l) := by positivity
  have b4 : 0 ≤ θ / (2 * l) := by positivity
  have q0 : 0 ≤ q := by linarith
  have sq := Real.sq_sqrt q0
  refine ⟨a, √q, fun g => ?_, Real.sqrt_nonneg _, ?_, ?_, fun v hv far => ?_⟩
  · have r0 : -(1 / 32) ≤ (p g - N) / (2 * l) := by rw [le_div_iff₀ L0]; have := row0 g; simp only [p]; linarith
    have r1 : (p g - N) / (2 * l) ≤ 1 / 32 := by rw [div_le_iff₀ L0]; have := row g; simp only [p]; linarith
    simp only [a]; constructor <;> linarith
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  · rw [av w hw, sq, ← hN, hq]; field_simp; ring
  · set d := formOf M (fun g => v g - w g) (fun g => v g - w g) with hd
    have ex := formOf_add M sy v w (-1)
    have e1 : (fun g => v g + -1 * w g) = fun g => v g - w g := funext fun g => by ring
    rw [e1, ← hd, ← hN] at ex
    have cs := formOf_cs M sy psd (fun g => v g - w g) w
    have e2 : formOf M (fun g => v g - w g) w = formOf M v w - N := by
      rw [← fp, hN, ← fp, ← fp, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
    rw [e2, ← hd, ← hN] at cs
    have d0 : 0 ≤ d := psd _
    set x := formOf M v w - N with hx
    have c : x ^ 2 / (2 * l) * 16 ≤ d / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ L0]; nlinarith [mul_le_mul_of_nonneg_left N1 d0]
    have ee : 2 * l * ((1 / 4 + x / (2 * l) * 4) ^ 2 - q) = 2 * x + x ^ 2 / (2 * l) * 16 + N + θ := by rw [hq]; field_simp; ring
    rw [av v hv, sq, ← hx, ee]
    linarith

variable [DecidableEq G] {l : ℝ}

lemma Layout.kernel_symm (L : Layout G l) (g h : G) : L.kernel g h = L.kernel h g := by
  unfold Layout.kernel; simp only [eq_comm (a := L.c g), min_comm (L.y g)]

lemma Layout.kernel_nonneg (L : Layout G l) (g h : G) : 0 ≤ L.kernel g h := by
  unfold Layout.kernel; split_ifs; exacts [le_min (L.y0 g) (L.y0 h), le_rfl]

/-- **From a form to a reversal.** If the mean form of the visits is at least `2 θ` between the uniform blend `w` and every blend of at most `k` groups, two scores exist where `B` wins on no blend of at most `k` groups, and on `w` by at least `θ / (16 R)`. -/
theorem visits_balance {J : ℕ} (hJ : 1 ≤ J) (l0 : 0 < l) (l1 : 2 * l ≤ 1) (L : Fin J → Layout G l) {w : G → ℝ} (hw : IsBlend w) {θ R : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ l / 16)
    (psd : ∀ j z, 0 ≤ formOf (L j).kernel z z) (row : ∀ j g, ∑ h, w h * (L j).kernel g h ≤ l / 16) (k : ℕ)
    (far : ∀ v, IsBlend v → (supp v).card ≤ k → 2 * θ * J ≤ ∑ j, formOf (L j).kernel (fun g => v g - w g) (fun g => v g - w g))
    (mean : ∀ j, 3 / 4 * l + (∑ g, w g * (L j).c g) / 2 ≤ R) :
    ∃ A B : Fin J → Model G (G × (Fin 3 ⊕ Bool)), (∀ j g, ∑ s, (A j).pos g s = 3 / 4 * l + (L j).c g / 2) ∧ (∀ j g, ∑ s, (B j).pos g s = 3 / 4 * l + (L j).c g / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → pooled (fun _ => 1) B v ≤ pooled (fun _ => 1) A v) ∧ θ / (16 * R) ≤ pooled (fun _ => 1) B w - pooled (fun _ => 1) A w := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  let M : G → G → ℝ := fun g h => (∑ j, (L j).kernel g h) / J
  have fM : ∀ u v, formOf M u v = (∑ j, formOf (L j).kernel u v) / J := fun u v => by
    have : ∀ g h, u g * v h * M g h = ∑ j, u g * v h * (L j).kernel g h / J := fun g h => by rw [← sum_div, ← mul_sum, mul_div_assoc]
    simp only [formOf, this, sum_div]
    rw [sum_congr rfl fun g _ => sum_comm, sum_comm]
  have rowM : ∀ g, ∑ h, w h * M g h = (∑ j, ∑ h, w h * (L j).kernel g h) / J := fun g => by
    rw [sum_comm, sum_div]; exact sum_congr rfl fun h _ => by rw [← mul_sum, mul_div_assoc]
  obtain ⟨a, e, a01, e0, e1, win, lose⟩ := tangent M (fun g h => by simp only [M]; congr 1; exact sum_congr rfl fun j _ => (L j).kernel_symm g h)
    (fun z => by rw [fM]; exact div_nonneg (sum_nonneg fun j _ => psd j z) J0.le) hw l0 θ0 θ1
    (fun g => by rw [rowM]; exact div_nonneg (sum_nonneg fun j _ => sum_nonneg fun h _ => mul_nonneg (hw.1 h) ((L j).kernel_nonneg g h)) J0.le)
    (fun g => by
      rw [rowM, div_le_iff₀ J0]
      refine (sum_le_sum fun j _ => row j g).trans ?_
      simp; linarith)
  let A : Fin J → Model G (G × (Fin 3 ⊕ Bool)) := fun j => (L j).model l0.le l1 a (fun g => (a01 g).1) (fun g => (a01 g).2) (L j).H (fun g => ((L j).y0 g).trans ((L j).yH g)) (fun _ => le_rfl)
  let B : Fin J → Model G (G × (Fin 3 ⊕ Bool)) := fun j => (L j).model l0.le l1 (fun _ => e) (fun _ => e0) (fun _ => e1) (fun g => (L j).H g - (L j).y g) (fun g => sub_nonneg.2 ((L j).yH g)) (fun g => sub_le_self _ ((L j).y0 g))
  have rA : ∀ j g, ∑ s, (A j).pos g s = 3 / 4 * l + (L j).c g / 2 := fun j g => (L j).model_rate ..
  have rB : ∀ j g, ∑ s, (B j).pos g s = 3 / 4 * l + (L j).c g / 2 := fun j g => (L j).model_rate ..
  have num : ∀ v, IsBlend v → 16 * (∑ j, (1:ℝ) ^ 2 * (B j).won v - ∑ j, (1:ℝ) ^ 2 * (A j).won v) = J * (2 * l * ((∑ g, v g * a g) ^ 2 - e ^ 2) - formOf M v v) := fun v hv => by
    have : ∀ j, 16 * ((B j).won v - (A j).won v) = 2 * l * ((∑ g, v g * a g) ^ 2 - e ^ 2) - formOf (L j).kernel v v := fun j => (L j).won_form a _ _ e e0 e1 hv
    simp only [one_pow, one_mul]
    rw [← sum_sub_distrib, mul_sum, sum_congr rfl fun j _ => this j, sum_sub_distrib, fM, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have pw : ∀ j, (B j).prev w = 3 / 4 * l + (∑ g, w g * (L j).c g) / 2 := fun j => by
    simp only [Model.prev, rB, mul_add, sum_add_distrib, ← sum_mul, hw.2]; rw [sum_div]; congr 1; · ring
    exact sum_congr rfl fun g _ => by ring
  have cp : ∀ j, 0 ≤ ∑ g, w g * (L j).c g ∧ ∑ g, w g * (L j).c g ≤ 1 := fun j => by
    have := fun g => (L j).low g; have := fun g => (L j).high g; have := fun g => ((L j).y0 g).trans ((L j).yH g)
    refine ⟨sum_nonneg fun g _ => mul_nonneg (hw.1 g) (by linarith [‹∀ g, 0 ≤ (L j).c g - (L j).H g› g, this g]), ?_⟩
    calc _ ≤ ∑ g, w g * 1 := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by linarith [‹∀ g, (L j).c g + (L j).H g ≤ 1› g, this g]) (hw.1 g)
      _ = 1 := by simp [hw.2]
  have pr : ∀ j, 0 < (B j).pairs w ∧ (B j).pairs w ≤ R := fun j => by
    have := cp j; have m := mean j; have e := pw j
    have p0 : 0 < (B j).prev w := by linarith
    have p1 : (B j).prev w < 1 := by linarith
    exact ⟨mul_pos p0 (sub_pos.2 p1), by unfold Model.pairs; nlinarith⟩
  refine ⟨A, B, rA, rB, fun v hv hk => ?_, ?_⟩
  · have := lose v hv (by rw [fM, le_div_iff₀ J0]; exact far v hv hk)
    have n := num v hv
    rw [← sub_nonpos, pooled_diff _ A B fun j g => (rA j g).trans (rB j g).symm]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sum_nonneg fun j _ => ?_)
    · nlinarith
    · obtain ⟨x, y⟩ := (B j).prev_mem hv
      exact mul_nonneg (sq_nonneg _) (mul_nonneg x (sub_nonneg.2 y))
  · have n := num w hw
    rw [win] at n
    rw [pooled_diff _ A B fun j g => (rA j g).trans (rB j g).symm]
    have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
    have d0 : 0 < ∑ j, (1:ℝ) ^ 2 * (B j).pairs w := sum_pos (fun j _ => by rw [one_pow, one_mul]; exact (pr j).1) univ_nonempty
    have d1 : ∑ j, (1:ℝ) ^ 2 * (B j).pairs w ≤ J * R := by
      refine (sum_le_sum fun j _ => (by rw [one_pow, one_mul]; exact (pr j).2 : (1:ℝ) ^ 2 * (B j).pairs w ≤ R)).trans ?_; simp
    have R0 : 0 < R := (pr ⟨0, hJ⟩).1.trans_le (pr _).2
    rw [div_le_div_iff₀ (by positivity) d0]
    have x : ∑ j, (1:ℝ) ^ 2 * (B j).won w - ∑ j, (1:ℝ) ^ 2 * (A j).won w = J * θ / 16 := by rw [eq_div_iff (by norm_num), mul_comm]; exact n
    rw [x]
    calc _ ≤ θ * (J * R) := mul_le_mul_of_nonneg_left d1 θ0
      _ = _ := by ring

end BlendAudit
