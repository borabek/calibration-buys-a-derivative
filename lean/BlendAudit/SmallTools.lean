import BlendAudit.ShiftWidth

/-!
# A distance in place of limits, the certificate for given data, and smaller tools
-/

open Finset MeasureTheory Filter

namespace BlendAudit

section distance
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- Rows for one half of a move: `m` rows on a nonnegative vector with total `σ` keep its distribution function within `σ / (m + 1)`. -/
lemma half_rows (B : Score ι T) {y : ι → ℝ} (y0 : ∀ g, 0 ≤ y g) {σ : ℝ} (σ0 : 0 < σ) (ys : ∑ g, y g = σ) (m : ℕ) :
    ∃ R : Fin m → ι → ℝ, ∀ a : ι → ℝ, (∀ g, 0 ≤ a g) → ∑ g, a g = σ → (∀ j, ∑ g, a g * R j g = ∑ g, y g * R j g) → ∀ t, |upto B.x (mix B.β a) t - upto B.x (mix B.β y) t| ≤ σ / (m + 1) := by
  have m0 : (0:ℝ) < m + 1 := by positivity
  have bl : ∀ a : ι → ℝ, (∀ g, 0 ≤ a g) → ∑ g, a g = σ → IsBlend fun g => a g / σ := fun a a0 as => ⟨fun g => div_nonneg (a0 g) σ0.le, by rw [← sum_div, as, div_self σ0.ne']⟩
  have hρ := bl y y0 ys
  have := B.nonempty hρ
  have hb := fun {v : ι → ℝ} (hv : IsBlend v) => mix_nonneg B.β_nonneg hv.1
  have e0 : ∀ i, 0 ≤ eql (m + 1) i := fun i => le_min zero_le_one (by positivity)
  have e1 : ∀ i, eql (m + 1) i ≤ 1 := fun i => min_le_left _ _
  have em : ∀ i j, i ≤ j → eql (m + 1) i ≤ eql (m + 1) j := fun i j h => min_le_min le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := B.x) (n := m) (hb hρ) (eql (m + 1)) (fun j _ => e0 j) (fun j _ => by rw [B.sum_β hρ]; exact e1 j)
  have cell : ∀ v, IsBlend v → Reach B.x (mix B.β v) τ θ (eql (m + 1)) → ∀ t, eql (m + 1) (idx τ t) ≤ upto B.x (mix B.β v) t ∧ upto B.x (mix B.β v) t ≤ eql (m + 1) (idx τ t + 1) := fun v hv h t =>
    (h.cell hθ (hb hv) (fun i j hij _ => em i j hij) (by simp [eql]) ((B.sum_β hv).trans (by rw [eql, div_self (by push_cast; exact m0.ne'), min_self])) t).1
  have scale : ∀ (a : ι → ℝ) t, upto B.x (mix B.β a) t = σ * upto B.x (mix B.β fun g => a g / σ) t := fun a t => by
    simp only [upto_mix, mul_sum]; exact sum_congr rfl fun g _ => by field_simp
  refine ⟨fun j g => split B.x (B.β g) (τ j) (θ j), fun a a0 as rows t => ?_⟩
  have ha := bl a a0 as
  have hRa : Reach B.x (mix B.β fun g => a g / σ) τ θ (eql (m + 1)) := fun j => by
    rw [← hR j, split_mix, split_mix]
    simp only [div_mul_eq_mul_div, ← sum_div, rows j]
  have p := cell _ hρ hR t; have q := cell _ ha hRa t
  have wd : eql (m + 1) (idx τ t + 1) - eql (m + 1) (idx τ t) ≤ 1 / (m + 1) := by
    set i := idx τ t
    have g : ((i + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = (i : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / (m + 1) := by push_cast; ring
    have s0 : (0:ℝ) ≤ 1 / (m + 1) := by positivity
    unfold eql
    rcases le_total 1 ((i:ℝ) / ((m + 1 : ℕ) : ℝ)) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (1:ℝ) (((i + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))]
    · rw [min_eq_right h]; linarith [min_le_right (1:ℝ) (((i + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))]
  rw [scale a, scale y, ← mul_sub, abs_mul, abs_of_pos σ0, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ (1:ℝ) / (m + 1))) σ0.le

/-- **A distance in place of limits.** Let `w` be the blend of today and let `B` win by at most `D ≥ -1/2` on every blend within the distance `τ` in which at most `2 (m + 1)` weights are neither old nor zero.
Then it wins by at most `D + 2 τ² / ((2 (m + 1))² p (1 - p))` on every blend within the distance `τ`. -/
theorem distance_law (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {w : ι → ℝ} (hw : IsBlend w) {τ : ℝ} {m : ℕ} {D : ℝ} (hD : -(1 / 2) ≤ D)
    (few : ∀ u, IsBlend u → ∑ g, |u g - w g| ≤ τ → (univ.filter fun g => u g ≠ w g ∧ u g ≠ 0).card ≤ 2 * (m + 1) → 0 < B.prev u → B.prev u < 1 → B.auroc u - A.auroc u ≤ D)
    {v : ι → ℝ} (hv : IsBlend v) (hd : ∑ g, |v g - w g| ≤ τ) (p0 : 0 < B.prev v) (p1 : B.prev v < 1) :
    B.auroc v - A.auroc v ≤ D + 2 * τ ^ 2 / ((2 * ((m:ℝ) + 1)) ^ 2 * (B.prev v * (1 - B.prev v))) := by
  classical
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  have P := mul_pos p0 (sub_pos.2 p1)
  have m0 : (0:ℝ) < m + 1 := by positivity
  set yp : ι → ℝ := fun g => max (v g - w g) 0 with hyp
  set yn : ι → ℝ := fun g => max (w g - v g) 0 with hyn
  have dif : ∀ g, yp g - yn g = v g - w g := fun g => by
    simp only [yp, yn]
    rcases le_total (v g) (w g) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have add : ∀ g, yp g + yn g = |v g - w g| := fun g => by
    simp only [yp, yn]
    rcases le_total (v g) (w g) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  have yp0 : ∀ g, 0 ≤ yp g := fun g => le_max_right _ _
  have yn0 : ∀ g, 0 ≤ yn g := fun g => le_max_right _ _
  have ynw : ∀ g, yn g ≤ w g := fun g => max_le (by linarith [hv.1 g]) (hw.1 g)
  set σ := ∑ g, yp g with hσ
  have same : ∑ g, yn g = σ := by
    have : ∑ g, (yp g - yn g) = 0 := by simp only [dif, sum_sub_distrib, hv.2, hw.2, sub_self]
    rw [sum_sub_distrib] at this; linarith
  have two : 2 * σ ≤ τ := by
    have : ∑ g, (yp g + yn g) = ∑ g, |v g - w g| := sum_congr rfl fun g _ => add g
    rw [sum_add_distrib, same] at this; linarith
  have σ0 : 0 ≤ σ := sum_nonneg fun g _ => yp0 g
  rcases σ0.eq_or_lt with z | σ0
  · -- nothing moves
    have a : ∀ g, yp g = 0 := fun g => (sum_eq_zero_iff_of_nonneg fun g _ => yp0 g).1 z.symm g (mem_univ g)
    have b : ∀ g, yn g = 0 := fun g => (sum_eq_zero_iff_of_nonneg fun g _ => yn0 g).1 (same.trans z.symm) g (mem_univ g)
    have e : ∀ g, v g = w g := fun g => by have := dif g; rw [a, b] at this; linarith
    have f := few v hv hd (by rw [filter_false_of_mem fun g _ => by simp [e g]]; simp) p0 p1
    have : 0 ≤ 2 * τ ^ 2 / ((2 * ((m:ℝ) + 1)) ^ 2 * (B.prev v * (1 - B.prev v))) := by positivity
    linarith
  obtain ⟨Rp, hRp⟩ := half_rows B.toScore yp0 σ0 rfl m
  obtain ⟨Rn, hRn⟩ := half_rows B.toScore yn0 σ0 same m
  -- moves are pairs: what comes in and what goes out
  let φ : (ι ⊕ ι → ℝ) → ι → ℝ := fun x g => w g + x (.inl g) - x (.inr g)
  let x₀ : ι ⊕ ι → ℝ := Sum.elim yp yn
  have φ₀ : φ x₀ = v := by funext g; simp only [φ, x₀, Sum.elim_inl, Sum.elim_inr]; linarith [dif g]
  let F := fun u => lifted A.toScore B.toScore v u - 2 * D * ((∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β u) t) - (∫ t in (0:ℝ)..1, upto A.toScore.x (mix A.toScore.β u) t) ^ 2)
  have cF : ConvexOn ℝ Set.univ F := lifted_rate_convex A B.toScore v hD
  have cG : ConvexOn ℝ Set.univ fun x => F (φ x) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : φ (a • x + b • y) = a • φ x + b • φ y := by
      funext g; simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : w g = a * w g + b * w g := by rw [← add_mul, hab, one_mul]
      linarith
    show F (φ (a • x + b • y)) ≤ _
    rw [e]; exact cF.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  let ℓ : (Unit ⊕ Unit) ⊕ (Fin m ⊕ Fin m) → (ι ⊕ ι → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (Sum.elim (fun _ => lin (Sum.elim (fun _ => 1) fun _ => 0)) fun _ => lin (Sum.elim (fun _ => 0) fun _ => 1))
      (Sum.elim (fun j => lin (Sum.elim (Rp j) fun _ => 0)) fun j => lin (Sum.elim (fun _ => 0) (Rn j)))
  obtain ⟨x, v1, v2, v3, -, v5, v6⟩ := box_sparse ℓ _ cG (lo := fun _ => 0) (hi := Sum.elim (fun _ => σ + 1) w) x₀
    (by rintro (g | g); exacts [yp0 g, yn0 g])
    (by
      rintro (g | g)
      · have : yp g ≤ σ := single_le_sum (fun i _ => yp0 i) (mem_univ g)
        show yp g ≤ σ + 1; linarith
      · exact ynw g)
  have sa : ∑ g, x (.inl g) = σ := by have := v3 (.inl (.inl ())); simpa [ℓ, x₀] using this
  have sb : ∑ g, x (.inr g) = σ := by have := v3 (.inl (.inr ())); simpa [ℓ, x₀, same] using this
  have ra : ∀ j, ∑ g, x (.inl g) * Rp j g = ∑ g, yp g * Rp j g := fun j => by have := v3 (.inr (.inl j)); simpa [ℓ, x₀] using this
  have rb : ∀ j, ∑ g, x (.inr g) * Rn j g = ∑ g, yn g * Rn j g := fun j => by have := v3 (.inr (.inr j)); simpa [ℓ, x₀] using this
  have a0 : ∀ g, 0 ≤ x (.inl g) := fun g => v1 (.inl g)
  have b0 : ∀ g, 0 ≤ x (.inr g) := fun g => v1 (.inr g)
  have bw : ∀ g, x (.inr g) ≤ w g := fun g => v2 (.inr g)
  set u := φ x with hu
  have ue : ∀ g, u g = w g + x (.inl g) - x (.inr g) := fun g => rfl
  have bu : IsBlend u := ⟨fun g => by rw [ue]; linarith [a0 g, bw g], by simp only [ue, sum_sub_distrib, sum_add_distrib, sa, sb, hw.2]; ring⟩
  have du : ∑ g, |u g - w g| ≤ τ := by
    calc _ ≤ ∑ g, (x (.inl g) + x (.inr g)) := sum_le_sum fun g _ => by rw [ue]; exact abs_le.2 ⟨by linarith [a0 g, b0 g], by linarith [a0 g, b0 g]⟩
      _ = 2 * σ := by rw [sum_add_distrib, sa, sb]; ring
      _ ≤ τ := two
  have cu : (univ.filter fun g => u g ≠ w g ∧ u g ≠ 0).card ≤ 2 * (m + 1) := by
    set N := between (fun _ => 0) (Sum.elim (fun _ => σ + 1) w) x
    have sub : (univ.filter fun g => u g ≠ w g ∧ u g ≠ 0) ⊆ N.image (Sum.elim id id) := fun g hg => by
      simp only [mem_filter, mem_univ, true_and, ue] at hg
      rw [mem_image]
      by_cases ha : x (.inl g) = 0
      · refine ⟨.inr g, ?_, rfl⟩
        simp only [N, between, mem_filter, mem_univ, true_and, Sum.elim_inr]
        refine ⟨fun h => hg.1 (by rw [ha, h]; ring), fun h => hg.2 (by rw [ha, h]; ring)⟩
      · refine ⟨.inl g, ?_, rfl⟩
        have : x (.inl g) ≤ σ := by rw [← sa]; exact single_le_sum (f := fun g => x (.inl g)) (fun i _ => a0 i) (mem_univ g)
        simp only [N, between, mem_filter, mem_univ, true_and, Sum.elim_inl]
        exact ⟨ha, by linarith⟩
    refine (card_le_card sub).trans (card_image_le.trans (v5.trans ?_))
    simp; omega
  have near : ∀ t, |upto B.toScore.x (mix B.toScore.β u) t - upto B.toScore.x (mix B.toScore.β v) t| ≤ 2 * σ / (m + 1) := fun t => by
    have p := hRp (fun g => x (.inl g)) a0 sa ra t
    have q := hRn (fun g => x (.inr g)) b0 sb rb t
    have e : upto B.toScore.x (mix B.toScore.β u) t - upto B.toScore.x (mix B.toScore.β v) t =
        (upto B.toScore.x (mix B.toScore.β fun g => x (.inl g)) t - upto B.toScore.x (mix B.toScore.β yp) t) - (upto B.toScore.x (mix B.toScore.β fun g => x (.inr g)) t - upto B.toScore.x (mix B.toScore.β yn) t) := by
      simp only [upto_mix, ← sum_sub_distrib, ← sub_mul]
      refine sum_congr rfl fun g _ => ?_
      congr 1; rw [ue]; linarith [dif g]
    rw [e]
    calc _ ≤ σ / (m + 1) + σ / (m + 1) := (abs_sub _ _).trans (add_le_add p q)
      _ = _ := by ring
  have cost : ∫ t in (0:ℝ)..1, (upto B.toScore.x (mix B.toScore.β u) t - upto B.toScore.x (mix B.toScore.β v) t) * (upto B.toScore.x (mix B.toScore.β u) t - upto B.toScore.x (mix B.toScore.β v) t) ≤ (τ / (m + 1)) ^ 2 := by
    refine (intervalIntegral.integral_mono_on zero_le_one (nice_gap B.toScore v u).integrable (Nice.const ((τ / (m + 1)) ^ 2)).integrable fun t _ => ?_).trans (by simp)
    have : |upto B.toScore.x (mix B.toScore.β u) t - upto B.toScore.x (mix B.toScore.β v) t| ≤ τ / (m + 1) := (near t).trans (div_le_div_of_nonneg_right two m0.le)
    rw [← abs_mul_abs_self, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have up : F v ≤ F u := by have := v6; simp only [φ₀] at this; exact this
  simp only [F, mean_upto A hv, mean_upto A bu, hprev] at up
  have key := lifted_vertex A B hAB hv bu p0 p1 (D := D) cost (by nlinarith) (few u bu du cu)
  refine key.trans (le_of_eq ?_)
  congr 1; field_simp

end distance

section certificate
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- the concave function of the certificate -/
noncomputable def capped (M : ι → ι → ℝ) (lo hi d v : ι → ℝ) : ℝ := (∑ g, ∑ h, v g * v h * M g h) - ∑ g, d g * v g ^ 2 + ∑ g, d g * ((lo g + hi g) * v g - lo g * hi g)

/-- its slope at `b` in the direction `g` -/
noncomputable def cappedSlope (M : ι → ι → ℝ) (lo hi d b : ι → ℝ) (g : ι) : ℝ := 2 * (∑ h, M g h * b h) - 2 * d g * b g + d g * (lo g + hi g)

/-- **The certificate for given data.** Let all weights have limits `lo < hi`, let `M` be symmetric and let `lam ≥ 0` be at least its largest value on unit vectors orthogonal to the ranges, after scaling by them.
Then the form is at most the capped function, and this is at most its tangent at any allowed blend `b`. -/
theorem capped_certificate (M : ι → ι → ℝ) (sym : ∀ g h, M g h = M h g) {lo hi : ι → ℝ} (R0 : ∀ g, lo g < hi g) {lam : ℝ} (l0 : 0 ≤ lam)
    (eig : ∀ z : ι → ℝ, ∑ g, (hi g - lo g) * z g = 0 → ∑ g, ∑ h, z g * z h * (M g h * (hi g - lo g) * (hi h - lo h)) ≤ lam * ∑ g, z g ^ 2)
    {b v : ι → ℝ} (hb : IsBlend b) (hv : IsBlend v) (v1 : ∀ g, lo g ≤ v g) (v2 : ∀ g, v g ≤ hi g) :
    ∑ g, ∑ h, v g * v h * M g h ≤ capped M lo hi (fun g => lam / (hi g - lo g) ^ 2) v ∧
      capped M lo hi (fun g => lam / (hi g - lo g) ^ 2) v ≤ capped M lo hi (fun g => lam / (hi g - lo g) ^ 2) b + ∑ g, cappedSlope M lo hi (fun g => lam / (hi g - lo g) ^ 2) b g * (v g - b g) := by
  have r0 : ∀ g, 0 < hi g - lo g := fun g => sub_pos.2 (R0 g)
  set d : ι → ℝ := fun g => lam / (hi g - lo g) ^ 2 with hd
  have d0 : ∀ g, 0 ≤ d g := fun g => div_nonneg l0 (sq_nonneg _)
  constructor
  · have : 0 ≤ ∑ g, d g * ((v g - lo g) * (hi g - v g)) := sum_nonneg fun g _ => mul_nonneg (d0 g) (mul_nonneg (sub_nonneg.2 (v1 g)) (sub_nonneg.2 (v2 g)))
    have e : ∑ g, d g * ((v g - lo g) * (hi g - v g)) = ∑ g, d g * ((lo g + hi g) * v g - lo g * hi g) - ∑ g, d g * v g ^ 2 := by rw [← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
    rw [e] at this; unfold capped; linarith
  · set y : ι → ℝ := fun g => v g - b g with hy
    have key := eig (fun g => y g / (hi g - lo g)) (by
      have : ∑ g, (hi g - lo g) * (y g / (hi g - lo g)) = ∑ g, y g := sum_congr rfl fun g _ => by have := (r0 g).ne'; field_simp
      rw [this]; simp only [y, sum_sub_distrib, hv.2, hb.2, sub_self])
    have k1 : ∑ g, ∑ h, y g / (hi g - lo g) * (y h / (hi h - lo h)) * (M g h * (hi g - lo g) * (hi h - lo h)) = ∑ g, ∑ h, y g * y h * M g h := sum_congr rfl fun g _ => sum_congr rfl fun h _ => by
      have := (r0 g).ne'; have := (r0 h).ne'; field_simp
    have k2 : lam * ∑ g, (y g / (hi g - lo g)) ^ 2 = ∑ g, d g * y g ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun g _ => by simp only [d, div_pow]; ring
    rw [k1, k2] at key
    have cr : ∑ g, ∑ h, b g * y h * M g h = ∑ g, ∑ h, y g * b h * M g h := by
      rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [sym h g]; ring
    have ev : ∑ g, ∑ h, v g * v h * M g h = ∑ g, ∑ h, b g * b h * M g h + 2 * ∑ g, ∑ h, y g * b h * M g h + ∑ g, ∑ h, y g * y h * M g h := by
      have : ∀ g h, v g * v h * M g h = b g * b h * M g h + (b g * y h * M g h + y g * b h * M g h) + y g * y h * M g h := fun g h => by simp only [y]; ring
      simp only [this, sum_add_distrib]; rw [cr]; ring
    have sl : ∑ g, cappedSlope M lo hi d b g * (v g - b g) = 2 * ∑ g, ∑ h, y g * b h * M g h - 2 * ∑ g, d g * b g * y g + ∑ g, d g * ((lo g + hi g) * y g) := by
      simp only [cappedSlope, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [add_mul, sub_mul, sum_mul]
      congr 1
      · congr 1
        · exact sum_congr rfl fun h _ => by simp only [y]; ring
        · simp only [y]; ring
      · simp only [y]; ring
    have dv : ∑ g, d g * v g ^ 2 = ∑ g, d g * b g ^ 2 + 2 * ∑ g, d g * b g * y g + ∑ g, d g * y g ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by simp only [y]; ring
    have lv : ∑ g, d g * ((lo g + hi g) * v g - lo g * hi g) = ∑ g, d g * ((lo g + hi g) * b g - lo g * hi g) + ∑ g, d g * ((lo g + hi g) * y g) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun g _ => by simp only [y]; ring
    rw [sl]; unfold capped; rw [ev, dv, lv]; linarith

/-- From the form to the win: a bound `m` on `v' (U - t P) v` gives `t + max m 0 / P₀`, if `v' P v` is at least `P₀`. -/
theorem form_to_win {N P t m P₀ : ℝ} (h0 : 0 < P₀) (hP : P₀ ≤ P) (h : N - t * P ≤ m) : N / P ≤ t + max m 0 / P₀ := by
  have p0 : 0 < P := h0.trans_le hP
  have : N / P - t ≤ max m 0 / P := by
    rw [le_div_iff₀ p0, sub_mul, div_mul_cancel₀ _ p0.ne']; exact h.trans (le_max_left _ _)
  have : max m 0 / P ≤ max m 0 / P₀ := div_le_div_of_nonneg_left (le_max_right _ _) h0 hP
  linarith

end certificate

section labelfree
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

omit [Fintype T] in
/-- Close distribution functions of the groups give close energies of all blends. -/
lemma energy_close (x x' : S → ℝ) (β β' : ι → S → ℝ) {θ : ℝ} (h : ∀ g s, 0 ≤ β g s) (h' : ∀ g s, 0 ≤ β' g s) (m : ∀ g, ∑ s, β g s = 1) (m' : ∀ g, ∑ s, β' g s = 1)
    (n : ∀ g t, |upto x' (β' g) t - upto x (β g) t| ≤ θ) {w : ι → ℝ} (hw : IsBlend w) : |energy x' (mix β' w) - energy x (mix β w)| ≤ θ := by
  have rng : ∀ (x : S → ℝ) (β : ι → S → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g, ∑ s, β g s = 1) → ∀ t, 0 ≤ upto x (mix β w) t ∧ upto x (mix β w) t ≤ 1 := fun x β h m t => by
    constructor
    · exact upto_nonneg (mix_nonneg h hw.1) t
    · refine (upto_le (mix_nonneg h hw.1) t).trans (le_of_eq ?_)
      exact (sum_comm).trans (by simp only [← mul_sum, m, mul_one]; exact hw.2)
  have c : ∀ t, |upto x' (mix β' w) t - upto x (mix β w) t| ≤ θ := fun t => by
    rw [upto_mix, upto_mix, ← sum_sub_distrib]
    calc _ ≤ ∑ g, |w g * upto x' (β' g) t - w g * upto x (β g) t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ g, w g * θ := sum_le_sum fun g _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 g)]; exact mul_le_mul_of_nonneg_left (n g t) (hw.1 g)
      _ = θ := by rw [← sum_mul, hw.2, one_mul]
  have ni := nice_energy x' (mix β' w); have nj := nice_energy x (mix β w)
  unfold energy
  rw [← intervalIntegral.integral_sub ni.integrable nj.integrable]
  have b : ∀ t, |(upto x' (mix β' w) t - upto x' (mix β' w) t * upto x' (mix β' w) t) - (upto x (mix β w) t - upto x (mix β w) t * upto x (mix β w) t)| ≤ θ := fun t => by
    obtain ⟨p0, p1⟩ := rng x' β' h' m' t; obtain ⟨q0, q1⟩ := rng x β h m t
    set p := upto x' (mix β' w) t; set q := upto x (mix β w) t
    have e : (p - p * p) - (q - q * q) = (p - q) * (1 - p - q) := by ring
    rw [e, abs_mul]
    calc |p - q| * |1 - p - q| ≤ |p - q| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ ≤ θ := by rw [mul_one]; exact c t
  rw [abs_le]
  constructor
  · have := intervalIntegral.integral_mono_on zero_le_one (Nice.const (-θ)).integrable (ni.sub nj).integrable fun t _ => (abs_le.1 (b t)).1
    simpa using this
  · have := intervalIntegral.integral_mono_on zero_le_one (ni.sub nj).integrable (Nice.const θ).integrable fun t _ => (abs_le.1 (b t)).2
    simpa using this

/-- **Labels are not needed, given the laws of the scores.** If the estimated distribution functions of all groups are within `θ` of the true ones, for both models, the estimate of the energies is within `2 θ`
for all blends at once, whatever the calibration is. -/
theorem label_free (x x' : S → ℝ) (β β' : ι → S → ℝ) (z z' : T → ℝ) (α α' : ι → T → ℝ) {θ : ℝ}
    (hβ : ∀ g s, 0 ≤ β g s) (hβ' : ∀ g s, 0 ≤ β' g s) (hα : ∀ g s, 0 ≤ α g s) (hα' : ∀ g s, 0 ≤ α' g s)
    (mβ : ∀ g, ∑ s, β g s = 1) (mβ' : ∀ g, ∑ s, β' g s = 1) (mα : ∀ g, ∑ s, α g s = 1) (mα' : ∀ g, ∑ s, α' g s = 1)
    (nb : ∀ g t, |upto x' (β' g) t - upto x (β g) t| ≤ θ) (na : ∀ g t, |upto z' (α' g) t - upto z (α g) t| ≤ θ) {w : ι → ℝ} (hw : IsBlend w) :
    |(energy x' (mix β' w) - energy z' (mix α' w)) - (energy x (mix β w) - energy z (mix α w))| ≤ 2 * θ := by
  have p := abs_le.1 (energy_close x x' β β' hβ hβ' mβ mβ' nb hw); have q := abs_le.1 (energy_close z z' α α' hα hα' mα mα' na hw)
  exact abs_le.2 ⟨by linarith [p.1, q.2], by linarith [p.2, q.1]⟩

end labelfree

/-- **One blend is enough.** Suppose that for each fixed blend the upper bound covers the win with limiting probability at least `1 - α`. If a best blend exists, the largest bound over all blends covers the
largest win with limiting probability at least `1 - α`. No correction for the number of blends is needed. -/
theorem one_blend_is_enough {V : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) (win : V → ℝ) (bound : ∀ n, Ω n → V → ℝ) {c : ENNReal}
    (cover : ∀ v, c ≤ liminf (fun n => μ n {ω | win v ≤ bound n ω v}) atTop) {best : V} (hbest : ∀ v, win v ≤ win best) :
    c ≤ liminf (fun n => μ n {ω | ∃ u, ∀ v, win v ≤ bound n ω u}) atTop :=
  (cover best).trans (liminf_le_liminf (Eventually.of_forall fun n => measure_mono fun _ h => ⟨best, fun v => (hbest v).trans h⟩))

section directions
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Many directions, the step without chance.** Let the win on a blend be `c - (1 - r) ∑ v² + e(v)` with an error of at most `ε`. If `r < 1`, a blend at least as good as the equal blend of all `n` groups uses at least
`min (n, (1 - r) / ε) / 3` groups. -/
theorem many_directions_step [Nonempty ι] {c r ε : ℝ} (hr : r < 1) (hε : 0 < ε) (win : (ι → ℝ) → ℝ) (near : ∀ v, IsBlend v → |win v - (c - (1 - r) * ∑ g, v g ^ 2)| ≤ ε)
    {v : ι → ℝ} (hv : IsBlend v) (best : win (fun _ => 1 / (Fintype.card ι : ℝ)) ≤ win v) : 1 / 3 * min (Fintype.card ι : ℝ) ((1 - r) / ε) ≤ (supp v).card := by
  have n0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have eq : IsBlend fun _ : ι => 1 / (Fintype.card ι : ℝ) := ⟨fun _ => by positivity, by simp⟩
  have a := abs_le.1 (near v hv); have b := abs_le.1 (near _ eq)
  have se : ∑ _g : ι, ((1:ℝ) / (Fintype.card ι : ℝ)) ^ 2 = (1:ℝ) / (Fintype.card ι : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  rw [se] at b
  have cs : 1 ≤ ((supp v).card : ℝ) * ∑ g, v g ^ 2 := by
    have h1 : ∑ g ∈ supp v, v g = 1 := by rw [← hv.2]; exact sum_subset (subset_univ _) fun g _ hg => by simpa [supp] using hg
    have h2 := sq_sum_le_card_mul_sum_sq (s := supp v) (f := v)
    rw [h1, one_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  set q := ∑ g, v g ^ 2
  set k : ℝ := ((supp v).card : ℝ)
  set n : ℝ := (Fintype.card ι : ℝ)
  have k0 : 0 < k := by
    by_contra h; push Not at h
    have : 0 ≤ q := sum_nonneg fun g _ => sq_nonneg _
    nlinarith
  set z := min n ((1 - r) / ε) with hz
  have r1 : 0 < 1 - r := by linarith
  have z0 : 0 < z := lt_min n0 (div_pos r1 hε)
  have hq : (1 - r) * q ≤ (1 - r) / n + 2 * ε := by have : (1 - r) * (1 / n) = (1 - r) / n := by ring
                                                    linarith [a.1, a.2, b.1, b.2]
  have e1 : ε ≤ (1 - r) / z := by rw [le_div_iff₀ z0]; have := min_le_right n ((1 - r) / ε); rw [← hz, le_div_iff₀ hε] at this; linarith
  have e2 : (1 - r) / n ≤ (1 - r) / z := div_le_div_of_nonneg_left r1.le z0 (min_le_left _ _)
  have e3 : (1 - r) * q ≤ (1 - r) * (3 / z) := by have : (1 - r) * (3 / z) = 3 * ((1 - r) / z) := by ring
                                                  linarith
  have e4 : q ≤ 3 / z := le_of_mul_le_mul_left e3 r1
  have : 1 ≤ k * (3 / z) := cs.trans (mul_le_mul_of_nonneg_left e4 k0.le)
  have e5 : k * (3 / z) = 3 * k / z := by ring
  rw [e5, le_div_iff₀ z0] at this
  linarith

end directions

end BlendAudit
