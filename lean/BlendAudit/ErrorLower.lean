import BlendAudit.ErrorFamily

/-!
# The term with the calibration error: lower bound

For every `0 ≤ γ < 1`, every outcome rate and every `ε` there are two scores with calibration error at most `ε` such that `B` wins on no blend of at most `k` groups and by the order `ε max (ε, ρ) ^ (γ - 1) k ^ (-(1 + γ))` on some blend.
-/

open Finset

namespace BlendAudit

variable {γ : ℝ}

/-! ### The two scores -/

section scores
variable (N : ℕ)

/-- Values of group `j`: two pairs, and one mirrored value. -/
abbrev Own (N : ℕ) := Fin N × (Bool × Bool) ⊕ Fin N

/-- Half the distance of a pair, with sign. -/
def off (h R : ℝ) (c : Bool × Bool) : ℝ := way c.2 * if c.1 then R * h else h
/-- The change on a pair. -/
noncomputable def lift (R : ℝ) (c : Bool × Bool) : ℝ := way c.2 * if c.1 then 1 / R else -1

/-- Values. -/
noncomputable def ownX (c : Fin N → ℝ) (h R : ℝ) : Own N → ℝ := Sum.elim (fun q => c q.1 + off h R q.2) fun j => 1 - c j
/-- Mass of group `i`. -/
noncomputable def ownβ (i : Fin N) : Own N → ℝ := Sum.elim (fun q => if q.1 = i then 1 / 16 else 0) fun j => if j = i then 1 / 4 else 0
noncomputable def allβ (i : Fin N) : Own N ⊕ Bool → ℝ := Sum.elim (ownβ N i) fun _ => 1 / 4
/-- Error of group `i`. -/
noncomputable def ownE (R τ : ℝ) (i : Fin N) : Own N ⊕ Bool → ℝ := Sum.elim (Sum.elim (fun q => if q.1 = i then τ * lift R q.2 else 0) fun _ => 0) fun _ => 0

variable {N}

lemma sum_four (f : Bool × Bool → ℝ) : ∑ c, f c = f (true, true) + f (true, false) + (f (false, true) + f (false, false)) := by
  rw [Fintype.sum_prod_type]; simp [Fintype.sum_bool]

lemma sum_ownβ (i : Fin N) (f : Own N → ℝ) : ∑ s, ownβ N i s * f s = 1 / 16 * ∑ c, f (.inl (i, c)) + 1 / 4 * f (.inr i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ownβ, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [if_true, mul_sum]

lemma sum_allβ (i : Fin N) (f : Own N ⊕ Bool → ℝ) : ∑ s, allβ N i s * f s = 1 / 16 * ∑ c, f (.inl (.inl (i, c))) + 1 / 4 * f (.inl (.inr i)) + 1 / 4 * ∑ b, f (.inr b) := by
  rw [Fintype.sum_sum_type]
  simp only [allβ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_ownβ i fun s => f (.inl s), ← mul_sum]

lemma sum_ownE (R τ : ℝ) (i : Fin N) (f : Own N ⊕ Bool → ℝ) : ∑ s, ownE N R τ i s * f s = τ * ∑ c, lift R c * f (.inl (.inl (i, c))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ownE, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_const_zero, add_zero]
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [if_true, mul_sum, mul_assoc]

/-- The conditions on the numbers. -/
structure FitsError (N : ℕ) (c : Fin N → ℝ) (h R ζ τ : ℝ) : Prop where
  h0 : 0 < h
  R1 : 2 ≤ R
  small : R * h ≤ 1 / 32
  lo : ∀ i, 1 / 8 ≤ c i
  hi : ∀ i, c i ≤ 3 / 8
  ζ0 : 0 ≤ ζ
  ζ1 : ζ ≤ 1 / 32
  τ0 : 0 ≤ τ
  τ1 : τ ≤ 1 / 256

lemma off_abs {h R : ℝ} (h0 : 0 < h) (R1 : 2 ≤ R) (c : Bool × Bool) : |off h R c| ≤ R * h := by
  have : h ≤ R * h := by nlinarith
  have p : 0 < R * h := by positivity
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [off, way, abs_of_pos h0, abs_of_pos p, abs_mul, this] <;> simp [abs_of_pos h0, abs_of_pos (by linarith : 0 < R), this]

lemma lift_abs {R : ℝ} (R1 : 2 ≤ R) (c : Bool × Bool) : |lift R c| ≤ 1 := by
  have p : 0 < R := by linarith
  have : 1 / R ≤ 1 := by rw [div_le_one p]; linarith
  have q : |1 / R| ≤ 1 := by rwa [abs_of_pos (by positivity)]
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [lift, way] <;> simpa using q

/-- Score with a gap `ζ` at the shared values and the error `τ`. -/
noncomputable def famScore {c : Fin N → ℝ} {h R ζ τ : ℝ} (F : FitsError N c h R ζ τ) : Score (Fin N) (Own N ⊕ Bool) where
  x := gapX (ownX N c h R) ζ
  pos i s := gapX (ownX N c h R) ζ s * allβ N i s + ownE N R τ i s
  neg i s := (1 - gapX (ownX N c h R) ζ s) * allβ N i s - ownE N R τ i s
  x_nonneg s := by
    rcases s with (⟨j, d⟩ | j) | b
    · have := (abs_le.1 (off_abs F.h0 F.R1 d)).1; have := F.lo j; have := F.small
      show 0 ≤ c j + off h R d; linarith
    · have := F.hi j; show 0 ≤ 1 - c j; linarith
    · have := F.ζ0; have := F.ζ1; show 0 ≤ 1 / 2 + way b * ζ; cases b <;> simp only [way, if_true, Bool.false_eq_true, if_false] <;> linarith
  x_le_one s := by
    rcases s with (⟨j, d⟩ | j) | b
    · have := (abs_le.1 (off_abs F.h0 F.R1 d)).2; have := F.hi j; have := F.small
      show c j + off h R d ≤ 1; linarith
    · have := F.lo j; show 1 - c j ≤ 1; linarith
    · have := F.ζ0; have := F.ζ1; show 1 / 2 + way b * ζ ≤ 1; cases b <;> simp only [way, if_true, Bool.false_eq_true, if_false] <;> linarith
  pos_nonneg i s := by
    rcases s with (⟨j, d⟩ | j) | b
    · have := (abs_le.1 (off_abs F.h0 F.R1 d)).1; have := F.lo j; have := F.small; have l := abs_le.1 (lift_abs F.R1 d); have := F.τ0; have := F.τ1
      show 0 ≤ (c j + off h R d) * (if j = i then 1 / 16 else 0) + if j = i then τ * lift R d else 0
      split_ifs
      · nlinarith [l.1]
      · simp
    · have := F.hi j
      show 0 ≤ (1 - c j) * (if j = i then 1 / 4 else 0) + 0
      split_ifs <;> [linarith; simp]
    · have := F.ζ0; have := F.ζ1; show 0 ≤ (1 / 2 + way b * ζ) * (1 / 4) + 0; cases b <;> simp only [way, if_true, Bool.false_eq_true, if_false] <;> linarith
  neg_nonneg i s := by
    rcases s with (⟨j, d⟩ | j) | b
    · have := (abs_le.1 (off_abs F.h0 F.R1 d)).2; have := F.hi j; have := F.small; have l := abs_le.1 (lift_abs F.R1 d); have := F.τ0; have := F.τ1
      show 0 ≤ (1 - (c j + off h R d)) * (if j = i then 1 / 16 else 0) - if j = i then τ * lift R d else 0
      split_ifs
      · nlinarith [l.2]
      · simp
    · have := F.lo j
      show 0 ≤ (1 - (1 - c j)) * (if j = i then 1 / 4 else 0) - 0
      split_ifs <;> [linarith; simp]
    · have := F.ζ0; have := F.ζ1; show 0 ≤ (1 - (1 / 2 + way b * ζ)) * (1 / 4) - 0; cases b <;> simp only [way, if_true, Bool.false_eq_true, if_false] <;> linarith
  mass i := by
    have := sum_allβ i fun _ => 1
    simp only [mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at this
    refine Eq.trans (sum_congr rfl fun s _ => by ring) (this.trans (by norm_num))

variable {c : Fin N → ℝ} {h R ζ τ : ℝ} (F : FitsError N c h R ζ τ)

lemma fam_β (i s) : (famScore F).β i s = allβ N i s := by
  show gapX (ownX N c h R) ζ s * allβ N i s + ownE N R τ i s + ((1 - gapX (ownX N c h R) ζ s) * allβ N i s - ownE N R τ i s) = _; ring

lemma fam_err (i s) : (famScore F).err i s = ownE N R τ i s := by
  unfold Score.err; rw [fam_β]
  show gapX (ownX N c h R) ζ s * allβ N i s + ownE N R τ i s - gapX (ownX N c h R) ζ s * allβ N i s = _; ring

/-- All outcome rates are one half. -/
lemma fam_rate (i) : ∑ s, (famScore F).pos i s = 1 / 2 := by
  have a := sum_allβ i (gapX (ownX N c h R) ζ)
  have b := sum_ownE R τ i fun _ => 1
  show ∑ s, (gapX (ownX N c h R) ζ s * allβ N i s + ownE N R τ i s) = _
  rw [sum_add_distrib, sum_congr rfl fun s _ => mul_comm _ (allβ N i s), a]
  simp only [mul_one] at b
  rw [b, sum_four, sum_four]
  simp only [gapX, ownX, Sum.elim_inl, Sum.elim_inr, off, lift, way, Fintype.sum_bool, if_true, if_false, Bool.false_eq_true]
  ring

lemma fam_calErr (i) : (famScore F).calErr i ≤ 4 * τ := by
  have e : (famScore F).calErr i = ∑ s, |ownE N R τ i s| := sum_congr rfl fun s _ => by rw [← fam_err F]; rfl
  rw [e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ownE, Sum.elim_inl, Sum.elim_inr, abs_zero, sum_const_zero, add_zero]
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [if_true]
  calc _ ≤ ∑ _c : Bool × Bool, τ := sum_le_sum fun d _ => by
        rw [abs_mul, abs_of_nonneg F.τ0]; exact mul_le_of_le_one_right F.τ0 (lift_abs F.R1 d)
    _ = _ := by simp

/-- The effect of the error of group `i` at a place `y`. -/
lemma lift_fourWay (z : ℝ) : ∑ d, lift R d * signPower γ (z + off h R d) = fourWay γ h R z := by
  rw [sum_four]; simp only [lift, off, way, if_true, if_false, Bool.false_eq_true, fourWay]
  rw [show z + 1 * (R * h) = z + R * h by ring, show z + -1 * (R * h) = z - R * h by ring, show z + 1 * h = z + h by ring, show z + -1 * h = z - h by ring]
  ring

/-- The rough part of the gain. -/
lemma fam_rough {v : Fin N → ℝ} (hv : IsBlend v) : crossForm ((famScore F).lead γ) (mix (famScore F).err v) (mix (famScore F).β v) =
    τ * ∑ i, v i * (∑ j, v j * (1 / 16 * own γ h R (c i - c j) + 1 / 4 * fourWay γ h R (c i + c j - 1)) + 1 / 4 * (fourWay γ h R (c i - 1 / 2 - ζ) + fourWay γ h R (c i - 1 / 2 + ζ))) := by
  rw [crossForm_mix_left, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [crossForm_mix_right]
  have each : ∀ j, crossForm ((famScore F).lead γ) ((famScore F).err i) ((famScore F).β j) =
      τ * ((1 / 16 * own γ h R (c i - c j) + 1 / 4 * fourWay γ h R (c i + c j - 1)) + 1 / 4 * (fourWay γ h R (c i - 1 / 2 - ζ) + fourWay γ h R (c i - 1 / 2 + ζ))) := fun j => by
    have s1 : crossForm ((famScore F).lead γ) ((famScore F).err i) ((famScore F).β j) = ∑ t, allβ N j t * ∑ s, ownE N R τ i s * signPower γ (gapX (ownX N c h R) ζ s - gapX (ownX N c h R) ζ t) := by
      unfold crossForm; rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [fam_err, fam_β]; unfold Score.lead; show _ * _ * signPower γ (gapX (ownX N c h R) ζ s - gapX (ownX N c h R) ζ t) = _; ring
    have s2 : ∀ y : ℝ, ∑ s, ownE N R τ i s * signPower γ (gapX (ownX N c h R) ζ s - y) = τ * fourWay γ h R (c i - y) := fun y => by
      rw [sum_ownE R τ i fun s => signPower γ (gapX (ownX N c h R) ζ s - y), ← lift_fourWay]
      congr 1; exact sum_congr rfl fun d _ => by
        show _ * signPower γ (c i + off h R d - y) = _; rw [show c i + off h R d - y = c i - y + off h R d by ring]
    rw [s1]; simp only [s2]
    rw [sum_allβ j fun t => τ * fourWay γ h R (c i - gapX (ownX N c h R) ζ t), sum_four, Fintype.sum_bool]
    simp only [gapX, ownX, Sum.elim_inl, Sum.elim_inr, off, way, if_true, if_false, Bool.false_eq_true, own]
    rw [show c i - (c j + 1 * (R * h)) = c i - c j - R * h by ring, show c i - (c j + -1 * (R * h)) = c i - c j + R * h by ring, show c i - (c j + 1 * h) = c i - c j - h by ring, show c i - (c j + -1 * h) = c i - c j + h by ring,
      show c i - (1 - c j) = c i + c j - 1 by ring, show c i - (1 / 2 + 1 * ζ) = c i - 1 / 2 - ζ by ring, show c i - (1 / 2 + -1 * ζ) = c i - 1 / 2 + ζ by ring]
    ring
  simp only [each]
  have one : ∀ X : ℝ, ∑ j, v j * X = X := fun X => by rw [← sum_mul, hv.2, one_mul]
  rw [mul_left_comm τ (v i)]
  congr 1
  have gen : ∀ (f : Fin N → ℝ) (X : ℝ), ∑ j, v j * (τ * (f j + X)) = τ * (∑ j, v j * f j + X) := fun f X => by
    calc _ = ∑ j, (τ * (v j * f j) + v j * (τ * X)) := sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_add_distrib, one, ← mul_sum]; ring
  exact gen _ _

/-! ### Bounds -/

/-- The distance of two places in a list. -/
def apart (i j : ℕ) : ℕ := if j < i then i - j else j - i

lemma apart_comm (i j : ℕ) : apart i j = apart j i := by unfold apart; split_ifs <;> omega

/-- Effect of a group on the group `n` places further. -/
noncomputable def reachX (γ h R : ℝ) (n : ℕ) : ℝ := 8 * h * ((8 * (R * h) * n - 2 * (R * h)) ^ (γ - 1) - (8 * (R * h) * (n + 1 : ℕ) - 2 * (R * h)) ^ (γ - 1))

lemma reach_nonneg (h1 : γ < 1) (h0 : 0 < h) (R1 : 2 ≤ R) (n : ℕ) (hn : 1 ≤ n) : 0 ≤ reachX γ h R n := by
  have p : 0 < R * h := by positivity
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine mul_nonneg (by linarith) (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (by nlinarith) ?_ (by linarith)))
  push_cast; nlinarith

lemma reach_sum (g0 : 0 ≤ γ) (h1 : γ < 1) (h0 : 0 < h) (R1 : 2 ≤ R) (far : 64 * R ^ (γ - 1) ≤ 1) (M : ℕ) : ∑ n ∈ range M, reachX γ h R (n + 1) ≤ 1 / 8 * h ^ γ := by
  have p : 0 < R * h := by positivity
  let G : ℕ → ℝ := fun n => 8 * h * (8 * (R * h) * (n + 1 : ℕ) - 2 * (R * h)) ^ (γ - 1)
  have : ∀ n, reachX γ h R (n + 1) = G n - G (n + 1) := fun n => by simp only [reachX, G]; ring
  rw [sum_congr rfl fun n _ => this n, sum_range_sub']
  have a : 0 ≤ G M := mul_nonneg (by linarith) (Real.rpow_nonneg (by push_cast; nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]) _)
  have b : G 0 ≤ 8 * h * (R * h) ^ (γ - 1) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p ?_ (by linarith)) (by linarith)
    push_cast; linarith
  have e : 8 * h * (R * h) ^ (γ - 1) = 8 * R ^ (γ - 1) * h ^ γ := by
    rw [Real.mul_rpow (by linarith) h0.le, Real.rpow_sub_one h0.ne']; field_simp
  have g : 0 < h ^ γ := Real.rpow_pos_of_pos h0 _
  nlinarith

/-- Two different groups hardly see each other. -/
lemma own_reach (g0 : 0 ≤ γ) (h1 : γ < 1) (h0 : 0 < h) (R1 : 2 ≤ R) {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : |z| = 8 * (R * h) * n) : |own γ h R z| ≤ reachX γ h R n := by
  have p : 0 < R * h := by positivity
  have hp : h ≤ R * h := by nlinarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have each : ∀ u : ℝ, |u| ≤ R * h → |fourWay γ h R (z + u)| ≤ 2 * h * ((8 * (R * h) * n - 2 * (R * h)) ^ (γ - 1) - (8 * (R * h) * (n + 1 : ℕ) - 2 * (R * h)) ^ (γ - 1)) := fun u hu => by
    have a := abs_add_le z u
    have b := abs_sub_abs_le_abs_add z u
    refine fourWay_far g0 h1 h0 (by linarith) (by nlinarith) (by linarith) ?_
    push_cast; linarith
  have e1 := each (-h) (by rwa [abs_neg, abs_of_pos h0])
  have e2 := each h (by rwa [abs_of_pos h0])
  have e3 := each (-(R * h)) (by rw [abs_neg, abs_of_pos p])
  have e4 := each (R * h) (by rw [abs_of_pos p])
  unfold own reachX
  rw [show z - h = z + -h by ring, show z - R * h = z + -(R * h) by ring]
  have t1 := abs_add_le (fourWay γ h R (z + -h) + fourWay γ h R (z + h)) (fourWay γ h R (z + -(R * h)) + fourWay γ h R (z + R * h))
  have t2 := abs_add_le (fourWay γ h R (z + -h)) (fourWay γ h R (z + h))
  have t3 := abs_add_le (fourWay γ h R (z + -(R * h))) (fourWay γ h R (z + R * h))
  linarith

/-- The loss of `B` from its error. -/
noncomputable def fall (γ : ℝ) (c : Fin N → ℝ) (h R ζ : ℝ) (v : Fin N → ℝ) : ℝ :=
  -∑ i, v i * (∑ j, v j * (1 / 16 * own γ h R (c i - c j) + 1 / 4 * fourWay γ h R (c i + c j - 1)) + 1 / 4 * (fourWay γ h R (c i - 1 / 2 - ζ) + fourWay γ h R (c i - 1 / 2 + ζ)))

include F in
/-- **The loss is of the order `h ^ γ ∑ v_i²`.** -/
lemma fall_bounds (g0 : 0 ≤ γ) (h1 : γ < 1) (far : 64 * R ^ (γ - 1) ≤ 1) (grid : ∀ i, c i = 1 / 8 + 8 * (R * h) * (i:ℕ)) {v : Fin N → ℝ} (hv : IsBlend v) :
    3 / 4 * (1 / 16 * (2 ^ γ * h ^ γ)) * ∑ i, v i ^ 2 - 1536 * R * h ^ 2 ≤ fall γ c h R ζ v ∧ fall γ c h R ζ v ≤ 13 / 4 * (1 / 16 * (2 ^ γ * h ^ γ)) * ∑ i, v i ^ 2 + 1536 * R * h ^ 2 := by
  have p : 0 < R * h := mul_pos (by linarith [F.R1]) F.h0
  have g : 0 < h ^ γ := Real.rpow_pos_of_pos F.h0 _
  have two : (1:ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) g0
  have S0 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have self := own_self g0 h1 F.h0 F.R1 far
  -- far places
  let Z : Fin N → Fin N → ℝ := fun i j => 1 / 4 * fourWay γ h R (c i + c j - 1) + 1 / 4 * (fourWay γ h R (c i - 1 / 2 - ζ) + fourWay γ h R (c i - 1 / 2 + ζ))
  have ZB : ∀ i j, |Z i j| ≤ 1536 * R * h ^ 2 := fun i j => by
    have R1 : 1 ≤ R := by linarith [F.R1]
    have i1 := F.lo i; have i2 := F.hi i; have j1 := F.lo j; have j2 := F.hi j; have z0 := F.ζ0; have z1 := F.ζ1
    have q1 := fourWay_const g0 h1 F.h0 R1 F.small (z := c i + c j - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)
    have q2 := fourWay_const g0 h1 F.h0 R1 F.small (z := c i - 1 / 2 - ζ) (by rw [abs_of_nonpos (by linarith)]; linarith)
    have q3 := fourWay_const g0 h1 F.h0 R1 F.small (z := c i - 1 / 2 + ζ) (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [abs_le] at q1 q2 q3 ⊢
    constructor <;> simp only [Z] <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
  have one : ∀ X : ℝ, ∑ j, v j * X = X := fun X => by rw [← sum_mul, hv.2, one_mul]
  have split : fall γ c h R ζ v = -(1 / 16 * ∑ i, ∑ j, v i * v j * own γ h R (c i - c j)) - ∑ i, v i * ∑ j, v j * Z i j := by
    unfold fall
    rw [mul_sum, ← neg_add', ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have gen : ∀ (f k : Fin N → ℝ) (X : ℝ), v i * (∑ j, v j * (1 / 16 * f j + 1 / 4 * k j) + 1 / 4 * X) = 1 / 16 * ∑ j, v i * v j * f j + v i * ∑ j, v j * (1 / 4 * k j + 1 / 4 * X) := fun f k X => by
      have a : ∑ j, v j * (1 / 4 * k j + 1 / 4 * X) = ∑ j, v j * (1 / 4 * k j) + 1 / 4 * X := by simp only [mul_add (v _), sum_add_distrib, one]
      have b : ∑ j, v j * (1 / 16 * f j + 1 / 4 * k j) = 1 / 16 * ∑ j, v j * f j + ∑ j, v j * (1 / 4 * k j) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      have d : ∑ j, v i * v j * f j = v i * ∑ j, v j * f j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [a, b, d]; ring
    exact gen _ _ _
  have farB : |∑ i, v i * ∑ j, v j * Z i j| ≤ 1536 * R * h ^ 2 := by
    calc _ ≤ ∑ i, v i * (1536 * R * h ^ 2) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hv.1 i)]
          refine mul_le_mul_of_nonneg_left ?_ (hv.1 i)
          calc _ ≤ ∑ j, v j * (1536 * R * h ^ 2) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_nonneg (hv.1 j)]; exact mul_le_mul_of_nonneg_left (ZB i j) (hv.1 j))
            _ = _ := one _)
      _ = _ := one _
  -- other groups
  have near : |∑ i, ∑ j ∈ univ.erase i, v i * v j * own γ h R (c i - c j)| ≤ 1 / 4 * h ^ γ * ∑ i, v i ^ 2 := by
    let f : ℕ → ℝ := fun n => if n = 0 then 0 else reachX γ h R n
    have f0 : ∀ n, 0 ≤ f n := fun n => by
      simp only [f]; split_ifs with hn
      · exact le_rfl
      · exact reach_nonneg h1 F.h0 F.R1 n (by omega)
    have fs : ∀ M, ∑ n ∈ range M, f (n + 1) ≤ 1 / 8 * h ^ γ := fun M => by
      simp only [f, Nat.succ_ne_zero, if_false]; exact reach_sum g0 h1 F.h0 F.R1 far M
    have row : ∀ i : Fin N, ∑ j ∈ univ.erase i, f (apart i j) ≤ 1 / 4 * h ^ γ := fun i => by
      have := off_sum f f0 fs N i i.2
      have e : ∑ j ∈ univ.erase i, f (apart i j) = ∑ j ∈ (range N).erase i, f (if j < (i:ℕ) then i - j else j - i) := by
        refine sum_bij (fun j _ => (j:ℕ)) (fun j hj => mem_erase.2 ⟨fun h => (mem_erase.1 hj).1 (Fin.ext h), mem_range.2 j.2⟩) (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, mem_range.1 (mem_erase.1 hj).2⟩, mem_erase.2 ⟨fun h => (mem_erase.1 hj).1 (congrArg Fin.val h), mem_univ _⟩, rfl⟩) fun j _ => rfl
      rw [e]; linarith
    have each : ∀ i j, j ≠ i → |v i * v j * own γ h R (c i - c j)| ≤ (v i ^ 2 + v j ^ 2) / 2 * f (apart i j) := fun i j hj => by
      have hij : (j:ℕ) ≠ i := fun h => hj (Fin.ext h)
      have n1 : 1 ≤ apart i j := by unfold apart; split_ifs <;> omega
      have dist : |c i - c j| = 8 * (R * h) * (apart i j : ℕ) := by
        rw [grid, grid, show 1 / 8 + 8 * (R * h) * ((i:ℕ):ℝ) - (1 / 8 + 8 * (R * h) * ((j:ℕ):ℝ)) = 8 * (R * h) * (((i:ℕ):ℝ) - (j:ℕ)) by ring, abs_mul, abs_of_pos (by positivity : 0 < 8 * (R * h))]
        congr 1; unfold apart; split_ifs with hlt
        · rw [Nat.cast_sub hlt.le, abs_of_nonneg]
          have : ((j:ℕ):ℝ) ≤ (i:ℕ) := by exact_mod_cast hlt.le
          linarith
        · have le : (i:ℕ) ≤ j := by omega
          rw [Nat.cast_sub le, abs_of_nonpos]
          · ring
          have : ((i:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast le
          linarith
      have b := own_reach g0 h1 F.h0 F.R1 n1 dist
      have e : f (apart i j) = reachX γ h R (apart i j) := if_neg (by omega)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hv.1 i) (hv.1 j)), e]
      exact mul_le_mul (by nlinarith [sq_nonneg (v i - v j)]) b (abs_nonneg _) (by positivity)
    have swap : ∑ i, ∑ j ∈ univ.erase i, v j ^ 2 * f (apart i j) = ∑ i, ∑ j ∈ univ.erase i, v i ^ 2 * f (apart i j) := by
      rw [sum_comm' (s' := fun j => univ.erase j) (t' := univ) (fun i j => by simp only [mem_univ, mem_erase, true_and, and_true]; exact ne_comm)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [apart_comm]
    calc _ ≤ ∑ i, ∑ j ∈ univ.erase i, (v i ^ 2 + v j ^ 2) / 2 * f (apart i j) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => each i j (mem_erase.1 hj).1))
      _ = ∑ i, ∑ j ∈ univ.erase i, v i ^ 2 * f (apart i j) := by
          have : ∀ i j, (v i ^ 2 + v j ^ 2) / 2 * f (apart i j) = 1 / 2 * (v i ^ 2 * f (apart i j)) + 1 / 2 * (v j ^ 2 * f (apart i j)) := fun i j => by ring
          simp only [this, sum_add_distrib, ← mul_sum]
          simp only [mul_sum] at swap ⊢
          simp only [← mul_sum] at swap ⊢
          rw [swap]; ring
      _ ≤ ∑ i, v i ^ 2 * (1 / 4 * h ^ γ) := sum_le_sum fun i _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  have diag : ∑ i, ∑ j, v i * v j * own γ h R (c i - c j) = own γ h R 0 * ∑ i, v i ^ 2 + ∑ i, ∑ j ∈ univ.erase i, v i * v j * own γ h R (c i - c j) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase _ _ (mem_univ i), sub_self]; ring
  rw [abs_le] at near farB
  rw [split, diag]
  have s1 := mul_le_mul_of_nonneg_right self.1 S0
  have s2 := mul_le_mul_of_nonneg_right self.2 S0
  have t : h ^ γ * ∑ i, v i ^ 2 ≤ 2 ^ γ * h ^ γ * ∑ i, v i ^ 2 := by
    have := mul_le_mul_of_nonneg_right two (mul_nonneg g.le S0); linarith
  constructor
  · linarith [near.1, near.2, farB.1, farB.2]
  · linarith [near.1, near.2, farB.1, farB.2]

end scores

/-- **The difference of the gains**: the shared values help `B`, its error hurts. -/
lemma gain_second (g0 : 0 ≤ γ) (h1 : γ < 1) {N : ℕ} {c : Fin N → ℝ} {h R y τ X : ℝ} (FB : FitsError N c h R (y / 2) τ) (FA : FitsError N c h R 0 0) (yX : y ^ (1 + γ) = X) (v : Fin N → ℝ) (hv : IsBlend v) :
    X / 16 - τ * fall γ c h R (y / 2) v ≤ ((famScore FB).gain γ v - (famScore FA).gain γ v) / 4 ∧ ((famScore FB).gain γ v - (famScore FA).gain γ v) / 4 ≤ X / 16 + 2 * y ^ 2 - τ * fall γ c h R (y / 2) v := by
  let A := famScore FA
  let B := famScore FB
  have h0 := FA.h0
  have small := FA.small
  have chi := FA.hi
  show X / 16 - τ * fall γ c h R (y / 2) v ≤ (B.gain γ v - A.gain γ v) / 4 ∧ (B.gain γ v - A.gain γ v) / 4 ≤ X / 16 + 2 * y ^ 2 - τ * fall γ c h R (y / 2) v
  have rate : ∀ {ζ τ : ℝ} (F : FitsError N c h R ζ τ) {v : Fin N → ℝ}, IsBlend v → (famScore F).prev v = 1 / 2 := fun F v hv => by
    unfold Score.prev; simp only [fam_rate F]; rw [← sum_mul, hv.2, one_mul]
  have eB := B.gain_num g0 v hv.1
  have eA := A.gain_num g0 v hv.1
  have rB : crossForm (B.lead γ) (mix B.err v) (mix B.β v) = -(τ * fall γ c h R (y / 2) v) := by rw [fam_rough FB hv]; unfold fall; ring
  have rA : crossForm (A.lead γ) (mix A.err v) (mix A.β v) = 0 := by rw [fam_rough FA hv]; ring
  let f : Own N → ℝ := mix (ownβ N) v
  have mm : ∀ {ζ τ : ℝ} (F : FitsError N c h R ζ τ), mix (famScore F).β v = Sum.elim f fun _ => 1 / 4 := fun F => by
    funext s; unfold mix; simp only [fam_β]
    rcases s with s | s
    · rfl
    · show ∑ g, v g * (1 / 4) = 1 / 4
      rw [← sum_mul, hv.2, one_mul]
  have f0 : ∀ s, 0 ≤ f s := fun s => sum_nonneg fun i _ => mul_nonneg (hv.1 i) (by
    rcases s with s | s
    · show 0 ≤ if s.1 = i then (1:ℝ) / 16 else 0; split_ifs <;> norm_num
    · show 0 ≤ if s = i then (1:ℝ) / 4 else 0; split_ifs <;> norm_num)
  have f1 : ∑ s, f s = 1 / 2 := by
    have a : ∀ i, ∑ s, ownβ N i s = 1 / 2 := fun i => by
      have := sum_ownβ i fun _ => 1
      simp only [mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at this
      rw [this]; norm_num
    simp only [f, mix]; rw [sum_comm]; simp only [← mul_sum, a]; rw [← sum_mul, hv.2, one_mul]
  have away : ∀ s, 3 / 32 ≤ |1 / 2 - ownX N c h R s| := fun s => by
    rcases s with ⟨j, d⟩ | j
    · have := abs_le.1 (off_abs h0 FA.R1 d); have := chi j
      show 3 / 32 ≤ |1 / 2 - (c j + off h R d)|
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := chi j
      show 3 / 32 ≤ |1 / 2 - (1 - c j)|
      rw [abs_of_nonpos (by linarith)]; linarith
  have G := gapX_gain g0 h1 FB.ζ0 FB.ζ1 (ownX N c h R) away f f0 f1
  simp only [] at G
  have fB : crossForm (B.far γ) (mix B.β v) (mix B.β v) = crossForm (fun s t => |gapX (ownX N c h R) (y / 2) s - gapX (ownX N c h R) (y / 2) t| ^ (1 + γ)) (Sum.elim f fun _ => 1 / 4) (Sum.elim f fun _ => 1 / 4) := by rw [mm FB]; rfl
  have fA : crossForm (A.far γ) (mix A.β v) (mix A.β v) = crossForm (fun s t => |gapX (ownX N c h R) 0 s - gapX (ownX N c h R) 0 t| ^ (1 + γ)) (Sum.elim f fun _ => 1 / 4) (Sum.elim f fun _ => 1 / 4) := by rw [mm FA]; rfl
  rw [show 2 * (y / 2) = y by ring, yX] at G
  have gB : B.gain γ v / 4 = crossForm (B.far γ) (mix B.β v) (mix B.β v) / 2 + crossForm (B.lead γ) (mix B.err v) (mix B.β v) := by
    rw [← eB]; unfold Score.gain; rw [show B.prev v = 1 / 2 from rate FB hv]; ring
  have gA : A.gain γ v / 4 = crossForm (A.far γ) (mix A.β v) (mix A.β v) / 2 + crossForm (A.lead γ) (mix A.err v) (mix A.β v) := by
    rw [← eA]; unfold Score.gain; rw [show A.prev v = 1 / 2 from rate FA hv]; ring
  rw [sub_div, gB, gA, rB, rA, fB, fA]
  constructor
  · linarith [G.1]
  · linarith [G.2]

/-! ### The reversal at outcome rate one half -/

set_option maxHeartbeats 1000000 in
/-- **One half.** For `0 ≤ γ < 1` there is `c > 0` such that for all large `k` and every `ε` in `(0, 1]` two scores with outcome rate `1 / 2` and calibration error at most `ε` have a hidden win of `c ε k ^ (-(1 + γ))`. -/
lemma error_half (g0 : 0 ≤ γ) (h1 : γ < 1) : ∃ c, 0 < c ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (A B : Score ι S), (∀ g, ∑ s, A.pos g s = 1 / 2 ∧ ∑ s, B.pos g s = 1 / 2) ∧ (∀ g, A.calErr g ≤ ε ∧ B.calErr g ≤ ε) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → B.gain γ v ≤ A.gain γ v) ∧ ∃ w, IsBlend w ∧ c * ε * (k:ℝ) ^ (-(1 + γ)) ≤ B.gain γ w - A.gain γ w := by
  have δ0 : 0 < 1 - γ := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 64 ^ (1 / (1 - γ)) := ⟨_, rfl⟩
  have R64 : 64 ≤ R := by
    rw [hR]; calc (64:ℝ) = 64 ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [le_div_iff₀ δ0]; linarith)
  have R0 : 0 < R := by linarith
  have far : 64 * R ^ (γ - 1) ≤ 1 := by
    have : R ^ (γ - 1) = 1 / 64 := by
      rw [hR, ← Real.rpow_mul (by norm_num), show 1 / (1 - γ) * (γ - 1) = -1 by field_simp; ring, Real.rpow_neg_one]; norm_num
    rw [this]; norm_num
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max 1 ((384:ℝ) ^ (2 / (1 - γ))))
  have k01 : (1:ℝ) ≤ k₀ := (le_max_left _ _).trans hk₀
  refine ⟨1 / (8192 * (512 * R) ^ γ), by positivity, k₀, by exact_mod_cast k01, fun k hk ε ε0 ε1 => ?_⟩
  have kk : (k₀:ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := k01.trans kk
  have k0 : (0:ℝ) < k := by linarith
  -- small powers
  have tiny : ∀ x : ℝ, 0 < x → x ≤ 1 / k → 384 * x ^ ((1 - γ) / 2) ≤ 1 := fun x x0 hx => by
    have a : (384:ℝ) ≤ (k:ℝ) ^ ((1 - γ) / 2) := by
      calc (384:ℝ) = (384 ^ (2 / (1 - γ))) ^ ((1 - γ) / 2) := by
            rw [← Real.rpow_mul (by norm_num), show 2 / (1 - γ) * ((1 - γ) / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans (hk₀.trans kk)) (by linarith)
    have b : x ^ ((1 - γ) / 2) ≤ ((k:ℝ) ^ ((1 - γ) / 2))⁻¹ := by
      rw [← Real.inv_rpow k0.le]; exact Real.rpow_le_rpow x0.le (by rwa [← one_div]) (by linarith)
    have p : 0 < (k:ℝ) ^ ((1 - γ) / 2) := by positivity
    calc _ ≤ (k:ℝ) ^ ((1 - γ) / 2) * ((k:ℝ) ^ ((1 - γ) / 2))⁻¹ := mul_le_mul a b (Real.rpow_nonneg x0.le _) p.le
      _ = 1 := mul_inv_cancel₀ p.ne'
  have weaker : ∀ {x p : ℝ}, 0 < x → x ≤ 1 → (1 - γ) / 2 ≤ p → x ^ p ≤ x ^ ((1 - γ) / 2) := fun x0 x1 hp => Real.rpow_le_rpow_of_exponent_ge x0 x1 hp
  have ik : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one k0]; exact k1
  -- the numbers
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / (512 * R * k) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have hk' : R * h * k = 1 / 512 := by rw [hh]; field_simp
  have hle : h ≤ 1 / k := by
    rw [hh]; refine one_div_le_one_div_of_le k0 ?_
    nlinarith
  have small : R * h ≤ 1 / 512 := by
    have : R * h * 1 ≤ R * h * k := mul_le_mul_of_nonneg_left k1 (by positivity)
    linarith
  have hg : 0 < h ^ γ := Real.rpow_pos_of_pos h0 _
  have two : (1:ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) g0
  have two' : (2:ℝ) ^ γ ≤ 2 := by calc (2:ℝ) ^ γ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
                                    _ = 2 := Real.rpow_one _
  have hg1 : h ^ γ ≤ 1 := Real.rpow_le_one h0.le (hle.trans ik) g0
  have hs : 384 * h ≤ h ^ γ := by
    have a : 384 * h ^ (1 - γ) ≤ 1 := by
      have := weaker h0 (hle.trans ik) (show (1 - γ) / 2 ≤ 1 - γ by linarith); linarith [tiny h h0 hle]
    have b : h ^ (1 - γ) * h ^ γ = h := by rw [← Real.rpow_add h0]; simp
    calc 384 * h = 384 * h ^ (1 - γ) * h ^ γ := by rw [mul_assoc, b]
      _ ≤ 1 * h ^ γ := mul_le_mul_of_nonneg_right a hg.le
      _ = _ := one_mul _
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 1 / 16 * (2 ^ γ * h ^ γ) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have μ1 : μ ≤ 1 / 8 := by rw [hμ]; nlinarith
  have μh : h ^ γ ≤ 16 * μ := by rw [hμ]; nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ε / 256 := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 1 / 256 := by rw [hτ]; linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 8 * τ * μ / k := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have Xk : X ≤ 1 / k := by
    rw [hX]; refine div_le_div_of_nonneg_right ?_ k0.le
    nlinarith [mul_le_mul τ1 μ1 μ0.le (by norm_num)]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = X ^ (1 / (1 + γ)) := ⟨_, rfl⟩
  have g1 : 0 < 1 + γ := by linarith
  have y0 : 0 < y := by rw [hy]; positivity
  have yX : y ^ (1 + γ) = X := by rw [hy, ← Real.rpow_mul X0.le, one_div_mul_cancel g1.ne', Real.rpow_one]
  have ys : 384 * y ^ (1 - γ) ≤ 1 := by
    have : y ^ (1 - γ) = X ^ ((1 - γ) / (1 + γ)) := by rw [hy, ← Real.rpow_mul X0.le]; congr 1; ring
    rw [this]
    have := weaker X0 (Xk.trans ik) (show (1 - γ) / 2 ≤ (1 - γ) / (1 + γ) from div_le_div_of_nonneg_left δ0.le g1 (by linarith))
    linarith [tiny X X0 Xk]
  have y1 : y ≤ 1 := by rw [hy]; exact Real.rpow_le_one X0.le (Xk.trans ik) (by positivity)
  have yy : 384 * y ≤ 1 := by
    have : y ≤ y ^ (1 - γ) := by
      calc y = y ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge y0 y1 (by linarith)
    linarith
  have y2 : 384 * y ^ 2 ≤ X := by
    have e : y ^ (1 - γ) * y ^ (1 + γ) = y ^ 2 := by rw [← Real.rpow_add y0, show 1 - γ + (1 + γ) = ((2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
    calc 384 * y ^ 2 = 384 * y ^ (1 - γ) * y ^ (1 + γ) := by rw [mul_assoc, e]
      _ ≤ 1 * X := by rw [yX]; exact mul_le_mul_of_nonneg_right ys X0.le
      _ = X := one_mul _
  have F1 : 1536 * R * h ^ 2 ≤ μ / (8 * k) := by
    rw [le_div_iff₀ (by positivity)]
    calc 1536 * R * h ^ 2 * (8 * k) = 12288 * h * (R * h * k) := by ring
      _ = 24 * h := by rw [hk']; ring
      _ ≤ μ := by linarith
  -- the family
  have kn : 1 ≤ k := by exact_mod_cast k1
  obtain ⟨N, hN⟩ : ∃ N, N = 16 * k := ⟨_, rfl⟩
  have N0 : 0 < N := by omega
  have Nr : (N:ℝ) = 16 * k := by rw [hN]; push_cast; ring
  let c : Fin N → ℝ := fun i => 1 / 8 + 8 * (R * h) * (i:ℕ)
  have clo : ∀ i, 1 / 8 ≤ c i := fun i => le_add_of_nonneg_right (by positivity)
  have chi : ∀ i, c i ≤ 3 / 8 := fun i => by
    have : ((i:ℕ):ℝ) ≤ 16 * k := by rw [← Nr]; exact_mod_cast i.2.le
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * (R * h))
    have e : 8 * (R * h) * (16 * k) = 1 / 4 := by rw [show 8 * (R * h) * (16 * (k:ℝ)) = 128 * (R * h * k) by ring, hk']; norm_num
    simp only [c]; linarith
  have FB : FitsError N c h R (y / 2) τ := ⟨h0, by linarith, by linarith, clo, chi, by linarith, by linarith, τ0.le, τ1⟩
  have FA : FitsError N c h R 0 0 := ⟨h0, by linarith, by linarith, clo, chi, le_rfl, by norm_num, le_rfl, by norm_num⟩
  let A := famScore FA
  let B := famScore FB
  have diff : ∀ v, IsBlend v → X / 16 - τ * fall γ c h R (y / 2) v ≤ (B.gain γ v - A.gain γ v) / 4 ∧ (B.gain γ v - A.gain γ v) / 4 ≤ X / 16 + 2 * y ^ 2 - τ * fall γ c h R (y / 2) v := fun v hv => gain_second g0 h1 FB FA yX v hv
  have bounds := fun v hv => fall_bounds FB (v := v) g0 h1 far (fun i => rfl) hv
  rw [← hμ] at bounds
  have Xe : X / 16 = τ * (μ / (2 * k)) := by rw [hX]; field_simp; norm_num
  have y3 : 2 * y ^ 2 ≤ τ * (μ / (16 * k)) := by
    have : τ * (μ / (16 * k)) = X / 128 := by rw [hX]; field_simp; norm_num
    rw [this]; linarith
  refine ⟨Fin N, Own N ⊕ Bool, inferInstance, inferInstance, A, B, fun g => ⟨fam_rate FA g, fam_rate FB g⟩, fun g => ⟨?_, ?_⟩, fun v hv hs => ?_, fun _ => 1 / (N:ℝ), ?_, ?_⟩
  · exact (fam_calErr FA g).trans (by linarith)
  · exact (fam_calErr FB g).trans (by rw [hτ]; linarith)
  · have d := (diff v hv).2
    have b := (bounds v hv).1
    have cs : 1 / (k:ℝ) ≤ ∑ i, v i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := supp v) (f := v)
      have e1 : ∑ i ∈ supp v, v i = 1 := by rw [← hv.2]; exact sum_subset (subset_univ _) fun i _ hi => by simpa [supp] using hi
      have e2 : ∑ i ∈ supp v, v i ^ 2 ≤ ∑ i, v i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      rw [e1, one_pow] at this
      have s0 : 0 ≤ ∑ i ∈ supp v, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have hs' : ((supp v).card:ℝ) ≤ k := by exact_mod_cast hs
      rw [div_le_iff₀ k0]
      nlinarith [mul_le_mul_of_nonneg_right hs' s0]
    have cs' := mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 3 / 4 * μ)
    have low : 5 / 8 * (μ / k) ≤ fall γ c h R (y / 2) v := by
      have e1 : 3 / 4 * μ * (1 / (k:ℝ)) = 3 / 4 * (μ / k) := by ring
      have e2 : μ / (8 * (k:ℝ)) = 1 / 8 * (μ / k) := by field_simp
      rw [e1] at cs'; rw [e2] at F1; linarith
    have low' : 5 / 8 * (τ * (μ / k)) ≤ τ * fall γ c h R (y / 2) v := le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left low τ0.le)
    have e3 : τ * (μ / (2 * k)) + τ * (μ / (16 * k)) = 9 / 16 * (τ * (μ / k)) := by field_simp; norm_num
    have : 0 ≤ τ * (μ / k) := by positivity
    have : (B.gain γ v - A.gain γ v) / 4 ≤ 0 := by rw [Xe] at d; linarith
    linarith
  · exact ⟨fun _ => by positivity, by simp [N0.ne']⟩
  · have hw : IsBlend fun _ : Fin N => 1 / (N:ℝ) := ⟨fun _ => by positivity, by simp [N0.ne']⟩
    have d := (diff _ hw).1
    have b := (bounds _ hw).2
    have sqs : ∑ _i : Fin N, (1 / (N:ℝ)) ^ 2 = 1 / (16 * (k:ℝ)) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nr]; field_simp
    rw [sqs] at b
    have up : fall γ c h R (y / 2) (fun _ => 1 / (N:ℝ)) ≤ 21 / 64 * (μ / k) := by
      have e1 : 13 / 4 * μ * (1 / (16 * (k:ℝ))) = 13 / 64 * (μ / k) := by field_simp; norm_num
      have e2 : μ / (8 * (k:ℝ)) = 1 / 8 * (μ / k) := by field_simp
      rw [e1] at b; rw [e2] at F1; linarith
    have up' : τ * fall γ c h R (y / 2) (fun _ => 1 / (N:ℝ)) ≤ 21 / 64 * (τ * (μ / k)) := (mul_le_mul_of_nonneg_left up τ0.le).trans (le_of_eq (by ring))
    have e3 : τ * (μ / (2 * k)) = 1 / 2 * (τ * (μ / k)) := by field_simp
    have win : 1 / 8 * (τ * (μ / k)) ≤ (B.gain γ (fun _ => 1 / (N:ℝ)) - A.gain γ fun _ => 1 / (N:ℝ)) / 4 := by
      have : 0 ≤ τ * (μ / k) := by positivity
      rw [Xe, e3] at d; linarith
    refine le_trans ?_ (by linarith : 1 / 2 * (τ * (μ / k)) ≤ B.gain γ (fun _ => 1 / (N:ℝ)) - A.gain γ fun _ => 1 / (N:ℝ))
    have kp : (k:ℝ) ^ (-(1 + γ)) = 1 / (k * (k:ℝ) ^ γ) := by rw [Real.rpow_neg k0.le, Real.rpow_add k0, Real.rpow_one, one_div]
    have hp : h ^ γ = 1 / ((512 * R) ^ γ * (k:ℝ) ^ γ) := by rw [hh, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, Real.mul_rpow (by positivity) k0.le]
    have kγ : 0 < (k:ℝ) ^ γ := by positivity
    have Rγ : 0 < (512 * R) ^ γ := by positivity
    have e : 1 / (8192 * (512 * R) ^ γ) * ε * (k:ℝ) ^ (-(1 + γ)) = 1 / 2 * (τ * (1 / 16 * h ^ γ / k)) := by
      rw [kp, hp, hτ]; field_simp; norm_num
    rw [e]
    have : 1 / 16 * h ^ γ ≤ μ := by linarith
    gcongr

end BlendAudit
