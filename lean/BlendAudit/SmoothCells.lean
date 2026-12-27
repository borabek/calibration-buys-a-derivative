import BlendAudit.SmoothBlocks

/-!
# Few groups for a smooth family

The groups form finitely many curves. In every curve the law is a sum of steps, with smooth heights and places. A blend with a density is replaced by a blend of few groups: each curve is cut into
blocks, and each block into cells. The number of cells in a block fits the size of the error there.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace BlendAudit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth family of groups with a weight. The groups are the pairs `(i, t)` with `0 ≤ t ≤ 1`. In the group `(i, t)` the law has a step of height `q i j t` at `x i j t` for every `j`, and a smooth part. -/
structure SmoothFamily (P L : Type*) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  w : P → ℝ → ℝ
  q : P → L → ℝ → ℝ
  x : P → L → ℝ → ℝ
  dx : P → L → ℝ → ℝ
  G : P → ℝ → E
  Q : ℝ
  w0 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w i t
  w1 : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, w i t ≤ Q
  wlip : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |w i s - w i t| ≤ Q * |s - t|
  q0 : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ q i j t
  q1 : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, q i j t ≤ 1
  qlip : ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |q i j s - q i j t| ≤ Q * |s - t|
  mem : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, x i j t ∈ Icc (0:ℝ) 1
  mono : ∀ i j, MonotoneOn (x i j) (Icc 0 1) ∨ AntitoneOn (x i j) (Icc 0 1)
  der : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (x i j) (dx i j t) (Icc 0 1) t
  dcont : ∀ i j, ContinuousOn (dx i j) (Icc 0 1)
  dbd : ∀ i j, ∀ t ∈ Icc (0:ℝ) 1, |dx i j t| ≤ Q
  Glip : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖G i s - G i t‖ ≤ Q * |s - t|
  meet : ∀ i j j', j ≠ j' → volume {t | t ∈ Icc (0:ℝ) 1 ∧ x i j t = x i j' t} = 0

/-! ### Staying in a block -/

/-- The nearest point of a block. -/
noncomputable def blockClip (a b t : ℝ) : ℝ := max a (min b t)

lemma clip_mem {a b : ℝ} (ab : a ≤ b) (t : ℝ) : blockClip a b t ∈ Icc a b := ⟨le_max_left _ _, max_le ab (min_le_left _ _)⟩
lemma clip_self {a b t : ℝ} (h : t ∈ Icc a b) : blockClip a b t = t := by rw [blockClip, min_eq_right h.2, max_eq_right h.1]
lemma clip_mono (a b : ℝ) : Monotone (blockClip a b) := fun s t h => max_le_max le_rfl (min_le_min le_rfl h)
lemma clip_lip (a b s t : ℝ) : |blockClip a b s - blockClip a b t| ≤ |s - t| := by
  have h1 := abs_max_sub_max_le_max a (min b s) a (min b t)
  have h2 := abs_min_sub_min_le_max b s b t
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min b s - min b t))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (s - t))] at h2
  exact h1.trans h2
lemma clip_cont (a b : ℝ) : Continuous (blockClip a b) := by unfold blockClip; fun_prop

variable {P L : Type*} [Fintype L]

namespace SmoothFamily

variable (f : SmoothFamily P L E)

lemma Q0 (i : P) : 0 ≤ f.Q := (f.w0 i 0 (by simp)).trans (f.w1 i 0 (by simp))

/-- The law of a group. -/
noncomputable def law (e : ℝ → E) (g : P × ℝ) : E := lawCurve e (f.q g.1) (f.x g.1) (f.G g.1) g.2

/-- The curve on a block. -/
lemma curve {e : ℝ → E} (he : Steps e) (eb : ∀ a ∈ Icc (0:ℝ) 1, ‖e a‖ ≤ 1) (i : P) {a b : ℝ} (ab : a ≤ b) (a0 : 0 ≤ a) (b1 : b ≤ 1) {X : L → ℝ} (hX : ∀ j, ∀ t ∈ Icc a b, |f.dx i j t| ≤ X j) :
    IsCurve e (fun j t => f.q i j (blockClip a b t)) (fun j t => f.x i j (blockClip a b t)) (fun t => f.G i (blockClip a b t)) X f.Q := by
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a0 b1
  have m : ∀ t, blockClip a b t ∈ Icc (0:ℝ) 1 := fun t => sub (clip_mem ab t)
  have q0 := f.Q0 i
  refine ⟨he, eb, fun j => ?_, fun j t => f.mem i j _ (m t), fun j s t => ?_, fun j t => f.q0 i j _ (m t), fun j t => f.q1 i j _ (m t), fun j s t => ?_, fun s t => ?_⟩
  · rcases f.mono i j with h | h
    · exact .inl fun s t st => h (m s) (m t) (clip_mono a b st)
    · exact .inr fun s t st => h (m s) (m t) (clip_mono a b st)
  · have X0 : 0 ≤ X j := (abs_nonneg _).trans (hX j a ⟨le_rfl, ab⟩)
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f.x i j) (f' := f.dx i j) (C := X j) (fun t ht => (f.der i j t (sub ht)).mono sub) (fun t ht => hX j t ht) (clip_mem ab t) (clip_mem ab s)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (clip_lip a b s t) X0)
  · exact (f.qlip i j _ (m s) _ (m t)).trans (mul_le_mul_of_nonneg_left (clip_lip a b s t) q0)
  · exact (f.Glip i _ (m s) _ (m t)).trans (mul_le_mul_of_nonneg_left (clip_lip a b s t) q0)

end SmoothFamily

/-! ### Finitely many representatives -/

/-- The places of the midpoints. -/
noncomputable def midSet (a l θ : ℝ) (n : ℕ) : Finset ℝ := (Finset.Icc (-1 : ℤ) n).image fun m : ℤ => a + l * ((m : ℝ) + θ + 1 / 2)

lemma midSet_card (a l θ : ℝ) (n : ℕ) : (midSet a l θ n).card ≤ n + 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]; omega

lemma mids_mem {a l θ : ℝ} (l0 : 0 < l) (hθ : θ ∈ Icc (0:ℝ) 1) {n : ℕ} {t : ℝ} (ht : t ∈ Icc a (a + n * l)) : mids a l θ t ∈ midSet a l θ n := by
  refine Finset.mem_image.2 ⟨⌊(t - a) / l - θ⌋, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
  · rw [Int.le_floor]; push_cast
    have : 0 ≤ (t - a) / l := div_nonneg (by linarith [ht.1]) l0.le
    linarith [hθ.2]
  · have : (t - a) / l ≤ n := by rw [div_le_iff₀ l0]; linarith [ht.2]
    exact_mod_cast (Int.floor_le _).trans (by linarith [hθ.1] : (t - a) / l - θ ≤ n)

/-- An integral over finitely many values is a finite sum. -/
lemma finite_values {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {r : ℝ → ℝ} (mr : Measurable r) {C : Finset ℝ} {a b : ℝ} (ab : a ≤ b) (hr : ∀ t ∈ Ioc a b, r t ∈ C) {w : ℝ → ℝ} (iw : IntegrableOn w (Ioc a b)) (g : ℝ → F) :
    ∫ t in a..b, w t • g (r t) = ∑ y ∈ C, (∫ t in Ioc a b ∩ r ⁻¹' {y}, w t) • g y := by
  have ms : ∀ y, MeasurableSet (r ⁻¹' {y}) := fun y => mr (measurableSet_singleton y)
  rw [intervalIntegral.integral_of_le ab]
  have e : ∫ t in Ioc a b, w t • g (r t) = ∫ t in Ioc a b, ∑ y ∈ C, (r ⁻¹' {y}).indicator (fun t => w t • g y) t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [Finset.sum_eq_single (r t) (fun y _ ne => indicator_of_notMem (fun h => ne (by simpa using h.symm)) _) (fun h => absurd (hr t ht) h), indicator_of_mem (by simp)]
  rw [e, integral_finsetSum _ fun y _ => ((iw.smul_const (g y)).indicator (ms y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MeasureTheory.integral_indicator (ms y), Measure.restrict_restrict (ms y), inter_comm, integral_smul_const]

/-! ### All blocks -/

/-- The left end of a block. -/
noncomputable def left (N : ℕ) (m : Fin N) : ℝ := (m : ℕ) / N

omit [Fintype L] in
/-- A sum over groups, sorted by blocks. -/
lemma sum_groups {B F : Type*} [Fintype B] [DecidableEq P] [NormedAddCommGroup F] [NormedSpace ℝ F] (p : B → P) (C : B → Finset ℝ) (v : B → ℝ → ℝ) (g : P × ℝ → F) [∀ (β : B) (h : P × ℝ), Decidable (p β = h.1 ∧ h.2 ∈ C β)] :
    ∑ h ∈ Finset.univ.biUnion (fun β => (C β).image fun y => (p β, y)), (∑ β, if p β = h.1 ∧ h.2 ∈ C β then v β h.2 else 0) • g h = ∑ β, ∑ y ∈ C β, v β y • g (p β, y) := by
  classical
  simp only [Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have im : (C β).image (fun y => (p β, y)) ⊆ Finset.univ.biUnion (fun β => (C β).image fun y => (p β, y)) := Finset.subset_biUnion_of_mem (fun β => (C β).image fun y => (p β, y)) (Finset.mem_univ β)
  rw [← Finset.sum_subset im, Finset.sum_image fun y _ y' _ h => (Prod.ext_iff.1 h).2]
  · exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_left ⟨rfl, hy⟩]
  · intro h _ hn
    rw [ite_eq_right, zero_smul]
    rintro ⟨h1, h2⟩; exact hn (Finset.mem_image.2 ⟨h.2, h2, Prod.ext h1 rfl⟩)

omit [Fintype L] in
lemma cut_blocks {F : Type*} [Fintype P] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} (N0 : 0 < N) (g : P → ℝ → F) (cg : ∀ i, ContinuousOn (g i) (Icc 0 1)) :
    ∑ i, ∫ t in (0:ℝ)..1, g i t = ∑ β : P × Fin N, ∫ t in (left N β.2)..(left N β.2 + 1 / N), g β.1 t := by
  have nn : (0:ℝ) < N := by exact_mod_cast N0
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g i) (a := fun m : ℕ => (m:ℝ) / N) (n := N) fun m hm => by
    refine ((cg i).mono ?_).intervalIntegrable
    rw [uIcc_of_le (by gcongr; simp)]
    refine Icc_subset_Icc (by positivity) ?_
    rw [div_le_one nn]; exact_mod_cast hm
  simp only [Nat.cast_zero, zero_div, div_self nn.ne'] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range fun m : ℕ => ∫ t in ((m:ℝ) / N)..(((m + 1 : ℕ) : ℝ) / N), g i t]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [left]; congr 1; push_cast; ring

section blocks
variable [Fintype P] [CompleteSpace E] (f : SmoothFamily P L E) {e : ℝ → E} {N : ℕ}

lemma left_mem (N0 : 0 < N) (m : Fin N) : 0 ≤ left N m ∧ left N m + 1 / N ≤ 1 := by
  have : (0:ℝ) < N := by exact_mod_cast N0
  refine ⟨by unfold left; positivity, ?_⟩
  have : ((m : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast m.2
  rw [left, ← add_div, div_le_one (by assumption)]; exact this

/-- The mean of the family. -/
noncomputable def SmoothFamily.mean (e : ℝ → E) : E := ∑ i, ∫ t in (0:ℝ)..1, f.w i t • f.law e (i, t)

/-- The two constants of the blocks. -/
noncomputable def SmoothFamily.S₁ : ℝ := (Fintype.card L + 1) * f.Q
noncomputable def SmoothFamily.S₂ : ℝ := Fintype.card L * √f.Q + (Fintype.card L + 1) * f.Q

set_option maxHeartbeats 1000000 in
/-- **The blocks together.** The number `φ β` is a bound for the size of the error in the block `β`, and `Φ` is its mean. -/
theorem fixed_blocks (he : Steps e) (eb : ∀ a ∈ Icc (0:ℝ) 1, ‖e a‖ ≤ 1) (N0 : 0 < N) {X qb : P × Fin N → L → ℝ} {φ : P × Fin N → ℝ} {η η' Φ : ℝ} (η0 : 0 < η) (η0' : 0 < η') (hφη : ∀ β, η ≤ φ β)
    (XQ : ∀ β j, X β j ≤ f.Q) (hX : ∀ β j, ∀ t ∈ Icc (left N β.2) (left N β.2 + 1 / N), |f.dx β.1 j t| ≤ X β j) (hq : ∀ β j, ∀ t ∈ Icc (left N β.2) (left N β.2 + 1 / N), f.q β.1 j t ≤ qb β j)
    (hφ : ∀ β, f.w β.1 (left N β.2) ^ 2 * ∑ j, qb β j ^ 2 * X β j ≤ φ β ^ 3) (hΦ : Φ = ∑ β, 1 / N * φ β) (bad : Finset (P × Fin N))
    (good : ∀ β ∉ bad, ∀ i j, i ≠ j → (∀ s ∈ Icc (left N β.2) (left N β.2 + 1 / N), ∀ t ∈ Icc (left N β.2) (left N β.2 + 1 / N), f.x β.1 i s ≤ f.x β.1 j t) ∨
      ∀ s ∈ Icc (left N β.2) (left N β.2 + 1 / N), ∀ t ∈ Icc (left N β.2) (left N β.2 + 1 / N), f.x β.1 j s ≤ f.x β.1 i t) :
    ∃ V : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ (C : Finset (P × ℝ)) (v : P × ℝ → ℝ), C.card ≤ m + 3 * Fintype.card (P × Fin N) ∧ (∀ g ∈ C, g.2 ∈ Icc (0:ℝ) 1) ∧ (∀ g, 0 ≤ v g) ∧ ∑ g ∈ C, v g = ∑ i, ∫ t in (0:ℝ)..1, f.w i t ∧
      (m:ℝ) ^ 2 * ‖∑ g ∈ C, v g • f.law e g - f.mean e‖ ^ 2 ≤
        (1 + η') * ((1 + η') * (Φ ^ 3 / 12) + (1 + η') * (Fintype.card L * (Φ ^ 2 / 12 * ∑ β ∈ bad, 1 / N * φ β)) + (1 + 1 / η') * (f.Q * f.S₁ * (Φ / η)) ^ 2 * Fintype.card P * (1 / N) + V / √m) +
        (1 + 1 / η') * (Fintype.card P * f.Q * f.S₂ * (Φ / η)) ^ 2 * (1 / N) := by
  classical
  have nn : (0:ℝ) < N := by exact_mod_cast N0
  set δ : ℝ := 1 / N with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := by rw [hδ, div_le_one nn]; exact_mod_cast N0
  have φ0 : ∀ β, 0 < φ β := fun β => η0.trans_le (hφη β)
  by_cases hP : Nonempty P
  swap
  · rw [not_nonempty_iff] at hP
    refine ⟨0, fun m hm => ⟨∅, 0, by simp, by simp, by simp, by simp, ?_⟩⟩
    simp only [SmoothFamily.mean, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_zero]
    have : bad = ∅ := Finset.eq_empty_of_isEmpty bad
    have P0 : 0 ≤ Φ := by rw [hΦ]; simp
    simp [this]; positivity
  obtain ⟨i₁⟩ := hP
  have Q0 := f.Q0 i₁
  have ne : Nonempty (P × Fin N) := ⟨(i₁, ⟨0, N0⟩)⟩
  have Φ0 : 0 < Φ := by rw [hΦ]; exact Finset.sum_pos (fun β _ => by have := φ0 β; positivity) Finset.univ_nonempty
  have S10 : 0 ≤ f.S₁ := by unfold SmoothFamily.S₁; positivity
  have S20 : 0 ≤ f.S₂ := by unfold SmoothFamily.S₂; positivity
  obtain ⟨cP, hcP⟩ : ∃ c : ℝ, c = (Fintype.card P : ℝ) := ⟨_, rfl⟩
  rw [← hcP]
  have cB : (Fintype.card (P × Fin N) : ℝ) * δ = cP := by rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [hδ, hcP]; field_simp
  let a : P × Fin N → ℝ := fun β => left N β.2
  have ab : ∀ β, a β ≤ a β + δ := fun β => by linarith
  have a0 : ∀ β, 0 ≤ a β := fun β => (left_mem N0 β.2).1
  have a1 : ∀ β, a β + δ ≤ 1 := fun β => (left_mem N0 β.2).2
  have sub : ∀ β, Icc (a β) (a β + δ) ⊆ Icc (0:ℝ) 1 := fun β => Icc_subset_Icc (a0 β) (a1 β)
  let W : P × Fin N → ℝ := fun β => f.w β.1 (a β)
  have aI : ∀ β, a β ∈ Icc (0:ℝ) 1 := fun β => sub β ⟨le_rfl, ab β⟩
  have W0 : ∀ β, 0 ≤ W β := fun β => f.w0 _ _ (aI β)
  have W1 : ∀ β, W β ≤ f.Q := fun β => f.w1 _ _ (aI β)
  let cl : P × Fin N → ℝ → ℝ := fun β => blockClip (a β) (a β + δ)
  let q' : P × Fin N → L → ℝ → ℝ := fun β j t => f.q β.1 j (cl β t)
  let x' : P × Fin N → L → ℝ → ℝ := fun β j t => f.x β.1 j (cl β t)
  let G' : P × Fin N → ℝ → E := fun β t => f.G β.1 (cl β t)
  have cur : ∀ β, IsCurve e (q' β) (x' β) (G' β) (X β) f.Q := fun β => f.curve he eb β.1 (ab β) (a0 β) (a1 β) (hX β)
  let Γ : P × Fin N → ℝ → E := fun β => lawCurve e (q' β) (x' β) (G' β)
  have Γe : ∀ β t, Γ β t = f.law e (β.1, cl β t) := fun β t => rfl
  have SX : ∀ β, ∑ j, √(X β j) + (Fintype.card L + 1) * f.Q ≤ f.S₂ := fun β => by
    unfold SmoothFamily.S₂; gcongr
    calc _ ≤ ∑ _j : L, √f.Q := Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt (XQ β j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hol : ∀ β s t, ‖Γ β s - Γ β t‖ ≤ f.S₂ * √|s - t| := fun β s t => by
    have idem : ∀ t, Γ β (cl β t) = Γ β t := fun t => by simp only [Γe, cl]; rw [clip_self (clip_mem (ab β) t)]
    have near : |cl β s - cl β t| ≤ 1 := by
      have h1 := clip_mem (ab β) s; have h2 := clip_mem (ab β) t
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [← idem s, ← idem t]
    exact ((cur β).root near).trans (mul_le_mul (SX β) (Real.sqrt_le_sqrt (clip_lip _ _ _ _)) (Real.sqrt_nonneg _) S20)
  set lam := Φ / η with hlam
  have lam0 : 0 < lam := by positivity
  let z : P × Fin N → ℝ := fun β => (1 + η') * ((if β ∈ bad then (Fintype.card L : ℝ) else 0) * (Φ ^ 2 / 12 * (δ * φ β)) + Φ ^ 2 / 12 * (δ * φ β)) + (1 + 1 / η') * (f.Q * f.S₁ * lam) ^ 2 * δ ^ 2
  have z0 : ∀ β, 0 ≤ z β := fun β => by have := φ0 β; simp only [z]; split_ifs <;> positivity
  refine ⟨2 * (∑ β, √(z β)) * (Fintype.card (P × Fin N) * (f.Q * f.S₂ * (√lam * lam))), fun m hm => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  -- the cells
  let n : P × Fin N → ℕ := fun β => ⌊m * (δ * φ β) / Φ⌋₊ + 1
  let l : P × Fin N → ℝ := fun β => δ / n β
  have np : ∀ β, (0:ℝ) < n β := fun β => by simp only [n]; positivity
  have l0 : ∀ β, 0 < l β := fun β => div_pos δ0 (np β)
  have nl : ∀ β, n β * l β = δ := fun β => by have := (np β).ne'; simp only [l]; field_simp
  have ln : ∀ β, l β ≤ Φ / (m * φ β) := fun β => by
    have := φ0 β
    have a : m * (δ * φ β) / Φ ≤ n β := by simp only [n]; push_cast; exact (Nat.lt_floor_add_one _).le
    simp only [l]
    calc δ / n β ≤ δ / (m * (δ * φ β) / Φ) := by gcongr
      _ = _ := by field_simp
  have ll : ∀ β, l β ≤ lam / m := fun β => (ln β).trans (by
    have := φ0 β; rw [hlam, div_div, mul_comm η]; gcongr; exact hφη β)
  -- the errors
  let F : P × Fin N → Icc (0:ℝ) 1 → E := fun β θ => ∫ t in (a β)..(a β + n β * l β), W β • (Γ β (mids (a β) (l β) θ t) - Γ β t)
  have hZ : ∀ β θ, ‖F β θ‖ ^ 2 ≤ z β / m ^ 2 := fun β θ => by
    have p := φ0 β
    have hqb : ∀ j t, q' β j t ≤ qb β j := fun j t => hq β j _ (clip_mem (ab β) t)
    obtain ⟨b1, b2⟩ := block_sharp (a := a β) (θ := θ) (n := n β) (cur β) (l0 β) (W0 β) hqb η0'
    have main : W β ^ 2 * (∑ j, qb β j ^ 2 * X β j) * (n β * l β * l β ^ 2 / 12) ≤ Φ ^ 2 / 12 * (δ * φ β) / m ^ 2 := by
      rw [nl]
      calc _ ≤ φ β ^ 3 * (δ * (Φ / (m * φ β)) ^ 2 / 12) := by
            have := hφ β; have := l0 β; gcongr; exact ln β
        _ = _ := by field_simp
    have tail : (W β * ((Fintype.card L + 1) * f.Q) * l β * (n β * l β)) ^ 2 ≤ (f.Q * f.S₁ * lam) ^ 2 * δ ^ 2 / m ^ 2 := by
      rw [nl]
      have := W0 β; have := l0 β
      calc _ ≤ (f.Q * f.S₁ * (lam / m) * δ) ^ 2 := by unfold SmoothFamily.S₁; gcongr; exacts [W1 β, ll β]
        _ = _ := by field_simp
    have t1 : 0 ≤ 1 + 1 / η' := by positivity
    by_cases hb : β ∈ bad
    · refine b1.trans ?_
      have : z β / m ^ 2 = (1 + η') * ((Fintype.card L + 1) * (Φ ^ 2 / 12 * (δ * φ β) / m ^ 2)) + (1 + 1 / η') * ((f.Q * f.S₁ * lam) ^ 2 * δ ^ 2 / m ^ 2) := by simp only [z, ite_eq_left hb]; ring
      have B0 : 0 ≤ Φ ^ 2 / 12 * (δ * φ β) / m ^ 2 := by positivity
      rw [this]
      refine add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left main (Nat.cast_nonneg _)).trans ?_) (by positivity)) (mul_le_mul_of_nonneg_left tail t1)
      exact mul_le_mul_of_nonneg_right (by linarith) B0
    · refine (b2 fun i j ij => ?_).trans ?_
      · rcases good β hb i j ij with o | o
        · exact .inl fun s t => o _ (clip_mem (ab β) s) _ (clip_mem (ab β) t)
        · exact .inr fun s t => o _ (clip_mem (ab β) s) _ (clip_mem (ab β) t)
      · have : z β / m ^ 2 = (1 + η') * (Φ ^ 2 / 12 * (δ * φ β) / m ^ 2) + (1 + 1 / η') * ((f.Q * f.S₁ * lam) ^ 2 * δ ^ 2 / m ^ 2) := by simp only [z, ite_eq_right hb]; ring
        rw [this]; gcongr
  let μ : ℝ := f.Q * f.S₂ * (√(lam / m) * (lam / m))
  have μ0 : 0 ≤ μ := by positivity
  have pick : ∀ β V, ∃ θ, ⟪V, F β θ⟫ ≤ ‖V‖ * μ := fun β V => by
    have lb := l0 β
    obtain ⟨θ, hθ, le⟩ := good_shift (hol β) S20 V (a := a β) (b := a β + n β * l β) (l := l β) (by rw [nl]; exact ab β) (l0 β)
    refine ⟨⟨θ, hθ⟩, ?_⟩
    simp only [F]; rw [intervalIntegral.integral_smul, real_inner_smul_right]
    calc _ ≤ W β * (‖V‖ * (f.S₂ * √(l β) * l β)) := mul_le_mul_of_nonneg_left le (W0 β)
      _ ≤ f.Q * (‖V‖ * (f.S₂ * √(lam / m) * (lam / m))) := by gcongr; exacts [W1 β, ll β, ll β]
      _ = _ := by simp only [μ]; ring
  obtain ⟨θ, hθ⟩ := greedy_sum F (fun β => z β / m ^ 2) (fun _ => μ) hZ (fun _ => μ0) pick Finset.univ le_rfl
  -- the representatives
  let r : P × Fin N → ℝ → ℝ := fun β t => cl β (mids (a β) (l β) (θ β) t)
  have mr : ∀ β, Measurable (r β) := fun β => (clip_cont _ _).measurable.comp mids_meas
  let C' : P × Fin N → Finset ℝ := fun β => (midSet (a β) (l β) (θ β) (n β)).image (cl β)
  have hr : ∀ β, ∀ t ∈ Ioc (a β) (a β + δ), r β t ∈ C' β := fun β t ht => Finset.mem_image_of_mem _ (mids_mem (l0 β) (θ β).2 (by rw [nl]; exact ⟨ht.1.le, ht.2⟩))
  have wc : ∀ i, ContinuousOn (f.w i) (Icc 0 1) := fun i => by
    refine (LipschitzOnWith.of_dist_le_mul (K := f.Q.toNNReal) fun s hs t ht => ?_).continuousOn
    rw [Real.coe_toNNReal _ Q0]; exact f.wlip i s hs t ht
  have iw : ∀ β, IntegrableOn (f.w β.1) (Ioc (a β) (a β + δ)) := fun β => (((wc β.1).mono (sub β)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let v' : P × Fin N → ℝ → ℝ := fun β y => ∫ t in Ioc (a β) (a β + δ) ∩ r β ⁻¹' {y}, f.w β.1 t
  have v0 : ∀ β y, 0 ≤ v' β y := fun β y => setIntegral_nonneg (measurableSet_Ioc.inter (mr β (measurableSet_singleton y))) fun t ht => f.w0 _ _ (sub β ⟨ht.1.1.le, ht.1.2⟩)
  let C : Finset (P × ℝ) := Finset.univ.biUnion fun β => (C' β).image fun y => (β.1, y)
  let v : P × ℝ → ℝ := fun g => ∑ β, if β.1 = g.1 ∧ g.2 ∈ C' β then v' β g.2 else 0
  have lawc : ∀ i, ContinuousOn (fun t => f.law e (i, t)) (Icc 0 1) := fun i => by
    have cu := f.curve he eb i zero_le_one le_rfl le_rfl (X := fun _ => f.Q) fun j t ht => f.dbd i j t ht
    have c : Continuous (lawCurve e (fun j t => f.q i j (blockClip 0 1 t)) (fun j t => f.x i j (blockClip 0 1 t)) fun t => f.G i (blockClip 0 1 t)) := by
      unfold lawCurve; exact (continuous_finsetSum _ fun j _ => (cu.cq j).smul (cu.cx j)).add cu.cG
    refine c.continuousOn.congr fun t ht => ?_
    simp only [SmoothFamily.law, lawCurve]; rw [clip_self ht]
  have ic : ∀ β, IntervalIntegrable (fun t => f.w β.1 t • f.law e (β.1, t)) volume (a β) (a β + δ) := fun β => by
    refine (((wc β.1).smul (lawc β.1)).mono ?_).intervalIntegrable
    rw [uIcc_of_le (ab β)]; exact sub β
  refine ⟨C, v, ?_, fun g hg => ?_, fun g => ?_, ?_, ?_⟩
  · have c1 : ∀ β, (C' β).card ≤ n β + 2 := fun β => Finset.card_image_le.trans (midSet_card _ _ _ _)
    have c2 : (∑ β, (⌊m * (δ * φ β) / Φ⌋₊ : ℝ)) ≤ m := by
      calc _ ≤ ∑ β, m * (δ * φ β) / Φ := Finset.sum_le_sum fun β _ => Nat.floor_le (by have := φ0 β; positivity)
        _ = m := by rw [← Finset.sum_div, ← Finset.mul_sum, ← hΦ]; field_simp
    have c3 : ∑ β, ⌊m * (δ * φ β) / Φ⌋₊ ≤ m := by exact_mod_cast c2
    calc C.card ≤ ∑ β, ((C' β).image fun y => (β.1, y)).card := Finset.card_biUnion_le
      _ ≤ ∑ β, (⌊m * (δ * φ β) / Φ⌋₊ + 3) := Finset.sum_le_sum fun β _ => Finset.card_image_le.trans (c1 β)
      _ ≤ _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  · obtain ⟨β, _, h⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hy
    exact sub β (clip_mem (ab β) u)
  · exact Finset.sum_nonneg fun β _ => by split_ifs; exacts [v0 _ _, le_rfl]
  · have := sum_groups (F := ℝ) (fun β : P × Fin N => β.1) C' v' fun _ => 1
    simp only [smul_eq_mul, mul_one] at this
    rw [show ∑ g ∈ C, v g = _ from this, cut_blocks N0 f.w wc]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := finite_values (mr β) (ab β) (hr β) (iw β) fun _ => (1:ℝ)
    simp only [smul_eq_mul, mul_one] at this; exact this.symm
  · let R : P × Fin N → E := fun β => ∫ t in (a β)..(a β + n β * l β), (f.w β.1 (cl β t) - W β) • (Γ β (mids (a β) (l β) (θ β) t) - Γ β t)
    have cΓ : ∀ β, Continuous (Γ β) := fun β => root_continuous (hol β)
    have cw : ∀ β, Continuous fun t => f.w β.1 (cl β t) := fun β => (wc β.1).comp_continuous (clip_cont _ _) fun t => sub β (clip_mem (ab β) t)
    have mΓ : ∀ β, AEStronglyMeasurable (fun t => Γ β (mids (a β) (l β) (θ β) t) - Γ β t) volume := fun β => ((cΓ β).comp_aestronglyMeasurable mids_meas.aestronglyMeasurable).sub (cΓ β).aestronglyMeasurable
    have bΓ : ∀ β t, ‖Γ β (mids (a β) (l β) (θ β) t) - Γ β t‖ ≤ f.S₂ * √(l β) := fun β t => (hol β _ _).trans (by gcongr; exact (mids_near (l0 β) t).trans (by linarith [l0 β]))
    have osc : ∀ β t, |f.w β.1 (cl β t) - W β| ≤ f.Q * δ := fun β t => by
      have h1 := clip_mem (ab β) t
      refine (f.wlip _ _ (sub β h1) _ (aI β)).trans ?_
      gcongr; rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.2]
    have hR : ∀ β, ‖R β‖ ≤ f.Q * δ * f.S₂ * (√δ * (lam / m)) := fun β => by
      have := block_rough (a := a β) (θ := θ β) (n := n β) (c := fun t => f.w β.1 (cl β t) - W β) (cur β) (l0 β) ((cw β).measurable.sub_const _) (osc β) (by rw [nl]; exact δ1)
      refine this.trans ?_
      have lb := l0 β
      rw [nl]; gcongr; exacts [SX β, ll β]
    have err : ∑ g ∈ C, v g • f.law e g - f.mean e = ∑ β, F β (θ β) + ∑ β, R β := by
      rw [show ∑ g ∈ C, v g • f.law e g = _ from sum_groups (fun β : P × Fin N => β.1) C' v' (f.law e), SmoothFamily.mean, cut_blocks N0 (fun i t => f.w i t • f.law e (i, t)) fun i => (wc i).smul (lawc i), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have fv := finite_values (mr β) (ab β) (hr β) (iw β) fun y => f.law e (β.1, y)
      simp only [F, R]; rw [nl]
      have i1 : IntervalIntegrable (fun t => W β • (Γ β (mids (a β) (l β) (θ β) t) - Γ β t)) volume (a β) (a β + δ) := (bounded_interval (mΓ β) (bΓ β) _ _).smul (W β)
      have i2 : IntervalIntegrable (fun t => (f.w β.1 (cl β t) - W β) • (Γ β (mids (a β) (l β) (θ β) t) - Γ β t)) volume (a β) (a β + δ) :=
        bounded_interval (((cw β).sub continuous_const).aestronglyMeasurable.smul (mΓ β)) (M := f.Q * δ * (f.S₂ * √(l β))) (fun t => by
          change ‖(f.w β.1 (cl β t) - W β) • (Γ β (mids (a β) (l β) (θ β) t) - Γ β t)‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (osc β t) (bΓ β t) (norm_nonneg _) (by positivity)) _ _
      rw [← intervalIntegral.integral_add i1 i2]
      have i3 : IntervalIntegrable (fun t => f.w β.1 t • f.law e (β.1, r β t)) volume (a β) (a β + δ) := by
        have := (i1.add i2).add (ic β)
        refine this.congr fun t ht => ?_
        rw [uIoc_of_le (ab β)] at ht
        have c : cl β t = t := clip_self ⟨ht.1.le, ht.2⟩
        simp only [Pi.add_apply, Γe, c]; rw [← add_smul, add_sub_cancel, smul_sub, sub_add_cancel]
      simp only [v']; rw [← fv, ← intervalIntegral.integral_sub i3 (ic β)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (ab β)] at ht
      have c : cl β t = t := clip_self ht
      simp only [Γe, c]; rw [← add_smul, add_sub_cancel, smul_sub]
    rw [err]
    set A := ∑ β, F β (θ β) with hA
    have B2 : ‖∑ β, R β‖ ≤ cP * f.Q * f.S₂ * (√δ * (lam / m)) := by
      calc _ ≤ ∑ _β : P × Fin N, f.Q * δ * f.S₂ * (√δ * (lam / m)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hR β)
        _ = (Fintype.card (P × Fin N) * δ) * f.Q * f.S₂ * (√δ * (lam / m)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ = _ := by rw [cB]
    have add : ‖A + ∑ β, R β‖ ^ 2 ≤ (1 + η') * ‖A‖ ^ 2 + (1 + 1 / η') * ‖∑ β, R β‖ ^ 2 := by
      have t := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A (∑ β, R β)) 2
      have : (1 + η') * ‖A‖ ^ 2 + (1 + 1 / η') * ‖∑ β, R β‖ ^ 2 - (‖A‖ + ‖∑ β, R β‖) ^ 2 = (η' * ‖A‖ - ‖∑ β, R β‖) ^ 2 / η' := by field_simp; ring
      have : 0 ≤ (η' * ‖A‖ - ‖∑ β, R β‖) ^ 2 / η' := by positivity
      linarith
    have R2 : (m:ℝ) ^ 2 * ‖∑ β, R β‖ ^ 2 ≤ (cP * f.Q * f.S₂ * lam) ^ 2 * δ := by
      calc _ ≤ (m:ℝ) ^ 2 * (cP * f.Q * f.S₂ * (√δ * (lam / m))) ^ 2 := by gcongr
        _ = (cP * f.Q * f.S₂ * lam) ^ 2 * √δ ^ 2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt δ0.le]
    have zs : ∑ β, z β = (1 + η') * (Φ ^ 3 / 12) + (1 + η') * (Fintype.card L * (Φ ^ 2 / 12 * ∑ β ∈ bad, δ * φ β)) + (1 + 1 / η') * (f.Q * f.S₁ * lam) ^ 2 * cP * δ := by
      have e1 : ∑ β, (if β ∈ bad then (Fintype.card L : ℝ) else 0) * (Φ ^ 2 / 12 * (δ * φ β)) = Fintype.card L * (Φ ^ 2 / 12 * ∑ β ∈ bad, δ * φ β) := by
        simp only [ite_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum, Finset.mul_sum]
      have e2 : ∑ β, Φ ^ 2 / 12 * (δ * φ β) = Φ ^ 3 / 12 := by rw [← Finset.mul_sum, ← hΦ]; ring
      simp only [z]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, e1, e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (Fintype.card (P × Fin N) : ℝ) * ((1 + 1 / η') * (f.Q * f.S₁ * lam) ^ 2 * δ ^ 2) = (1 + 1 / η') * (f.Q * f.S₁ * lam) ^ 2 * (Fintype.card (P × Fin N) * δ) * δ by ring, cB]; ring
    have A2 : (m:ℝ) ^ 2 * ‖A‖ ^ 2 ≤ ∑ β, z β + 2 * (∑ β, √(z β)) * (Fintype.card (P × Fin N) * (f.Q * f.S₂ * (√lam * lam))) / √m := by
      have s1 : ∑ β, √(z β / m ^ 2) = (∑ β, √(z β)) / m := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun β _ => by rw [Real.sqrt_div (z0 β), Real.sqrt_sq m0.le]
      have s2 : ∑ _β : P × Fin N, μ = Fintype.card (P × Fin N) * μ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [s1, s2, ← Finset.sum_div] at hθ
      calc _ ≤ (m:ℝ) ^ 2 * ((∑ β, z β) / m ^ 2 + 2 * ((∑ β, √(z β)) / m) * (Fintype.card (P × Fin N) * μ)) := by gcongr
        _ = _ := by
            have r0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 m0
            simp only [μ]; rw [Real.sqrt_div lam0.le]; field_simp
    calc _ ≤ (m:ℝ) ^ 2 * ((1 + η') * ‖A‖ ^ 2 + (1 + 1 / η') * ‖∑ β, R β‖ ^ 2) := by gcongr
      _ = (1 + η') * ((m:ℝ) ^ 2 * ‖A‖ ^ 2) + (1 + 1 / η') * ((m:ℝ) ^ 2 * ‖∑ β, R β‖ ^ 2) := by ring
      _ ≤ (1 + η') * (∑ β, z β + 2 * (∑ β, √(z β)) * (Fintype.card (P × Fin N) * (f.Q * f.S₂ * (√lam * lam))) / √m) + (1 + 1 / η') * ((cP * f.Q * f.S₂ * lam) ^ 2 * δ) := by gcongr
      _ = _ := by rw [zs]; ring

end blocks

end BlendAudit
