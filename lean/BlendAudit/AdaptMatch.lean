import BlendAudit.AdaptCells
import BlendAudit.FarCells
import BlendAudit.DimensionError

/-!
# Laws that match on adaptive cells

Two probability laws on the half-open cube have the same moments of degree at most `d + 2` on the adaptive cells of one of them. Then the energy of their difference is at most `C m ^ (-(1 + q / d))`, and for `q > 1`
the field of the difference is at most `C m ^ (-(1 + (q - 1) / d))` at every place.
-/

open Finset MeasureTheory

namespace BlendAudit

variable {d : ℕ}

/-! ### Sums over a lattice -/

lemma line_sum_rpow {e : ℝ} (he : 1 < e) : ∃ C, 0 < C ∧ ∀ (F : Finset ℤ) (X : ℝ), ∑ z ∈ F, (1 + |X - z|) ^ (-e) ≤ C := by
  have s1 : Summable fun n : ℕ => (1 + (n:ℝ)) ^ (-e) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 e).2 he).congr fun n => ?_
    rw [abs_of_nonneg (by positivity), add_comm, Real.rpow_neg (by positivity), one_div]
  have s2 : Summable fun z : ℤ => (1 + |(z:ℝ)|) ^ (-e) := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> refine s1.congr fun n => ?_
    · simp
    · simp
  have p : ∀ z : ℤ, 0 ≤ (1 + |(z:ℝ)|) ^ (-e) := fun z => by positivity
  have T0 : 0 ≤ ∑' z : ℤ, (1 + |(z:ℝ)|) ^ (-e) := tsum_nonneg p
  refine ⟨2 ^ e * (∑' z : ℤ, (1 + |(z:ℝ)|) ^ (-e)) + 1, by positivity, fun F X => ?_⟩
  have le : ∀ z : ℤ, (1 + |X - z|) ^ (-e) ≤ 2 ^ e * (1 + |((z - ⌊X⌋ : ℤ) : ℝ)|) ^ (-e) := fun z => by
    have h1 := Int.floor_le X
    have h2 := Int.lt_floor_add_one X
    have h3 : |((z - ⌊X⌋ : ℤ) : ℝ)| ≤ |X - z| + 1 := by
      push_cast
      calc |(z:ℝ) - ⌊X⌋| = |(X - ⌊X⌋) - (X - z)| := by congr 1; ring
        _ ≤ |X - ⌊X⌋| + |X - z| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg (by linarith : 0 ≤ X - ⌊X⌋)]; linarith
    have a := abs_nonneg (X - z)
    have b := abs_nonneg ((z - ⌊X⌋ : ℤ) : ℝ)
    have c : (1 + |((z - ⌊X⌋ : ℤ) : ℝ)|) / 2 ≤ 1 + |X - z| := by linarith
    calc _ ≤ ((1 + |((z - ⌊X⌋ : ℤ) : ℝ)|) / 2) ^ (-e) := Real.rpow_le_rpow_of_nonpos (by positivity) c (by linarith)
      _ = _ := by rw [Real.div_rpow (by positivity) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
  calc _ ≤ ∑ z ∈ F, 2 ^ e * (1 + |((z - ⌊X⌋ : ℤ) : ℝ)|) ^ (-e) := sum_le_sum fun z _ => le z
    _ = 2 ^ e * ∑ z ∈ F.map (Equiv.subRight ⌊X⌋).toEmbedding, (1 + |(z:ℝ)|) ^ (-e) := by rw [← mul_sum, sum_map]; rfl
    _ ≤ 2 ^ e * ∑' z : ℤ, (1 + |(z:ℝ)|) ^ (-e) := by gcongr; exact s2.sum_le_tsum _ fun z _ => p z
    _ ≤ _ := by linarith

/-- The decay `(1 + ‖X - z‖) ^ (-(d + 1))` has bounded sums over the lattice, for all places `X` alike. -/
lemma lattice_sum_next (hd : 1 ≤ d) : ∃ C, 0 < C ∧ ∀ (F : Finset (Fin d → ℕ)) (X : Fin d → ℝ), ∑ z ∈ F, (1 + ‖X - fun i => (z i : ℝ)‖) ^ (-((d:ℝ) + 1)) ≤ C := by
  classical
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have dp : 0 < 1 / (d:ℝ) := by positivity
  obtain ⟨C, C0, hC⟩ := line_sum_rpow (e := 1 + 1 / (d:ℝ)) (by linarith)
  refine ⟨C ^ d, by positivity, fun F X => ?_⟩
  have le : ∀ z : Fin d → ℕ, (1 + ‖X - fun i => (z i : ℝ)‖) ^ (-((d:ℝ) + 1)) ≤ ∏ i, (1 + |X i - ((z i : ℤ) : ℝ)|) ^ (-(1 + 1 / (d:ℝ))) := fun z => by
    have : ∏ _i : Fin d, (1 + ‖X - fun i => (z i : ℝ)‖) ^ (-(1 + 1 / (d:ℝ))) = (1 + ‖X - fun i => (z i : ℝ)‖) ^ (-((d:ℝ) + 1)) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; field_simp
    rw [← this]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have n := norm_le_pi_norm (X - fun i => (z i : ℝ)) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at n
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  let G : Fin d → Finset ℤ := fun i => F.image fun z => (z i : ℤ)
  let J : (Fin d → ℕ) ↪ (Fin d → ℤ) := ⟨fun z i => (z i : ℤ), fun z z' h => funext fun i => Int.ofNat_inj.1 (congrFun h i)⟩
  have sub : F.map J ⊆ Fintype.piFinset G := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
    exact Fintype.mem_piFinset.2 fun i => mem_image_of_mem (fun z : Fin d → ℕ => (z i : ℤ)) hy
  calc _ ≤ ∑ z ∈ F, ∏ i, (1 + |X i - ((z i : ℤ) : ℝ)|) ^ (-(1 + 1 / (d:ℝ))) := sum_le_sum fun z _ => le z
    _ = ∑ z ∈ F.map J, ∏ i, (1 + |X i - ((z i : ℤ) : ℝ)|) ^ (-(1 + 1 / (d:ℝ))) := by rw [sum_map]; rfl
    _ ≤ ∑ z ∈ Fintype.piFinset G, ∏ i, (1 + |X i - ((z i : ℤ) : ℝ)|) ^ (-(1 + 1 / (d:ℝ))) := sum_le_sum_of_subset_of_nonneg sub fun z _ _ => prod_nonneg fun i _ => by positivity
    _ = ∏ i, ∑ z ∈ G i, (1 + |X i - (z:ℝ)|) ^ (-(1 + 1 / (d:ℝ))) := (prod_univ_sum G fun i z => (1 + |X i - (z:ℝ)|) ^ (-(1 + 1 / (d:ℝ)))).symm
    _ ≤ ∏ _i : Fin d, C := prod_le_prod₀ (fun i _ => sum_nonneg fun z _ => by positivity) fun i _ => hC _ _
    _ = _ := by simp

/-! ### Distances from a dyadic cube -/

lemma dyad_near {i : ℕ} {z : Fin d → ℕ} {y : Fin d → ℝ} (h : y ∈ dyad i z) : ‖(2:ℝ) ^ i • y - fun j => (z j : ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    have := h j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]; rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma dyad_size {i : ℕ} {z : Fin d → ℕ} {y y' : Fin d → ℝ} (h : y ∈ dyad i z) (h' : y' ∈ dyad i z) : ‖y - y'‖ ≤ (1 / 2 : ℝ) ^ i :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a := h j
    have b := h' j
    have p : (0:ℝ) < 2 ^ i := by positivity
    rw [Pi.sub_apply, Real.norm_eq_abs, one_div_pow, le_div_iff₀ p, abs_sub_comm, abs_sub_comm (y' j), mul_comm, show 2 ^ i * |y j - y' j| = |2 ^ i * (y j - y' j)| by rw [abs_mul, abs_of_pos p], abs_le]
    constructor <;> nlinarith [a.1, a.2, b.1, b.2]

lemma dyad_convex (i : ℕ) (z : Fin d → ℕ) : Convex ℝ (dyad i z) := fun x hx y hy a b ha hb hab => fun j => by
  have p := hx j
  have q := hy j
  have e : (2:ℝ) ^ i * (a • x + b • y) j = a * (2 ^ i * x j) + b * (2 ^ i * y j) := by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : ((z j : ℕ) : ℝ) = a * z j + b * z j := by rw [← add_mul, hab, one_mul]
  rw [e]
  constructor
  · rw [e2]; exact add_le_add (mul_le_mul_of_nonneg_left p.1 ha) (mul_le_mul_of_nonneg_left q.1 hb)
  · rcases eq_or_lt_of_le ha with h | h
    · rw [← h, zero_add] at hab; rw [← h, hab]; linarith [q.2]
    · have := mul_lt_mul_of_pos_left p.2 h
      have := mul_le_mul_of_nonneg_left q.2.le hb
      nlinarith

/-- The decay with the distance, in terms of the lattice. -/
lemma decay {l D n p e : ℝ} (l0 : 0 < l) (n0 : 0 ≤ n) (hD : l * (n - 2) ≤ D) (p0 : 0 ≤ p) (e0 : e ≤ p) : (l / max l D) ^ p ≤ 4 ^ p * (1 + n) ^ (-e) := by
  have a : l / max l D ≤ 4 * (1 + n)⁻¹ := by
    have M : 0 < max l D := l0.trans_le (le_max_left _ _)
    rw [← div_eq_mul_inv, div_le_div_iff₀ M (by positivity)]
    rcases le_total n 3 with h | h
    · nlinarith [le_max_left l D]
    · nlinarith [le_max_right l D]
  calc _ ≤ (4 * (1 + n)⁻¹) ^ p := Real.rpow_le_rpow (by positivity) a p0
    _ = 4 ^ p * (1 + n) ^ (-p) := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    _ ≤ _ := by gcongr; linarith

/-! ### The two functions -/

lemma euclid_smooth {z : Fin d → ℝ} (hz : z ≠ 0) (n : ℕ) : ContDiffAt ℝ n euclid z := by
  have a : ContDiffAt ℝ n (fun z : Fin d → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))) z := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.contDiff.contDiffAt
  exact a.norm ℝ fun h => hz (by rwa [WithLp.toLp_eq_zero] at h)

lemma euclid_scale {t : ℝ} (t0 : 0 < t) (z : Fin d → ℝ) : euclid (t • z) = t * euclid z := by
  unfold euclid; rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg t0.le]

lemma power_homog {q : ℝ} (_ : 0 < q) : Homog (fun z : Fin d → ℝ => euclid z ^ q) q :=
  ⟨fun z hz n => (euclid_smooth hz n).rpow_const_of_ne (euclid_pos hz).ne', fun t t0 z => by rw [euclid_scale t0, Real.mul_rpow t0.le (euclid_nonneg z)]⟩

/-! ### Cells and laws -/

section laws
variable {μ : Measure (Fin d → ℝ)} {α : ℝ} {m : ℕ} {P : Finset (ℕ × (Fin d → ℕ))}

/-- An integral is the sum over the cells. -/
lemma Adapted.sum (A : Adapted μ α m P) {ρ : Measure (Fin d → ℝ)} (hρ : ∀ᵐ x ∂ρ, x ∈ halfCube d) {f : (Fin d → ℝ) → ℝ} (I : Integrable f ρ) : ∫ x, f x ∂ρ = ∑ R ∈ P, ∫ x in dyad R.1 R.2, f x ∂ρ := by
  have dis : Set.Pairwise (↑P) (Function.onFun Disjoint fun R : ℕ × (Fin d → ℕ) => dyad R.1 R.2) := fun R hR R' hR' ne => Set.disjoint_left.2 fun x a b => ne (A.unique R hR R' hR' x a b)
  rw [← integral_biUnion_finset P (fun R _ => dyad_meas _ _) dis fun R _ => I.integrableOn]
  rw [Measure.restrict_eq_self_of_ae_mem (hρ.mono fun x hx => by obtain ⟨R, a, b⟩ := A.cover x hx; exact Set.mem_iUnion₂.2 ⟨R, a, b⟩)]

lemma Adapted.total (A : Adapted μ α m P) [IsProbabilityMeasure μ] : ∑ R ∈ P, μ.real (dyad R.1 R.2) ≤ 1 := by
  rw [← measureReal_biUnion_finset (fun R hR R' hR' ne => Set.disjoint_left.2 fun x a b => ne (A.unique R hR R' hR' x a b)) fun R _ => dyad_meas _ _]; exact measureReal_le_one

end laws

lemma cube_dist {x y : Fin d → ℝ} (hx : x ∈ halfCube d) (hy : y ∈ halfCube d) : ‖x - y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2]

section pairs
variable {h : (Fin d → ℝ) → ℝ} {a : ℝ}

lemma diff_int (H : Homog h a) (a0 : 0 ≤ a) {σ τ : Measure (Fin d → ℝ)} [IsFiniteMeasure σ] [IsFiniteMeasure τ] (hσ : ∀ᵐ x ∂σ, x ∈ halfCube d) (hτ : ∀ᵐ x ∂τ, x ∈ halfCube d) :
    Integrable (Function.uncurry fun x y : Fin d → ℝ => h (x - y)) (σ.prod τ) := by
  obtain ⟨K, K0, hK⟩ := H.size a0
  have m1 : Measurable (Function.uncurry fun x y : Fin d → ℝ => h (x - y)) := H.meas.comp (measurable_fst.sub measurable_snd)
  have a1 : ∀ᵐ p ∂(σ.prod τ), p.1 ∈ halfCube d := Measure.quasiMeasurePreserving_fst.ae hσ
  have a2 : ∀ᵐ p ∂(σ.prod τ), p.2 ∈ halfCube d := Measure.quasiMeasurePreserving_snd.ae hτ
  refine Integrable.of_bound m1.aestronglyMeasurable K ((a1.and a2).mono fun p hp => (hK _).trans (mul_le_of_le_one_right K0.le (Real.rpow_le_one (norm_nonneg _) (cube_dist hp.1 hp.2) a0)))

lemma point_int (H : Homog h a) (a0 : 0 ≤ a) {τ : Measure (Fin d → ℝ)} [IsFiniteMeasure τ] (hτ : ∀ᵐ x ∂τ, x ∈ halfCube d) (x : Fin d → ℝ) : Integrable (fun y => h (x - y)) τ := by
  obtain ⟨K, K0, hK⟩ := H.size a0
  refine Integrable.of_bound (H.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (K * (‖x‖ + 1) ^ a) (hτ.mono fun y hy => (hK _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ a0) K0.le))
  have : ‖y‖ ≤ 1 := by have := cube_dist hy (show (0 : Fin d → ℝ) ∈ halfCube d from fun j => by simp); rwa [sub_zero] at this
  exact (norm_sub_le _ _).trans (by linarith)

/-- The contribution of a pair of sets. -/
noncomputable def pairTerm (h : (Fin d → ℝ) → ℝ) (ρ β : Measure (Fin d → ℝ)) (A B : Set (Fin d → ℝ)) : ℝ :=
  ∫ x in A, (∫ y in B, h (x - y) ∂ρ - ∫ y in B, h (x - y) ∂β) ∂ρ - ∫ x in A, (∫ y in B, h (x - y) ∂ρ - ∫ y in B, h (x - y) ∂β) ∂β

lemma pairTerm_symm (H : Homog h a) (a0 : 0 ≤ a) (ev : ∀ z, h (-z) = h z) {ρ β : Measure (Fin d → ℝ)} [IsFiniteMeasure ρ] [IsFiniteMeasure β] (hρ : ∀ᵐ x ∂ρ, x ∈ halfCube d) (hβ : ∀ᵐ x ∂β, x ∈ halfCube d)
    (A B : Set (Fin d → ℝ)) : pairTerm h ρ β A B = pairTerm h ρ β B A := by
  have r : ∀ (σ : Measure (Fin d → ℝ)) (E : Set (Fin d → ℝ)), (∀ᵐ x ∂σ, x ∈ halfCube d) → ∀ᵐ x ∂(σ.restrict E), x ∈ halfCube d := fun σ E h => ae_restrict_of_ae h
  have sw : ∀ (σ τ : Measure (Fin d → ℝ)) [IsFiniteMeasure σ] [IsFiniteMeasure τ], (∀ᵐ x ∂σ, x ∈ halfCube d) → (∀ᵐ x ∂τ, x ∈ halfCube d) → ∫ x, ∫ y, h (x - y) ∂τ ∂σ = ∫ x, ∫ y, h (x - y) ∂σ ∂τ := fun σ τ _ _ hσ hτ => by
    rw [integral_integral_swap (diff_int H a0 hσ hτ)]
    refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
    simp only; rw [← ev, neg_sub]
  have sp : ∀ (σ : Measure (Fin d → ℝ)) [IsFiniteMeasure σ] (E F : Set (Fin d → ℝ)), (∀ᵐ x ∂σ, x ∈ halfCube d) → ∫ x in E, (∫ y in F, h (x - y) ∂ρ - ∫ y in F, h (x - y) ∂β) ∂σ =
      ∫ x in E, ∫ y in F, h (x - y) ∂ρ ∂σ - ∫ x in E, ∫ y in F, h (x - y) ∂β ∂σ := fun σ _ E F hσ =>
    integral_sub (diff_int H a0 (r σ E hσ) (r ρ F hρ)).integral_prod_left (diff_int H a0 (r σ E hσ) (r β F hβ)).integral_prod_left
  unfold pairTerm
  rw [sp ρ A B hρ, sp β A B hβ, sp ρ B A hρ, sp β B A hβ, sw _ _ (r ρ A hρ) (r ρ B hρ), sw _ _ (r ρ A hρ) (r β B hβ), sw _ _ (r β A hβ) (r ρ B hρ), sw _ _ (r β A hβ) (r β B hβ)]
  ring

end pairs

/-- The sum of a geometric series that starts at `i`. -/
lemma geo_tail {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (F : Finset ℕ) (i : ℕ) (hF : ∀ k ∈ F, i ≤ k) : ∑ k ∈ F, t ^ k ≤ t ^ i * (1 / (1 - t)) := by
  have S := summable_geometric_of_lt_one t0.le t1
  have inj : Set.InjOn (fun k => k - i) (F : Set ℕ) := fun k hk k' hk' e => by have := hF k hk; have := hF k' hk'; simp only at e; omega
  calc _ = ∑ k ∈ F, t ^ i * t ^ (k - i) := sum_congr rfl fun k hk => by rw [← pow_add]; congr 1; have := hF k hk; omega
    _ = t ^ i * ∑ k ∈ F.image fun k => k - i, t ^ k := by rw [← mul_sum, sum_image inj]
    _ ≤ _ := by
        rw [one_div, ← tsum_geometric_of_lt_one t0.le t1]
        exact mul_le_mul_of_nonneg_left (S.sum_le_tsum _ fun k _ => by positivity) (by positivity)

variable {q : ℝ}

/-- **Laws that match on adaptive cells, energy.** Two probability laws on `[0, 1) ^ d` have the same moments of degree at most `d + 2` on the adaptive cells with exponent `q`. Then the energy of their difference is
at most `C m ^ (-(1 + q / d))`. -/
theorem matched_energy (hd : 1 ≤ d) (h0 : 0 < q) (h2 : q < 2) : ∃ C, 0 < C ∧ ∀ (ρ β : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure β], (∀ᵐ x ∂ρ, x ∈ halfCube d) → (∀ᵐ x ∂β, x ∈ halfCube d) →
    ∀ (m : ℕ) (P : Finset (ℕ × (Fin d → ℕ))), 1 ≤ m → Adapted β q m P → (∀ R ∈ P, Matches ρ β (dyad R.1 R.2) (d + 2)) →
    |∫ x, ∫ y, euclid (x - y) ^ q ∂ρ ∂ρ - 2 * ∫ x, ∫ y, euclid (x - y) ^ q ∂β ∂ρ + ∫ x, ∫ y, euclid (x - y) ^ q ∂β ∂β| ≤ C * (m:ℝ) ^ (-(1 + q / d)) := by
  classical
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have H := power_homog (d := d) h0
  obtain ⟨C, C0, far⟩ := far_cell H h0.le (s := d + 2) (by push_cast; linarith)
  obtain ⟨L, L0, hL⟩ := lattice_sum_next hd
  set h : (Fin d → ℝ) → ℝ := fun z => euclid z ^ q with hh
  have ev : ∀ z, h (-z) = h z := fun z => by simp only [hh]; rw [euclid_neg]
  set p : ℝ := ((d + 2 : ℕ) : ℝ) + 1 - q with hp
  have p1 : (d:ℝ) + 1 ≤ p := by rw [hp]; push_cast; linarith
  set t := (1 / 2 : ℝ) ^ q with ht
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) h0
  have u0 : 0 < 1 - t := by linarith
  refine ⟨2 * (2 * C * 4 ^ p * L * (1 / (1 - t))), by positivity, fun ρ β _ _ hρ hβ m P hm A M => ?_⟩
  set τ := (m:ℝ) ^ (-(1 + q / d)) with hτ
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have τ0 : 0 < τ := by positivity
  let w : ℕ × (Fin d → ℕ) → ℝ := fun R => β.real (dyad R.1 R.2)
  have w0 : ∀ R, 0 ≤ w R := fun R => measureReal_nonneg
  let E : ℕ × (Fin d → ℕ) → ℕ × (Fin d → ℕ) → ℝ := fun R R' => pairTerm h ρ β (dyad R.1 R.2) (dyad R'.1 R'.2)
  have sym : ∀ R R', E R R' = E R' R := fun R R' => pairTerm_symm H h0.le ev hρ hβ _ _
  -- the energy is the sum over the pairs of cells
  have whole : ∫ x, ∫ y, h (x - y) ∂ρ ∂ρ - 2 * ∫ x, ∫ y, h (x - y) ∂β ∂ρ + ∫ x, ∫ y, h (x - y) ∂β ∂β = ∑ R ∈ P, ∑ R' ∈ P, E R R' := by
    have s1 : ∀ x, ∫ y, h (x - y) ∂ρ - ∫ y, h (x - y) ∂β = ∑ R' ∈ P, (∫ y in dyad R'.1 R'.2, h (x - y) ∂ρ - ∫ y in dyad R'.1 R'.2, h (x - y) ∂β) := fun x => by
      rw [A.sum hρ (point_int H h0.le hρ x), A.sum hβ (point_int H h0.le hβ x), sum_sub_distrib]
    have i1 : ∀ (σ : Measure (Fin d → ℝ)) [IsFiniteMeasure σ], (∀ᵐ x ∂σ, x ∈ halfCube d) → ∀ F : Set (Fin d → ℝ), Integrable (fun x => ∫ y in F, h (x - y) ∂ρ - ∫ y in F, h (x - y) ∂β) σ := fun σ _ hσ F =>
      (diff_int H h0.le hσ (ae_restrict_of_ae hρ)).integral_prod_left.sub (diff_int H h0.le hσ (ae_restrict_of_ae hβ)).integral_prod_left
    have s2 : ∀ (σ : Measure (Fin d → ℝ)) [IsFiniteMeasure σ], (∀ᵐ x ∂σ, x ∈ halfCube d) → ∫ x, (∫ y, h (x - y) ∂ρ - ∫ y, h (x - y) ∂β) ∂σ =
        ∑ R ∈ P, ∑ R' ∈ P, ∫ x in dyad R.1 R.2, (∫ y in dyad R'.1 R'.2, h (x - y) ∂ρ - ∫ y in dyad R'.1 R'.2, h (x - y) ∂β) ∂σ := fun σ _ hσ => by
      simp only [s1]
      rw [integral_finsetSum _ fun R' _ => i1 σ hσ _, sum_comm]
      exact sum_congr rfl fun R' _ => A.sum hσ (i1 σ hσ _)
    have s3 : ∀ (σ : Measure (Fin d → ℝ)) [IsFiniteMeasure σ], (∀ᵐ x ∂σ, x ∈ halfCube d) → ∫ x, (∫ y, h (x - y) ∂ρ - ∫ y, h (x - y) ∂β) ∂σ = ∫ x, ∫ y, h (x - y) ∂ρ ∂σ - ∫ x, ∫ y, h (x - y) ∂β ∂σ := fun σ _ hσ =>
      integral_sub (diff_int H h0.le hσ hρ).integral_prod_left (diff_int H h0.le hσ hβ).integral_prod_left
    have cr : ∫ x, ∫ y, h (x - y) ∂ρ ∂β = ∫ x, ∫ y, h (x - y) ∂β ∂ρ := by
      rw [integral_integral_swap (diff_int H h0.le hβ hρ)]
      refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
      simp only; rw [← ev, neg_sub]
    have a1 := (s3 ρ hρ).symm.trans (s2 ρ hρ)
    have a2 := (s3 β hβ).symm.trans (s2 β hβ)
    simp only [E, pairTerm, sum_sub_distrib]
    rw [← a1, ← a2, cr]; ring
  -- one pair, the second cell being the smaller one
  have pair : ∀ R ∈ P, ∀ R' ∈ P, R.1 ≤ R'.1 → ∃ X : Fin d → ℝ, (∀ S ∈ P, S.1 = R.1 → |E S R'| ≤ 2 * C * 4 ^ p * τ * w R' * t ^ (R'.1 - R.1) * (1 + ‖X - fun i => (S.2 i : ℝ)‖) ^ (-((d:ℝ) + 1))) := fun R hR R' hR' le => by
    set l' := (1 / 2 : ℝ) ^ R'.1 with hl'
    set l := (1 / 2 : ℝ) ^ R.1 with hl
    have l0 : 0 < l := by positivity
    have l0' : 0 < l' := by positivity
    have ll : l' ≤ l := pow_le_pow_of_le_one (by norm_num) (by norm_num) le
    rcases (dyad R'.1 R'.2).eq_empty_or_nonempty with em | ⟨y₀, hy₀⟩
    · refine ⟨0, fun S _ _ => ?_⟩
      simp only [E, pairTerm, em]; simp only [Measure.restrict_empty, integral_zero_measure, sub_zero, integral_zero, abs_zero]
      have := w0 R'; positivity
    refine ⟨(2:ℝ) ^ R.1 • y₀, fun S hS eS => ?_⟩
    set n := ‖(2:ℝ) ^ R.1 • y₀ - fun i => (S.2 i : ℝ)‖ with hn
    have n0 : 0 ≤ n := norm_nonneg _
    have g : ∀ x ∈ dyad S.1 S.2, |∫ y in dyad R'.1 R'.2, h (x - y) ∂ρ - ∫ y in dyad R'.1 R'.2, h (x - y) ∂β| ≤ C * w R' * l' ^ q * (4 ^ p * (1 + n) ^ (-((d:ℝ) + 1))) := fun x hx => by
      have f := far ρ β (dyad R'.1 R'.2) l' (dyad_meas _ _) (dyad_convex _ _) l0' (fun y hy y' hy' => dyad_size hy hy') (M R' hR') x
      refine f.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg C0.le (w0 R')) (by positivity)))
      have D : l * (n - 2) ≤ Metric.infDist x (dyad R'.1 R'.2) := by
        refine (Metric.le_infDist ⟨y₀, hy₀⟩).2 fun y hy => ?_
        rw [dist_eq_norm]
        rw [eS] at hx
        have b1 := dyad_near hx
        have b2 := (dyad_size hy₀ hy).trans ll
        have two : l * 2 ^ R.1 = 1 := by rw [hl, ← mul_pow]; norm_num
        have b3 : n ≤ 2 ^ R.1 * ‖x - y‖ + 2 ^ R.1 * ‖y₀ - y‖ + 1 := by
          have e : (2:ℝ) ^ R.1 • y₀ - (fun i => (S.2 i : ℝ)) = -((2:ℝ) ^ R.1 • (x - y)) + (2:ℝ) ^ R.1 • (y₀ - y) + ((2:ℝ) ^ R.1 • x - fun i => (S.2 i : ℝ)) := by simp only [smul_sub]; abel
          have pn : ‖(2:ℝ) ^ R.1‖ = 2 ^ R.1 := Real.norm_of_nonneg (by positivity)
          rw [hn, e]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) b1)
          rw [norm_neg, norm_smul, norm_smul, pn]
        have b4 := mul_le_mul_of_nonneg_left b3 l0.le
        have b5 : l * (2 ^ R.1 * ‖x - y‖ + 2 ^ R.1 * ‖y₀ - y‖ + 1) = ‖x - y‖ + ‖y₀ - y‖ + l := by linear_combination (‖x - y‖ + ‖y₀ - y‖) * two
        linarith
      have mono : l' / max l' (Metric.infDist x (dyad R'.1 R'.2)) ≤ l / max l (Metric.infDist x (dyad R'.1 R'.2)) := by
        have D0 : 0 ≤ Metric.infDist x (dyad R'.1 R'.2) := Metric.infDist_nonneg
        generalize Metric.infDist x (dyad R'.1 R'.2) = D at D0 ⊢
        rw [div_le_div_iff₀ (l0'.trans_le (le_max_left _ _)) (l0.trans_le (le_max_left _ _))]
        rcases le_total l D with h | h
        · rw [max_eq_right h, max_eq_right (ll.trans h)]; exact mul_le_mul_of_nonneg_right ll D0
        · rw [max_eq_left h]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) l0.le
      exact (Real.rpow_le_rpow (by positivity) mono (by linarith)).trans (decay l0 n0 D (by linarith) p1)
    set G := C * w R' * l' ^ q * (4 ^ p * (1 + n) ^ (-((d:ℝ) + 1))) with hG
    have k1 : |E S R'| ≤ 2 * (G * w S) := by
      have a1 := norm_setIntegral_le_of_norm_le_const (μ := ρ) (f := fun x => ∫ y in dyad R'.1 R'.2, h (x - y) ∂ρ - ∫ y in dyad R'.1 R'.2, h (x - y) ∂β) (C := G) (measure_lt_top _ (dyad S.1 S.2)) g
      have a2 := norm_setIntegral_le_of_norm_le_const (μ := β) (f := fun x => ∫ y in dyad R'.1 R'.2, h (x - y) ∂ρ - ∫ y in dyad R'.1 R'.2, h (x - y) ∂β) (C := G) (measure_lt_top _ (dyad S.1 S.2)) g
      rw [(M S hS).mass] at a1
      refine (abs_sub _ _).trans ?_
      rw [Real.norm_eq_abs] at a1 a2
      change _ ≤ 2 * (G * β.real (dyad S.1 S.2)); linarith
    have k2 : w S * l ^ q ≤ τ := by rw [hl, ← eS]; exact A.mass S hS
    have k3 : l' ^ q = l ^ q * t ^ (R'.1 - R.1) := by rw [hl', hl, side_pow, side_pow, ← pow_add]; congr 1; omega
    refine k1.trans ?_
    calc _ = 2 * C * 4 ^ p * w R' * t ^ (R'.1 - R.1) * (1 + n) ^ (-((d:ℝ) + 1)) * (w S * l ^ q) := by rw [hG, k3]; ring
      _ ≤ 2 * C * 4 ^ p * w R' * t ^ (R'.1 - R.1) * (1 + n) ^ (-((d:ℝ) + 1)) * τ := mul_le_mul_of_nonneg_left k2 (by have := w0 R'; positivity)
      _ = _ := by ring
  -- all larger cells for one smaller cell
  have col : ∀ R' ∈ P, ∑ R ∈ P.filter (fun R => R.1 ≤ R'.1), |E R R'| ≤ 2 * C * 4 ^ p * L * (1 / (1 - t)) * τ * w R' := fun R' hR' => by
    have lev : ∀ k ∈ range (R'.1 + 1), ∑ R ∈ (P.filter fun R => R.1 ≤ R'.1) with R.1 = k, |E R R'| ≤ 2 * C * 4 ^ p * τ * w R' * L * t ^ (R'.1 - k) := fun k hk => by
      have hk' : k ≤ R'.1 := by have := mem_range.1 hk; omega
      rcases ((P.filter fun R => R.1 ≤ R'.1).filter fun R => R.1 = k).eq_empty_or_nonempty with em | ⟨R, hR⟩
      · rw [em, sum_empty]; have := w0 R'; positivity
      obtain ⟨a1, a2⟩ := mem_filter.1 hR
      obtain ⟨a3, a4⟩ := mem_filter.1 a1
      obtain ⟨X, hX⟩ := pair R a3 R' hR' a4
      have inj : Set.InjOn (fun S : ℕ × (Fin d → ℕ) => S.2) (((P.filter fun R => R.1 ≤ R'.1).filter fun R => R.1 = k : Finset (ℕ × (Fin d → ℕ))) : Set (ℕ × (Fin d → ℕ))) := fun S hS S' hS' e =>
        Prod.ext ((mem_filter.1 hS).2.trans (mem_filter.1 hS').2.symm) e
      calc _ ≤ ∑ S ∈ (P.filter fun R => R.1 ≤ R'.1) with S.1 = k, 2 * C * 4 ^ p * τ * w R' * t ^ (R'.1 - k) * (1 + ‖X - fun i => (S.2 i : ℝ)‖) ^ (-((d:ℝ) + 1)) := sum_le_sum fun S hS => by
            obtain ⟨b1, b2⟩ := mem_filter.1 hS
            have := hX S (mem_filter.1 b1).1 (b2.trans a2.symm)
            rwa [a2] at this
        _ = 2 * C * 4 ^ p * τ * w R' * t ^ (R'.1 - k) * ∑ z ∈ ((P.filter fun R => R.1 ≤ R'.1).filter fun R => R.1 = k).image fun S => S.2, (1 + ‖X - fun i => (z i : ℝ)‖) ^ (-((d:ℝ) + 1)) := by rw [← mul_sum, sum_image inj]
        _ ≤ 2 * C * 4 ^ p * τ * w R' * t ^ (R'.1 - k) * L := mul_le_mul_of_nonneg_left (hL _ _) (by have := w0 R'; positivity)
        _ = _ := by ring
    rw [← sum_fiberwise_of_maps_to (t := range (R'.1 + 1)) (g := fun R => R.1) fun R hR => mem_range.2 (by have := (mem_filter.1 hR).2; omega)]
    refine (sum_le_sum lev).trans ?_
    rw [← mul_sum]
    have ref : ∑ k ∈ range (R'.1 + 1), t ^ (R'.1 - k) = ∑ k ∈ range (R'.1 + 1), t ^ k := by
      rw [← sum_range_reflect (fun k => t ^ k)]; exact sum_congr rfl fun k _ => by congr 1
    have gs := geo_tail t0 t1 (range (R'.1 + 1)) 0 fun k _ => Nat.zero_le _
    rw [pow_zero, one_mul] at gs
    rw [ref]
    calc _ ≤ 2 * C * 4 ^ p * τ * w R' * L * (1 / (1 - t)) := mul_le_mul_of_nonneg_left gs (by have := w0 R'; positivity)
      _ = _ := by ring
  change |∫ x, ∫ y, h (x - y) ∂ρ ∂ρ - 2 * ∫ x, ∫ y, h (x - y) ∂β ∂ρ + ∫ x, ∫ y, h (x - y) ∂β ∂β| ≤ _
  rw [whole]
  have half : ∑ R ∈ P, ∑ R' ∈ P, (if R.1 ≤ R'.1 then |E R R'| else 0) ≤ 2 * C * 4 ^ p * L * (1 / (1 - t)) * τ := by
    rw [sum_comm]
    calc _ ≤ ∑ R' ∈ P, 2 * C * 4 ^ p * L * (1 / (1 - t)) * τ * w R' := sum_le_sum fun R' hR' => by rw [← sum_filter]; exact col R' hR'
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) A.total
  calc _ ≤ ∑ R ∈ P, ∑ R' ∈ P, |E R R'| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ R ∈ P, ∑ R' ∈ P, ((if R.1 ≤ R'.1 then |E R R'| else 0) + if R'.1 ≤ R.1 then |E R' R| else 0) := sum_le_sum fun R _ => sum_le_sum fun R' _ => by
        rcases le_total R.1 R'.1 with g | g
        · rw [if_pos g]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
        · rw [if_pos g, sym R R']; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    _ = ∑ R ∈ P, ∑ R' ∈ P, (if R.1 ≤ R'.1 then |E R R'| else 0) + ∑ R ∈ P, ∑ R' ∈ P, (if R.1 ≤ R'.1 then |E R R'| else 0) := by
        simp only [sum_add_distrib]; congr 1; exact sum_comm
    _ ≤ _ := by linarith

/-- **Laws that match on adaptive cells, one function.** Let `h` be smooth away from zero and homogeneous of degree `a` with `0 < a ≤ 2`. Two probability laws on `[0, 1) ^ d` have the same moments of degree at most
`d + 2` on the adaptive cells with exponent `a / 2`. Then the integrals of `h (x - y)` differ by at most `C m ^ (-(1 + a / d))`, for every `x`. -/
theorem matched_function (hd : 1 ≤ d) {h : (Fin d → ℝ) → ℝ} {a : ℝ} (H : Homog h a) (a0 : 0 < a) (a2 : a ≤ 2) : ∃ C, 0 < C ∧ ∀ (ρ β : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure β],
    (∀ᵐ x ∂ρ, x ∈ halfCube d) → (∀ᵐ x ∂β, x ∈ halfCube d) → ∀ (m : ℕ) (P : Finset (ℕ × (Fin d → ℕ))), 1 ≤ m → Adapted β (a / 2) m P → (∀ R ∈ P, Matches ρ β (dyad R.1 R.2) (d + 2)) →
    ∀ x, |∫ y, h (x - y) ∂ρ - ∫ y, h (x - y) ∂β| ≤ C * (m:ℝ) ^ (-(1 + a / d)) := by
  classical
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨C, C0, far⟩ := far_cell H a0.le (s := d + 2) (by push_cast; linarith)
  obtain ⟨L, L0, hL⟩ := lattice_sum_next hd
  set p : ℝ := ((d + 2 : ℕ) : ℝ) + 1 - a with hp
  have p1 : (d:ℝ) + 1 ≤ p := by rw [hp]; push_cast; linarith
  set t := (1 / 2 : ℝ) ^ (a / 2) with ht
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have u0 : 0 < 1 - t := by linarith
  refine ⟨C * 4 ^ p * L * (1 / (1 - t)), by positivity, fun ρ β _ _ hρ hβ m P hm A M x => ?_⟩
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  set τ := (m:ℝ) ^ (-(1 + a / 2 / d)) with hτ
  have τ0 : 0 < τ := by positivity
  have one : ∀ R ∈ P, |∫ y in dyad R.1 R.2, h (x - y) ∂ρ - ∫ y in dyad R.1 R.2, h (x - y) ∂β| ≤ C * 4 ^ p * τ * t ^ R.1 * (1 + ‖(2:ℝ) ^ R.1 • x - fun i => (R.2 i : ℝ)‖) ^ (-((d:ℝ) + 1)) := fun R hR => by
    set l := (1 / 2 : ℝ) ^ R.1 with hl
    have l0 : 0 < l := by positivity
    set n := ‖(2:ℝ) ^ R.1 • x - fun i => (R.2 i : ℝ)‖ with hn
    have n0 : 0 ≤ n := norm_nonneg _
    rcases (dyad R.1 R.2).eq_empty_or_nonempty with em | ne
    · rw [em]; simp only [Measure.restrict_empty, integral_zero_measure, sub_zero, abs_zero]; positivity
    have f := far ρ β (dyad R.1 R.2) l (dyad_meas _ _) (dyad_convex _ _) l0 (fun y hy y' hy' => dyad_size hy hy') (M R hR) x
    have D : l * (n - 2) ≤ Metric.infDist x (dyad R.1 R.2) := by
      refine (Metric.le_infDist ne).2 fun y hy => ?_
      rw [dist_eq_norm]
      have b1 := dyad_near hy
      have two : l * 2 ^ R.1 = 1 := by rw [hl, ← mul_pow]; norm_num
      have b3 : n ≤ 2 ^ R.1 * ‖x - y‖ + 1 := by
        have e : (2:ℝ) ^ R.1 • x - (fun i => (R.2 i : ℝ)) = (2:ℝ) ^ R.1 • (x - y) + ((2:ℝ) ^ R.1 • y - fun i => (R.2 i : ℝ)) := by simp only [smul_sub]; abel
        have pn : ‖(2:ℝ) ^ R.1‖ = 2 ^ R.1 := Real.norm_of_nonneg (by positivity)
        rw [hn, e]
        refine (norm_add_le _ _).trans (add_le_add ?_ b1)
        rw [norm_smul, pn]
      have b4 := mul_le_mul_of_nonneg_left b3 l0.le
      have b5 : l * (2 ^ R.1 * ‖x - y‖ + 1) = ‖x - y‖ + l := by linear_combination ‖x - y‖ * two
      linarith
    have w0 : 0 ≤ β.real (dyad R.1 R.2) := measureReal_nonneg
    have k2 : β.real (dyad R.1 R.2) * l ^ (a / 2) ≤ τ := A.mass R hR
    have k3 : l ^ a = l ^ (a / 2) * t ^ R.1 := by rw [ht, ← side_pow, ← hl, ← Real.rpow_add l0]; congr 1; ring
    calc _ ≤ _ := f
      _ ≤ C * β.real (dyad R.1 R.2) * l ^ a * (4 ^ p * (1 + n) ^ (-((d:ℝ) + 1))) := mul_le_mul_of_nonneg_left (decay l0 n0 D (by linarith) p1) (by positivity)
      _ = C * 4 ^ p * t ^ R.1 * (1 + n) ^ (-((d:ℝ) + 1)) * (β.real (dyad R.1 R.2) * l ^ (a / 2)) := by rw [k3]; ring
      _ ≤ C * 4 ^ p * t ^ R.1 * (1 + n) ^ (-((d:ℝ) + 1)) * τ := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring
  rw [A.sum hρ (point_int H a0.le hρ x), A.sum hβ (point_int H a0.le hβ x), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [← sum_fiberwise_of_maps_to (t := P.image fun R => R.1) (g := fun R => R.1) fun R hR => mem_image_of_mem _ hR]
  have lev : ∀ k ∈ P.image fun R => R.1, ∑ R ∈ P with R.1 = k, C * 4 ^ p * τ * t ^ R.1 * (1 + ‖(2:ℝ) ^ R.1 • x - fun i => (R.2 i : ℝ)‖) ^ (-((d:ℝ) + 1)) ≤ C * 4 ^ p * τ * L * t ^ k := fun k _ => by
    have inj : Set.InjOn (fun S : ℕ × (Fin d → ℕ) => S.2) ((P.filter fun R => R.1 = k : Finset (ℕ × (Fin d → ℕ))) : Set (ℕ × (Fin d → ℕ))) := fun S hS S' hS' e =>
      Prod.ext ((mem_filter.1 hS).2.trans (mem_filter.1 hS').2.symm) e
    calc _ = ∑ R ∈ P with R.1 = k, C * 4 ^ p * τ * t ^ k * (1 + ‖(2:ℝ) ^ k • x - fun i => (R.2 i : ℝ)‖) ^ (-((d:ℝ) + 1)) := sum_congr rfl fun R hR => by rw [(mem_filter.1 hR).2]
      _ = C * 4 ^ p * τ * t ^ k * ∑ z ∈ (P.filter fun R => R.1 = k).image fun S => S.2, (1 + ‖(2:ℝ) ^ k • x - fun i => (z i : ℝ)‖) ^ (-((d:ℝ) + 1)) := by rw [← mul_sum, sum_image inj]
      _ ≤ C * 4 ^ p * τ * t ^ k * L := mul_le_mul_of_nonneg_left (hL _ _) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum lev).trans ?_
  rw [← mul_sum]
  rcases P.eq_empty_or_nonempty with em | ne
  · rw [em, image_empty, sum_empty, mul_zero]; positivity
  obtain ⟨R₀, hR₀, least⟩ := P.exists_min_image (fun R => R.1) ne
  have gs := geo_tail t0 t1 (P.image fun R => R.1) R₀.1 fun k hk => by obtain ⟨R, hR, rfl⟩ := mem_image.1 hk; exact least R hR
  have first : t ^ R₀.1 ≤ (m:ℝ) ^ (-(a / 2 / d)) := by
    rw [ht, ← side_pow]
    calc _ ≤ ((m:ℝ) ^ (-(1 / (d:ℝ)))) ^ (a / 2) := Real.rpow_le_rpow (by positivity) (A.side R₀ hR₀) (by positivity)
      _ = _ := by rw [← Real.rpow_mul m0.le]; congr 1; ring
  have e : (m:ℝ) ^ (-(1 + a / d)) = τ * (m:ℝ) ^ (-(a / 2 / d)) := by rw [hτ, ← Real.rpow_add m0]; congr 1; ring
  rw [e]
  calc _ ≤ C * 4 ^ p * τ * L * ((m:ℝ) ^ (-(a / 2 / d)) * (1 / (1 - t))) := by
        refine mul_le_mul_of_nonneg_left (gs.trans ?_) (by positivity); gcongr
    _ = _ := by ring

lemma field_homog (q : ℝ) (i : Fin d) : Homog (fun z : Fin d → ℝ => powerField q z i) (q - 1) := by
  refine ⟨fun z hz n => ?_, fun t t0 z => ?_⟩
  · change ContDiffAt ℝ n (fun z : Fin d → ℝ => euclid z ^ (q - 2) * z i) z
    exact ((euclid_smooth hz n).rpow_const_of_ne (euclid_pos hz).ne').mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.contDiffAt
  · change euclid (t • z) ^ (q - 2) * (t * z i) = t ^ (q - 1) * (euclid z ^ (q - 2) * z i)
    rw [euclid_scale t0, Real.mul_rpow t0.le (euclid_nonneg z), show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one t0.ne']; ring

/-- **Laws that match on adaptive cells, field.** Let `1 < q < 2` and `Φ z = |z| ^ (q - 2) z`. Two probability laws on `[0, 1) ^ d` have the same moments of degree at most `d + 2` on the adaptive cells with exponent
`(q - 1) / 2`. Then the field of the difference is at most `C m ^ (-(1 + (q - 1) / d))`, at every place. -/
theorem matched_field (hd : 1 ≤ d) (h1 : 1 < q) (h2 : q < 2) : ∃ C, 0 < C ∧ ∀ (ρ β : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure β],
    (∀ᵐ x ∂ρ, x ∈ halfCube d) → (∀ᵐ x ∂β, x ∈ halfCube d) → ∀ (m : ℕ) (P : Finset (ℕ × (Fin d → ℕ))), 1 ≤ m → Adapted β ((q - 1) / 2) m P → (∀ R ∈ P, Matches ρ β (dyad R.1 R.2) (d + 2)) →
    ∀ x, euclid (fun i => ∫ y, powerField q (x - y) i ∂ρ - ∫ y, powerField q (x - y) i ∂β) ≤ C * (m:ℝ) ^ (-(1 + (q - 1) / d)) := by
  have ex := fun i : Fin d => matched_function hd (field_homog q i) (by linarith) (by linarith)
  choose C C0 hC using ex
  have S0 : ∀ i, C i ≤ ∑ j, C j := fun i => single_le_sum (fun j _ => (C0 j).le) (mem_univ i)
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have p : 0 < ∑ j, C j := (C0 ⟨0, hd⟩).trans_le (S0 _)
  refine ⟨d * ∑ j, C j, by positivity, fun ρ β _ _ hρ hβ m P hm A M x => (euclid_le_sup hd _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) d0.le
  exact (hC i ρ β hρ hβ m P hm A M x).trans (mul_le_mul_of_nonneg_right (S0 i) (by positivity))

end BlendAudit
