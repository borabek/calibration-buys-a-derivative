import BlendAudit.SecondCut

/-!
# Near is the same as unbiased

For a quadratic form, let `r` be the least mean of the form over random blends of at most `k` groups with mean `w`. Then there is a blend `x` such that every blend of at most `k` groups of `x`
keeps the distance `r` from `x`. So the worst case over all families is the same for the nearest sparse blend and for a random sparse blend with the right mean.
-/

open Finset

namespace BlendAudit

/-- A sum over a type is the sum over a larger type of the extension by zero. -/
lemma sum_extend {A B V : Type*} [Fintype A] [Fintype B] [AddCommMonoid V] (e : A ↪ B) (f : A → V) : ∑ i, Function.extend e f 0 i = ∑ a, f a := by
  classical
  rw [← Finset.sum_subset (subset_univ (univ.map e)) fun i _ hi => ?_, sum_map]
  · exact sum_congr rfl fun a _ => e.injective.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi (by simp [← ha])

/-- The convex hull of a compact set in a space of finite dimension is compact. -/
lemma hull_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  set d := Module.finrank ℝ E + 1
  let φ : (Fin d → ℝ) × (Fin d → E) → E := fun q => ∑ i, q.1 i • q.2 i
  have hφ : Continuous φ := by fun_prop
  have hc : IsCompact (stdSimplex ℝ (Fin d) ×ˢ Set.univ.pi fun _ : Fin d => K) := (isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hK)
  convert hc.image hφ using 1
  ext y; constructor
  · intro hy
    obtain ⟨A, fA, z, π, hz, hi, h0, h1, h2⟩ := eq_pos_convex_span_of_mem_convexHull hy
    have hd : Fintype.card A ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
    refine ⟨(Function.extend e π 0, Function.extend e z fun _ => p), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
    · by_cases h : ∃ a, e a = i
      · obtain ⟨a, rfl⟩ := h; simp only [e.injective.extend_apply]; exact (h0 a).le
      · simp only [Function.extend_apply' _ _ _ h]; exact le_rfl
    · rw [← h1]; exact sum_extend e π
    · by_cases h : ∃ a, e a = i
      · obtain ⟨a, rfl⟩ := h; simp only [e.injective.extend_apply]; exact hz ⟨a, rfl⟩
      · simp only [Function.extend_apply' _ _ _ h]; exact hp
    · rw [← h2, ← sum_extend e fun a => π a • z a]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : ∃ a, e a = i
      · obtain ⟨a, rfl⟩ := h; simp only [e.injective.extend_apply]
      · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_smul]
  · rintro ⟨q, ⟨⟨h0, h1⟩, hq⟩, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun i _ => h0 i) h1 fun i _ => subset_convexHull ℝ K (hq i trivial)

section draws
variable {ι : Type*} [Fintype ι]

/-- A quadratic form of the weights. -/
def gram (G : ι → ι → ℝ) (d : ι → ℝ) : ℝ := ∑ i, ∑ j, d i * d j * G i j

/-- A random blend of at most `k` groups with mean `w`. -/
structure IsDraw {T : Type*} [Fintype T] (k : ℕ) (w : ι → ℝ) (ρ : T → ℝ) (V : T → ι → ℝ) : Prop where
  law : IsBlend ρ
  sparse : ∀ t, IsBlend (V t) ∧ (supp (V t)).card ≤ k
  mean : ∀ i, ∑ t, ρ t * V t i = w i

lemma gram_continuous (G : ι → ι → ℝ) : Continuous (gram G) := by unfold gram; fun_prop

lemma gram_line (G : ι → ι → ℝ) (a b : ι → ℝ) (s : ℝ) : gram G (fun i => a i + s * b i) = gram G a + s * (∑ i, ∑ j, (a i * b j + b i * a j) * G i j) + s ^ 2 * gram G b := by
  unfold gram
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma blends_compact : IsCompact {v : ι → ℝ | IsBlend v} := by
  have : {v : ι → ℝ | IsBlend v} = stdSimplex ℝ ι := by ext v; simp only [stdSimplex, IsBlend, Set.mem_setOf_eq]
  rw [this]; exact isCompact_stdSimplex ℝ ι

lemma sparse_compact (k : ℕ) : IsCompact {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ k} := by
  classical
  have : {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ k} = ⋃ s ∈ (univ.filter fun s : Finset ι => s.card ≤ k), {v | IsBlend v} ∩ {v | ∀ i, i ∉ s → v i = 0} := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_filter, mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, b⟩; exact ⟨supp v, b, a, fun i hi => by simpa [supp] using hi⟩
    · rintro ⟨s, b, a, c⟩
      refine ⟨a, (card_le_card fun i hi => ?_).trans b⟩
      by_contra h; simp only [supp, mem_filter, mem_univ, true_and] at hi; exact hi (c i h)
  rw [this]
  refine (Finset.finite_toSet _).isCompact_biUnion fun s _ => blends_compact.inter_right ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

/-- One step of the proof: a point below the hull is separated from it by the graph of an affine function, and the minimiser `x` of the difference keeps its distance. -/
lemma keep_distance (G : ι → ι → ℝ) (k : ℕ) {w : ι → ℝ} (hw : IsBlend w) {r s : ℝ} (hs : s < r)
    (inn : (w, r) ∈ convexHull ℝ ((fun v => (v, gram G (fun i => v i - w i))) '' {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ k}))
    (out : (w, s) ∉ convexHull ℝ ((fun v => (v, gram G (fun i => v i - w i))) '' {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ k})) :
    ∃ x, IsBlend x ∧ ∀ v, IsBlend v → (supp v).card ≤ k → (∀ i, x i = 0 → v i = 0) → s ≤ gram G (fun i => v i - x i) := by
  classical
  set q : (ι → ℝ) → ℝ := fun v => gram G (fun i => v i - w i) with hq
  have qc : Continuous q := (gram_continuous G).comp (by fun_prop)
  have comp := hull_compact ((sparse_compact (ι := ι) k).image (f := fun v => (v, q v)) (by fun_prop))
  obtain ⟨f, u, fu, uf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) comp.isClosed out
  set μ := f (0, 1) with hμ
  let l : (ι → ℝ) → ℝ := fun v => f (v, 0)
  have lc : Continuous l := by fun_prop
  have split : ∀ v y, f (v, y) = l v + y * μ := fun v y => by
    have : ((v, y) : (ι → ℝ) × ℝ) = (v, 0) + y • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have a := uf _ inn
  rw [split] at fu a
  have μ0 : 0 < μ := by nlinarith
  obtain ⟨x, hx, mx⟩ := (blends_compact (ι := ι)).exists_isMinOn ⟨w, hw⟩ (f := fun v => μ * q v + l v) (by fun_prop)
  have qw : q w = 0 := by simp [hq, gram]
  have xw : μ * q x + l x ≤ l w := by have := mx (show w ∈ {v | IsBlend v} from hw); simpa [qw] using this
  refine ⟨x, hx, fun v hv hk h0 => ?_⟩
  have b := uf _ (subset_convexHull ℝ _ ⟨v, ⟨hv, hk⟩, rfl⟩)
  rw [split] at b
  -- the line through `x` and `v` can be continued a little beyond `x`
  set c := ∑ i, ∑ j, ((x i - w i) * (v j - x j) + (v i - x i) * (x j - w j)) * G i j with hc
  set Q := gram G (fun i => v i - x i) with hQ
  have line : ∀ e : ℝ, μ * q (fun i => x i + e * (v i - x i)) + l (fun i => x i + e * (v i - x i)) = μ * q x + l x + e * (μ * c + (l v - l x)) + e ^ 2 * (μ * Q) := fun e => by
    have h1 : q (fun i => x i + e * (v i - x i)) = q x + e * c + e ^ 2 * Q := by
      rw [hQ, hc, hq]; simp only; rw [← gram_line]; congr 1; funext i; ring
    have h2 : l (fun i => x i + e * (v i - x i)) = l x + e * (l v - l x) := by
      have : (((fun i => x i + e * (v i - x i)), 0) : (ι → ℝ) × ℝ) = (x, 0) + e • ((v, 0) - (x, 0)) := by ext <;> simp
      simp only [l]; rw [this, map_add, map_smul, map_sub, smul_eq_mul]
    rw [h1, h2]; ring
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 ≤ e → e ≤ δ → IsBlend fun i => x i + -e * (v i - x i) := by
    have pos : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 ≤ e → e ≤ δ → 0 ≤ x i + -e * (v i - x i) := fun i => by
      rcases (hx.1 i).eq_or_lt with h | h
      · exact ⟨1, one_pos, fun e _ _ => by rw [← h, h0 i h.symm]; simp⟩
      · refine ⟨x i, h, fun e e0 e1 => ?_⟩
        have : v i ≤ 1 := hv.2 ▸ single_le_sum (fun j _ => hv.1 j) (mem_univ i)
        nlinarith [hv.1 i, hx.1 i, mul_le_mul_of_nonneg_left this e0]
    choose d d0 hd using pos
    have ne : (univ : Finset ι).Nonempty := by
      by_contra h; have := hw.2; rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at this; exact zero_ne_one this
    refine ⟨univ.inf' ne d, (lt_inf'_iff ne).2 fun i _ => d0 i, fun e e0 e1 => ⟨fun i => hd i e e0 (e1.trans (inf'_le _ (mem_univ i))), ?_⟩⟩
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hx.2, hv.2]; ring
  have flat : μ * c + (l v - l x) ≤ 0 := by
    by_contra h; push Not at h
    set g := μ * c + (l v - l x)
    set e := min δ (g / (|μ * Q| + 1)) with he
    have p : 0 < |μ * Q| + 1 := by positivity
    have e0 : 0 < e := lt_min δ0 (div_pos h p)
    have e1 : e * (|μ * Q| + 1) ≤ g := by rw [← le_div_iff₀ p]; exact min_le_right _ _
    have m := mx (show (fun i => x i + -e * (v i - x i)) ∈ {v | IsBlend v} from hδ e e0.le (min_le_left _ _))
    simp only [Set.mem_setOf_eq] at m; rw [line] at m
    nlinarith [le_abs_self (μ * Q), mul_le_mul_of_nonneg_left (le_abs_self (μ * Q)) (sq_nonneg e), mul_le_mul_of_nonneg_left e1 e0.le, mul_pos e0 e0]
  have one := line 1
  have : (fun i => x i + 1 * (v i - x i)) = v := by funext i; ring
  rw [this] at one
  have : μ * s < μ * Q := by nlinarith
  exact (lt_of_mul_lt_mul_left this μ0.le).le

/-- **Near is the same as unbiased.** Some random blend of at most `k` groups with mean `w` has the least mean `r` of the quadratic form, and there is a blend `x` such that every blend of at most `k`
groups of `x` keeps the distance `r` from `x`. -/
theorem near_unbiased (G : ι → ι → ℝ) {k : ℕ} (hk : 1 ≤ k) {w : ι → ℝ} (hw : IsBlend w) :
    ∃ r, (∃ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V ∧ ∑ t, ρ t * gram G (fun i => V t i - w i) = r) ∧
      (∀ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V → r ≤ ∑ t, ρ t * gram G (fun i => V t i - w i)) ∧
      ∃ x, IsBlend x ∧ ∀ v, IsBlend v → (supp v).card ≤ k → (∀ i, x i = 0 → v i = 0) → r ≤ gram G (fun i => v i - x i) := by
  classical
  set q : (ι → ℝ) → ℝ := fun v => gram G (fun i => v i - w i) with hq
  have qc : Continuous q := (gram_continuous G).comp (by fun_prop)
  set K := (fun v => (v, q v)) '' {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ k} with hK
  have comp : IsCompact (convexHull ℝ K) := hull_compact ((sparse_compact (ι := ι) k).image (by fun_prop))
  have into : ∀ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V → (w, ∑ t, ρ t * q (V t)) ∈ convexHull ℝ K := fun n ρ V h => by
    have := (convex_convexHull ℝ K).sum_mem (t := univ) (fun t _ => h.law.1 t) h.law.2 fun t _ => subset_convexHull ℝ K ⟨V t, h.sparse t, rfl⟩
    convert this using 1
    ext i
    · simp only [Prod.fst_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact (h.mean i).symm
    · simp only [Prod.snd_sum, Prod.smul_mk, smul_eq_mul]
  have back : ∀ y, (w, y) ∈ convexHull ℝ K → ∃ (n : ℕ) (ρ : Fin n → ℝ) (V : Fin n → ι → ℝ), IsDraw k w ρ V ∧ ∑ t, ρ t * q (V t) = y := fun y hy => by
    obtain ⟨A, fA, z, π, hz, -, h0, h1, h2⟩ := eq_pos_convex_span_of_mem_convexHull hy
    have hz' : ∀ a, (IsBlend (z a).1 ∧ (supp (z a).1).card ≤ k) ∧ (z a).2 = q (z a).1 := fun a => by
      obtain ⟨v, hv, e⟩ := hz ⟨a, rfl⟩; rw [← e]; exact ⟨hv, rfl⟩
    let e := Fintype.equivFin A
    refine ⟨Fintype.card A, fun a => π (e.symm a), fun a => (z (e.symm a)).1, ⟨⟨fun a => (h0 _).le, ?_⟩, fun a => (hz' _).1, fun i => ?_⟩, ?_⟩
    · rw [← h1]; exact Equiv.sum_comp e.symm π
    · have := congrFun (congrArg Prod.fst h2) i
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]; exact Equiv.sum_comp e.symm fun a => π a * (z a).1 i
    · have := congrArg Prod.snd h2
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at this
      rw [← this, ← Equiv.sum_comp e.symm fun a => π a * (z a).2]; exact sum_congr rfl fun a _ => by rw [(hz' _).2]
  -- single groups give one random blend
  have some : ∃ y, (w, y) ∈ convexHull ℝ K := by
    let e := Fintype.equivFin ι
    refine ⟨_, into (Fintype.card ι) (fun a => w (e.symm a)) (fun a => Pi.single (e.symm a) 1) ⟨⟨fun a => hw.1 _, ?_⟩, fun a => ⟨⟨fun i => ?_, by simp⟩, ?_⟩, fun i => ?_⟩⟩
    · rw [← hw.2]; exact Equiv.sum_comp e.symm w
    · by_cases h : i = e.symm a
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · refine (card_le_card (t := {e.symm a}) fun i hi => ?_).trans (by simpa using hk)
      by_contra h; simp only [supp, mem_filter, mem_univ, true_and] at hi; exact hi (Pi.single_eq_of_ne (by simpa using h) _)
    · rw [Equiv.sum_comp e.symm fun a => w a * (Pi.single a 1 : ι → ℝ) i]; simp [Pi.single_apply]
  set Y := {y : ℝ | (w, y) ∈ convexHull ℝ K} with hY
  have Yc : IsCompact Y := by
    have : Y = Prod.snd '' (convexHull ℝ K ∩ {p | p.1 = w}) := by
      ext y; constructor
      · intro h; exact ⟨(w, y), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
    rw [this]; exact (comp.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨r, hr, mr⟩ := Yc.exists_isLeast some
  refine ⟨r, back r hr, fun n ρ V h => mr (into n ρ V h), ?_⟩
  -- a limit of the blends that keep the distance `r - 1/(m+1)`
  have step : ∀ m : ℕ, ∃ x, IsBlend x ∧ ∀ v, IsBlend v → (supp v).card ≤ k → (∀ i, x i = 0 → v i = 0) → r - 1 / ((m:ℝ) + 1) ≤ gram G (fun i => v i - x i) := fun m => by
    have : r - 1 / ((m:ℝ) + 1) < r := by have : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
                                         linarith
    exact keep_distance G k hw this hr fun h => absurd (mr h) (not_le.2 this)
  choose X hX far using step
  obtain ⟨x, hx, φ, hφ, lim⟩ := (blends_compact (ι := ι)).tendsto_subseq hX
  refine ⟨x, hx, fun v hv hc h0 => ?_⟩
  have t1 : Filter.Tendsto (fun m => gram G (fun i => v i - X (φ m) i)) Filter.atTop (nhds (gram G (fun i => v i - x i))) :=
    ((gram_continuous G).comp (show Continuous fun y : ι → ℝ => fun i => v i - y i by fun_prop)).continuousAt.tendsto.comp lim
  have t2 : Filter.Tendsto (fun m => r - 1 / ((φ m : ℝ) + 1)) Filter.atTop (nhds r) := by
    simpa using tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  refine le_of_tendsto_of_tendsto t2 t1 ?_
  have ev : ∀ i, ∀ᶠ m in Filter.atTop, X (φ m) i = 0 → v i = 0 := fun i => by
    by_cases h : x i = 0
    · exact Filter.Eventually.of_forall fun _ _ => h0 i h
    · exact (((continuous_apply i).continuousAt.tendsto.comp lim).eventually_ne h).mono fun m hm e => absurd e hm
  exact (Filter.eventually_all.2 ev).mono fun m hm => far (φ m) v hv hc hm

end draws

end BlendAudit
