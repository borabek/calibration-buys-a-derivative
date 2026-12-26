import BlendAudit.ListRounding

/-!
# Several lists

The groups are split into lists, in any way. In each list the running weights are rounded without bias. The errors of the lists are added one after the other, and every new one is chosen so that the
mixed term with the sum so far does no harm. So the squared errors add up, whatever the overlaps between the lists, and the number of groups is that of a single list plus a constant for each list.
If the mean laws of the lists span few dimensions, few lists are enough to begin with.
-/

open Finset MeasureTheory

namespace BlendAudit

/-- The variation of the functions `Φ` along a list. -/
noncomputable def along (N : ℕ) (Φ : ℕ → ℝ → ℝ) (t : ℝ) : ℝ := ∑ g ∈ range N, |Φ (g + 1) t - Φ g t|

/-- **One more list.** `P` is the error so far, `ω` the weight of the list and `u` the weights inside it. -/
theorem list_step (N L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 2 ≤ m) (q : ℤ) (hq : (L:ℝ) * m = q) (ω : ℝ) (u : ℕ → ℝ) (u0 : ∀ g, 0 ≤ u g) (u1 : ∑ g ∈ range (N + 1), u g = 1)
    (Φ : ℕ → ℝ → ℝ) (hΦ : ∀ g, Nice (Φ g)) (P : ℝ → ℝ) (hP : Nice P) (l : ℕ → ℝ) :
    ∃ v : ℕ → ℝ, (∀ g < N + 1, 0 ≤ v g) ∧ ∑ g ∈ range (N + 1), v g = 1 ∧ (∀ g, u g = 0 → v g = 0) ∧ (((range (N + 1)).filter fun g => v g ≠ 0).card : ℝ) ≤ m + 3 * L + 1 ∧
      (∫ t in (0:ℝ)..1, (P t + ω * ∑ g ∈ range (N + 1), (v g - u g) * Φ g t) ^ 2) + ω * ∑ g ∈ range (N + 1), (v g - u g) * l g ≤
        (∫ t in (0:ℝ)..1, P t ^ 2) + (1 / 12 + 1 / (4 * L ^ 2)) * (ω ^ 2 / m ^ 2 * ∫ t in (0:ℝ)..1, along N Φ t ^ 2) := by
  classical
  have m0 : 0 < m := by linarith
  let h : ℕ → ℝ → ℝ := fun g t => if g < N then Φ (g + 1) t - Φ g t else 0
  let hl : ℕ → ℝ := fun g => if g < N then l (g + 1) - l g else 0
  have nh : ∀ g, Nice (h g) := fun g => by
    by_cases hg : g < N
    · have : h g = fun t => Φ (g + 1) t - Φ g t := by funext t; simp [h, hg]
      rw [this]; exact (hΦ _).sub (hΦ _)
    · have : h g = fun _ => 0 := by funext t; simp [h, hg]
      rw [this]; exact Nice.const 0
  have na : ∀ g, Nice fun t => |h g t| := fun g => by
    obtain ⟨a, C, hC⟩ := nh g
    exact ⟨a.abs, C, fun t => by rw [abs_abs]; exact hC t⟩
  have eT : ∀ t, ∑ g ∈ range (N + 1), |h g t| = along N Φ t := fun t => by
    rw [sum_range_succ, along]; simp only [h, lt_irrefl, if_false, abs_zero, add_zero]
    exact sum_congr rfl fun g hg => by rw [if_pos (mem_range.1 hg)]
  have nT : Nice (along N Φ) := by
    have : along N Φ = fun t => ∑ g ∈ range (N + 1), |h g t| := by funext t; exact (eT t).symm
    rw [this]; exact Nice.sum _ fun g _ => na g
  have T0 : ∀ t, 0 ≤ along N Φ t := fun t => sum_nonneg fun g _ => abs_nonneg _
  let X : ℕ → ℝ := fun g => m * ∑ i ∈ range g, u i
  have Xm : Monotone X := fun a b hab => mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hab) fun i _ _ => u0 i) m0.le
  have Xs : ∀ g, X (g + 1) - X g = m * u g := fun g => by simp only [X, sum_range_succ]; ring
  let c : ℕ → ℝ := fun g => ω ^ 2 / m ^ 2 * ∫ t in (0:ℝ)..1, along N Φ t * |h g t|
  let a : ℕ → ℝ := fun g => -(2 * ω / m) * (∫ t in (0:ℝ)..1, P t * h g t) - ω / m * hl g
  have c0 : ∀ g, 0 ≤ c g := fun g => mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (T0 t) (abs_nonneg _))
  obtain ⟨U, U0, Un, Um, Us, Uc, Ue⟩ := list_rounding (N + 1) L hL m hm q hq X (by simp [X]) (by simp [X, u1]) Xm c a c0
  let v : ℕ → ℝ := fun g => (U (g + 1) - U g) / m
  let e : ℕ → ℝ := fun g => U g - X g
  have e0 : e 0 = 0 := by simp [e, U0, X]
  have en : e (N + 1) = 0 := by simp only [e, Un]; simp [X, u1]
  have dv : ∀ g, v g - u g = (e (g + 1) - e g) / m := fun g => by
    have : u g = (X (g + 1) - X g) / m := by rw [Xs]; field_simp
    rw [this]; simp only [v, e]; ring
  have parts : ∀ F : ℕ → ℝ, ∑ g ∈ range (N + 1), (v g - u g) * F g = -(1 / m) * ∑ g ∈ range (N + 1), e (g + 1) * (if g < N then F (g + 1) - F g else 0) := fun F => by
    have p := by_parts e F e0 (N + 1)
    rw [en, zero_mul, zero_sub, sum_range_succ (fun g => e (g + 1) * (F (g + 1) - F g)), en, zero_mul, add_zero] at p
    have r : ∑ g ∈ range (N + 1), e (g + 1) * (if g < N then F (g + 1) - F g else 0) = ∑ g ∈ range N, e (g + 1) * (F (g + 1) - F g) := by
      rw [sum_range_succ]; simp only [lt_irrefl, if_false, mul_zero, add_zero]
      exact sum_congr rfl fun g hg => by rw [if_pos (mem_range.1 hg)]
    rw [r, neg_mul, ← mul_neg, ← p, mul_sum]
    exact sum_congr rfl fun g _ => by rw [dv]; ring
  refine ⟨v, fun g hg => div_nonneg (sub_nonneg.2 (Um g hg)) m0.le, ?_, fun g hg => ?_, ?_, ?_⟩
  · simp only [v]; rw [← sum_div, sum_range_sub, U0, Un, sub_zero, div_self m0.ne']
  · have : X (g + 1) = X g := by have := Xs g; rw [hg, mul_zero] at this; linarith
    simp only [v, Us _ _ this, sub_self, zero_div]
  · refine le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_)) Uc
    obtain ⟨h1, h2⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨h1, fun e => h2 (by simp only [v, e, sub_self, zero_div])⟩
  · have E : ∀ t, ω * ∑ g ∈ range (N + 1), (v g - u g) * Φ g t = -(ω / m) * ∑ g ∈ range (N + 1), e (g + 1) * h g t := fun t => by
      rw [parts fun g => Φ g t]; ring
    have pt : ∀ t, (P t + ω * ∑ g ∈ range (N + 1), (v g - u g) * Φ g t) ^ 2 ≤
        P t ^ 2 + ∑ g ∈ range (N + 1), (ω ^ 2 / m ^ 2 * e (g + 1) ^ 2 * (along N Φ t * |h g t|) + -(2 * ω / m) * e (g + 1) * (P t * h g t)) := fun t => by
      have w := weighted_square (N + 1) (fun g => e (g + 1)) fun g => h g t
      rw [eT] at w
      have w' := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ ω ^ 2 / m ^ 2)
      have s1 : ∑ g ∈ range (N + 1), (ω ^ 2 / m ^ 2 * e (g + 1) ^ 2 * (along N Φ t * |h g t|) + -(2 * ω / m) * e (g + 1) * (P t * h g t)) =
          ω ^ 2 / m ^ 2 * (along N Φ t * ∑ g ∈ range (N + 1), e (g + 1) ^ 2 * |h g t|) + -(2 * ω / m) * P t * ∑ g ∈ range (N + 1), e (g + 1) * h g t := by
        rw [sum_add_distrib, mul_sum, mul_sum, mul_sum]
        exact congrArg₂ _ (sum_congr rfl fun g _ => by ring) (sum_congr rfl fun g _ => by ring)
      rw [E, s1]
      have : (P t + -(ω / m) * ∑ g ∈ range (N + 1), e (g + 1) * h g t) ^ 2 =
          P t ^ 2 + (ω ^ 2 / m ^ 2 * (∑ g ∈ range (N + 1), e (g + 1) * h g t) ^ 2 + -(2 * ω / m) * P t * ∑ g ∈ range (N + 1), e (g + 1) * h g t) := by ring
      rw [this]; linarith
    have nE : Nice fun t => P t + ω * ∑ g ∈ range (N + 1), (v g - u g) * Φ g t := hP.add ((Nice.const _).mul (Nice.sum _ fun g _ => (Nice.const _).mul (hΦ g)))
    have n1 : ∀ g, Nice fun t => ω ^ 2 / m ^ 2 * e (g + 1) ^ 2 * (along N Φ t * |h g t|) := fun g => (Nice.const _).mul (nT.mul (na g))
    have n2 : ∀ g, Nice fun t => -(2 * ω / m) * e (g + 1) * (P t * h g t) := fun g => (Nice.const _).mul (hP.mul (nh g))
    have nP : Nice fun t => P t ^ 2 := by simpa only [sq] using hP.mul hP
    have I : ∫ t in (0:ℝ)..1, (P t + ω * ∑ g ∈ range (N + 1), (v g - u g) * Φ g t) ^ 2 ≤
        (∫ t in (0:ℝ)..1, P t ^ 2) + ∑ g ∈ range (N + 1), (c g * e (g + 1) ^ 2 + -(2 * ω / m) * (∫ t in (0:ℝ)..1, P t * h g t) * e (g + 1)) := by
      refine (intervalIntegral.integral_mono_on zero_le_one (by simpa only [sq] using (nE.mul nE).integrable)
        (nP.add (Nice.sum _ fun g _ => (n1 g).add (n2 g))).integrable fun t _ => pt t).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_add nP.integrable (Nice.sum _ fun g _ => (n1 g).add (n2 g)).integrable, intervalIntegral.integral_finsetSum fun g _ => ((n1 g).add (n2 g)).integrable]
      congr 1
      refine sum_congr rfl fun g _ => ?_
      rw [intervalIntegral.integral_add (n1 g).integrable (n2 g).integrable, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [c]; ring
    have lin : ω * ∑ g ∈ range (N + 1), (v g - u g) * l g = ∑ g ∈ range (N + 1), -(ω / m) * hl g * e (g + 1) := by
      rw [parts l, mul_sum, mul_sum]
      exact sum_congr rfl fun g _ => by simp only [hl]; ring
    have sc : ∑ g ∈ range (N + 1), c g = ω ^ 2 / m ^ 2 * ∫ t in (0:ℝ)..1, along N Φ t ^ 2 := by
      simp only [c]
      rw [← mul_sum, ← intervalIntegral.integral_finsetSum fun g _ => (nT.mul (na g)).integrable]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← mul_sum, eT, sq]
    rw [lin, ← sc]
    refine (add_le_add_left I _).trans ?_
    rw [add_assoc, ← sum_add_distrib]
    refine add_le_add_right (le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) Ue) _
    simp only [e, a]; ring

/-- `x² y` is at most the cube of the weighted mean. -/
lemma cube_mean {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 * y ≤ ((2 * x + y) / 3) ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ 8 * x + y)]

section lists
variable {κ : Type*} [Fintype κ] {n : κ → ℕ}

/-- The functions of list `c`, continued by zero. -/
noncomputable def inList (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (c : κ) (g : ℕ) (t : ℝ) : ℝ := if h : g < n c + 1 then F ⟨c, ⟨g, h⟩⟩ t else 0

/-- The squared variation along list `c`. -/
noncomputable def spanSq (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (c : κ) : ℝ := ∫ t in (0:ℝ)..1, (∑ i : Fin (n c), |F ⟨c, i.succ⟩ t - F ⟨c, i.castSucc⟩ t|) ^ 2

lemma spanSq_nonneg (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (c : κ) : 0 ≤ spanSq F c := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _

lemma along_listed (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (c : κ) (t : ℝ) : along (n c) (inList F c) t = ∑ i : Fin (n c), |F ⟨c, i.succ⟩ t - F ⟨c, i.castSucc⟩ t| := by
  rw [along, Finset.sum_range]
  refine sum_congr rfl fun i _ => ?_
  have a : (i:ℕ) + 1 < n c + 1 := by omega
  have b : (i:ℕ) < n c + 1 := by omega
  simp only [inList, dif_pos a, dif_pos b]; rfl

/-- One list, with weights on `Fin`. -/
lemma list_step_fin (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (hF : ∀ i, Nice (F i)) (c : κ) (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 2 ≤ m) (q : ℤ) (hq : (L:ℝ) * m = q) (ω : ℝ)
    {u : Fin (n c + 1) → ℝ} (hu : IsBlend u) (P : ℝ → ℝ) (hP : Nice P) (l : (Σ c, Fin (n c + 1)) → ℝ) :
    ∃ v : Fin (n c + 1) → ℝ, IsBlend v ∧ (∀ g, u g = 0 → v g = 0) ∧ ((supp v).card : ℝ) ≤ m + 3 * L + 1 ∧
      (∫ t in (0:ℝ)..1, (P t + ω * ∑ g, (v g - u g) * F ⟨c, g⟩ t) ^ 2) + ω * ∑ g, (v g - u g) * l ⟨c, g⟩ ≤
        (∫ t in (0:ℝ)..1, P t ^ 2) + (1 / 12 + 1 / (4 * L ^ 2)) * (ω ^ 2 / m ^ 2 * spanSq F c) := by
  classical
  let u' : ℕ → ℝ := fun i => if h : i < n c + 1 then u ⟨i, h⟩ else 0
  let l' : ℕ → ℝ := fun i => if h : i < n c + 1 then l ⟨c, ⟨i, h⟩⟩ else 0
  have ui : ∀ i : Fin (n c + 1), u' i = u i := fun i => dif_pos i.2
  have li : ∀ i : Fin (n c + 1), l' i = l ⟨c, i⟩ := fun i => dif_pos i.2
  have Fi : ∀ (i : Fin (n c + 1)) t, inList F c i t = F ⟨c, i⟩ t := fun i t => dif_pos i.2
  have nl : ∀ g, Nice (inList F c g) := fun g => by
    by_cases h : g < n c + 1
    · have : inList F c g = F ⟨c, ⟨g, h⟩⟩ := by funext t; exact dif_pos h
      rw [this]; exact hF _
    · have : inList F c g = fun _ => 0 := by funext t; exact dif_neg h
      rw [this]; exact Nice.const 0
  obtain ⟨v, v0, v1, vz, vc, ve⟩ := list_step (n c) L hL m hm q hq ω u' (fun i => by simp only [u']; split_ifs; exacts [hu.1 _, le_rfl])
    (by rw [Finset.sum_range]; simp only [ui]; exact hu.2) (inList F c) nl P hP l'
  refine ⟨fun i => v i, ⟨fun i => v0 i i.2, by rw [← v1, Finset.sum_range]⟩, fun g hg => vz g (by rw [ui, hg]), ?_, ?_⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun i : Fin (n c + 1) => (i : ℕ)) (fun i hi => ?_) fun a _ b _ h => Fin.ext h)) vc
    have : v i ≠ 0 := by simpa [supp] using hi
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]; exact ⟨i.2, this⟩
  · simp only [Finset.sum_range, ui, li, Fi, along_listed] at ve
    exact ve

/-- **The lists one after the other.** -/
theorem lists_step (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (hF : ∀ i, Nice (F i)) (L : ℕ) (hL : 1 ≤ L) (m : κ → ℝ) (hm : ∀ c, 2 ≤ m c) (q : κ → ℤ) (hq : ∀ c, (L:ℝ) * m c = q c) (ω : κ → ℝ)
    (u : ∀ c, Fin (n c + 1) → ℝ) (hu : ∀ c, IsBlend (u c)) (l : (Σ c, Fin (n c + 1)) → ℝ) (s : Finset κ) :
    ∃ v : ∀ c, Fin (n c + 1) → ℝ, (∀ c, IsBlend (v c)) ∧ (∀ c g, u c g = 0 → v c g = 0) ∧ (∀ c ∈ s, ((supp (v c)).card : ℝ) ≤ m c + 3 * L + 1) ∧
      (∫ t in (0:ℝ)..1, (∑ c ∈ s, ω c * ∑ g, (v c g - u c g) * F ⟨c, g⟩ t) ^ 2) + ∑ c ∈ s, ω c * ∑ g, (v c g - u c g) * l ⟨c, g⟩ ≤
        (1 / 12 + 1 / (4 * L ^ 2)) * ∑ c ∈ s, ω c ^ 2 / m c ^ 2 * spanSq F c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨u, hu, fun _ _ h => h, by simp, by simp⟩
  | insert c s hc ih =>
    obtain ⟨v, v1, v2, v3, v4⟩ := ih
    have nP : Nice fun t => ∑ c ∈ s, ω c * ∑ g, (v c g - u c g) * F ⟨c, g⟩ t := Nice.sum _ fun c _ => (Nice.const _).mul (Nice.sum _ fun g _ => (Nice.const _).mul (hF _))
    obtain ⟨z, z1, z2, z3, z4⟩ := list_step_fin F hF c L hL (m c) (hm c) (q c) (hq c) (ω c) (hu c) _ nP l
    have off : ∀ d ∈ s, Function.update v c z d = v d := fun d hd => Function.update_of_ne (by rintro rfl; exact hc hd) _ _
    refine ⟨Function.update v c z, fun d => ?_, fun d g h => ?_, fun d hd => ?_, ?_⟩
    · by_cases e : d = c
      · subst e; rw [Function.update_self]; exact z1
      · rw [Function.update_of_ne e]; exact v1 d
    · by_cases e : d = c
      · subst e; rw [Function.update_self]; exact z2 g h
      · rw [Function.update_of_ne e]; exact v2 d g h
    · rcases mem_insert.1 hd with e | e
      · subst e; rw [Function.update_self]; exact z3
      · rw [off d e]; exact v3 d e
    · have a : ∀ f : (Σ c, Fin (n c + 1)) → ℝ, ∑ d ∈ insert c s, ω d * ∑ g, (Function.update v c z d g - u d g) * f ⟨d, g⟩ =
          (∑ d ∈ s, ω d * ∑ g, (v d g - u d g) * f ⟨d, g⟩) + ω c * ∑ g, (z g - u c g) * f ⟨c, g⟩ := fun f => by
        rw [sum_insert hc, Function.update_self, add_comm]
        congr 1
        exact sum_congr rfl fun d hd => by rw [off d hd]
      have a' : ∀ t, ∑ d ∈ insert c s, ω d * ∑ g, (Function.update v c z d g - u d g) * F ⟨d, g⟩ t =
          (∑ d ∈ s, ω d * ∑ g, (v d g - u d g) * F ⟨d, g⟩ t) + ω c * ∑ g, (z g - u c g) * F ⟨c, g⟩ t := fun t => a fun i => F i t
      simp only [a', a l]
      rw [sum_insert hc, mul_add]
      linarith

/-- **Few groups for few lists.** Only the lists in `s` have weight. The groups are shared out by the mean of the weight, counted twice, and the share of the squared variation. -/
theorem lists_core (F : (Σ c, Fin (n c + 1)) → ℝ → ℝ) (hF : ∀ i, Nice (F i)) (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) {ω : κ → ℝ} (hω : IsBlend ω) (s : Finset κ) (hs : ∀ c, c ∉ s → ω c = 0)
    (u : ∀ c, Fin (n c + 1) → ℝ) (hu : ∀ c, IsBlend (u c)) (l : (Σ c, Fin (n c + 1)) → ℝ) :
    ∃ v : ∀ c, Fin (n c + 1) → ℝ, (∀ c, IsBlend (v c)) ∧ (∀ c g, u c g = 0 → v c g = 0) ∧ ∑ c ∈ s, (supp (v c)).card ≤ k + (3 * L + 4) * s.card ∧
      (∫ t in (0:ℝ)..1, (∑ c, ω c * ∑ g, (v c g - u c g) * F ⟨c, g⟩ t) ^ 2) + ∑ c, ω c * ∑ g, (v c g - u c g) * l ⟨c, g⟩ ≤
        (1 + 3 / L ^ 2) / (12 * k ^ 2) * ∑ c ∈ s, spanSq F c := by
  classical
  have L0 : (0:ℝ) < L := by exact_mod_cast hL
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set S := ∑ c ∈ s, spanSq F c with hS
  have D0 := spanSq_nonneg F
  have S0 : 0 ≤ S := sum_nonneg fun c _ => D0 c
  let α : κ → ℝ := fun c => (2 * ω c + spanSq F c / S) / 3
  have α0 : ∀ c, 0 ≤ α c := fun c => by have := hω.1 c; have := div_nonneg (D0 c) S0; simp only [α]; linarith
  have ωs : ∑ c ∈ s, ω c = 1 := by rw [← hω.2]; exact sum_subset (subset_univ s) fun c _ h => hs c h
  have αs : ∑ c ∈ s, α c ≤ 1 := by
    have : ∑ c ∈ s, α c = (2 + S / S) / 3 := by simp only [α]; rw [← sum_div, sum_add_distrib, ← mul_sum, ωs, ← sum_div, mul_one]
    rw [this]; linarith [div_self_le_one S]
  let m : κ → ℝ := fun c => 2 + ⌈L * k * α c⌉ / L
  have m_ge : ∀ c, k * α c ≤ m c - 2 := fun c => by
    have := Int.le_ceil (L * k * α c)
    simp only [m, add_sub_cancel_left]; rw [le_div_iff₀ L0]; linarith
  have m_le : ∀ c, m c ≤ k * α c + 3 := fun c => by
    have a := (Int.ceil_lt_add_one (L * k * α c)).le
    have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
    have : (⌈L * k * α c⌉ : ℝ) / L ≤ k * α c + 1 := by rw [div_le_iff₀ L0]; linarith
    simp only [m]; linarith
  have m2 : ∀ c, 2 ≤ m c := fun c => by have := m_ge c; have := mul_nonneg k0.le (α0 c); linarith
  obtain ⟨v, v1, v2, v3, v4⟩ := lists_step F hF L hL m m2 (fun c => 2 * L + ⌈L * k * α c⌉) (fun c => by simp only [m]; push_cast; field_simp) ω u hu l s
  refine ⟨v, v1, v2, ?_, ?_⟩
  · have a : (∑ c ∈ s, ((supp (v c)).card : ℝ)) ≤ ∑ c ∈ s, (k * α c + (3 * L + 4)) := sum_le_sum fun c hc => by linarith [v3 c hc, m_le c]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at a
    have b : (∑ c ∈ s, ((supp (v c)).card : ℝ)) ≤ k + (3 * L + 4) * s.card := by nlinarith
    exact_mod_cast b
  · have ext : ∀ f : κ → ℝ, ∑ c, ω c * f c = ∑ c ∈ s, ω c * f c := fun f => (sum_subset (subset_univ s) fun c _ h => by rw [hs c h, zero_mul]).symm
    simp only [ext]
    refine v4.trans ?_
    have each : ∀ c ∈ s, ω c ^ 2 / m c ^ 2 * spanSq F c ≤ S / k ^ 2 * α c := fun c hc => by
      have mp : 0 < m c := by linarith [m2 c]
      rcases S0.eq_or_lt with z | pos
      · have : spanSq F c = 0 := (sum_eq_zero_iff_of_nonneg fun c _ => D0 c).1 (hS ▸ z.symm) c hc
        rw [this, ← z]; simp
      · have cube := cube_mean (hω.1 c) (div_nonneg (D0 c) S0)
        have e : ω c ^ 2 * spanSq F c = S * (ω c ^ 2 * (spanSq F c / S)) := by field_simp
        have h1 : ω c ^ 2 * spanSq F c ≤ S * α c ^ 3 := by rw [e]; exact mul_le_mul_of_nonneg_left cube S0
        have h2 : (k * α c) ^ 2 ≤ m c ^ 2 := pow_le_pow_left₀ (mul_nonneg k0.le (α0 c)) (by linarith [m_ge c]) 2
        have h3 : S * α c ^ 3 ≤ S / k ^ 2 * α c * m c ^ 2 := by
          have : S * α c ^ 3 = S / k ^ 2 * α c * (k * α c) ^ 2 := by field_simp
          rw [this]; exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (α0 c))
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have tot : ∑ c ∈ s, ω c ^ 2 / m c ^ 2 * spanSq F c ≤ S / k ^ 2 := by
      refine (sum_le_sum each).trans ?_
      rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) αs
    refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

end lists

end BlendAudit
