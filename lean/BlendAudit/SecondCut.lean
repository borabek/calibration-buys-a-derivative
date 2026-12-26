import BlendAudit.CellGains
import BlendAudit.Quantisation

/-!
# The second cut

A blend with values at given levels is a mean of blends of few groups with the same values at these levels.
So any blend can be cut to few groups, and the cost is seen at every place from the two levels around it. The levels here are a line of points at distance one,
each moved by at most one half. All but `m + 2` of them lie outside `[0, m]`, where they cost nothing.
-/

open Finset MeasureTheory

namespace BlendAudit

section hull
variable {ι : Type*} [Fintype ι]

/-- A blend is a mean of blends of few groups that agree with it on `r` linear quantities. -/
lemma into_sparse {r : ℕ} (R : Fin r → ι → ℝ) (w : ι → ℝ) (hw : IsBlend w) :
    w ∈ convexHull ℝ {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ r + 1 ∧ ∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g} := by
  classical
  set K := {v : ι → ℝ | IsBlend v ∧ (supp v).card ≤ r + 1 ∧ ∀ j, ∑ g, v g * R j g = ∑ g, w g * R j g} with hK
  let ℓ : Option (Fin r) → (ι → ℝ) →ₗ[ℝ] ℝ := fun o => o.elim total fun j => lin (R j)
  have hc : Fintype.card (Option (Fin r)) = r + 1 := by simp
  suffices H : ∀ n, ∀ u : ι → ℝ, (supp u).card = n → IsBlend u → (∀ j, ∑ g, u g * R j g = ∑ g, w g * R j g) → u ∈ convexHull ℝ K from H _ w rfl hw fun _ => rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu hr
    by_cases h : (supp u).card ≤ r + 1
    · exact subset_convexHull ℝ K ⟨hu, h, hr⟩
    obtain ⟨d, hd0, hd, hker⟩ := exists_direction ℓ u (by rw [hc]; exact not_le.1 h)
    have d1 : ∑ i, d i = 0 := by simpa [ℓ] using hker none
    have d2 : ∀ j, ∑ g, d g * R j g = 0 := fun j => by simpa [ℓ] using hker (some j)
    have neg : ∀ e : ι → ℝ, e ≠ 0 → ∑ i, e i = 0 → ∃ i, e i < 0 := fun e e0 e1 => by
      by_contra hh
      push Not at hh
      exact absurd e1 (sum_pos_of_ne_zero e hh e0).ne'
    have hd' : ∀ i, u i = 0 → (-d) i = 0 := fun i hi => by simp [hd i hi]
    obtain ⟨t, ht, hta, htz⟩ := exists_step u d hu.1 hd (neg d hd0 d1)
    obtain ⟨s, hs, hsa, hsz⟩ := exists_step u (-d) hu.1 hd' (neg (-d) (neg_ne_zero.2 hd0) (by simp [d1]))
    have move : ∀ (e : ι → ℝ) (q : ℝ), ∑ i, e i = 0 → (∀ j, ∑ g, e g * R j g = 0) → (∀ i, 0 ≤ u i + q * e i) → IsBlend (fun i => u i + q * e i) ∧
        ∀ j, ∑ g, (u g + q * e g) * R j g = ∑ g, w g * R j g := fun e q e1 e2 e3 =>
      ⟨⟨e3, by rw [sum_add_distrib, ← mul_sum, e1, hu.2]; ring⟩, fun j => by
        have : ∀ g, (u g + q * e g) * R j g = u g * R j g + q * (e g * R j g) := fun g => by ring
        rw [sum_congr rfl fun g _ => this g, sum_add_distrib, ← mul_sum, e2, hr]; ring⟩
    have x1 := move d t d1 d2 hta
    have x2 := move (-d) s (by simp [d1]) (fun j => by simp [d2]) hsa
    have m1 := ih _ (hn ▸ supp_card_lt u d t hd htz) _ rfl x1.1 x1.2
    have m2 := ih _ (hn ▸ supp_card_lt u (-d) s hd' hsz) _ rfl x2.1 x2.2
    refine (convex_convexHull ℝ K).segment_subset m1 m2 ?_
    have hst : 0 < s + t := by linarith
    refine ⟨s / (s + t), t / (s + t), by positivity, by positivity, by field_simp, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    field_simp; ring

/-- The same with positive weights and finitely many blends. -/
lemma cast_sparse {r : ℕ} (R : Fin r → ι → ℝ) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ (n : ℕ) (π : Fin n → ℝ) (v : Fin n → ι → ℝ), (∀ a, 0 < π a) ∧ ∑ a, π a = 1 ∧ (∀ a, IsBlend (v a) ∧ (supp (v a)).card ≤ r + 1 ∧ ∀ j, ∑ g, v a g * R j g = ∑ g, w g * R j g) ∧
      ∀ g, ∑ a, π a * v a g = w g := by
  obtain ⟨A, fA, z, π, hz, -, h0, h1, h2⟩ := eq_pos_convex_span_of_mem_convexHull (into_sparse R w hw)
  let e := Fintype.equivFin A
  refine ⟨Fintype.card A, fun a => π (e.symm a), fun a => z (e.symm a), fun a => h0 _, ?_, fun a => hz ⟨_, rfl⟩, fun g => ?_⟩
  · rw [← h1]; exact Equiv.sum_comp e.symm π
  · have := congrFun h2 g
    rw [Finset.sum_apply] at this
    rw [← this]; exact Equiv.sum_comp e.symm fun a => π a * z a g

end hull

/-! ### Levels -/

section levels
variable {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (m : ℕ)

/-- Height of a blend at the place `t`, in units of `1 / m`. -/
noncomputable def height (v : ι → ℝ) (t : ℝ) : ℝ := m * upto x (mix β v) t

lemma height_nice (v : ι → ℝ) : Nice (height x β m v) := (Nice.const _).mul (nice_upto _ _)

variable {x β m}

lemma height_sum {A : Type*} [Fintype A] (π : A → ℝ) (v : A → ι → ℝ) (u : ι → ℝ) (h : ∀ g, ∑ a, π a * v a g = u g) (t : ℝ) : ∑ a, π a * height x β m (v a) t = height x β m u t := by
  have e : ∀ a, π a * height x β m (v a) t = m * ∑ g, π a * v a g * upto x (β g) t := fun a => by
    rw [height, upto_mix, mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun g _ => by ring
  rw [sum_congr rfl fun a _ => e a, ← mul_sum, sum_comm, height, upto_mix]
  congr 1
  exact sum_congr rfl fun g _ => by rw [← sum_mul, h]

lemma height_comb (v z : ι → ℝ) (p q t : ℝ) : height x β m (p • v + q • z) t = p * height x β m v t + q * height x β m z t := by
  rw [height, upto_comb, height, height]; ring

variable (hb : ∀ g s, 0 ≤ β g s) (h1 : ∀ g, ∑ s, β g s = 1)
include hb h1

omit [Fintype S] hb h1 in
lemma mass_one [Fintype S] (h1 : ∀ g, ∑ s, β g s = 1) {v : ι → ℝ} (hv : IsBlend v) : ∑ s, mix β v s = 1 := by
  simp only [mix]; rw [sum_comm]; simp only [← mul_sum, h1, mul_one, hv.2]

lemma height_mem {v : ι → ℝ} (hv : IsBlend v) (t : ℝ) : 0 ≤ height x β m v t ∧ height x β m v t ≤ m := by
  have b := mix_nonneg hb hv.1
  have u0 := upto_nonneg (x := x) b t
  have u1 := (upto_le (x := x) b t).trans (mass_one h1 hv).le
  exact ⟨mul_nonneg (Nat.cast_nonneg m) u0, mul_le_of_le_one_right (Nat.cast_nonneg m) u1⟩

/-- **One cut.** Every blend is a mean of blends of `m + 3` groups that stay on the same side of every level. -/
lemma one_cut (hm : 1 ≤ m) {ϑ : ℝ} (t0 : 0 ≤ ϑ) (t1 : ϑ < 1) (L : ℤ → ℝ) (hL : ∀ j, |L j - (ϑ + j)| ≤ 1 / 2) (u : ι → ℝ) (hu : IsBlend u) :
    ∃ (n : ℕ) (π : Fin n → ℝ) (v : Fin n → ι → ℝ), (∀ a, 0 < π a) ∧ ∑ a, π a = 1 ∧ (∀ a, IsBlend (v a) ∧ (supp (v a)).card ≤ m + 3) ∧ (∀ g, ∑ a, π a * v a g = u g) ∧
      ∀ a j t, (L j ≤ height x β m u t → L j ≤ height x β m (v a) t) ∧ (height x β m u t ≤ L j → height x β m (v a) t ≤ L j) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := mass_one h1 hu
    simp at this
  let Q : ℕ → ℝ := fun i => min 1 (max 0 (L ((i : ℤ) - 2) / m))
  obtain ⟨τ, θ, hθ, hR⟩ := exists_reach (x := x) (n := m + 2) (mix_nonneg hb hu.1) Q (fun j _ => le_min zero_le_one (le_max_left _ _)) fun j _ => by rw [mass_one h1 hu]; exact min_le_left _ _
  obtain ⟨n, π, v, p0, p1, hv, mean⟩ := cast_sparse (fun j g => split x (β g) (τ j) (θ j)) u hu
  refine ⟨n, π, v, p0, p1, fun a => ⟨(hv a).1, (hv a).2.1⟩, mean, fun a j t => ?_⟩
  have rng := fun b => height_mem (x := x) (m := m) hb h1 (hv b).1 t
  have rngu := height_mem (x := x) (m := m) hb h1 hu t
  have Lj := abs_le.1 (hL j)
  by_cases neg : L j < 0
  · exact ⟨fun _ => neg.le.trans (rng a).1, fun h => absurd (rngu.1.trans h) (not_le.2 neg)⟩
  by_cases big : (m:ℝ) < L j
  · exact ⟨fun h => absurd (h.trans rngu.2) (not_le.2 big), fun _ => (rng a).2.trans big.le⟩
  push Not at neg big
  have j0 : -1 ≤ j := by
    by_contra h
    have : (j:ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
    linarith [Lj.2]
  have j1 : j ≤ m := by
    by_contra h
    have : (m:ℝ) + 1 ≤ j := by exact_mod_cast (by omega : (m:ℤ) + 1 ≤ j)
    linarith [Lj.1]
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 2), ((i.val + 1 : ℕ) : ℤ) - 2 = j := ⟨⟨(j + 1).toNat, by omega⟩, by simp only []; omega⟩
  have qi : Q (i.val + 1) = L j / m := by
    simp only [Q, hi]
    rw [max_eq_right (div_nonneg neg m0.le), min_eq_right ((div_le_one m0).2 big)]
  have side : ∀ b, (t < τ i → height x β m (v b) t ≤ L j) ∧ (τ i ≤ t → L j ≤ height x β m (v b) t) := fun b => by
    have e : split x (mix β (v b)) (τ i) (θ i) = L j / m := by rw [← qi, ← hR i, split_mix, split_mix]; exact (hv b).2.2 i
    have bb := mix_nonneg hb (hv b).1.1
    have lu := lower_le_upto (x := x) bb (τ i)
    have θi := hθ i
    rw [split] at e
    have a1 : lower x (mix β (v b)) (τ i) ≤ L j / m := by nlinarith
    have a2 : L j / m ≤ upto x (mix β (v b)) (τ i) := by nlinarith
    rw [le_div_iff₀ m0] at a1; rw [div_le_iff₀ m0] at a2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := mul_le_mul_of_nonneg_left (upto_le_lower (x := x) bb h) m0.le
      rw [height]; linarith
    · have := mul_le_mul_of_nonneg_left (upto_mono (x := x) bb h) m0.le
      rw [height]; linarith
  have avg := height_sum (x := x) (β := β) (m := m) π v u mean t
  rcases lt_or_ge t (τ i) with h | h
  · refine ⟨fun hh => ?_, fun _ => (side a).1 h⟩
    by_contra hc
    push Not at hc
    have : ∑ b, π b * height x β m (v b) t < ∑ b, π b * L j :=
      sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ((side b).1 h) (p0 b).le) ⟨a, mem_univ a, mul_lt_mul_of_pos_left hc (p0 a)⟩
    rw [avg, ← sum_mul, p1] at this; linarith
  · refine ⟨fun _ => (side a).2 h, fun hh => ?_⟩
    by_contra hc
    push Not at hc
    have : ∑ b, π b * L j < ∑ b, π b * height x β m (v b) t :=
      sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ((side b).2 h) (p0 b).le) ⟨a, mem_univ a, mul_lt_mul_of_pos_left hc (p0 a)⟩
    rw [avg, ← sum_mul, p1] at this; linarith

omit hb h1 in
/-- Places are compared through the values that they have passed. -/
lemma upto_of_card {b : S → ℝ} (h0 : ∀ s, 0 ≤ b s) {s r : ℝ} (h : (univ.filter fun i => x i ≤ s).card ≤ (univ.filter fun i => x i ≤ r).card) : upto x b s ≤ upto x b r := by
  classical
  rcases le_total s r with k | k
  · exact upto_mono h0 k
  · have e := eq_of_subset_of_card_le (monotone_filter_right univ fun i _ (hi : x i ≤ r) => hi.trans k) h
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    have := Finset.ext_iff.1 e i
    simp only [mem_filter, mem_univ, true_and] at this
    simp only [step, this]

end levels

/-! ### What a comparison must satisfy -/

/-- `Z` measures what a blend loses against `w`. Replacing a blend by a mean of blends costs at most the squared distance, and every blend of few groups loses at least `T`. -/
structure Loss {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (β : ι → S → ℝ) (m : ℕ) (w : ι → ℝ) (T : ℝ) (Z : (ι → ℝ) → ℝ) : Prop where
  zero : Z w ≤ 0
  mean : ∀ (A : Type) [Fintype A] (π : A → ℝ) (v : A → ι → ℝ) (u : ι → ℝ), (∀ a, 0 ≤ π a) → ∑ a, π a = 1 → (∀ a, IsBlend (v a)) → IsBlend u → (∀ g, ∑ a, π a * v a g = u g) →
    ∑ a, π a * Z (v a) ≤ Z u + ∑ a, π a * itg fun t => (height x β m (v a) t - height x β m u t) ^ 2
  sparse : ∀ u, IsBlend u → (supp u).card ≤ m + 3 → T ≤ Z u

section law
variable {ι S : Type*} [Fintype ι] [Fintype S] {x : S → ℝ} {β : ι → S → ℝ} {m : ℕ} {w : ι → ℝ} {T : ℝ} {Z : (ι → ℝ) → ℝ}
variable (hb : ∀ g s, 0 ≤ β g s) (h1 : ∀ g, ∑ s, β g s = 1) (hm : 1 ≤ m) (hw : IsBlend w) (hZ : Loss x β m w T Z)
include hb h1 hm hZ

/-- The cost of cutting the blend `u`, read off at every place from two levels around it. -/
lemma Loss.recut {ϑ : ℝ} (t0 : 0 ≤ ϑ) (t1 : ϑ < 1) (L : ℤ → ℝ) (hL : ∀ j, |L j - (ϑ + j)| ≤ 1 / 2) (u : ι → ℝ) (hu : IsBlend u) {q : ℝ → ℝ} (nq : Nice q)
    (hq : ∀ t, ∃ i j, L i ≤ height x β m u t ∧ height x β m u t ≤ L j ∧ (height x β m u t - L i) * (L j - height x β m u t) ≤ q t) : T ≤ Z u + itg q := by
  obtain ⟨n, π, v, p0, p1, hv, mean, side⟩ := one_cut hb h1 hm t0 t1 L hL u hu
  have a := hZ.mean (Fin n) π v u (fun a => (p0 a).le) p1 (fun a => (hv a).1) hu mean
  have b : T ≤ ∑ a, π a * Z (v a) := by
    calc T = ∑ a, π a * T := by rw [← sum_mul, p1, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hZ.sparse _ (hv a).1 (hv a).2) (p0 a).le
  have nd : ∀ a, Nice fun t => (height x β m (v a) t - height x β m u t) ^ 2 := fun a => by
    simpa only [sq] using ((height_nice x β m (v a)).sub (height_nice x β m u)).mul ((height_nice x β m (v a)).sub (height_nice x β m u))
  have c : ∑ a, π a * (itg fun t => (height x β m (v a) t - height x β m u t) ^ 2) ≤ itg q := by
    have e : ∑ a, π a * (itg fun t => (height x β m (v a) t - height x β m u t) ^ 2) = itg fun t => ∑ a, π a * (height x β m (v a) t - height x β m u t) ^ 2 := by
      rw [itg_sum _ fun a _ => (Nice.const _).mul (nd a)]; exact sum_congr rfl fun a _ => (itg_mul _ _).symm
    rw [e]
    refine itg_mono (Nice.sum _ fun a _ => (Nice.const _).mul (nd a)) nq fun t => ?_
    obtain ⟨i, j, l1, l2, l3⟩ := hq t
    refine le_trans ?_ l3
    have avg := height_sum (x := x) (β := β) (m := m) π v u mean t
    have pt : ∀ a, π a * (height x β m (v a) t - height x β m u t) ^ 2 ≤ (L i + L j - 2 * height x β m u t) * (π a * height x β m (v a) t) + π a * (height x β m u t ^ 2 - L i * L j) := fun a => by
      have s1 := (side a i t).1 l1; have s2 := (side a j t).2 l2
      nlinarith [mul_nonneg (p0 a).le (mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s2))]
    refine (sum_le_sum fun a _ => pt a).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, avg, ← sum_mul, p1]; ring
  linarith

end law
end BlendAudit
