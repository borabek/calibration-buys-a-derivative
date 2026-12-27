import BlendAudit.KernelWaves
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Cells that fit a law

Points of the cube `[0, 1] ^ d` carry masses. Every point gets the largest dyadic cube around it, of side at most `2 ^ (-i₀)`, whose mass is small for its size. There are few such cubes, and the
decay of a function away from a cube can be summed over all of them.
-/

open Finset

namespace BlendAudit

variable {d : ℕ}

/-! ### Sums over a lattice -/

lemma line_sum : ∃ C, 0 < C ∧ ∀ (F : Finset ℤ) (X : ℝ), ∑ z ∈ F, 1 / (1 + |X - z|) ^ 2 ≤ C := by
  have s1 : Summable fun n : ℕ => 1 / (1 + (n:ℝ)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine this.congr fun n => ?_
    push_cast; rw [add_comm]
  have s2 : Summable fun z : ℤ => 1 / (1 + |(z:ℝ)|) ^ 2 := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> refine s1.congr fun n => ?_
    · simp
    · simp
  have p : ∀ z : ℤ, 0 ≤ 1 / (1 + |(z:ℝ)|) ^ 2 := fun z => by positivity
  refine ⟨4 * (∑' z : ℤ, 1 / (1 + |(z:ℝ)|) ^ 2) + 1, by have : 0 ≤ ∑' z : ℤ, 1 / (1 + |(z:ℝ)|) ^ 2 := tsum_nonneg p; linarith, fun F X => ?_⟩
  have le : ∀ z : ℤ, 1 / (1 + |X - z|) ^ 2 ≤ 4 * (1 / (1 + |((z - ⌊X⌋ : ℤ) : ℝ)|) ^ 2) := fun z => by
    have h1 := Int.floor_le X
    have h2 := Int.lt_floor_add_one X
    have h3 : |((z - ⌊X⌋ : ℤ) : ℝ)| ≤ |X - z| + 1 := by
      push_cast
      calc |(z:ℝ) - ⌊X⌋| = |(X - ⌊X⌋) - (X - z)| := by congr 1; ring
        _ ≤ |X - ⌊X⌋| + |X - z| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg (by linarith : 0 ≤ X - ⌊X⌋)]; linarith
    have a := abs_nonneg (X - z)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have b := abs_nonneg ((z - ⌊X⌋ : ℤ) : ℝ)
    nlinarith
  calc _ ≤ ∑ z ∈ F, 4 * (1 / (1 + |((z - ⌊X⌋ : ℤ) : ℝ)|) ^ 2) := sum_le_sum fun z _ => le z
    _ = 4 * ∑ z ∈ F.map (Equiv.subRight ⌊X⌋).toEmbedding, 1 / (1 + |(z:ℝ)|) ^ 2 := by rw [← mul_sum, sum_map]; rfl
    _ ≤ 4 * ∑' z : ℤ, 1 / (1 + |(z:ℝ)|) ^ 2 := by gcongr; exact s2.sum_le_tsum _ fun z _ => p z
    _ ≤ _ := by linarith

/-- The decay `(1 + ‖X - z‖) ^ (-2 d)` has bounded sums over the lattice, for all places `X` alike. -/
lemma lattice_sum (d : ℕ) : ∃ C, 0 < C ∧ ∀ (F : Finset (Fin d → ℤ)) (X : Fin d → ℝ), ∑ z ∈ F, 1 / (1 + ‖X - fun i => (z i : ℝ)‖) ^ (2 * d) ≤ C := by
  classical
  obtain ⟨C, C0, hC⟩ := line_sum
  refine ⟨C ^ d, by positivity, fun F X => ?_⟩
  have le : ∀ z : Fin d → ℤ, 1 / (1 + ‖X - fun i => (z i : ℝ)‖) ^ (2 * d) ≤ ∏ i, 1 / (1 + |X i - z i|) ^ 2 := fun z => by
    have : ∏ i : Fin d, 1 / (1 + ‖X - fun i => (z i : ℝ)‖) ^ 2 = 1 / (1 + ‖X - fun i => (z i : ℝ)‖) ^ (2 * d) := by
      rw [prod_const, card_univ, Fintype.card_fin, div_pow, one_pow, ← pow_mul]
    rw [← this]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have := norm_le_pi_norm (X - fun i => (z i : ℝ)) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    gcongr
  let G : Fin d → Finset ℤ := fun i => F.image fun z => z i
  have sub : F ⊆ Fintype.piFinset G := fun z hz => Fintype.mem_piFinset.2 fun i => mem_image_of_mem (fun z : Fin d → ℤ => z i) hz
  calc _ ≤ ∑ z ∈ F, ∏ i, 1 / (1 + |X i - z i|) ^ 2 := sum_le_sum fun z _ => le z
    _ ≤ ∑ z ∈ Fintype.piFinset G, ∏ i, 1 / (1 + |X i - z i|) ^ 2 := sum_le_sum_of_subset_of_nonneg sub fun z _ _ => prod_nonneg fun i _ => by positivity
    _ = ∏ i, ∑ z ∈ G i, 1 / (1 + |X i - z|) ^ 2 := (prod_univ_sum G fun i z => 1 / (1 + |X i - (z:ℝ)|) ^ 2).symm
    _ ≤ ∏ _i : Fin d, C := prod_le_prod₀ (fun i _ => sum_nonneg fun z _ => by positivity) fun i _ => hC _ _
    _ = _ := by simp

/-! ### The cubes -/

section cubes
variable {S : Type*} [Fintype S] (x : S → Fin d → ℝ) (M : S → ℝ) (i₀ : ℕ) (α τ : ℝ)

/-- The dyadic cube of side `2 ^ (-i)` around a point. -/
noncomputable def box (i : ℕ) (s : S) : Fin d → ℤ := fun j => ⌊2 ^ i * x s j⌋

open Classical in
/-- The mass of this cube. -/
noncomputable def boxMass (i : ℕ) (s : S) : ℝ := ∑ t, if box x i t = box x i s then M t else 0

/-- The cube is light for its size. -/
def Light (i : ℕ) (s : S) : Prop := i₀ ≤ i ∧ boxMass x M i s * (2 ^ i)⁻¹ ^ α ≤ τ

variable {x M i₀ α τ}

lemma box_parent {i j : ℕ} (h : i ≤ j) {s t : S} (e : box x j s = box x j t) : box x i s = box x i t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ s l, box x i s l = box x (i + n) s l / 2 ^ n := fun s l => by
    have : (2:ℝ) ^ i * x s l = (2 ^ (i + n) * x s l) / ((2 ^ n : ℕ) : ℝ) := by push_cast; rw [pow_add]; field_simp
    simp only [box]; rw [this, Int.floor_div_natCast]; push_cast; rfl
  ext l; rw [key, key, e]

lemma boxMass_le (M0 : ∀ s, 0 ≤ M s) (M1 : ∑ s, M s ≤ 1) (i : ℕ) (s : S) : 0 ≤ boxMass x M i s ∧ boxMass x M i s ≤ 1 := by
  classical
  refine ⟨sum_nonneg fun t _ => by split_ifs; exacts [M0 t, le_rfl], le_trans (sum_le_sum fun t _ => ?_) M1⟩
  split_ifs; exacts [le_rfl, M0 t]

lemma light_exists (M0 : ∀ s, 0 ≤ M s) (M1 : ∑ s, M s ≤ 1) (hα : 0 < α) (hτ : 0 < τ) (s : S) : ∃ i, Light x M i₀ α τ i s := by
  have r1 : ((2:ℝ)⁻¹) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have r0 : 0 ≤ ((2:ℝ)⁻¹) ^ α := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hτ r1
  refine ⟨i₀ + n, by omega, ?_⟩
  have e : ((2:ℝ) ^ (i₀ + n))⁻¹ ^ α = (((2:ℝ)⁻¹) ^ α) ^ (i₀ + n) := by
    rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have b := boxMass_le (x := x) M0 M1 (i₀ + n) s
  rw [e]
  calc _ ≤ 1 * (((2:ℝ)⁻¹) ^ α) ^ (i₀ + n) := by gcongr; exact b.2
    _ ≤ (((2:ℝ)⁻¹) ^ α) ^ n := by rw [one_mul]; exact pow_le_pow_of_le_one r0 r1.le (by omega)
    _ ≤ τ := hn.le

open Classical in
/-- The level of a point: its cube has side `2 ^ (-level)`. -/
noncomputable def cellLevel (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) (s : S) : ℕ := Nat.find (h s)

/-- The cube of a point, with its level. -/
noncomputable def cellKey (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) (s : S) : ℕ × (Fin d → ℤ) := (cellLevel h s, box x (cellLevel h s) s)

lemma level_light (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) (s : S) : Light x M i₀ α τ (cellLevel h s) s := by classical exact Nat.find_spec (h s)

lemma light_same {i : ℕ} {s t : S} (e : box x i s = box x i t) (h : Light x M i₀ α τ i s) : Light x M i₀ α τ i t := by
  unfold Light boxMass at *; rw [← e]; exact h

/-- Points of one cube have the same level. -/
lemma level_same (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) {s t : S} (e : box x (cellLevel h s) t = box x (cellLevel h s) s) : cellLevel h t = cellLevel h s := by
  classical
  have le : cellLevel h t ≤ cellLevel h s := Nat.find_min' (h t) (light_same e.symm (level_light h s))
  refine le_antisymm le (Nat.find_min' (h s) (light_same (box_parent le e) (level_light h t)))

lemma key_iff (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) {s t : S} : cellKey h t = cellKey h s ↔ box x (cellLevel h s) t = box x (cellLevel h s) s := by
  constructor
  · intro e; have a := congrArg Prod.fst e; have b := congrArg Prod.snd e; simp only [cellKey] at a b; rw [← b, a]
  · intro e; have a := level_same h e; simp only [cellKey, a, e]

/-- The mass of a cube, by its points. -/
lemma key_mass [DecidableEq (ℕ × (Fin d → ℤ))] (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) (s : S) : (∑ t, if cellKey h t = cellKey h s then M t else 0) = boxMass x M (cellLevel h s) s := by
  classical
  unfold boxMass; exact sum_congr rfl fun t _ => by simp only [key_iff]

/-- Before its level the cube of a point is heavy. -/
lemma heavy_before (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) {s : S} {i : ℕ} (h0 : i₀ ≤ i) (h1 : i < cellLevel h s) : τ < boxMass x M i s * (2 ^ i)⁻¹ ^ α := by
  classical
  have := Nat.find_min (h s) h1
  unfold Light at this; push Not at this; exact this h0

/-- Few cubes of one side are heavy. -/
lemma heavy_few (M0 : ∀ s, 0 ≤ M s) (M1 : ∑ s, M s ≤ 1) (hτ : 0 < τ) (i : ℕ) [DecidableEq (Fin d → ℤ)] :
    (((univ.filter fun s => τ < boxMass x M i s * (2 ^ i)⁻¹ ^ α).image (box x i)).card : ℝ) * τ ≤ ((2:ℝ) ^ i)⁻¹ ^ α := by
  classical
  set H := (univ.filter fun s => τ < boxMass x M i s * (2 ^ i)⁻¹ ^ α).image (box x i)
  have p : (0:ℝ) ≤ ((2:ℝ) ^ i)⁻¹ ^ α := by positivity
  have one : ∀ z ∈ H, τ ≤ (∑ t, if box x i t = z then M t else 0) * ((2:ℝ) ^ i)⁻¹ ^ α := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    have := (mem_filter.1 hs).2; unfold boxMass at this; convert this.le
  calc _ = ∑ _z ∈ H, τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ H, (∑ t, if box x i t = z then M t else 0) * ((2:ℝ) ^ i)⁻¹ ^ α := sum_le_sum one
    _ = (∑ t, ∑ z ∈ H, if box x i t = z then M t else 0) * ((2:ℝ) ^ i)⁻¹ ^ α := by rw [← sum_mul, sum_comm]
    _ ≤ 1 * ((2:ℝ) ^ i)⁻¹ ^ α := by
        gcongr
        refine le_trans (sum_le_sum fun t _ => ?_) M1
        rw [sum_ite_eq]; split_ifs; exacts [le_rfl, M0 t]
    _ = _ := one_mul _

/-- A cube has at most `2 ^ d` children. -/
lemma children (P : Finset S) (i : ℕ) [DecidableEq (Fin d → ℤ)] : (P.image (box x (i + 1))).card ≤ 2 ^ d * (P.image (box x i)).card := by
  classical
  let f : (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → Bool) := fun z => (fun l => z l / 2, fun l => z l % 2 = 0)
  have inj : Function.Injective f := fun z z' e => by
    have a := congrArg Prod.fst e; have b := congrArg Prod.snd e
    ext l
    have a' := congrFun a l; have b' := congrFun b l
    simp only [f, decide_eq_decide] at a' b'
    omega
  have half : ∀ s, (fun l => box x (i + 1) s l / 2) = box x i s := fun s => by
    ext l
    have : (2:ℝ) ^ i * x s l = (2 ^ (i + 1) * x s l) / ((2 : ℕ) : ℝ) := by push_cast; rw [pow_succ]; field_simp
    simp only [box]; rw [this, Int.floor_div_natCast]; rfl
  have sub : (P.image (box x (i + 1))).image f ⊆ (P.image (box x i)) ×ˢ (univ : Finset (Fin d → Bool)) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    refine mem_product.2 ⟨?_, mem_univ _⟩
    show (fun l => box x (i + 1) s l / 2) ∈ _
    rw [half]; exact mem_image_of_mem _ hs
  have := card_le_card sub
  rw [card_image_of_injective _ inj, card_product, card_univ] at this
  simpa [mul_comm] using this

lemma cell_ratio_pow (i : ℕ) : ((2:ℝ) ^ i)⁻¹ ^ α = (((2:ℝ)⁻¹) ^ α) ^ i := by
  rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

lemma ratio_sum (hα : 0 < α) (n : ℕ) : ∑ i ∈ Finset.Ico i₀ n, ((2:ℝ) ^ i)⁻¹ ^ α ≤ ((2:ℝ) ^ i₀)⁻¹ ^ α / (1 - ((2:ℝ)⁻¹) ^ α) := by
  have r1 : ((2:ℝ)⁻¹) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have r0 : 0 ≤ ((2:ℝ)⁻¹) ^ α := by positivity
  simp only [cell_ratio_pow]
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add, ← mul_sum]
  rw [div_eq_mul_one_div]; gcongr
  have := (summable_geometric_of_lt_one r0 r1).sum_le_tsum (range (n - i₀)) fun i _ => by positivity
  refine this.trans_eq ?_
  rw [tsum_geometric_of_lt_one r0 r1, one_div (1 - ((2:ℝ)⁻¹) ^ α)]

/-- **There are few cubes.** -/
lemma key_count (M0 : ∀ s, 0 ≤ M s) (M1 : ∑ s, M s ≤ 1) (hα : 0 < α) (hτ : 0 < τ) (cube : ∀ s j, 0 ≤ x s j ∧ x s j ≤ 1) (h : ∀ s : S, ∃ i, Light x M i₀ α τ i s) [DecidableEq (ℕ × (Fin d → ℤ))] :
    ((univ.image (cellKey h)).card : ℝ) ≤ (2 ^ i₀ + 1) ^ d + 2 ^ d * (((2:ℝ) ^ i₀)⁻¹ ^ α / (1 - ((2:ℝ)⁻¹) ^ α)) / τ := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ∀ s, cellLevel h s ≤ n := ⟨univ.sup (cellLevel h), fun s => le_sup (f := cellLevel h) (mem_univ s)⟩
  let L : ℕ → Finset (ℕ × (Fin d → ℤ)) := fun i => (univ.filter fun s => cellLevel h s = i).image (cellKey h)
  have cov : univ.image (cellKey h) ⊆ L i₀ ∪ (Finset.Ico i₀ n).biUnion fun i => L (i + 1) := fun y hy => by
    obtain ⟨s, -, rfl⟩ := mem_image.1 hy
    have a : i₀ ≤ cellLevel h s := (level_light h s).1
    rcases a.eq_or_lt with e | l
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, e.symm⟩))
    · refine mem_union_right _ (mem_biUnion.2 ⟨cellLevel h s - 1, mem_Ico.2 ⟨by omega, by have := hn s; omega⟩, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, by omega⟩)⟩)
  have lev : ∀ i, (L i).card ≤ ((univ.filter fun s => cellLevel h s = i).image (box x i)).card := fun i => by
    have : L i ⊆ ((univ.filter fun s => cellLevel h s = i).image (box x i)).image fun z => (i, z) := fun y hy => by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
      have e := (mem_filter.1 hs).2
      refine mem_image.2 ⟨box x i s, mem_image_of_mem _ hs, ?_⟩
      simp only [cellKey, e]
    exact (card_le_card this).trans card_image_le
  have first : ((L i₀).card : ℝ) ≤ (2 ^ i₀ + 1) ^ d := by
    have sub : (univ.filter fun s => cellLevel h s = i₀).image (box x i₀) ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc (0:ℤ) (2 ^ i₀) := fun y hy => by
      obtain ⟨s, -, rfl⟩ := mem_image.1 hy
      refine Fintype.mem_piFinset.2 fun j => mem_Icc.2 ⟨Int.floor_nonneg.2 (mul_nonneg (by positivity) (cube s j).1), ?_⟩
      have : (2:ℝ) ^ i₀ * x s j ≤ 2 ^ i₀ := mul_le_of_le_one_right (by positivity) (cube s j).2
      have := Int.floor_le_floor this
      refine this.trans_eq ?_
      have : ((2:ℝ) ^ i₀) = (((2:ℤ) ^ i₀ : ℤ) : ℝ) := by push_cast; rfl
      rw [this, Int.floor_intCast]
    have c := (lev i₀).trans (card_le_card sub)
    rw [Fintype.card_piFinset] at c
    have e : (Finset.Icc (0:ℤ) (2 ^ i₀)).card = 2 ^ i₀ + 1 := by
      rw [Int.card_Icc, sub_zero]; exact_mod_cast Int.toNat_natCast (2 ^ i₀ + 1)
    simp only [e, prod_const, card_univ, Fintype.card_fin] at c
    exact_mod_cast c
  have later : ∀ i ∈ Finset.Ico i₀ n, ((L (i + 1)).card : ℝ) ≤ 2 ^ d * ((2:ℝ) ^ i)⁻¹ ^ α / τ := fun i hi => by
    have i0 := (mem_Ico.1 hi).1
    set P := univ.filter fun s => cellLevel h s = i + 1 with hP
    have a := (lev (i + 1)).trans (children P i)
    have sub : P.image (box x i) ⊆ (univ.filter fun s => τ < boxMass x M i s * (2 ^ i)⁻¹ ^ α).image (box x i) := image_subset_image fun s hs => by
      have := (mem_filter.1 hs).2
      exact mem_filter.2 ⟨mem_univ _, heavy_before h i0 (by omega)⟩
    have b := heavy_few (x := x) (α := α) M0 M1 hτ i
    rw [le_div_iff₀ hτ]
    calc ((L (i + 1)).card : ℝ) * τ ≤ (2 ^ d * ((univ.filter fun s => τ < boxMass x M i s * (2 ^ i)⁻¹ ^ α).image (box x i)).card : ℝ) * τ := by
          gcongr; exact_mod_cast a.trans (Nat.mul_le_mul_left _ (card_le_card sub))
      _ = 2 ^ d * (((univ.filter fun s => τ < boxMass x M i s * (2 ^ i)⁻¹ ^ α).image (box x i)).card * τ) := by ring
      _ ≤ _ := by gcongr
  calc ((univ.image (cellKey h)).card : ℝ) ≤ (L i₀).card + ∑ i ∈ Finset.Ico i₀ n, ((L (i + 1)).card : ℝ) := by
        exact_mod_cast (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ (2 ^ i₀ + 1) ^ d + ∑ i ∈ Finset.Ico i₀ n, 2 ^ d * ((2:ℝ) ^ i)⁻¹ ^ α / τ := add_le_add first (sum_le_sum later)
    _ ≤ _ := by
        rw [← sum_div, ← mul_sum]; gcongr; exact ratio_sum hα n

end cubes

end BlendAudit
