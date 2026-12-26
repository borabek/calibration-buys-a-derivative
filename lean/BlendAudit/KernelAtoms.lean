import BlendAudit.KernelLattice
import BlendAudit.KernelBalance

/-!
# A family with a hidden win, on a lattice

The atoms are the centre of the cube, two opposite corners, and a pair of mirrored points for every group. All means are at the centre.
-/

open Finset MeasureTheory
open scoped Real

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

/-- The bilinear form of a kernel matrix. -/
def crossForm {S : Type*} [Fintype S] (K : S → S → ℝ) (μ ν : S → ℝ) : ℝ := ∑ s, ∑ t, μ s * ν t * K s t

section crossForm
variable {S ι : Type*} [Fintype S] [Fintype ι] (K : S → S → ℝ)

lemma crossForm_add_left (μ μ' ν : S → ℝ) : crossForm K (fun s => μ s + μ' s) ν = crossForm K μ ν + crossForm K μ' ν := by
  simp only [crossForm, ← sum_add_distrib]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_add_right (μ ν ν' : S → ℝ) : crossForm K μ (fun s => ν s + ν' s) = crossForm K μ ν + crossForm K μ ν' := by
  simp only [crossForm, ← sum_add_distrib]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_symm (hK : ∀ s t, K s t = K t s) (μ ν : S → ℝ) : crossForm K μ ν = crossForm K ν μ := by
  unfold crossForm; rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hK]; ring

lemma crossForm_sum_left (e : ι → ℝ) (f : ι → S → ℝ) (ν : S → ℝ) : crossForm K (fun s => ∑ g, e g * f g s) ν = ∑ g, e g * crossForm K (f g) ν := by
  simp only [crossForm, mul_sum, sum_mul]
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  simp only [sum_comm (s := (univ : Finset S)) (t := (univ : Finset ι))]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma crossForm_sum_right (hK : ∀ s t, K s t = K t s) (e : ι → ℝ) (f : ι → S → ℝ) (μ : S → ℝ) : crossForm K μ (fun s => ∑ g, e g * f g s) = ∑ g, e g * crossForm K μ (f g) := by
  rw [crossForm_symm K hK, crossForm_sum_left]; exact sum_congr rfl fun g _ => by rw [crossForm_symm K hK]

lemma crossForm_sums (hK : ∀ s t, K s t = K t s) (e : ι → ℝ) (f : ι → S → ℝ) :
    crossForm K (fun s => ∑ g, e g * f g s) (fun s => ∑ g, e g * f g s) = ∑ g, ∑ h, e g * e h * crossForm K (f g) (f h) := by
  rw [crossForm_sum_left]; exact sum_congr rfl fun g _ => by rw [crossForm_sum_right K hK, mul_sum]; exact sum_congr rfl fun h _ => by ring

/-- The form of a base law with a sum of small changes. -/
lemma crossForm_expand (hK : ∀ s t, K s t = K t s) (o : S → ℝ) (e : ι → ℝ) (f : ι → S → ℝ) :
    crossForm K (fun s => o s + ∑ g, e g * f g s) (fun s => o s + ∑ g, e g * f g s) =
      crossForm K o o + 2 * ∑ g, e g * crossForm K o (f g) + ∑ g, ∑ h, e g * e h * crossForm K (f g) (f h) := by
  rw [crossForm_add_left, crossForm_add_right, crossForm_add_right, crossForm_symm K hK (fun s => ∑ g, e g * f g s) o, crossForm_sum_right K hK, crossForm_sums K hK]; ring

lemma crossForm_abs {b m m' : ℝ} (hK : ∀ s t, |K s t| ≤ b) (b0 : 0 ≤ b) (μ ν : S → ℝ) (h : ∑ s, |μ s| ≤ m) (h' : ∑ s, |ν s| ≤ m') : |crossForm K μ ν| ≤ m * m' * b := by
  calc _ ≤ ∑ s, ∑ t, |μ s| * |ν t| * b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hK s t) (by positivity)))
    _ = (∑ s, |μ s|) * (∑ t, |ν t|) * b := by rw [sum_mul_sum, sum_mul]; exact sum_congr rfl fun s _ => by rw [sum_mul]
    _ ≤ _ := by
        have : 0 ≤ ∑ t, |ν t| := sum_nonneg fun _ _ => abs_nonneg _
        have : 0 ≤ ∑ t, |μ t| := sum_nonneg fun _ _ => abs_nonneg _
        gcongr; linarith

end crossForm

lemma kern_neg (z : Fin d → ℝ) : kern κ (-z) = kern κ z := by simp [kern]

lemma kern_zero : kern κ 0 = 0 := by simp [kern]

/-- Moving both ways costs at most the size of the move. -/
lemma Spectrum.kern_two (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (hd : 1 ≤ d) (z y : Fin d → ℝ) : kern κ (z - y) + kern κ (z + y) ≤ 2 * kern κ z + 2 * kern κ y := by
  have e1 : kern κ (z - y) + kern κ (z + y) = ∫ ξ, ((1 - Real.cos (ξ ⬝ᵥ (z - y))) * κ ξ + (1 - Real.cos (ξ ⬝ᵥ (z + y))) * κ ξ) := (integral_add (h.kern_int c0 hd _) (h.kern_int c0 hd _)).symm
  have e2 : 2 * kern κ z + 2 * kern κ y = ∫ ξ, (2 * ((1 - Real.cos (ξ ⬝ᵥ z)) * κ ξ) + 2 * ((1 - Real.cos (ξ ⬝ᵥ y)) * κ ξ)) := by
    rw [integral_add ((h.kern_int c0 hd _).const_mul 2) ((h.kern_int c0 hd _).const_mul 2), integral_const_mul, integral_const_mul]; rfl
  rw [e1, e2]
  refine integral_mono ((h.kern_int c0 hd _).add (h.kern_int c0 hd _)) (((h.kern_int c0 hd _).const_mul 2).add ((h.kern_int c0 hd _).const_mul 2)) fun ξ => ?_
  have k := h.nonneg c0 ξ
  have p : 0 ≤ (1 - Real.cos (ξ ⬝ᵥ z)) * (1 - Real.cos (ξ ⬝ᵥ y)) * κ ξ :=
    mul_nonneg (mul_nonneg (by linarith [Real.cos_le_one (ξ ⬝ᵥ z)]) (by linarith [Real.cos_le_one (ξ ⬝ᵥ y)])) k
  simp only [dotProduct_sub, dotProduct_add, Real.cos_sub, Real.cos_add]
  nlinarith

/-- The atoms: the centre, and a mirrored pair for the corners (`none`) and for each group. -/
abbrev Atom (ι : Type*) := Option (Option ι × Bool)

/-- Mass `p` on each corner, the rest at the centre. -/
noncomputable def cornerLaw {ι : Type*} (p : ℝ) : Atom ι → ℝ
  | none => 1 - 2 * p
  | some (none, _) => p
  | some (some _, _) => 0

/-- Half on each of the two mirrored points of group `q`. -/
noncomputable def pairLaw {ι : Type*} [DecidableEq ι] (q : ι) : Atom ι → ℝ
  | none => 0
  | some (none, _) => 0
  | some (some r, _) => if r = q then 1 / 2 else 0

/-- The place of an atom, for shifts `Y`. -/
noncomputable def place.{u} {d : ℕ} {ι : Type u} (Y : Option ι → Fin d → ℝ) (s : Atom ι) : Fin d → ℝ :=
  match s with
  | none => fun _ => 1 / 2
  | some (o, true) => fun i => 1 / 2 + Y o i
  | some (o, false) => fun i => 1 / 2 - Y o i

lemma place_none {ι : Type*} (Y : Option ι → Fin d → ℝ) : place Y none = fun _ => 1 / 2 := rfl
lemma place_up {ι : Type*} (Y : Option ι → Fin d → ℝ) (o) : place Y (some (o, true)) = (fun _ => 1 / 2 : Fin d → ℝ) + Y o := rfl
lemma place_down {ι : Type*} (Y : Option ι → Fin d → ℝ) (o) : place Y (some (o, false)) = (fun _ => 1 / 2 : Fin d → ℝ) - Y o := rfl

section atoms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma sum_atom (f : Atom ι → ℝ) : ∑ s, f s = f none + (f (some (none, true)) + f (some (none, false))) + ∑ q, (f (some (some q, true)) + f (some (some q, false))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_option]; simp only [Fintype.sum_bool]; ring

omit [DecidableEq ι] in
lemma corner_sum (p : ℝ) (f : Atom ι → ℝ) : ∑ s, cornerLaw p s * f s = (1 - 2 * p) * f none + p * (f (some (none, true)) + f (some (none, false))) := by
  rw [sum_atom]; simp [cornerLaw]; ring

lemma pair_sum (q : ι) (f : Atom ι → ℝ) : ∑ s, pairLaw q s * f s = (f (some (some q, true)) + f (some (some q, false))) / 2 := by
  rw [sum_atom]; simp only [pairLaw, ite_mul, zero_mul, zero_add, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; ring

omit [DecidableEq ι] in
/-- The form as an average of potentials. -/
lemma crossForm_corner (K : Atom ι → Atom ι → ℝ) (p : ℝ) (ν : Atom ι → ℝ) :
    crossForm K (cornerLaw p) ν = ∑ t, ν t * ((1 - 2 * p) * K none t + p * (K (some (none, true)) t + K (some (none, false)) t)) := by
  unfold crossForm; rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
  rw [← corner_sum p fun s => K s t, mul_sum]; exact sum_congr rfl fun s _ => by ring

omit [DecidableEq ι] in
lemma corner_energy (Y : Option ι → Fin d → ℝ) (p : ℝ) : crossForm (fun s t => kern κ (place Y s - place Y t)) (cornerLaw p) (cornerLaw p) =
    4 * p * (1 - 2 * p) * kern κ (Y none) + 2 * p ^ 2 * kern κ (Y none + Y none) := by
  rw [crossForm_corner, corner_sum]
  simp only [place_none, place_up, place_down]
  have e0 : ((fun _ => 1 / 2 : Fin d → ℝ)) - (fun _ => 1 / 2) = 0 := sub_self _
  have e1 : ((fun _ => 1 / 2 : Fin d → ℝ)) + Y none - (fun _ => 1 / 2) = Y none := by abel
  have e2 : ((fun _ => 1 / 2 : Fin d → ℝ)) - Y none - (fun _ => 1 / 2) = -Y none := by abel
  have e3 : ((fun _ => 1 / 2 : Fin d → ℝ)) - ((fun _ => 1 / 2) + Y none) = -Y none := by abel
  have e4 : ((fun _ => 1 / 2 : Fin d → ℝ)) - ((fun _ => 1 / 2) - Y none) = Y none := by abel
  have e5 : ((fun _ => 1 / 2 : Fin d → ℝ)) - Y none - ((fun _ => 1 / 2) + Y none) = -(Y none + Y none) := by abel
  have e6 : ((fun _ => 1 / 2 : Fin d → ℝ)) + Y none - ((fun _ => 1 / 2) - Y none) = Y none + Y none := by abel
  simp only [e0, e1, e2, e3, e4, e5, e6, kern_neg, sub_self, kern_zero]; ring

lemma pair_energy (Y : Option ι → Fin d → ℝ) (q : ι) : crossForm (fun s t => kern κ (place Y s - place Y t)) (cornerLaw (1 / 4)) (pairLaw q) =
    kern κ (Y (some q)) / 2 + (kern κ (Y none - Y (some q)) + kern κ (Y none + Y (some q))) / 4 := by
  rw [crossForm_corner, pair_sum]
  simp only [place_none, place_up, place_down]
  set y := Y (some q)
  have e3 : ((fun _ => 1 / 2 : Fin d → ℝ)) - ((fun _ => 1 / 2) + y) = -y := by abel
  have e4 : ((fun _ => 1 / 2 : Fin d → ℝ)) - ((fun _ => 1 / 2) - y) = y := by abel
  have e5 : ((fun _ => 1 / 2 : Fin d → ℝ)) - Y none - ((fun _ => 1 / 2) + y) = -(Y none + y) := by abel
  have e6 : ((fun _ => 1 / 2 : Fin d → ℝ)) + Y none - ((fun _ => 1 / 2) - y) = Y none + y := by abel
  have e7 : ((fun _ => 1 / 2 : Fin d → ℝ)) + Y none - ((fun _ => 1 / 2) + y) = Y none - y := by abel
  have e8 : ((fun _ => 1 / 2 : Fin d → ℝ)) - Y none - ((fun _ => 1 / 2) - y) = -(Y none - y) := by abel
  simp only [e3, e4, e5, e6, e7, e8, kern_neg]; ring

end atoms

end BlendAudit
