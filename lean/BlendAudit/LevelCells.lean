import BlendAudit.LevelCheck
import BlendAudit.LevelPlaces

/-!
# What a successful check of a cell proves

If the checker accepts a cell of shifts, then every blend of at most `k` groups that matches the levels at a shift of the cell keeps the squared distance `h / (La R²)`, up to a constant.
-/

open Finset

namespace BlendAudit.Levels

lemma dot_eq (l m : List ℤ) (n : ℕ) (hl : l.length ≤ n) : dot l m = ∑ i : Fin n, l.getD i 0 * m.getD i 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0 * m.getD i 0) n]
  induction l generalizing m n with
  | nil => simp [dot]
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
    rw [sum_range_succ']
    cases m with
    | nil => simp [dot]
    | cons b m => rw [dot, ih m n (by simpa using hl)]; simp [add_comm]

lemma dotSq_eq (l m : List ℤ) (n : ℕ) (hl : l.length ≤ n) : dotSq l m = ∑ i : Fin n, l.getD i 0 * (m.getD i 0) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0 * (m.getD i 0) ^ 2) n]
  induction l generalizing m n with
  | nil => simp [dotSq]
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
    rw [sum_range_succ']
    cases m with
    | nil => simp [dotSq]
    | cons b m => rw [dotSq, ih m n (by simpa using hl)]; simp [add_comm, sq]

lemma sum_eq (l : List ℤ) (n : ℕ) (hl : l.length ≤ n) : l.sum = ∑ i : Fin n, l.getD i 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0) n]
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
    rw [sum_range_succ', List.sum_cons, ih n (by simpa using hl)]; simp [add_comm]

lemma rows_spec {a b B : ℤ} {E L : List ℤ} : ∀ {m : ℕ} {U Y Z : List (List ℤ)}, rows a b B E L m U Y Z = true → ∀ g : ℕ, g < U.length → g < Y.length → g < Z.length → m.testBit g = false →
    B ≤ a * dot (U.getD g []) E + b * dot (Y.getD g []) L ∧ B ≤ a * dot (U.getD g []) E + b * dot (Z.getD g []) L
  | m, u :: U, y :: Y, z :: Z, h, g, hU, hY, hZ, hg => by
    simp only [rows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases g with
    | zero =>
      rcases h.1 with c | c
      · simp [Nat.testBit_zero, c] at hg
      · simpa using c
    | succ g =>
      have := rows_spec h.2 g (by simpa using hU) (by simpa using hY) (by simpa using hZ) (by rw [← hg, Nat.testBit_succ])
      simpa using this
  | _, [], _, _, _, _, hU, _, _, _ => by simp at hU
  | _, _ :: _, [], _, _, _, _, hY, _, _ => by simp at hY
  | _, _ :: _, _ :: _, [], _, _, _, _, hZ, _ => by simp at hZ

variable (F : Family) (N P : ℕ)

/-- Mass of a group at a place, in halves. -/
def atPlace (g : Fin N) (i : Fin P) : ℤ := (F.mass.getD g []).getD i 0

/-- The sums in the record of the family are right. -/
structure Family.Good : Prop where
  om0 : 0 < F.Om
  la0 : 0 < F.La
  r0 : 0 < F.R
  lenM : F.mass.length = N
  lenU : F.U.length = N
  lenD : F.wd.length = P
  wd0 : ∀ i : Fin P, 0 < F.wd.getD i 0
  wd1 : ∑ i : Fin P, F.wd.getD i 0 = F.La
  wt0 : ∀ g : Fin N, 0 ≤ F.wt.getD g 0
  wt1 : ∑ g : Fin N, F.wt.getD g 0 = F.Om
  mass0 : ∀ g i, 0 ≤ atPlace F N P g i
  mass1 : ∀ g, ∑ i, atPlace F N P g i = 2
  omp : ∀ i : Fin P, 0 < F.om.getD i 0
  om1 : ∀ i : Fin P, F.om.getD i 0 = ∑ g : Fin N, F.wt.getD g 0 * atPlace F N P g i
  cl1 : ∀ i : Fin P, F.cl.getD i 0 = ∑ j : Fin P, if j < i then F.om.getD j 0 else 0
  low1 : ∀ (g : Fin N) (i : Fin P), (F.low.getD g []).getD i 0 = ∑ j : Fin P, if j < i then atPlace F N P g j else 0
  U0 : ∀ g : Fin N, (F.U.getD g []).length ≤ P
  U1 : ∀ (g : Fin N) (i : Fin P), (F.U.getD g []).getD i 0 = F.wd.getD i 0 * (F.Om * ((F.low.getD g []).getD i 0 + atPlace F N P g i) - F.cl.getD i 0 - F.om.getD i 0)

/-- Lengths of the places, laws of the groups and weights of the blend. -/
noncomputable def len (i : Fin P) : ℝ := (F.wd.getD i 0 : ℝ) / F.La
noncomputable def law (g : Fin N) (i : Fin P) : ℝ := (atPlace F N P g i : ℝ) / 2
noncomputable def wts (g : Fin N) : ℝ := (F.wt.getD g 0 : ℝ) / F.Om

variable {F N P} (hF : F.Good N P)
include hF

lemma len_pos (i : Fin P) : 0 < len F P i := div_pos (by exact_mod_cast hF.wd0 i) (by exact_mod_cast hF.la0)
lemma len_one : ∑ i, len F P i = 1 := by
  have : (F.La : ℝ) ≠ 0 := by exact_mod_cast hF.la0.ne'
  unfold len; rw [← sum_div, div_eq_one_iff_eq this]; exact_mod_cast hF.wd1
lemma law_blend (g : Fin N) : IsBlend (law F N P g) :=
  ⟨fun i => div_nonneg (by exact_mod_cast hF.mass0 g i) (by norm_num), by unfold law; rw [← sum_div, div_eq_one_iff_eq (by norm_num)]; exact_mod_cast hF.mass1 g⟩
lemma wts_blend : IsBlend (wts F N) := by
  have : (0 : ℝ) < F.Om := by exact_mod_cast hF.om0
  exact ⟨fun g => div_nonneg (by exact_mod_cast hF.wt0 g) this.le, by unfold wts; rw [← sum_div, div_eq_one_iff_eq this.ne']; exact_mod_cast hF.wt1⟩

lemma mix_eq (i : Fin P) : mix (law F N P) (wts F N) i = (F.om.getD i 0 : ℝ) / (2 * F.Om) := by
  have : (F.Om : ℝ) ≠ 0 := by exact_mod_cast hF.om0.ne'
  rw [hF.om1]; push_cast; rw [sum_div]; unfold mix wts law
  exact sum_congr rfl fun g _ => by field_simp
lemma below_eq (i : Fin P) : below (mix (law F N P) (wts F N)) i = (F.cl.getD i 0 : ℝ) / (2 * F.Om) := by
  rw [hF.cl1]; push_cast; rw [sum_div]; unfold below
  exact sum_congr rfl fun j _ => by split_ifs <;> simp [mix_eq hF]
lemma law_below (g : Fin N) (i : Fin P) : below (law F N P g) i = ((F.low.getD g []).getD i 0 : ℝ) / 2 := by
  rw [hF.low1]; push_cast; rw [sum_div]; unfold below law
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- **A checked cell.** -/
theorem cell_sound {sets : List ℕ} (hs : ∀ A : Finset (Fin N), A.card ≤ F.k → ∃ s ∈ sets, ∀ g ∈ A, s.testBit g = true) {C : Cell} (hC : C.ok F sets = true)
    {θ : ℝ} (t0 : (C.T : ℝ) / C.Z ≤ θ) (t1 : θ ≤ (C.T + 1) / C.Z) {v : Fin N → ℝ} (hv : IsBlend v) (hk : (supp v).card ≤ F.k)
    (hm : MatchesLevels (below (len F P)) (law F N P) (wts F N) v F.k θ) :
    (C.h : ℝ) / (F.La * F.R ^ 2) ≤ lawVar (below (len F P)) (mix (law F N P) v) (mix (law F N P) (wts F N)) := by
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hC
  obtain ⟨Z0, D0, lA, lB, pl, hA, hB, cs, cov⟩ := hC
  -- a certificate that covers the groups of `v`
  obtain ⟨s, ss, sv⟩ := hs (supp v) hk
  simp only [Cell.covers, List.all_eq_true, List.any_eq_true, beq_iff_eq] at cov
  obtain ⟨c, cc, sc⟩ := cov s ss
  have ok := List.all_eq_true.1 cs c cc
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at ok
  obtain ⟨-, lL, z1, z2, hBd, hrows⟩ := ok
  have clear : ∀ g : Fin N, v g ≠ 0 → c.bad.testBit g = false := fun g hg => by
    have a := sv g (by simp [supp, hg])
    have b := congrArg (fun n => n.testBit g) sc
    simpa [Nat.testBit_land, a] using b
  have hO : (0 : ℝ) < F.Om := by exact_mod_cast hF.om0
  have hL : (0 : ℝ) < F.La := by exact_mod_cast hF.la0
  have hR : (0 : ℝ) < F.R := by exact_mod_cast hF.r0
  have hD : (0 : ℝ) < C.D := by exact_mod_cast D0
  have hZ : (0 : ℝ) < C.Z := by exact_mod_cast Z0
  simp only [Cell.places, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at pl
  have k0 : ∀ j : Fin F.k, (0 : ℝ) < F.k := fun j => by exact_mod_cast (Nat.zero_le _).trans_lt j.2
  let q : Fin F.k → Fin P := fun j => ⟨C.q.getD j 0, by rw [← hF.lenD]; exact (pl j j.2).1⟩
  have hq : ∀ j : Fin F.k, below (mix (law F N P) (wts F N)) (q j) ≤ (j + (C.T : ℝ) / C.Z) / F.k ∧
      (j + ((C.T : ℝ) + 1) / C.Z) / F.k ≤ below (mix (law F N P) (wts F N)) (q j) + mix (law F N P) (wts F N) (q j) := fun j => by
    obtain ⟨-, a, b⟩ := pl j j.2
    have a' : (F.k : ℝ) * C.Z * F.cl.getD (C.q.getD j 0) 0 ≤ 2 * F.Om * (j * C.Z + C.T) := by exact_mod_cast a
    have b' : 2 * (F.Om : ℝ) * (j * C.Z + C.T + 1) ≤ F.k * C.Z * (F.cl.getD (C.q.getD j 0) 0 + F.om.getD (C.q.getD j 0) 0) := by exact_mod_cast b
    have := k0 j
    rw [below_eq hF, mix_eq hF, ← add_div]
    constructor
    · rw [show ((j : ℝ) + C.T / C.Z) / F.k = (j * C.Z + C.T) / (F.k * C.Z) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]; simp only [q]; linarith
    · rw [show ((j : ℝ) + (C.T + 1) / C.Z) / F.k = (j * C.Z + C.T + 1) / (F.k * C.Z) by field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]; simp only [q]; linarith
  -- the heights in the tables
  have ht : ∀ (t : ℤ) (Y : List (List ℤ)), heights F C t Y = true → ∀ (g : Fin N) (j : Fin F.k),
      riseAt (mix (law F N P) (wts F N)) (law F N P g) (q j) ((j + (t : ℝ) / C.Z) / F.k) - (j + (t : ℝ) / C.Z) / F.k = ((Y.getD g []).getD j 0 : ℝ) / C.D := fun t Y h g j => by
    simp only [heights, heightOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have e := h g (by rw [hF.lenM]; exact g.2) j j.2
    have e' : ((Y.getD g []).getD j 0 : ℝ) * (2 * F.om.getD (C.q.getD j 0) 0 * (F.k * C.Z)) = C.D * (F.k * C.Z * (F.low.getD g []).getD (C.q.getD j 0) 0 * F.om.getD (C.q.getD j 0) 0 +
        (2 * F.Om * (j * C.Z + t) - F.k * C.Z * F.cl.getD (C.q.getD j 0) 0) * (F.mass.getD g []).getD (C.q.getD j 0) 0 - 2 * F.om.getD (C.q.getD j 0) 0 * (j * C.Z + t)) := by exact_mod_cast e
    have o0 : (0 : ℝ) < F.om.getD (C.q.getD j 0) 0 := by exact_mod_cast hF.omp (q j)
    have := k0 j
    rw [riseAt, below_eq hF, mix_eq hF, law_below hF, law, atPlace]
    simp only [q]
    rw [eq_div_iff hD.ne', ← mul_left_inj' (show (2 * (F.om.getD (C.q.getD j 0) 0 : ℝ) * (F.k * C.Z)) ≠ 0 by positivity), e']
    field_simp
  let e : Fin P → ℝ := fun i => (c.E.getD i 0 : ℝ) / F.R
  let lam : Fin F.k → ℝ := fun j => (c.L.getD j 0 : ℝ) / (F.La * F.R ^ 2)
  have he : ∑ i, len F P i * e i = 0 := by
    rw [dot_eq _ _ P hF.lenD.le] at z1
    have : ∑ i : Fin P, (F.wd.getD i 0 : ℝ) * c.E.getD i 0 = 0 := by exact_mod_cast z1
    calc _ = (∑ i : Fin P, (F.wd.getD i 0 : ℝ) * c.E.getD i 0) / (F.La * F.R) := by rw [sum_div]; exact sum_congr rfl fun i _ => by simp only [len, e]; field_simp
      _ = 0 := by rw [this, zero_div]
  have hl : ∑ j, lam j = 0 := by
    rw [sum_eq _ F.k lL.le] at z2
    simp only [lam]; rw [← sum_div]
    have : ∑ j : Fin F.k, (c.L.getD j 0 : ℝ) = 0 := by exact_mod_cast z2
    rw [this, zero_div]
  -- the value of the certificate for a group
  have val : ∀ (t : ℤ) (Y : List (List ℤ)), heights F C t Y = true → ∀ g : Fin N, c.B ≤ C.D * F.R * dot (F.U.getD g []) c.E + F.Om * dot (Y.getD g []) c.L →
      (C.h : ℝ) / (F.La * F.R ^ 2) ≤ 2 * ∑ s, len F P s * e s * (through (law F N P g) s - through (mix (law F N P) (wts F N)) s) - ∑ s, len F P s * e s ^ 2 +
        ∑ j, lam j * (riseAt (mix (law F N P) (wts F N)) (law F N P g) (q j) ((j + (t : ℝ) / C.Z) / F.k) - (j + (t : ℝ) / C.Z) / F.k) := fun t Y h g hg => by
    have e1 : ∑ s, len F P s * e s * (through (law F N P g) s - through (mix (law F N P) (wts F N)) s) = (dot (F.U.getD g []) c.E : ℝ) / (2 * F.Om * F.La * F.R) := by
      rw [dot_eq _ _ P (hF.U0 g)]; push_cast; rw [sum_div]
      refine sum_congr rfl fun s _ => ?_
      rw [hF.U1, through_eq, through_eq, below_eq hF, mix_eq hF, law_below hF, law]; push_cast; simp only [len, e]; field_simp; ring
    have e2 : ∑ s, len F P s * e s ^ 2 = (dotSq F.wd c.E : ℝ) / (F.La * F.R ^ 2) := by
      rw [dotSq_eq _ _ P hF.lenD.le]; push_cast; rw [sum_div]
      exact sum_congr rfl fun s _ => by simp only [len, e]; field_simp
    have e3 : ∑ j, lam j * (riseAt (mix (law F N P) (wts F N)) (law F N P g) (q j) ((j + (t : ℝ) / C.Z) / F.k) - (j + (t : ℝ) / C.Z) / F.k) = (dot (Y.getD g []) c.L : ℝ) / (C.D * (F.La * F.R ^ 2)) := by
      have comm : dot (Y.getD g []) c.L = dot c.L (Y.getD g []) := by
        generalize Y.getD g [] = a; generalize c.L = b
        induction a generalizing b with
        | nil => cases b <;> simp [dot]
        | cons x a ih => cases b with
          | nil => simp [dot]
          | cons y b => simp only [dot, ih b, mul_comm]
      rw [comm, dot_eq _ _ F.k lL.le]; push_cast; rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [ht t Y h g j]; simp only [lam]; field_simp
    rw [e1, e2, e3]
    have i1 : (F.Om : ℝ) * C.D * (dotSq F.wd c.E + C.h) ≤ C.D * F.R * dot (F.U.getD g []) c.E + F.Om * dot (Y.getD g []) c.L := by exact_mod_cast hBd.trans hg
    have : 2 * ((dot (F.U.getD g []) c.E : ℝ) / (2 * F.Om * F.La * F.R)) - dotSq F.wd c.E / (F.La * F.R ^ 2) + dot (Y.getD g []) c.L / (C.D * (F.La * F.R ^ 2)) - C.h / (F.La * F.R ^ 2) =
        (C.D * F.R * dot (F.U.getD g []) c.E + F.Om * dot (Y.getD g []) c.L - F.Om * C.D * (dotSq F.wd c.E + C.h)) / (F.Om * C.D * F.La * F.R ^ 2) := by field_simp; ring
    have : 0 ≤ (C.D * F.R * dot (F.U.getD g []) c.E + F.Om * dot (Y.getD g []) c.L - F.Om * C.D * (dotSq F.wd c.E + C.h)) / ((F.Om : ℝ) * C.D * F.La * F.R ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have two : ∀ g : Fin N, v g ≠ 0 → _ := fun g hg => rows_spec hrows g (by rw [hF.lenU]; exact g.2) (by rw [lA, hF.lenM]; exact g.2) (by rw [lB, hF.lenM]; exact g.2) (clear g hg)
  refine interval_bound (len_pos hF) (len_one hF) (law F N P) (wts F N) (fun i => ?_) (p := (C.T : ℝ) / C.Z) (r := ((C.T : ℝ) + 1) / C.Z) (by gcongr; linarith) q hq e lam he hl hv
    (fun g hg => ?_) (fun g hg => ?_) t0 t1 hm
  · rw [mix_eq hF]; exact div_pos (by exact_mod_cast hF.omp i) (by positivity)
  · have := val C.T C.YA hA g (two g hg).1; push_cast at this; exact this
  · have := val (C.T + 1) C.YB hB g (two g hg).2; push_cast at this; exact this

end BlendAudit.Levels
