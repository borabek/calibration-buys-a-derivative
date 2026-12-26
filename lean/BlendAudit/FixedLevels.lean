import BlendAudit.LevelFive1
import BlendAudit.LevelFive2
import BlendAudit.LevelTwelve1
import BlendAudit.LevelTwelve2
import BlendAudit.LevelTwelve3

/-!
# Evenly spaced levels are not enough

For the constant of the quantisation law one would like a blend of at most `k` groups whose distribution function stays, up to a constant, within the squared distance `1 / (12 k²)` of the one of `w`.
A natural way is to match the levels `(j + θ) / k` and to choose the shift `θ` well. Two families show that this way fails. In the first the mean over the shifts is above the bound, in the second every
shift is.
-/

open Finset MeasureTheory

namespace BlendAudit
open Levels

/-- What the two families share: places in order on the circle, laws, a blend, and matched blends of at most `k` groups at every shift. -/
structure LevelFamily {N P : ℕ} (x : Fin P → ℝ) (β : Fin N → Fin P → ℝ) (w : Fin N → ℝ) (k : ℕ) : Prop where
  places : StrictMono x ∧ ∀ s, 0 ≤ x s ∧ x s < 1
  laws : ∀ g, IsBlend (β g)
  blend : IsBlend w
  matched : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ MatchesLevels x β w v k θ

lemma Levels.mix_pos {F : Family} {N P : ℕ} (hF : F.Good N P) (i : Fin P) : 0 < mix (law F N P) (wts F N) i := by
  have : (0:ℝ) < F.Om := by exact_mod_cast hF.om0
  rw [mix_eq hF]; exact div_pos (by exact_mod_cast hF.omp i) (by positivity)

lemma Levels.family {F : Family} {N P : ℕ} (hF : F.Good N P) (hk : 0 < F.k) : LevelFamily (below (len F P)) (law F N P) (wts F N) F.k where
  places := ⟨below_strict (len_pos hF), fun s => ⟨(below_mem (len_pos hF) (len_one hF) s).1, by
    have h := rest_len (len_one hF) s
    have : 0 < ∑ i, if s ≤ i then len F P i else 0 := sum_pos' (fun i _ => by split_ifs; exacts [(len_pos hF i).le, le_rfl]) ⟨s, mem_univ _, by simpa using len_pos hF s⟩
    linarith⟩⟩
  laws := law_blend hF
  blend := wts_blend hF
  matched _ t0 t1 := matched_exists (len_pos hF) _ (law_blend hF) (wts_blend hF)
    (mix_pos hF) hk t0 t1

namespace Levels
set_option maxRecDepth 100000

def fiveCells : List Cell := fiveA ++ fiveB
def twelveCells : List Cell := twelveA ++ twelveB ++ twelveC
theorem fiveCells_ok : fiveCells.all (Cell.ok fiveGroups (masks 5 fiveGroups.k)) = true := by
  have e : masks 5 fiveGroups.k = threes := threes_eq.symm
  rw [e, fiveCells, List.all_append, fiveA_ok, fiveB_ok, Bool.and_self]
theorem twelveCells_ok : twelveCells.all (Cell.ok twelveGroups (masks 12 twelveGroups.k)) = true := by
  have e : masks 12 twelveGroups.k = sevens := sevens_eq.symm
  rw [e, twelveCells, List.all_append, List.all_append, twelveA_ok, twelveB_ok, twelveC_ok, Bool.and_self, Bool.and_self]
theorem fiveCells_chain : chain 0 1 fiveCells = true := by decide +kernel
theorem twelveCells_chain : chain 0 1 twelveCells = true := by decide +kernel
theorem fiveCells_grid : ∀ C ∈ fiveCells, C.Z = 368 ∧ C.T + 1 ≤ C.Z := by
  have h : fiveCells.all (fun C => decide (C.Z = 368 ∧ C.T + 1 ≤ C.Z)) = true := by decide +kernel
  exact fun C hC => of_decide_eq_true (List.all_eq_true.1 h C hC)
theorem fiveCells_sum : 116 * (16 * 60000 ^ 2 * 368) < 100 * 108 * (fiveCells.map Cell.h).sum := by decide +kernel
theorem twelveCells_least : ∀ C ∈ twelveCells, 102 * (40 * 84000 ^ 2) ≤ 100 * 588 * C.h := by
  have h : twelveCells.all (fun C => decide (102 * (40 * 84000 ^ 2) ≤ 100 * 588 * C.h)) = true := by decide +kernel
  exact fun C hC => of_decide_eq_true (List.all_eq_true.1 h C hC)
end Levels

/-- **The mean over the shifts can be too large.** Five groups, three levels. The least squared distance of the matched blends of at most three groups has a mean over the shifts above `1.16 / (12 · 3²)`. -/
theorem levels_mean : ∃ (x : Fin 6 → ℝ) (β : Fin 5 → Fin 6 → ℝ) (w : Fin 5 → ℝ) (c : ℝ → ℝ), LevelFamily x β w 3 ∧ Nice c ∧
    (∀ θ, 0 ≤ θ → θ < 1 → ∀ v, IsBlend v → (supp v).card ≤ 3 → MatchesLevels x β w v 3 θ → c θ ≤ lawVar x (mix β v) (mix β w)) ∧
    1.16 / (12 * 3 ^ 2) < ∫ θ in (0:ℝ)..1, c θ := by
  refine ⟨_, _, _, profile fiveGroups fiveCells, family fiveGroups_good (by decide), profile_nice _ _, fun θ t0 t1 v hv hk hm =>
    mean_shift fiveGroups_good (by decide) fiveCells_ok fiveCells_chain t0 t1 hv hk hm, ?_⟩
  rw [profile_integral 368 (by norm_num) _ fiveCells_grid, lt_div_iff₀ (by simp only [fiveGroups]; norm_num)]
  have h : (116 * (16 * 60000 ^ 2 * 368) : ℝ) < 100 * 108 * (((fiveCells.map Cell.h).sum : ℤ) : ℝ) := by exact_mod_cast fiveCells_sum
  generalize (((fiveCells.map Cell.h).sum : ℤ) : ℝ) = r at h ⊢
  simp only [fiveGroups]; push_cast; linarith

/-- **Every shift can be too large.** Twelve groups, seven levels. Every blend of at most seven groups that matches the levels, at any shift, keeps a squared distance of at least `1.02 / (12 · 7²)`. -/
theorem levels_everywhere : ∃ (x : Fin 14 → ℝ) (β : Fin 12 → Fin 14 → ℝ) (w : Fin 12 → ℝ), LevelFamily x β w 7 ∧
    ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ v, IsBlend v → (supp v).card ≤ 7 → MatchesLevels x β w v 7 θ → 1.02 / (12 * 7 ^ 2) ≤ lawVar x (mix β v) (mix β w) := by
  refine ⟨_, _, _, family twelveGroups_good (by decide), fun θ t0 t1 v hv hk hm =>
    all_shifts twelveGroups_good (by decide) twelveCells_ok twelveCells_chain (fun C hC => ?_) t0 t1 hv hk hm⟩
  rw [le_div_iff₀ (by simp only [twelveGroups]; norm_num)]
  have h : (102 * (40 * 84000 ^ 2) : ℝ) ≤ 100 * 588 * (C.h : ℝ) := by exact_mod_cast twelveCells_least C hC
  simp only [twelveGroups]; push_cast; linarith

end BlendAudit
