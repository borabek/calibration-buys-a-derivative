import BlendAudit.LevelCells
import BlendAudit.SharpUpper

/-!
# Cells that cover every shift

A chain of cells leaves no gap in `[0, 1]`. So checked cells bound the squared distance of every matched blend at every shift, and also the mean of the least squared distance over the shifts.
The last part shows that matched blends of at most `k` groups always exist.
-/

open Finset MeasureTheory

namespace BlendAudit

namespace Levels

/-- The cells follow each other from `a / b` to `1`. -/
def chain : ℕ → ℕ → List Cell → Bool
  | _, _, [] => false
  | a, b, [C] => C.T * b == a * C.Z && C.T + 1 == C.Z
  | a, b, C :: D :: l => C.T * b == a * C.Z && chain (C.T + 1) C.Z (D :: l)

lemma chain_cons {a b : ℕ} {C : Cell} : ∀ {l : List Cell}, chain a b (C :: l) = true → C.T * b = a * C.Z ∧ ((l = [] ∧ C.T + 1 = C.Z) ∨ (l ≠ [] ∧ chain (C.T + 1) C.Z l = true))
  | [], h => by simpa [chain] using h
  | D :: l, h => by simpa [chain] using h

/-- All sets of `k` out of `N` groups, as masks. -/
def masks (N k : ℕ) : List ℕ := (List.range (2 ^ N)).filter fun s => ((List.range N).filter s.testBit).length == k

lemma masks_cover {N k : ℕ} (hk : k ≤ N) (A : Finset (Fin N)) (hA : A.card ≤ k) : ∃ s ∈ masks N k, ∀ g ∈ A, s.testBit g = true := by
  obtain ⟨B, hB, cB⟩ := exists_superset_card_eq hA (by simpa using hk)
  have tb : ∀ i (h : i < N), (Nat.ofBits fun g : Fin N => decide (g ∈ B)).testBit i = decide ((⟨i, h⟩ : Fin N) ∈ B) := fun i h => Nat.testBit_ofBits_lt _ i h
  refine ⟨Nat.ofBits fun g : Fin N => decide (g ∈ B), ?_, fun g hg => by rw [tb g g.2]; simpa using hB hg⟩
  simp only [masks, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨Nat.ofBits_lt_two_pow _, ?_⟩
  rw [← cB, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  symm
  refine card_bij (fun g _ => (g : ℕ)) (fun g hg => ?_) (fun a _ b _ h => Fin.ext h) (fun i hi => ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨g.2, by rw [tb g g.2]; simpa using hg⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
    have := hi.2; rw [tb i hi.1] at this; simpa using this

lemma chain_covers : ∀ {l : List Cell} {a b : ℕ}, 0 < b → (∀ C ∈ l, 0 < C.Z) → chain a b l = true → ∀ θ : ℝ, (a : ℝ) / b ≤ θ → θ ≤ 1 →
    ∃ C ∈ l, (C.T : ℝ) / C.Z ≤ θ ∧ θ ≤ (C.T + 1) / C.Z
  | [], _, _, _, _, h, _, _, _ => by simp [chain] at h
  | C :: l, a, b, hb, hZ, h, θ, t0, t1 => by
    have h := chain_cons h
    have z : 0 < C.Z := hZ C (by simp)
    have e : (C.T : ℝ) / C.Z = a / b := by rw [div_eq_div_iff (by positivity) (by positivity)]; exact_mod_cast h.1
    rcases le_total θ (((C.T : ℝ) + 1) / C.Z) with c | c
    · exact ⟨C, by simp, e ▸ t0, c⟩
    · rcases h.2 with ⟨rfl, h2⟩ | ⟨-, h2⟩
      · have : (C.T : ℝ) + 1 = C.Z := by exact_mod_cast h2
        exact ⟨C, by simp, e ▸ t0, by rw [this, div_self (by positivity)]; exact t1⟩
      · obtain ⟨E, hE, x⟩ := chain_covers z (fun E hE => hZ E (List.mem_cons_of_mem _ hE)) h2 θ (by push_cast; exact c) t1
        exact ⟨E, List.mem_cons_of_mem _ hE, x⟩

variable {F : Family} {N P : ℕ}

lemma cell_pos {sets : List ℕ} {C : Cell} (h : C.ok F sets = true) : 0 < C.Z := by
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h; exact h.1

/-- **Every shift.** -/
theorem all_shifts (hF : F.Good N P) (hN : F.k ≤ N) {l : List Cell} (hl : l.all (Cell.ok F (masks N F.k)) = true) (hc : chain 0 1 l = true) {γ : ℝ}
    (hg : ∀ C ∈ l, γ ≤ (C.h : ℝ) / (F.La * F.R ^ 2)) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) {v : Fin N → ℝ} (hv : IsBlend v) (hk : (supp v).card ≤ F.k)
    (hm : MatchesLevels (below (len F P)) (law F N P) (wts F N) v F.k θ) : γ ≤ lawVar (below (len F P)) (mix (law F N P) v) (mix (law F N P) (wts F N)) := by
  rw [List.all_eq_true] at hl
  obtain ⟨C, hC, a, b⟩ := chain_covers one_pos (fun C hC => cell_pos (hl C hC)) hc θ (by simpa using t0) t1
  exact (hg C hC).trans (cell_sound hF (masks_cover hN) (hl C hC) a b hv hk hm)

/-- The bounds of the cells, as a function of the shift. -/
noncomputable def profile (F : Family) : List Cell → ℝ → ℝ
  | [], _ => 0
  | C :: l, t => (C.h : ℝ) / (F.La * F.R ^ 2) * (step ((C.T : ℝ) / C.Z) t - step (((C.T : ℝ) + 1) / C.Z) t) + profile F l t

lemma profile_nice (F : Family) : ∀ l, Nice (profile F l)
  | [] => Nice.const 0
  | _ :: l => ((Nice.const _).mul ((Nice.step _).sub (Nice.step _))).add (profile_nice F l)

lemma profile_before : ∀ {l : List Cell} {a b : ℕ}, 0 < b → (∀ C ∈ l, 0 < C.Z) → chain a b l = true → ∀ t : ℝ, t < (a : ℝ) / b → profile F l t = 0
  | [], _, _, _, _, _, _, _ => rfl
  | C :: l, a, b, hb, hZ, h, t, ht => by
    have h := chain_cons h
    have z : 0 < C.Z := hZ C (by simp)
    have e : (C.T : ℝ) / C.Z = a / b := by rw [div_eq_div_iff (by positivity) (by positivity)]; exact_mod_cast h.1
    have u : (C.T : ℝ) / C.Z < (C.T + 1) / C.Z := by gcongr; linarith
    rw [← e] at ht
    rw [profile, step, step, if_neg (not_le.2 ht), if_neg (not_le.2 (ht.trans u))]
    rcases h.2 with ⟨rfl, -⟩ | ⟨-, h2⟩
    · simp [profile]
    · rw [profile_before z (fun E hE => hZ E (List.mem_cons_of_mem _ hE)) h2 t (by push_cast; exact ht.trans u)]; ring

lemma profile_at : ∀ {l : List Cell} {a b : ℕ}, 0 < b → (∀ C ∈ l, 0 < C.Z) → chain a b l = true → ∀ t : ℝ, (a : ℝ) / b ≤ t → t < 1 →
    ∃ C ∈ l, (C.T : ℝ) / C.Z ≤ t ∧ t ≤ (C.T + 1) / C.Z ∧ profile F l t = (C.h : ℝ) / (F.La * F.R ^ 2)
  | [], _, _, _, _, h, _, _, _ => by simp [chain] at h
  | C :: l, a, b, hb, hZ, h, t, t0, t1 => by
    have h := chain_cons h
    have z : 0 < C.Z := hZ C (by simp)
    have e : (C.T : ℝ) / C.Z = a / b := by rw [div_eq_div_iff (by positivity) (by positivity)]; exact_mod_cast h.1
    rw [← e] at t0
    rcases h.2 with ⟨rfl, h2⟩ | ⟨-, h2⟩
    · have : (C.T : ℝ) + 1 = C.Z := by exact_mod_cast h2
      have o : ((C.T : ℝ) + 1) / C.Z = 1 := by rw [this, div_self (by positivity)]
      refine ⟨C, by simp, t0, by rw [o]; exact t1.le, ?_⟩
      rw [profile, step, step, if_pos t0, o, if_neg (not_le.2 t1), profile]; ring
    · have hZ' : ∀ E ∈ l, 0 < E.Z := fun E hE => hZ E (List.mem_cons_of_mem _ hE)
      rcases lt_or_ge t (((C.T : ℝ) + 1) / C.Z) with c | c
      · refine ⟨C, by simp, t0, c.le, ?_⟩
        rw [profile, step, step, if_pos t0, if_neg (not_le.2 c), profile_before z hZ' h2 t (by push_cast; exact c)]; ring
      · obtain ⟨E, hE, x, y, w⟩ := profile_at z hZ' h2 t (by push_cast; exact c) t1
        refine ⟨E, List.mem_cons_of_mem _ hE, x, y, ?_⟩
        rw [profile, step, step, if_pos t0, if_pos c, w]; ring

lemma profile_integral (n : ℕ) (hn : 0 < n) : ∀ l : List Cell, (∀ C ∈ l, C.Z = n ∧ C.T + 1 ≤ C.Z) →
    ∫ t in (0:ℝ)..1, profile F l t = (((l.map Cell.h).sum : ℤ) : ℝ) / (F.La * F.R ^ 2 * n)
  | [], _ => by simp [profile]
  | C :: l, h => by
    obtain ⟨e, u⟩ := h C (by simp)
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have u' : (C.T : ℝ) + 1 ≤ n := by exact_mod_cast e ▸ u
    have a1 : (C.T : ℝ) / n ≤ 1 := by rw [div_le_one n0]; linarith
    have b1 : ((C.T : ℝ) + 1) / n ≤ 1 := by rwa [div_le_one n0]
    simp only [profile, e]
    rw [intervalIntegral.integral_add ((Nice.const _).mul ((Nice.step _).sub (Nice.step _))).integrable (profile_nice F l).integrable, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Nice.step _).integrable (Nice.step _).integrable, integral_step (by positivity) a1, integral_step (by positivity) b1,
      profile_integral n hn l fun E hE => h E (List.mem_cons_of_mem _ hE)]
    simp only [List.map_cons, List.sum_cons]; push_cast
    rw [show 1 - (C.T : ℝ) / n - (1 - (C.T + 1) / n) = 1 / n by ring, div_mul_div_comm, mul_one, ← add_div]

/-- **The mean over the shifts.** -/
theorem mean_shift (hF : F.Good N P) (hN : F.k ≤ N) {l : List Cell} (hl : l.all (Cell.ok F (masks N F.k)) = true) (hc : chain 0 1 l = true)
    {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) {v : Fin N → ℝ} (hv : IsBlend v) (hk : (supp v).card ≤ F.k)
    (hm : MatchesLevels (below (len F P)) (law F N P) (wts F N) v F.k θ) : profile F l θ ≤ lawVar (below (len F P)) (mix (law F N P) v) (mix (law F N P) (wts F N)) := by
  rw [List.all_eq_true] at hl
  obtain ⟨C, hC, a, b, e⟩ := profile_at (F := F) one_pos (fun C hC => cell_pos (hl C hC)) hc θ (by simpa using t0) t1
  rw [e]; exact cell_sound hF (masks_cover hN) (hl C hC) a b hv hk hm

end Levels

section exist
variable {P : ℕ} {ι : Type*} [Fintype ι]

/-- Every level is reached. -/
lemma reach {ω : Fin P → ℝ} (pos : ∀ i, 0 < ω i) (one : ∑ i, ω i = 1) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) : ∃ (s : Fin P) (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ below ω s + a * ω s = l := by
  classical
  have ne : (univ.filter fun s => l ≤ through ω s).Nonempty := by
    rcases Nat.eq_zero_or_pos P with h | h
    · subst h; simp at one
    · refine ⟨⟨P - 1, by omega⟩, ?_⟩
      simp only [mem_filter, mem_univ, true_and]
      have : through ω ⟨P - 1, by omega⟩ = 1 := by
        rw [← one, through]; exact sum_congr rfl fun i _ => if_pos (Fin.le_def.2 (by have := i.2; simp only; omega))
      rw [this]; exact l1
  set s := (univ.filter fun s => l ≤ through ω s).min' ne with hs
  have h1 : l ≤ through ω s := by simpa using min'_mem _ ne
  have h2 : below ω s ≤ l := by
    rcases Nat.eq_zero_or_pos s.1 with h | h
    · have : below ω s = 0 := sum_eq_zero fun i _ => if_neg (by rw [Fin.lt_def, h]; omega)
      rw [this]; exact l0
    · let p : Fin P := ⟨s.1 - 1, by have := s.2; omega⟩
      have ps : p < s := Fin.lt_def.2 (by simp only [p]; omega)
      have : through ω p < l := by
        by_contra c
        exact absurd (min'_le (univ.filter fun s => l ≤ through ω s) p (by simpa using c)) (not_le.2 ps)
      have e := below_gap ω ps
      have z : ∑ i, (if p < i ∧ i < s then ω i else 0) = 0 := sum_eq_zero fun i _ => if_neg fun c => by
        have := Fin.lt_def.1 c.1; have := Fin.lt_def.1 c.2; simp only [p] at *; omega
      rw [z, add_zero, ← through_eq] at e
      rw [e]; exact this.le
  rw [through_eq] at h1
  have ps := pos s
  exact ⟨s, (l - below ω s) / ω s, div_nonneg (by linarith) ps.le, by rw [div_le_one ps]; linarith, by field_simp; ring⟩

/-- **Matched blends exist.** For every shift some blend of at most `k` groups matches the levels. -/
theorem matched_exists {len : Fin P → ℝ} (pos : ∀ i, 0 < len i) (β : ι → Fin P → ℝ) (hβ : ∀ g, IsBlend (β g)) {w : ι → ℝ} (hw : IsBlend w) (full : ∀ i, 0 < mix β w i) {k : ℕ} (hk : 0 < k)
    {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) : ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ MatchesLevels (below len) β w v k θ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have one : ∑ i, mix β w i = 1 := by
    unfold mix; rw [sum_comm]; simp only [← mul_sum, (hβ _).2, mul_one]; exact hw.2
  have lev : ∀ j : Fin (m + 1), 0 ≤ ((j : ℝ) + θ) / ((m + 1 : ℕ) : ℝ) ∧ ((j : ℝ) + θ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := fun j => by
    have : (j : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast j.2
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  choose s a a0 a1 h using fun j => reach full one (lev j).1 (lev j).2
  let H : Fin (m + 1) → ι → ℝ := fun j g => below (β g) (s j) + a j * β g (s j)
  have Hmix : ∀ (u : ι → ℝ) j, below (mix β u) (s j) + a j * mix β u (s j) = ∑ g, u g * H j g := fun u j => by
    rw [below_mix, mix, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by simp only [H]; ring
  obtain ⟨v, hv, cv, rv, -⟩ := exists_sparse_rows' (fun (j : Fin m) g => H j.succ g - H 0 g) (fun _ => 0) (convexOn_const 0 convex_univ) w hw
  refine ⟨v, hv, by simpa using cv, s, a, (∑ g, v g * H 0 g) - ∑ g, w g * H 0 g, fun j => ⟨a0 j, a1 j, ?_, ?_⟩⟩
  · rw [heightIn_below pos]; exact h j
  · rw [heightIn_below pos, Hmix, ← h j, Hmix]
    refine Fin.cases (by ring) (fun j => ?_) j
    have := rv j
    simp only [mul_sub, sum_sub_distrib] at this
    linarith

end exist

end BlendAudit
