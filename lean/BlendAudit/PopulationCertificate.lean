import BlendAudit.UnequalGroups
import BlendAudit.Certificate

/-!
# A certificate for the population

A certificate proves `Δ ≤ t` on every blend of the people in the sample. If its nonnegative part `N`
exceeds the sampling error of every pair of groups, then the same certificate proves `Δ ≤ t` on every
blend of the populations, with probability at least `1 - δ`. The bound `t` and the certificate may
depend on the data.
-/

open Finset

namespace BlendAudit

variable {K q : ℕ} {Z : Type*} [Fintype Z]

/-! ### The finite check -/

/-- The check. `n` are the group sizes and `l` stands for `log (K (K + 1) / δ)`. -/
def Certifies (A B : Table K q) (n : Fin K → ℕ) (l t : ℚ) (L N : Fin K → Fin K → ℚ)
    (d : Fin K → ℚ) : Prop :=
  (∀ i, 2 ≤ n i) ∧ (-1 ≤ t ∧ t ≤ 1) ∧ (∀ i, ∑ s, (A.pos i s + A.neg i s) = n i) ∧
    (∀ i, ∑ s, B.pos i s = ∑ s, A.pos i s) ∧ (∀ i, ∑ s, B.neg i s = ∑ s, A.neg i s) ∧
    Valid (fun i j => (B.wins i j - A.wins i j) / couples n i j) (fun i j => A.all i j / couples n i j)
      t L N d ∧
    ∀ i j, noise n i j * l ≤ 2 * N i j ^ 2

instance (A B : Table K q) (n : Fin K → ℕ) (l t : ℚ) (L N : Fin K → Fin K → ℚ) (d : Fin K → ℚ) :
    Decidable (Certifies A B n l t L N d) := by unfold Certifies; infer_instance

/-- Counts of the people drawn, by group and score level. -/
def counts {n : Fin K → ℕ} (a : Z → Fin q) (X : (Σ g, Fin (n g)) → Z × Bool) : Table K q where
  pos g s := ∑ i, if (X ⟨g, i⟩).2 = true ∧ a (X ⟨g, i⟩).1 = s then 1 else 0
  neg g s := ∑ i, if (X ⟨g, i⟩).2 = false ∧ a (X ⟨g, i⟩).1 = s then 1 else 0

section link
variable {n : Fin K → ℕ} (a : Z → Fin q) (X : (Σ g, Fin (n g)) → Z × Bool)

omit [Fintype Z] in
lemma sum_counts_pos (g : Fin K) (F : Fin q → ℚ) :
    ∑ s, (counts a X).pos g s * F s = ∑ i, if (X ⟨g, i⟩).2 = true then F (a (X ⟨g, i⟩).1) else 0 := by
  simp only [counts, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (X ⟨g, i⟩).2 = true <;> simp [h]

omit [Fintype Z] in
lemma sum_counts_neg (g : Fin K) (F : Fin q → ℚ) :
    ∑ s, (counts a X).neg g s * F s = ∑ i, if (X ⟨g, i⟩).2 = false then F (a (X ⟨g, i⟩).1) else 0 := by
  simp only [counts, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (X ⟨g, i⟩).2 = false <;> simp [h]

omit [Fintype Z] in
lemma counts_wins {x : Z → ℝ} (ha : ∀ u v, credit (x u) (x v) = (half (a u) (a v) : ℝ)) (g h : Fin K) :
    ((counts a X).wins g h : ℝ) = ∑ i, ∑ j, ker x (X ⟨g, i⟩) (X ⟨h, j⟩) := by
  have e : (counts a X).wins g h = ∑ i, ∑ j,
      if (X ⟨g, i⟩).2 = true ∧ (X ⟨h, j⟩).2 = false then half (a (X ⟨g, i⟩).1) (a (X ⟨h, j⟩).1) else 0 := by
    rw [Table.wins, sum_counts_pos a X g fun s => ∑ m, (counts a X).neg h m * half s m]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_counts_neg]
    by_cases h1 : (X ⟨g, i⟩).2 = true <;> simp [h1]
  rw [e]; push_cast
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ker, ha]
  split_ifs <;> simp

omit [Fintype Z] in
lemma counts_all (g h : Fin K) :
    ((counts a X).all g h : ℝ) = ∑ i, ∑ j, mark (X ⟨g, i⟩) (X ⟨h, j⟩) := by
  have p := sum_counts_pos a X g fun _ => 1
  have m := sum_counts_neg a X h fun _ => 1
  simp only [mul_one] at p m
  rw [Table.all, p, m, sum_mul_sum]; push_cast
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mark]
  by_cases h1 : (X ⟨g, i⟩).2 = true <;> by_cases h2 : (X ⟨h, j⟩).2 = false <;> simp [h1, h2]

end link

/-! ### The pair function -/

/-- Credit of `B` minus credit of `A` minus `t`, for a pair in either order. -/
noncomputable def margin (A B : Score (Fin K) Z) (t : ℝ) (u v : Z × Bool) : ℝ :=
  (ker B.x u v - ker A.x u v - t * mark u v) + (ker B.x v u - ker A.x v u - t * mark v u)

section pair
variable (A B : Score (Fin K) Z)

omit [Fintype Z] in
lemma credit_mem (a b : ℝ) : 0 ≤ credit a b ∧ credit a b ≤ 1 := by
  rw [credit]; split_ifs <;> norm_num

lemma margin_mem {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) (u v : Z × Bool) :
    -1 - t ≤ margin A B t u v ∧ margin A B t u v ≤ 1 - t := by
  obtain ⟨z, b⟩ := u
  obtain ⟨z', b'⟩ := v
  have c1 := credit_mem (B.x z) (B.x z')
  have c2 := credit_mem (A.x z) (A.x z')
  have c3 := credit_mem (B.x z') (B.x z)
  have c4 := credit_mem (A.x z') (A.x z)
  cases b <;> cases b' <;> simp [margin, ker, mark] <;> constructor <;> linarith

lemma margin_self (t : ℝ) (v : Z × Bool) : margin A B t v v = 0 := by
  obtain ⟨z, b⟩ := v
  cases b <;> simp [margin, ker, mark]

lemma margin_swap (t : ℝ) (u v : Z × Bool) : margin A B t u v = margin A B t v u := by
  rw [margin, margin]; ring

lemma margin_mix (t : ℝ) (u v : Z × Bool) :
    margin A B t u v = (1 + t) / 2 * margin A B 1 u v + (1 - t) / 2 * margin A B (-1) u v := by
  simp only [margin]; ring

lemma cross_swap (M : Score (Fin K) Z) (f : Z × Bool → Z × Bool → ℝ) (g h : Fin K) :
    M.cross (fun u v => f v u) g h = M.cross f h g := by
  simp only [Score.cross, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma cross_linear (M : Score (Fin K) Z) (f f' : Z × Bool → Z × Bool → ℝ) (c c' : ℝ) (g h : Fin K) :
    M.cross (fun u v => c * f u v + c' * f' u v) g h = c * M.cross f g h + c' * M.cross f' g h := by
  simp only [Score.cross, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma cross_excess (M : Score (Fin K) Z) (t : ℝ) (g h : Fin K) :
    M.cross (margin A B t) g h =
      (M.cross (ker B.x) g h - M.cross (ker A.x) g h - t * M.cross mark g h) +
      (M.cross (ker B.x) h g - M.cross (ker A.x) h g - t * M.cross mark h g) := by
  rw [← cross_swap M (ker B.x) g h, ← cross_swap M (ker A.x) g h, ← cross_swap M mark g h]
  simp only [Score.cross, margin, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

variable {n : Fin K → ℕ}

lemma average_mix (t : ℝ) (g h : Fin K) (X : (Σ g, Fin (n g)) → Z × Bool) :
    average (margin A B t) g h X = (1 + t) / 2 * average (margin A B 1) g h X +
      (1 - t) / 2 * average (margin A B (-1)) g h X := by
  simp only [average]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => margin_mix A B t _ _

omit [Fintype Z] in
lemma couples_swap (g h : Fin K) : couples n g h = couples n h g := by
  rw [couples, couples]
  by_cases e : g = h
  · subst e; rfl
  · simp [e, Ne.symm e]; ring

omit [Fintype Z] in
lemma noise_swap (g h : Fin K) : noise n g h = noise n h g := by
  rw [noise, noise]
  by_cases e : g = h
  · subst e; rfl
  · simp [e, Ne.symm e]; ring

lemma average_swap (t : ℝ) (g h : Fin K) (X : (Σ g, Fin (n g)) → Z × Bool) :
    average (margin A B t) g h X = average (margin A B t) h g X := by
  rw [average, average, couples_swap, sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => margin_swap A B t _ _

lemma average_counts {a b : Z → Fin q} (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ)) (t : ℝ) (g h : Fin K)
    (X : (Σ g, Fin (n g)) → Z × Bool) :
    average (margin A B t) g h X =
      ((((counts b X).wins g h - (counts a X).wins g h) / couples n g h : ℚ) : ℝ) +
      ((((counts b X).wins h g - (counts a X).wins h g) / couples n h g : ℚ) : ℝ) -
      t * ((((counts a X).all g h / couples n g h : ℚ) : ℝ) +
        (((counts a X).all h g / couples n h g : ℚ) : ℝ)) := by
  rw [couples_swap h g]
  push_cast
  rw [counts_wins a X ha, counts_wins b X hb, counts_wins a X ha, counts_wins b X hb, counts_all,
    counts_all, sum_comm (f := fun i j => ker B.x (X ⟨h, i⟩) (X ⟨g, j⟩)),
    sum_comm (f := fun i j => ker A.x (X ⟨h, i⟩) (X ⟨g, j⟩)),
    sum_comm (f := fun i j => mark (X ⟨h, i⟩) (X ⟨g, j⟩)), average]
  simp only [margin, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

end pair

/-! ### The theorem -/

omit [Fintype Z] in
/-- Unordered pairs of groups, a group with itself included. -/
lemma card_pairs (K : ℕ) :
    2 * (univ.filter fun p : Fin K × Fin K => p.1 ≤ p.2).card = K * (K + 1) := by
  have sw : (univ.filter fun p : Fin K × Fin K => p.2 ≤ p.1).card =
      (univ.filter fun p : Fin K × Fin K => p.1 ≤ p.2).card :=
    card_equiv (Equiv.prodComm _ _) (by simp)
  have un : (univ.filter fun p : Fin K × Fin K => p.1 ≤ p.2) ∪
      (univ.filter fun p : Fin K × Fin K => p.2 ≤ p.1) = univ := by
    ext p; simp [le_total]
  have it : (univ.filter fun p : Fin K × Fin K => p.1 ≤ p.2) ∩
      (univ.filter fun p : Fin K × Fin K => p.2 ≤ p.1) = univ.image fun i : Fin K => (i, i) := by
    ext ⟨i, j⟩
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    exact ⟨fun h => ⟨i, rfl, le_antisymm h.1 h.2⟩, by rintro ⟨k, rfl, rfl⟩; simp⟩
  have c := card_union_add_card_inter (univ.filter fun p : Fin K × Fin K => p.1 ≤ p.2)
    (univ.filter fun p : Fin K × Fin K => p.2 ≤ p.1)
  rw [un, it, sw, card_image_of_injective _ fun i j h => (Prod.mk.inj h).1] at c
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at c
  linarith

lemma gram_nonneg {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ} (hd : ∀ r, 0 ≤ d r) (w : Fin K → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * ∑ r, (d r : ℝ) * L i r * L j r := by
  have : ∑ i, ∑ j, w i * w j * ∑ r, (d r : ℝ) * L i r * L j r =
      ∑ r, (d r : ℝ) * (∑ i, w i * L i r) ^ 2 := by
    simp only [mul_sum]
    calc _ = ∑ i, ∑ r, ∑ j, w i * w j * ((d r : ℝ) * L i r * L j r) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ r, ∑ i, ∑ j, w i * w j * ((d r : ℝ) * L i r * L j r) := sum_comm
      _ = _ := sum_congr rfl fun r _ => by
          rw [pow_two, sum_mul_sum, mul_sum]
          exact sum_congr rfl fun i _ => by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this]
  exact sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast hd r) (sq_nonneg _)

/-- All pairs of groups at once, for every `t` between `-1` and `1`. -/
lemma all_pairs (A B : Score (Fin K) Z) {n : Fin K → ℕ} (hn : ∀ g, 2 ≤ n g) {δ l : ℝ} (hl : 0 ≤ l)
    (hδ : (K:ℝ) * (K + 1) ≤ δ * Real.exp l) :
    1 - δ ≤ prob (fun s : Σ g, Fin (n g) => A.law s.1) fun X => ∀ t : ℝ, -1 ≤ t → t ≤ 1 → ∀ g h,
      A.cross (margin A B t) g h ≤ average (margin A B t) g h X + √((noise n g h : ℝ) * l / 2) := by
  classical
  have hp : ∀ s : Σ g, Fin (n g), IsBlend (A.law s.1) := fun s => A.law_blend s.1
  let S := univ.filter fun p : Fin K × Fin K => p.1 ≤ p.2
  let τ : Bool → ℝ := fun b => if b then 1 else -1
  have τ1 : ∀ b, -1 ≤ τ b ∧ τ b ≤ 1 := fun b => by cases b <;> simp [τ]
  let Bad : S × Bool → ((Σ g, Fin (n g)) → Z × Bool) → Prop := fun j X =>
    √((noise n j.1.1.1 j.1.1.2 : ℝ) * l / 2) ≤
      A.cross (margin A B (τ j.2)) j.1.1.1 j.1.1.2 - average (margin A B (τ j.2)) j.1.1.1 j.1.1.2 X
  have one : ∀ j, prob (fun s : Σ g, Fin (n g) => A.law s.1) (Bad j) ≤ Real.exp (-l) := fun j =>
    average_tail A hn (margin_self A B _) (fun u v u' v' => by
      have h1 := margin_mem A B (τ1 j.2).1 (τ1 j.2).2 u v
      have h2 := margin_mem A B (τ1 j.2).1 (τ1 j.2).2 u' v'
      linarith) _ _ hl
  have tot : prob (fun s : Σ g, Fin (n g) => A.law s.1) (fun X => ∃ j, Bad j X) ≤ δ := by
    refine (prob_exists hp Bad).trans ((sum_le_sum fun j _ => one j).trans ?_)
    have c : (Fintype.card (S × Bool) : ℝ) = K * (K + 1) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm]
      exact_mod_cast card_pairs K
    rw [sum_const, card_univ, nsmul_eq_mul, c, Real.exp_neg]
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos l)]
    exact hδ
  have good := prob_not hp fun X => ∃ j, Bad j X
  refine le_trans (by rw [good]; linarith)
    (prob_mono hp (E := fun X => ¬ ∃ j, Bad j X) fun X hX t h1 h2 g h => ?_)
  have base : ∀ (b : Bool) (g h : Fin K), A.cross (margin A B (τ b)) g h ≤
      average (margin A B (τ b)) g h X + √((noise n g h : ℝ) * l / 2) := fun b g h => by
    have le : ∀ g h : Fin K, g ≤ h → A.cross (margin A B (τ b)) g h ≤
        average (margin A B (τ b)) g h X + √((noise n g h : ℝ) * l / 2) := fun g h hgh => by
      by_contra hc
      exact hX ⟨(⟨(g, h), by simpa [S] using hgh⟩, b), by
        show _ ≤ _
        linarith [not_le.mp hc]⟩
    rcases le_total g h with hgh | hgh
    · exact le g h hgh
    · have := le h g hgh
      rw [average_swap, noise_swap, ← cross_swap] at this
      have e : (fun u v => margin A B (τ b) v u) = margin A B (τ b) := by
        funext u v; exact margin_swap A B _ _ _
      rwa [e] at this
  have b1 := mul_le_mul_of_nonneg_left (base true g h) (by linarith : 0 ≤ (1 + t) / 2)
  have b2 := mul_le_mul_of_nonneg_left (base false g h) (by linarith : 0 ≤ (1 - t) / 2)
  have cm : A.cross (margin A B t) g h = (1 + t) / 2 * A.cross (margin A B 1) g h +
      (1 - t) / 2 * A.cross (margin A B (-1)) g h := by
    rw [← cross_linear]; congr 1; funext u v; exact margin_mix A B t u v
  rw [cm, average_mix]
  simp only [τ, ite_true, Bool.false_eq_true, ite_false] at b1 b2
  linarith

/-- From the pairs of groups to one blend. -/
lemma verdict_of (A B : Score (Fin K) Z) (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) {t : ℝ}
    {G : Fin K → Fin K → ℝ} {w : Fin K → ℝ} (hw : IsBlend w) (g0 : 0 ≤ ∑ g, ∑ h, w g * w h * G g h)
    (p0 : 0 < A.prev w) (p1 : A.prev w < 1)
    (key : ∀ g h, A.cross (margin A B t) g h ≤ -G g h) :
    B.auroc w - A.auroc w ≤ t := by
  have law : B.law = A.law := by funext g v; rw [Score.law, Score.law, hpos, hneg]
  have fb : B.form (ker B.x) w = A.form (ker B.x) w := by simp only [Score.form, Score.cross, law]
  have pr : B.prev w = A.prev w := by rw [B.prev_law, A.prev_law, law]
  have sw : ∀ F : Fin K → Fin K → ℝ, ∑ g, ∑ h, w g * w h * F h g = ∑ g, ∑ h, w g * w h * F g h :=
    fun F => by
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  have tot : ∑ g, ∑ h, w g * w h * A.cross (margin A B t) g h =
      2 * (A.form (ker B.x) w - A.form (ker A.x) w - t * A.form mark w) := by
    simp only [cross_excess, mul_add, sum_add_distrib]
    rw [sw fun g h => A.cross (ker B.x) g h - A.cross (ker A.x) g h - t * A.cross mark g h, ← two_mul]
    congr 1
    simp only [Score.form, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  have le : ∑ g, ∑ h, w g * w h * A.cross (margin A B t) g h ≤
      -∑ g, ∑ h, w g * w h * G g h := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun h _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (key g h) (mul_nonneg (hw.1 g) (hw.1 h))
  have D : 0 < A.prev w * (1 - A.prev w) := mul_pos p0 (by linarith)
  rw [A.form_mark hw] at tot
  rw [A.auroc_form, B.auroc_form, fb, pr, ← sub_div, div_le_iff₀ D]
  linarith

/-- From the pairs of groups to every blend. -/
lemma verdict (A B : Score (Fin K) Z) (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) {t : ℝ}
    {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ} (hd : ∀ r, 0 ≤ d r) {w : Fin K → ℝ} (hw : IsBlend w)
    (p0 : 0 < A.prev w) (p1 : A.prev w < 1)
    (key : ∀ g h, A.cross (margin A B t) g h ≤ -∑ r, (d r : ℝ) * L g r * L h r) :
    B.auroc w - A.auroc w ≤ t :=
  verdict_of A B hpos hneg hw (gram_nonneg (L := L) hd w) p0 p1 key

/-- **A certificate for the population.** Draw `n g` labelled people from each group `g`, with
independent draws. With probability at least `1 - δ`, whenever the finite check accepts a bound `t`,
the AUROC of `B` exceeds that of `A` by at most `t` on every blend of the populations. The bound and
the certificate may be chosen after looking at the data. -/
theorem population_certificate (A B : Score (Fin K) Z) (hpos : A.pos = B.pos) (hneg : A.neg = B.neg)
    {a b : Z → Fin q} (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ)) (n : Fin K → ℕ) {δ : ℝ} {l : ℚ}
    (h0 : 0 ≤ δ) (hl : 0 ≤ l) (hδ : (K:ℝ) * (K + 1) ≤ δ * Real.exp l) :
    1 - δ ≤ prob (fun s : Σ g, Fin (n g) => A.law s.1) fun X =>
      ∀ t L N d, Certifies (counts a X) (counts b X) n l t L N d →
        ∀ w, IsBlend w → 0 < A.prev w → A.prev w < 1 → B.auroc w - A.auroc w ≤ t := by
  classical
  have hp : ∀ s : Σ g, Fin (n g), IsBlend (A.law s.1) := fun s => A.law_blend s.1
  by_cases hn : ∀ g, 2 ≤ n g
  swap
  · have : prob (fun s : Σ g, Fin (n g) => A.law s.1) (fun _ => True) = 1 := by
      simp [prob, mean_const hp]
    refine le_trans (by linarith) (this.symm.le.trans (prob_mono hp fun X _ t L N d hC => ?_))
    exact absurd hC.1 hn
  refine (all_pairs A B hn (by exact_mod_cast hl) hδ).trans (prob_mono hp fun X hX t L N d hC w hw p0 p1 => ?_)
  obtain ⟨-, ⟨t1, t2⟩, -, -, -, ⟨hd, hN, he⟩, hr⟩ := hC
  have key : ∀ g h, A.cross (margin A B t) g h ≤ -∑ r, (d r : ℝ) * L g r * L h r := fun g h => by
    have h1 := hX t (by exact_mod_cast t1) (by exact_mod_cast t2) g h
    have h2 : √((noise n g h : ℝ) * l / 2) ≤ N g h := by
      refine Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hN g h, ?_⟩
      have : (noise n g h : ℝ) * l ≤ 2 * (N g h : ℝ) ^ 2 := by exact_mod_cast hr g h
      linarith
    have h3 := congrArg (fun x : ℚ => (x : ℝ)) (he g h)
    rw [average_counts A B ha hb] at h1
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_sum] at h3 h1 ⊢
    linarith
  exact verdict A B hpos hneg hd hw p0 p1 key

omit [Fintype Z] in
/-- Scores given by their level satisfy the assumption on `a` and `b`. -/
lemma credit_level (hq : 0 < q) (i j : Fin q) :
    credit ((i:ℝ) / q) ((j:ℝ) / q) = (half i j : ℝ) := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  have lt : (j:ℝ) / q < (i:ℝ) / q ↔ (j:ℕ) < i := by rw [div_lt_div_iff_of_pos_right h]; exact Nat.cast_lt
  have eq : (i:ℝ) / q = (j:ℝ) / q ↔ (i:ℕ) = j := by rw [div_left_inj₀ h.ne']; exact Nat.cast_inj
  simp only [credit, half, lt, eq]
  split_ifs <;> simp

/-- Four groups at the 95% level: `l = 6` is enough. -/
lemma four_groups : ((4:ℕ):ℝ) * ((4:ℕ) + 1) ≤ 1 / 20 * Real.exp ((6:ℚ):ℝ) := by
  have h : Real.exp ((6:ℚ):ℝ) = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
  have e := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  rw [h]; norm_num at e ⊢; linarith

/-- Nine groups at the 95% level: `l = 15 / 2` is enough. -/
lemma nine_groups : ((9:ℕ):ℝ) * ((9:ℕ) + 1) ≤ 1 / 20 * Real.exp ((15 / 2 : ℚ):ℝ) := by
  have h : Real.exp ((15 / 2 : ℚ):ℝ) ^ 2 = Real.exp 1 ^ 15 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  have e := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 15
  have : (1800:ℝ) ≤ Real.exp ((15 / 2 : ℚ):ℝ) :=
    le_of_sq_le_sq (by rw [h]; exact le_trans (by norm_num) e) (Real.exp_pos _).le
  push_cast at this ⊢
  linarith

end BlendAudit
