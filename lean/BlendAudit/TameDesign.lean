import BlendAudit.DrawsBound

/-!
# Samples drawn without replacement

A law on samples is tame when the mean of every product `∏ φ (x i)` of non-negative factors is at most
`exp (∑ v, M v * (φ v - 1))`, with `M v` the expected number of times that `v` is drawn. Independent draws are tame,
so is a uniform sample without replacement from a finite list, and so is a sample that joins tame samples from any number of strata,
with any rates. The bounds for sums over units need nothing else.
-/

open Finset

namespace BlendAudit

/-! ### Laws on a finite set -/

section law
variable {S : Type*} [Fintype S] {Q : S → ℝ}

open Classical in
/-- Probability of an event under a law on a finite set. -/
noncomputable def chance (Q : S → ℝ) (E : S → Prop) : ℝ := ∑ x, if E x then Q x else 0

lemma chance_markov (hQ : ∀ x, 0 ≤ Q x) {E : S → Prop} {f : S → ℝ} (f0 : ∀ x, 0 ≤ f x) (h : ∀ x, E x → 1 ≤ f x) :
    chance Q E ≤ ∑ x, Q x * f x := by
  classical
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact le_mul_of_one_le_right (hQ x) (h x hx)
  · exact mul_nonneg (hQ x) (f0 x)

lemma chance_mono (hQ : ∀ x, 0 ≤ Q x) {E E' : S → Prop} (h : ∀ x, E x → E' x) : chance Q E ≤ chance Q E' := by
  classical
  refine sum_le_sum fun x _ => ?_
  by_cases h1 : E x
  · simp [h1, h x h1]
  · rw [ite_eq_right h1]; split_ifs <;> simp [hQ x]

lemma chance_or (hQ : ∀ x, 0 ≤ Q x) (E E' : S → Prop) : chance Q (fun x => E x ∨ E' x) ≤ chance Q E + chance Q E' := by
  classical
  rw [chance, chance, chance, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h1 : E x <;> by_cases h2 : E' x <;> simp [h1, h2, hQ x]

lemma chance_exists (hQ : ∀ x, 0 ≤ Q x) {J : Type*} [Fintype J] (E : J → S → Prop) :
    chance Q (fun x => ∃ j, E j x) ≤ ∑ j, chance Q (E j) := by
  classical
  simp only [chance]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h0 : ∀ j ∈ univ, (0:ℝ) ≤ if E j x then Q x else 0 := fun j _ => by split_ifs <;> simp [hQ x]
  by_cases h : ∃ j, E j x
  · obtain ⟨j, hj⟩ := h
    rw [ite_eq_left ⟨j, hj⟩]
    have := single_le_sum h0 (mem_univ j)
    simpa [hj] using this
  · rw [ite_eq_right h]; exact sum_nonneg h0

lemma chance_not (hQ : ∑ x, Q x = 1) (E : S → Prop) : chance Q (fun x => ¬ E x) = 1 - chance Q E := by
  classical
  rw [eq_sub_iff_add_eq, chance, chance, ← sum_add_distrib, ← hQ]
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

lemma chance_none {E : S → Prop} (h : ∀ x, ¬ E x) : chance Q E = 0 := by simp [chance, h]

/-- A law that gives no sample more than `C` times its probability under `P`. -/
lemma chance_tilted {P : S → ℝ} (P1 : ∑ x, P x = 1) (Q1 : ∑ x, Q x = 1) {C δ : ℝ} (hQ : ∀ x, Q x ≤ C * P x)
    {E : S → Prop} (hE : 1 - δ ≤ chance P E) : 1 - C * δ ≤ chance Q E := by
  classical
  have C0 : 0 ≤ C := by
    have := sum_le_sum fun x (_ : x ∈ univ) => hQ x
    rw [Q1, ← mul_sum, P1] at this; linarith
  have bad : chance Q (fun x => ¬ E x) ≤ C * chance P fun x => ¬ E x := by
    rw [chance, chance, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h : E x
    · simp [h]
    · simpa [h] using hQ x
  rw [chance_not Q1, chance_not P1] at bad
  have := mul_le_mul_of_nonneg_left (show 1 - chance P E ≤ δ by linarith) C0
  linarith

end law

/-! ### Independent parts -/

section parts
variable {T : Type*} [Fintype T] [DecidableEq T] {B : T → Type*} [∀ t, Fintype (B t)] {Q : ∀ t, B t → ℝ}

lemma prod_law_one (hQ : ∀ t, ∑ y, Q t y = 1) : ∑ Y : ∀ t, B t, ∏ t, Q t (Y t) = 1 := by
  have := prod_univ_sum (fun t => (univ : Finset (B t))) Q
  rw [Fintype.piFinset_univ] at this
  rw [← this]; exact prod_eq_one fun t _ => hQ t

/-- One part taken out. -/
lemma law_split (t : T) (G : B t → (∀ s : {s // s ≠ t}, B s) → ℝ) :
    ∑ Y : ∀ t, B t, (∏ s, Q s (Y s)) * G (Y t) (fun s => Y s) =
      ∑ x, Q t x * ∑ r : ∀ s : {s // s ≠ t}, B s, (∏ s, Q s.1 (r s)) * G x r := by
  rw [← (Equiv.piSplitAt t B).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have e1 : (Equiv.piSplitAt t B).symm (x, r) t = x := by simp [Equiv.piSplitAt]
  have e2 : ∀ s : {s // s ≠ t}, (Equiv.piSplitAt t B).symm (x, r) s = r s := fun s => by
    simp [Equiv.piSplitAt, s.2]
  rw [e1]
  simp only [e2]
  have : ∏ s, Q s ((Equiv.piSplitAt t B).symm (x, r) s) = Q t x * ∏ s : {s // s ≠ t}, Q s.1 (r s) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ t, e1]
    simp only [e2]
  rw [this]; ring

lemma law_one (hQ : ∀ t, ∑ y, Q t y = 1) (t : T) (f : B t → ℝ) :
    ∑ Y : ∀ t, B t, (∏ s, Q s (Y s)) * f (Y t) = ∑ x, Q t x * f x := by
  rw [law_split t fun x _ => f x]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, prod_law_one (fun s : {s // s ≠ t} => hQ s.1), one_mul]

lemma law_two (hQ : ∀ t, ∑ y, Q t y = 1) {t t' : T} (h : t' ≠ t) (F : B t → B t' → ℝ) :
    ∑ Y : ∀ t, B t, (∏ s, Q s (Y s)) * F (Y t) (Y t') = ∑ x, Q t x * ∑ y, Q t' y * F x y := by
  rw [law_split t fun x r => F x (r ⟨t', h⟩)]
  refine sum_congr rfl fun x _ => ?_
  rw [law_one (fun s : {s // s ≠ t} => hQ s.1) ⟨t', h⟩ fun y => F x y]

variable {V : Type*} [Fintype V] {A : T → Type*} [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]

/-- The law of a sample that joins independent samples. -/
def joined (Q : ∀ t, (A t → V) → ℝ) (x : (Σ t, A t) → V) : ℝ := ∏ t, Q t fun i => x ⟨t, i⟩

lemma joined_sum (Q : ∀ t, (A t → V) → ℝ) (f : (∀ t, A t → V) → ℝ) :
    ∑ x, joined Q x * f (fun t i => x ⟨t, i⟩) = ∑ Y : ∀ t, A t → V, (∏ t, Q t (Y t)) * f Y := by
  rw [← (Equiv.piCurry fun (t : T) (_ : A t) => V).symm.sum_comp]
  rfl

lemma joined_blend {Q : ∀ t, (A t → V) → ℝ} (hQ : ∀ t, IsBlend (Q t)) : IsBlend (joined Q) := by
  refine ⟨fun x => prod_nonneg fun t _ => (hQ t).1 _, ?_⟩
  have := joined_sum Q fun _ => 1
  simp only [mul_one] at this
  rw [this]; exact prod_law_one fun t => (hQ t).2

end parts

/-! ### TameLaw laws -/

variable {V : Type*} [Fintype V]

/-- A tame law, with `M v` the expected number of draws of `v`. -/
structure TameLaw {A : Type*} [Fintype A] [DecidableEq A] (Q : (A → V) → ℝ) (M : V → ℝ) : Prop where
  law : IsBlend Q
  pos : ∀ v, 0 ≤ M v
  tame : ∀ φ : V → ℝ, (∀ v, 0 ≤ φ v) → ∑ x, Q x * ∏ i, φ (x i) ≤ Real.exp (∑ v, M v * (φ v - 1))

section tame
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Independent draws, each with its own law. This includes the choice of every unit of a list by its own coin. -/
theorem tame_independent {p : A → V → ℝ} (hp : ∀ i, IsBlend (p i)) :
    TameLaw (fun x => ∏ i, p i (x i)) fun v => ∑ i, p i v := by
  refine ⟨⟨fun x => prod_nonneg fun i _ => (hp i).1 _, ?_⟩, fun v => sum_nonneg fun i _ => (hp i).1 v, fun φ h0 => ?_⟩
  · have := mean_const hp 1
    simpa [mean] using this
  · have h := mean_prod p fun _ v => φ v
    rw [mean] at h
    rw [h]
    have e : ∑ v, (∑ i, p i v) * (φ v - 1) = ∑ i, (∑ v, p i v * φ v - 1) := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_sub, mul_one, sum_sub_distrib, (hp i).2]
    rw [e, Real.exp_sum]
    gcongr with i
    · exact fun i _ => sum_nonneg fun v _ => mul_nonneg ((hp i).1 v) (h0 v)
    · have := Real.add_one_le_exp (∑ v, p i v * φ v - 1)
      linarith

/-- **Strata.** Independent tame samples together are tame; the rates may differ in any way. -/
theorem tame_strata {T : Type*} [Fintype T] [DecidableEq T] {A : T → Type*} [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
    {Q : ∀ t, (A t → V) → ℝ} {M : T → V → ℝ} (h : ∀ t, TameLaw (Q t) (M t)) : TameLaw (joined Q) fun v => ∑ t, M t v := by
  refine ⟨joined_blend fun t => (h t).law, fun v => sum_nonneg fun t _ => (h t).pos v, fun φ h0 => ?_⟩
  have e := joined_sum Q fun Y => ∏ t, ∏ i, φ (Y t i)
  simp only [← prod_mul_distrib] at e
  have e' : ∑ x, joined Q x * ∏ i, φ (x i) = ∏ t, ∑ y, Q t y * ∏ i, φ (y i) := by
    have f := prod_univ_sum (fun t => (univ : Finset (A t → V))) fun t y => Q t y * ∏ i, φ (y i)
    rw [Fintype.piFinset_univ] at f
    rw [f, ← e]
    exact sum_congr rfl fun x _ => by rw [Fintype.prod_sigma]
  have r : ∑ v, (∑ t, M t v) * (φ v - 1) = ∑ t, ∑ v, M t v * (φ v - 1) := by
    simp only [sum_mul]; exact sum_comm
  rw [e', r, Real.exp_sum]
  gcongr with t
  · exact fun t _ => sum_nonneg fun y _ => mul_nonneg ((h t).law.1 y) (prod_nonneg fun i _ => h0 _)
  · exact (h t).tame φ h0

/-- The bound with the squares. -/
lemma TameLaw.exp_le {Q : (A → V) → ℝ} {M : V → ℝ} (h : TameLaw Q M) {a : V → ℝ} (h0 : ∀ v, 0 ≤ a v) (h1 : ∀ v, a v < 1)
    {ξ : V → ℝ} (hξ : ∀ v, |ξ v| ≤ a v) :
    ∑ x, Q x * Real.exp (∑ i, (ξ (x i) - curb (a (x i)) * ξ (x i) ^ 2)) ≤ Real.exp (∑ v, M v * ξ v) := by
  simp only [Real.exp_sum]
  refine (h.tame (fun v => Real.exp (ξ v - curb (a v) * ξ v ^ 2)) fun v => (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (h.pos v))
  linarith [exp_curb (h0 v) (h1 v) (abs_le.mp (hξ v)).1]

end tame

/-! ### Sampling without replacement -/

section shuffle
variable {N : ℕ}

/-- Sum over all orders of the product of the first `n` values. -/
noncomputable def early (f : Fin N → ℝ) (n : ℕ) : ℝ := ∑ σ : Equiv.Perm (Fin N), ∏ i with i.val < n, f (σ i)

/-- One more factor costs at most the mean. -/
lemma early_step {f : Fin N → ℝ} (h0 : ∀ j, 0 ≤ f j) {n : ℕ} (hn : n < N) :
    N * early f (n + 1) ≤ (∑ j, f j) * early f n := by
  let k : Fin N := ⟨n, hn⟩
  let R : Equiv.Perm (Fin N) → ℝ := fun σ => ∏ i with i.val < n, f (σ i)
  have next : early f (n + 1) = ∑ σ, R σ * f (σ k) := by
    refine sum_congr rfl fun σ _ => ?_
    have : (univ.filter fun i : Fin N => i.val < n + 1) = insert k (univ.filter fun i : Fin N => i.val < n) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k]; omega
    rw [this, prod_insert (by simp [k]), mul_comm]
  have all : (∑ j, f j) * early f n = ∑ j, ∑ σ, R σ * f (σ j) := by
    rw [early, mul_sum, sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum, mul_comm]
    congr 1
    exact (Equiv.sum_comp σ f).symm
  have swap : ∀ (j : Fin N) (F : Equiv.Perm (Fin N) → ℝ), ∑ σ, F σ = ∑ σ, F (σ * Equiv.swap j k) := fun j F =>
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k)) F).symm
  have one : ∀ j, ∑ σ, R σ * f (σ k) ≤ ∑ σ, R σ * f (σ j) := fun j => by
    by_cases hj : j.val < n
    · let R' : Equiv.Perm (Fin N) → ℝ := fun σ => ∏ i ∈ (univ.filter fun i : Fin N => i.val < n).erase j, f (σ i)
      have r : ∀ σ, R σ = f (σ j) * R' σ := fun σ => (mul_prod_erase _ _ (by simp [hj])).symm
      have r0 : ∀ σ, 0 ≤ R' σ := fun σ => prod_nonneg fun i _ => h0 _
      have rs : ∀ σ, R' (σ * Equiv.swap j k) = R' σ := fun σ => prod_congr rfl fun i hi => by
        simp only [mem_erase, mem_filter, mem_univ, true_and] at hi
        have : i ≠ k := fun e => by rw [e] at hi; simp [k] at hi
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.1 this]
      have s : ∑ σ, R' σ * f (σ j) ^ 2 = ∑ σ, R' σ * f (σ k) ^ 2 := by
        rw [swap j]
        exact sum_congr rfl fun σ _ => by rw [rs, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have t : ∑ σ, 2 * (R σ * f (σ k)) ≤ ∑ σ, (R' σ * f (σ j) ^ 2 + R' σ * f (σ k) ^ 2) := sum_le_sum fun σ _ => by
        rw [r]
        have := mul_nonneg (r0 σ) (sq_nonneg (f (σ j) - f (σ k)))
        linarith
      rw [sum_add_distrib, ← s, ← mul_sum] at t
      have u : ∑ σ, R σ * f (σ j) = ∑ σ, R' σ * f (σ j) ^ 2 := sum_congr rfl fun σ _ => by rw [r]; ring
      linarith
    · refine le_of_eq ?_
      rw [swap j]
      refine sum_congr rfl fun σ _ => ?_
      congr 1
      · refine prod_congr rfl fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi
        have h1 : i ≠ j := fun e => hj (e ▸ hi)
        have h2 : i ≠ k := fun e => by rw [e] at hi; simp [k] at hi
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [all, next]
  have := sum_le_sum fun j (_ : j ∈ univ) => one j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

/-- Maclaurin's inequality in the form that is needed. -/
lemma early_le {f : Fin N → ℝ} (h0 : ∀ j, 0 ≤ f j) : ∀ {n : ℕ}, n ≤ N →
    early f n ≤ ((∑ j, f j) / N) ^ n * (N.factorial : ℝ)
  | 0, _ => by simp [early, Fintype.card_perm]
  | n + 1, hn => by
    have ih := early_le h0 (Nat.le_of_succ_le hn)
    have hN : (0:ℝ) < N := by exact_mod_cast (Nat.succ_pos n).trans_le hn
    have s := early_step h0 (Nat.lt_of_succ_le hn)
    have m0 : 0 ≤ (∑ j, f j) / N := div_nonneg (sum_nonneg fun j _ => h0 j) hN.le
    have : early f (n + 1) ≤ (∑ j, f j) / N * early f n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN]; linarith
    refine this.trans ((mul_le_mul_of_nonneg_left ih m0).trans (le_of_eq ?_))
    rw [pow_succ]; ring

open Classical in
/-- The law of `n` units taken without replacement from the list `h`: the first `n` places of a random order. -/
noncomputable def shuffled (h : Fin N → V) {n : ℕ} (hn : n ≤ N) (x : Fin n → V) : ℝ :=
  (#{σ : Equiv.Perm (Fin N) | (fun i => h (σ (Fin.castLE hn i))) = x} : ℝ) / N.factorial

open Classical in
lemma shuffled_sum (h : Fin N → V) {n : ℕ} (hn : n ≤ N) (F : (Fin n → V) → ℝ) :
    ∑ x, shuffled h hn x * F x = (∑ σ : Equiv.Perm (Fin N), F fun i => h (σ (Fin.castLE hn i))) / N.factorial := by
  have : ∑ σ : Equiv.Perm (Fin N), F (fun i => h (σ (Fin.castLE hn i))) =
      ∑ x, ∑ σ : Equiv.Perm (Fin N) with (fun i => h (σ (Fin.castLE hn i))) = x, F x := by
    rw [← sum_fiberwise univ fun σ : Equiv.Perm (Fin N) => fun i => h (σ (Fin.castLE hn i))]
    exact sum_congr rfl fun x _ => sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
  rw [this, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const, nsmul_eq_mul, shuffled]; ring

/-- **Sampling without replacement is tame.** The expected number of draws of `v` is the rate `n / N` times the
number of units of kind `v` in the list. -/
theorem tame_shuffled [DecidableEq V] (h : Fin N → V) {n : ℕ} (hn : n ≤ N) :
    TameLaw (shuffled h hn) fun v => (n : ℝ) / N * #{j | h j = v} := by
  classical
  have fac : (0:ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  refine ⟨⟨fun x => div_nonneg (Nat.cast_nonneg _) fac.le, ?_⟩, fun v => by positivity, fun φ h0 => ?_⟩
  · have := shuffled_sum h hn fun _ => 1
    simp only [mul_one, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this, div_self fac.ne']
  · rw [shuffled_sum h hn fun x => ∏ i, φ (x i), div_le_iff₀ fac]
    have e : ∀ σ : Equiv.Perm (Fin N), ∏ i : Fin n, φ (h (σ (Fin.castLE hn i))) = ∏ i with i.val < n, φ (h (σ i)) := fun σ => by
      symm
      refine prod_bij' (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) (fun i _ => Fin.castLE hn i) ?_ ?_ ?_ ?_ ?_ <;>
        simp
    simp only [e]
    refine (early_le (f := fun j => φ (h j)) (fun j => h0 _) hn).trans (mul_le_mul_of_nonneg_right ?_ fac.le)
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have : n = 0 := by omega
      subst this; simp
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have s : ∑ v, (n : ℝ) / N * #{j | h j = v} * (φ v - 1) = n * ((∑ j, φ (h j)) / N - 1) := by
      have c : ∑ j, (φ (h j) - 1) = ∑ v, (#{j | h j = v} : ℝ) * (φ v - 1) := by
        rw [← sum_fiberwise univ h]
        refine sum_congr rfl fun v _ => ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      have c' : ∑ j, (φ (h j) - 1) = ∑ j, φ (h j) - N := by simp
      calc _ = (n : ℝ) / N * ∑ v, (#{j | h j = v} : ℝ) * (φ v - 1) := by
            rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
        _ = _ := by rw [← c, c']; field_simp
    rw [s, Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j _ => h0 _) hN'.le) ?_ n
    linarith [Real.add_one_le_exp ((∑ j, φ (h j)) / N - 1)]

end shuffle
end BlendAudit
