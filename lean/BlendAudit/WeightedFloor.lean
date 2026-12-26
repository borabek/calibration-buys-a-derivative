import BlendAudit.HouseholdCertificate

/-!
# Survey weights, and a floor that no method can beat

A sampled person of weight `w` stands for `w` people. A household is a list of people with weights.
Read as a list with `w` copies of each person it is a household in the sense of
`HouseholdCertificate`, so that theorem covers survey weights. The only assumption on the weights
is a cap on the total weight of a household.

The second part shows that such a cap has a price. Let a method give upper bounds that are valid with
probability `1 - δ` for all populations under the cap. If one heavy household is added to a group with
probability `q`, a sample of `n` households misses it with probability `(1 - q) ^ n`. So on the original
population the method has to allow for it.
-/

open Finset

namespace BlendAudit

/-! ### Weights as copies -/

/-- A household with weights, as a list with copies. -/
def swell {V : Type*} (x : List (V × ℕ)) : List V := x.flatMap fun u => List.replicate u.2 u.1

/-- Total weight of a household. -/
def load {V : Type*} (x : List (V × ℕ)) : ℕ := (x.map Prod.snd).sum

section copies
variable {V : Type*}

lemma swell_length (x : List (V × ℕ)) : (swell x).length = load x := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    have : swell (u :: x) = List.replicate u.2 u.1 ++ swell x := rfl
    rw [this, List.length_append, List.length_replicate, ih]; rfl

lemma swell_sum (f : V → ℝ) (x : List (V × ℕ)) :
    ((swell x).map f).sum = (x.map fun u => (u.2 : ℝ) * f u.1).sum := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    have : swell (u :: x) = List.replicate u.2 u.1 ++ swell x := rfl
    rw [this, List.map_append, List.sum_append, ih, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      List.map_cons, List.sum_cons]

lemma bulk_swell (x : List (V × ℕ)) : bulk (fun _ => 1) (swell x) = load x := by
  rw [bulk, one_mul, swell_length]

end copies

variable {K : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The law of group `g` when households have the law `p g` and people count with their weights. The number `S g` is
the mean weight of a household. -/
def Folks {Ω : Type*} [Fintype Ω] (A : Score (Fin K) Z) (kin : Ω → List ((Z × Bool) × ℕ)) (p : Fin K → Ω → ℝ)
    (S : Fin K → ℝ) : Prop :=
  ∀ g v, A.law g v * S g = ∑ x, p g x * ((kin x).map fun u => if u.1 = v then (u.2 : ℝ) else 0).sum

omit [Fintype Z] in
lemma swell_count (x : List ((Z × Bool) × ℕ)) (v : Z × Bool) :
    ((swell x).count v : ℝ) = (x.map fun u => if u.1 = v then (u.2 : ℝ) else 0).sum := by
  induction x with
  | nil => simp [swell]
  | cons u x ih =>
    have : swell (u :: x) = List.replicate u.2 u.1 ++ swell x := rfl
    rw [this, List.count_append, Nat.cast_add, ih, List.map_cons, List.sum_cons, List.count_replicate]
    by_cases h : u.1 = v <;> simp [h]

lemma Folks.peoples {Ω : Type*} [Fintype Ω] {A : Score (Fin K) Z} {kin : Ω → List ((Z × Bool) × ℕ)}
    {p : Fin K → Ω → ℝ} {S : Fin K → ℝ} (h : Folks A kin p S) :
    Peoples A (fun _ => 1) (fun x => swell (kin x)) p S := fun g v => by
  rw [h g v]; exact sum_congr rfl fun x _ => by rw [swell_count]; simp

/-! ### The floor -/

section floor
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- If every law keeps the part `c i` of another one, so does every probability. -/
lemma prob_keep {p p' : I → V → ℝ} (hp : ∀ i, IsBlend (p i)) {c : I → ℝ} (c0 : ∀ i, 0 ≤ c i)
    (h : ∀ i v, c i * p i v ≤ p' i v) (E : (I → V) → Prop) : (∏ i, c i) * prob p E ≤ prob p' E := by
  classical
  rw [prob, prob, mean, mean, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
  have nn : ∀ i, 0 ≤ c i * p i (x i) := fun i => mul_nonneg (c0 i) ((hp i).1 _)
  gcongr with i
  · exact fun i _ => nn i
  · exact h i _

/-- A bound `U` that is valid under `p'` must also be large under `p`. -/
theorem unseen {p p' : I → V → ℝ} (hp : ∀ i, IsBlend (p i)) (hp' : ∀ i, IsBlend (p' i)) {c : I → ℝ}
    (c0 : ∀ i, 0 < c i) (h : ∀ i v, c i * p i v ≤ p' i v) {δ D : ℝ} (U : (I → V) → ℝ)
    (hU : 1 - δ ≤ prob p' fun X => D ≤ U X) : 1 - δ / ∏ i, c i ≤ prob p fun X => D ≤ U X := by
  have pos : 0 < ∏ i, c i := prod_pos fun i _ => c0 i
  have k := prob_keep hp (fun i => (c0 i).le) h fun X => ¬ D ≤ U X
  rw [prob_not hp, prob_not hp'] at k
  have : 1 - prob p (fun X => D ≤ U X) ≤ δ / ∏ i, c i := by rw [le_div_iff₀ pos]; linarith
  linarith

end floor

/-- All weight on one group. -/
def lone (g : Fin K) : Fin K → ℝ := fun h => if h = g then 1 else 0

lemma lone_mix (g : Fin K) (f : Fin K → ℝ) : ∑ h, lone g h * f h = f g := by simp [lone]

/-- Mean lead of a positive at `z` over the negatives of group `g`. -/
noncomputable def edgeOver (A B : Score (Fin K) Z) (g : Fin K) (z : Z) : ℝ :=
  (∑ s, A.neg g s * (credit (B.x z) (B.x s) - credit (A.x z) (A.x s))) / ∑ s, A.neg g s

omit [DecidableEq Z] in
lemma auroc_lone (M : Score (Fin K) Z) (g : Fin K) : M.auroc (lone g) =
    (∑ s, ∑ t, M.pos g s * M.neg g t * credit (M.x s) (M.x t)) / ((∑ s, M.pos g s) * ∑ s, M.neg g s) := by
  have m := M.mass g
  rw [sum_add_distrib] at m
  have e : M.prev (lone g) = ∑ s, M.pos g s := lone_mix g _
  rw [Score.auroc, e, show 1 - ∑ s, M.pos g s = ∑ s, M.neg g s by linarith]
  simp only [lone_mix]

/-- Difference in AUROC after a share `β` of positives at level `z` has been added to a group. -/
lemma added_gain {A B A' B' : Score (Fin K) Z} (hpos : A.pos = B.pos) (hneg : A.neg = B.neg)
    (hpos' : A'.pos = B'.pos) (hneg' : A'.neg = B'.neg) (hA : A'.x = A.x) (hB : B'.x = B.x) {g : Fin K} {z : Z}
    {α β : ℝ} (α0 : 0 < α) (β0 : 0 ≤ β) (h1 : ∀ s, A'.pos g s = α * A.pos g s + if s = z then β else 0)
    (h2 : ∀ s, A'.neg g s = α * A.neg g s) (p0 : 0 < ∑ s, A.pos g s) (n0 : 0 < ∑ s, A.neg g s) :
    B'.auroc (lone g) - A'.auroc (lone g) =
      (α * (∑ s, A.pos g s) * (B.auroc (lone g) - A.auroc (lone g)) + β * edgeOver A B g z) /
        (α * (∑ s, A.pos g s) + β) := by
  simp only [auroc_lone, ← hpos, ← hneg, ← hpos', ← hneg', hA, hB, edgeOver]
  set P := ∑ s, A.pos g s with hP
  set N := ∑ s, A.neg g s with hN
  have sP : ∑ s, A'.pos g s = α * P + β := by
    simp only [h1, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, hP]
  have sN : ∑ s, A'.neg g s = α * N := by simp only [h2, ← mul_sum, hN]
  have num : ∀ x : Z → ℝ, ∑ s, ∑ t, A'.pos g s * A'.neg g t * credit (x s) (x t) =
      α ^ 2 * (∑ s, ∑ t, A.pos g s * A.neg g t * credit (x s) (x t)) +
        α * β * ∑ t, A.neg g t * credit (x z) (x t) := fun x => by
    have : ∀ s, ∑ t, A'.pos g s * A'.neg g t * credit (x s) (x t) =
        α ^ 2 * (∑ t, A.pos g s * A.neg g t * credit (x s) (x t)) +
          if s = z then α * β * ∑ t, A.neg g t * credit (x z) (x t) else 0 := fun s => by
      simp only [h1, h2]
      by_cases hs : s = z
      · subst hs
        simp only [ite_true, mul_sum]
        rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
      · simp only [hs, ite_false, mul_sum, add_zero]; exact sum_congr rfl fun t _ => by ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  rw [sP, sN, num, num]
  simp only [mul_sub, sum_sub_distrib]
  have d : 0 < α * P + β := by positivity
  field_simp
  ring

/-- The difference in AUROC on group `g` after the change. -/
lemma mixed_gain {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A B A' B' : Score (Fin K) Z}
    (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) (hpos' : A'.pos = B'.pos) (hneg' : A'.neg = B'.neg)
    (hA : A'.x = A.x) (hB : B'.x = B.x) {kin : Ω → List ((Z × Bool) × ℕ)}
    {p p' : Fin K → Ω → ℝ} {S S' : Fin K → ℝ} (hS : Folks A kin p S) (hS' : Folks A' kin p' S')
    {g : Fin K} (S0 : 0 < S g) (S0' : 0 < S' g) {h : Ω} {z : Z} {τ : ℕ} (hh : kin h = [((z, true), τ)]) {q : ℝ}
    (q0 : 0 ≤ q) (q1' : 0 < 1 - q) (mix : ∀ x, p' g x = (1 - q) * p g x + if x = h then q else 0)
    (p0 : 0 < ∑ s, A.pos g s) (n0 : 0 < ∑ s, A.neg g s) :
    ((1 - q) * S g * (∑ s, A.pos g s) * (B.auroc (lone g) - A.auroc (lone g)) + q * τ * edgeOver A B g z) /
      ((1 - q) * S g * (∑ s, A.pos g s) + q * τ) = B'.auroc (lone g) - A'.auroc (lone g) := by
  have τ0 : (0:ℝ) ≤ τ := Nat.cast_nonneg _
  -- laws of the people
  have law : ∀ v, A'.law g v * S' g = (1 - q) * (A.law g v * S g) + if v = (z, true) then q * τ else 0 := fun v => by
    rw [hS' g v, hS g v, mul_sum]
    simp only [mix, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hh]
    congr 1
    · exact sum_congr rfl fun x _ => by ring
    · by_cases e : v = (z, true)
      · subst e; simp
      · have e' : ¬ (z, true) = v := fun c => e c.symm
        simp [e, e']
  have gain := added_gain hpos hneg hpos' hneg' hA hB (g := g) (z := z) (α := (1 - q) * S g / S' g) (β := q * τ / S' g)
    (by positivity) (by positivity)
    (fun s => by
      have : A'.pos g s * S' g = (1 - q) * (A.pos g s * S g) + if s = z then q * τ else 0 := by
        simpa [Score.law] using law (s, true)
      rw [eq_div_of_mul_eq S0'.ne' this, add_div]
      congr 1
      · ring
      · split_ifs
        · rfl
        · exact zero_div _)
    (fun s => by
      have : A'.neg g s * S' g = (1 - q) * (A.neg g s * S g) := by
        simpa [Score.law] using law (s, false)
      rw [eq_div_of_mul_eq S0'.ne' this]; ring) p0 n0
  rw [gain]
  have e1 : (1 - q) * S g / S' g * (∑ s, A.pos g s) * (B.auroc (lone g) - A.auroc (lone g)) +
      q * τ / S' g * edgeOver A B g z = ((1 - q) * S g * (∑ s, A.pos g s) *
        (B.auroc (lone g) - A.auroc (lone g)) + q * τ * edgeOver A B g z) / S' g := by ring
  have e2 : (1 - q) * S g / S' g * (∑ s, A.pos g s) + q * τ / S' g =
      ((1 - q) * S g * (∑ s, A.pos g s) + q * τ) / S' g := by ring
  rw [e1, e2, div_div_div_cancel_right₀ S0'.ne']

/-- **The price of a cap on the weights.** Let `U` be any upper bound for the difference on group `g`, computed from the sample,
that is valid with probability `1 - δ` when each household of group `g` is with probability `q` replaced by one household
of weight `τ` with positives at level `z`. Then on the original populations, with probability `1 - δ / (1 - q) ^ n`, it is at
least the value on the right. -/
theorem weighted_floor {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A B A' B' : Score (Fin K) Z}
    (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) (hpos' : A'.pos = B'.pos) (hneg' : A'.neg = B'.neg)
    (hA : A'.x = A.x) (hB : B'.x = B.x) {n : Fin K → Bool → ℕ} {kin : Ω → List ((Z × Bool) × ℕ)}
    {p p' : Fin K → Ω → ℝ} {S S' : Fin K → ℝ} (hp : ∀ g, IsBlend (p g)) (hS : Folks A kin p S) (hS' : Folks A' kin p' S')
    {g : Fin K} (S0 : 0 < S g) (S0' : 0 < S' g) {h : Ω} {z : Z} {τ : ℕ} (hh : kin h = [((z, true), τ)]) {q : ℝ}
    (q0 : 0 ≤ q) (q1 : q < 1) (same : ∀ g', g' ≠ g → p' g' = p g')
    (mix : ∀ x, p' g x = (1 - q) * p g x + if x = h then q else 0)
    (p0 : 0 < ∑ s, A.pos g s) (n0 : 0 < ∑ s, A.neg g s) {δ : ℝ} (U : (People n → Ω) → ℝ)
    (hU : 1 - δ ≤ prob (fun i : People n => p' i.1) fun X => B'.auroc (lone g) - A'.auroc (lone g) ≤ U X) :
    1 - δ / (1 - q) ^ partSize n g .whole ≤ prob (fun i : People n => p i.1) fun X =>
      ((1 - q) * S g * (∑ s, A.pos g s) * (B.auroc (lone g) - A.auroc (lone g)) + q * τ * edgeOver A B g z) /
        ((1 - q) * S g * (∑ s, A.pos g s) + q * τ) ≤ U X := by
  have q1' : 0 < 1 - q := by linarith
  have bp' : ∀ g', IsBlend (p' g') := fun g' => by
    by_cases e : g' = g
    · subst e
      refine ⟨fun x => ?_, ?_⟩
      · rw [mix]; have := (hp g').1 x; split_ifs <;> positivity
      · simp only [mix, sum_add_distrib, ← mul_sum, (hp g').2, sum_ite_eq', mem_univ, ite_true]; ring
    · rw [same g' e]; exact hp g'
  rw [mixed_gain hpos hneg hpos' hneg' hA hB hS hS' S0 S0' hh q0 q1' mix p0 n0]
  let c : People n → ℝ := fun i => if i.1 = g then 1 - q else 1
  have pc : ∏ i, c i = (1 - q) ^ partSize n g .whole := by
    simp only [c]
    rw [Fintype.prod_sigma, prod_eq_single g]
    · simp only [ite_true, prod_const, card_univ]
      simp [partSize]
    · intro g' _ hg'; simp [hg']
    · simp
  rw [← pc]
  have c0 : ∀ i, 0 < c i := fun i => by simp only [c]; split_ifs <;> linarith
  have keepc : ∀ (i : People n) (v : Ω), c i * p i.1 v ≤ p' i.1 v := fun i v => by
    simp only [c]
    by_cases hi : i.1 = g
    · rw [ite_eq_left hi, hi, mix]
      have : (0:ℝ) ≤ if v = h then q else 0 := by split_ifs <;> linarith
      linarith
    · rw [ite_eq_right hi, same _ hi, one_mul]
  exact unseen (p := fun i : People n => p i.1) (p' := fun i : People n => p' i.1) (fun i => hp i.1)
    (fun i => bp' i.1) c0 keepc U hU

end BlendAudit
