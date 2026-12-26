import BlendAudit.HouseholdCertificate

/-!
# A program for the household certificate

The sample is a list of household patterns with counts, sorted by household size. All sums over
people are whole numbers. `admits_sound` says that the program accepts only samples that satisfy the
check of `household_certificate`.
-/

open Finset

namespace BlendAudit

variable {K R q : ℕ}

/-- Label of a person: level pair and outcome. -/
abbrev Kind (R : ℕ) := Fin R × Bool

/-- Household patterns with their counts, by household size. -/
abbrev Roll (R : ℕ) := ℕ → List (ℕ × List (Kind R))

/-! ### Sums over a roll -/

/-- Sum of `f` over all households in a roll. -/
def tale {F : Type*} [Semiring F] (C : ℕ) (D : Roll R) (f : List (Kind R) → F) : F :=
  ∑ j ∈ range (C + 1), ((D j).map fun r => (r.1 : F) * f r.2).sum

/-- Every pattern stands under its size. -/
def Sorted (C : ℕ) (D : Roll R) : Prop := ∀ j < C + 1, ∀ r ∈ D j, r.2.length = j

/-- The roll lists exactly the households `x`. -/
def Lists (C : ℕ) (D : Roll R) {I : Type*} [Fintype I] (x : I → List (Kind R)) : Prop :=
  univ.val.map x = ∑ j ∈ range (C + 1), ((D j).map fun r => Multiset.replicate r.1 r.2).sum

lemma Lists.sum {C : ℕ} {D : Roll R} {I : Type*} [Fintype I] {x : I → List (Kind R)} (h : Lists C D x)
    (f : List (Kind R) → ℝ) : ∑ i, f (x i) = tale C D f := by
  let φ : Multiset (List (Kind R)) →+ ℝ :=
    { toFun := fun m => (m.map f).sum, map_zero' := by simp, map_add' := fun a b => by simp }
  have e := congrArg φ h
  rw [map_sum] at e
  have l : φ (univ.val.map x) = ∑ i, f (x i) := by
    change (Multiset.map f (univ.val.map x)).sum = _
    rw [Multiset.map_map]; rfl
  rw [← l, e, tale]
  refine sum_congr rfl fun j _ => ?_
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  change (Multiset.map f (Multiset.replicate r.1 r.2)).sum = _
  rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

lemma tale_le {C : ℕ} {D : Roll R} {f g : List (Kind R) → ℝ} (h : ∀ x, f x ≤ g x) :
    tale C D f ≤ tale C D g :=
  sum_le_sum fun _ _ => List.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)

lemma tale_mul {C : ℕ} {D : Roll R} (c : ℝ) (f : List (Kind R) → ℝ) :
    tale C D (fun x => c * f x) = c * tale C D f := by
  rw [tale, tale, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1; exact List.map_congr_left fun r _ => by ring

lemma tale_sum {C : ℕ} {D : Roll R} {J : Type*} (s : Finset J) (f : J → List (Kind R) → ℝ) :
    tale C D (fun x => ∑ v ∈ s, f v x) = ∑ v ∈ s, tale C D (f v) := by
  simp only [tale]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  induction D j with
  | nil => simp
  | cons r l ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, sum_add_distrib, mul_sum]

/-- Sorted rolls: a factor that depends on the size only. -/
lemma tale_size {C : ℕ} {D : Roll R} (hD : Sorted C D) (w : ℕ → ℝ) (f : List (Kind R) → ℝ) :
    tale C D (fun x => w x.length * f x) =
      ∑ j ∈ range (C + 1), w j * ((D j).map fun r => (r.1 : ℝ) * f r.2).sum := by
  refine sum_congr rfl fun j hj => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun r hr => by
    change (r.1:ℝ) * (w r.2.length * f r.2) = _
    rw [hD j (mem_range.mp hj) r hr]; ring

/-! ### Stored tables of whole numbers -/

/-- A stored function of the label. -/
abbrev Page (R : ℕ) := Vector (ℤ × ℤ) R

def Page.of (f : Kind R → ℤ) : Page R := keep fun z => (f (z, true), f (z, false))
def Page.at (S : Page R) (v : Kind R) : ℤ := if v.2 then S[v.1].1 else S[v.1].2

lemma Page.at_of (f : Kind R → ℤ) : (Page.of f).at = f := by
  funext ⟨z, o⟩; rw [Page.at, Page.of, keep_get]; cases o <;> rfl

/-- Add `x` at one label. -/
def Page.bump (S : Page R) (v : Kind R) (x : ℤ) : Page R :=
  S.set v.1 (if v.2 then (S[v.1].1 + x, S[v.1].2) else (S[v.1].1, S[v.1].2 + x))

lemma Page.at_bump (S : Page R) (v u : Kind R) (x : ℤ) :
    (S.bump v x).at u = S.at u + if v = u then x else 0 := by
  obtain ⟨z, o⟩ := v
  obtain ⟨z', o'⟩ := u
  by_cases h : z = z'
  · subst h
    cases o <;> cases o' <;> simp [Page.at, Page.bump]
  · have h' : (z : ℕ) ≠ z' := fun e => h (Fin.ext e)
    cases o' <;> simp [Page.at, Page.bump, h, h']

def Page.addAll (S : Page R) (x : ℤ) (l : List (Kind R)) : Page R := l.foldl (fun S v => S.bump v x) S

lemma Page.at_addAll (x : ℤ) (l : List (Kind R)) (u : Kind R) :
    ∀ S : Page R, (S.addAll x l).at u = S.at u + x * l.count u := by
  induction l with
  | nil => simp [Page.addAll]
  | cons v l ih =>
    intro S
    have := ih (S.bump v x)
    rw [Page.addAll, List.foldl_cons]
    rw [Page.addAll] at this
    rw [this, Page.at_bump, List.count_cons]
    by_cases h : v = u
    · simp [h]; ring
    · simp [h]

/-- Weighted number of members with each label, by one pass through the roll. -/
def pour (C : ℕ) (w : ℕ → ℕ) (D : Roll R) : Page R :=
  (List.range (C + 1)).foldl
    (fun S j => (D j).foldl (fun S r => S.addAll (r.1 * w j) r.2) S) (Page.of fun _ => 0)

/-- The same as a sum. -/
def weigh (C : ℕ) (w : ℕ → ℕ) (D : Roll R) (v : Kind R) : ℤ :=
  ∑ j ∈ range (C + 1), ((D j).map fun r => (r.1 : ℤ) * (w j * r.2.count v)).sum

lemma pour_at (C : ℕ) (w : ℕ → ℕ) (D : Roll R) : (pour C w D).at = weigh C w D := by
  funext v
  have one : ∀ (j : ℕ) (l : List (ℕ × List (Kind R))) (S : Page R),
      (l.foldl (fun S r => S.addAll (r.1 * w j) r.2) S).at v =
        S.at v + (l.map fun r => (r.1 : ℤ) * (w j * r.2.count v)).sum := fun j l => by
    induction l with
    | nil => simp
    | cons r l ih =>
      intro S
      rw [List.foldl_cons, ih, Page.at_addAll, List.map_cons, List.sum_cons]; ring
  have two : ∀ m : ℕ, ((List.range m).foldl
      (fun S j => (D j).foldl (fun S r => S.addAll (r.1 * w j) r.2) S) (Page.of fun _ => 0)).at v =
        ∑ j ∈ range m, ((D j).map fun r => (r.1 : ℤ) * (w j * r.2.count v)).sum := fun m => by
    induction m with
    | zero => simp [Page.at_of]
    | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, one, ih, sum_range_succ]
  exact two (C + 1)

/-! ### The numbers behind the check -/

/-- Twice the credit. -/
def duo (x y : Fin q) : ℤ := if y < x then 2 else if x = y then 1 else 0

/-- Twice the credit of `B` minus the credit of `A`. -/
def gap (a b : Fin R → Fin q) (z z' : Fin R) : ℤ := duo (b z) (b z') - duo (a z) (a z')

/-- Sum over the partners with the other outcome. -/
def flux (κ : Fin R → Fin R → ℤ) (M : Kind R → ℤ) (v : Kind R) : ℤ :=
  ∑ z', M (z', !v.2) * if v.2 then κ v.1 z' else κ z' v.1

/-- Number of partners with the other outcome. -/
def rest (M : Kind R → ℤ) (o : Bool) : ℤ := ∑ z', M (z', !o)

/-- Summary of a set of households. -/
structure Brief (R : ℕ) where
  mass : Kind R → ℤ
  wide : Kind R → ℤ
  flow : Bool → Kind R → ℤ
  sq : Bool → Kind R → ℤ

/-- The summary from the two weighted counts. The bound `t e` is `num e / den e`. -/
def brief (κ : Fin R → Fin R → ℤ) (num den : Bool → ℤ) (M W : Kind R → ℤ) : Brief R where
  mass := M
  wide := W
  flow e v := den e * flux κ M v - 2 * num e * rest M v.2
  sq e v := den e ^ 2 * flux (fun z z' => κ z z' ^ 2) W v - 4 * den e * num e * flux κ W v +
    4 * num e ^ 2 * rest W v.2

def Brief.add (x y : Brief R) : Brief R :=
  ⟨x.mass + y.mass, x.wide + y.wide, x.flow + y.flow, x.sq + y.sq⟩

/-- Summary of a part of the sample from one group. -/
def briefs (κ : Fin R → Fin R → ℤ) (num den : Bool → ℤ) (C : ℕ) (ω : ℕ → ℕ) (D : Bool → Roll R) : Part → Brief R
  | .whole => (side true).add (side false)
  | .yes => side true
  | .no => side false
where side (c : Bool) : Brief R := brief κ num den (weigh C ω (D c)) (weigh C (fun j => ω j ^ 2 * j) (D c))

/-- Sum over the households of one size of the squared sum of `F` over the members. -/
def heat (F : Kind R → ℤ) (l : List (ℕ × List (Kind R))) : ℤ :=
  l.foldl (fun s r => s + r.1 * r.2.foldl (fun s v => s + F v) 0 ^ 2) 0

/-- Number of households. -/
def many (l : List (ℕ × List (Kind R))) : ℤ := l.foldl (fun s r => s + r.1) 0

/-- A sum over the halves that make up a part. -/
def across (f : Bool → ℤ) : Part → ℤ
  | .whole => f true + f false
  | .yes => f true
  | .no => f false

/-- Upper confidence bound in exact fractions. -/
def lid (C : ℕ) (ω : ℕ → ℕ) (den : ℤ) (c : Knob) (N M : ℕ) (x y : Brief R) (e : Bool)
    (hx hy : ℕ → ℤ) : ℚ :=
  (∑ v, x.mass v * y.flow e v : ℤ) / (2 * den * M * N) +
    ((∑ j ∈ range (C + 1), push (N : ℚ) c.θ c.ζ c.a₁ (ω j * j : ℕ) * ω j ^ 2 * hx j) / ((2 * den * M) ^ 2 * N) +
      (∑ j ∈ range (C + 1), pull (M : ℚ) c.θ c.a₂ c.κ (ω j * j : ℕ) * ω j ^ 2 * hy j) / ((2 * den * N) ^ 2 * M) +
        c.l) / c.θ

/-- The ranges in exact fractions. -/
def Rests (C : ℕ) (ω : ℕ → ℕ) (top t : ℚ) (den : ℤ) (m : ℚ) (c : Knob) (N M : ℕ) (x y : Brief R) (e : Bool)
    (cy : ℕ → ℤ) (crest : ℕ) : Prop :=
  c.θ * (crest / (2 * den * M)) + 2 * (1 + |t|) * m *
    ((∑ j ∈ range (C + 1), pull (M : ℚ) c.θ c.a₂ c.κ (ω j * j : ℕ) * (ω j * j : ℕ) ^ 2 * cy j) / M) ≤ c.Λ ∧
  pull (M : ℚ) c.θ c.a₂ c.κ top * (∑ v, x.wide v * y.sq e v : ℤ) / ((2 * den) ^ 2 * M * N) ≤ c.s

/-- The test of `m` in exact fractions. -/
def Clears (top : ℚ) (den : ℤ) (c : Gate) (n : ℕ) (x : Brief R) (e : Bool) : Prop :=
  ∀ v, |(x.flow e v : ℚ)| / (2 * den * n) +
    (c.l + curb (c.a * top) * c.θ ^ 2 / n * (x.sq e v / ((2 * den) ^ 2 * n))) / c.θ ≤ c.m

/-- Largest value of the flow. -/
def Brief.crest (x : Brief R) (e : Bool) : ℕ := univ.sup fun v => (x.flow e v).natAbs

/-! ### Meaning of the numbers -/

lemma duo_half (x y : Fin q) : ((duo x y : ℤ) : ℚ) = 2 * half x y := by
  unfold duo half
  by_cases h : y < x
  · have : (y : ℕ) < x := h
    simp [h, this]
  · have h' : ¬ (y : ℕ) < x := h
    by_cases e : x = y
    · subst e; simp
    · have e' : (x : ℕ) ≠ y := fun c => e (Fin.ext c)
      simp [h, h', e, e']

lemma gap_lead (a b : Fin R → Fin q) (z z' : Fin R) : ((gap a b z z' : ℤ) : ℝ) = 2 * (lead a b z z' : ℚ) := by
  have : ((gap a b z z' : ℤ) : ℚ) = 2 * lead a b z z' := by
    rw [gap, lead]; push_cast; rw [duo_half, duo_half]; ring
  exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) this

section meaning
variable {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q}
  (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
  (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))

include ha hb

lemma brief_flow (num den : Bool → ℤ) (e : Bool) (hd : 0 < den e) {t : ℝ} (ht : t = num e / den e)
    (M W : Kind R → ℤ) (v : Kind R) : (((brief (gap a b) num den M W).flow e v : ℤ) : ℝ) =
      2 * den e * ∑ u, (M u : ℝ) * margin A B t u v := by
  have hd' : (den e : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨z, o⟩ := v
  simp only [margin_swap A B t _ (z, o)]
  rw [Fintype.sum_prod_type, mul_sum]
  simp only [brief, flux, rest, margin_lead A B ha hb]
  push_cast
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z' _ => ?_
  cases o <;> simp [gap_lead, ht] <;> field_simp

lemma brief_sq (num den : Bool → ℤ) (e : Bool) (hd : 0 < den e) {t : ℝ} (ht : t = num e / den e)
    (M W : Kind R → ℤ) (v : Kind R) : (((brief (gap a b) num den M W).sq e v : ℤ) : ℝ) =
      (2 * den e) ^ 2 * ∑ u, (W u : ℝ) * margin A B t u v ^ 2 := by
  have hd' : (den e : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨z, o⟩ := v
  simp only [margin_swap A B t _ (z, o)]
  rw [Fintype.sum_prod_type, mul_sum]
  simp only [brief, flux, rest, margin_lead A B ha hb]
  push_cast
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z' _ => ?_
  cases o <;> simp [gap_lead, ht] <;> field_simp <;> ring

variable {num den : Bool → ℤ} {C : ℕ} {ω : ℕ → ℕ} (D : Bool → Roll R) (p : Part) {e : Bool}

lemma briefs_flow (hd : 0 < den e) {t : ℝ} (ht : t = num e / den e) (v : Kind R) :
    (((briefs (gap a b) num den C ω D p).flow e v : ℤ) : ℝ) =
      2 * den e * ∑ u, ((briefs (gap a b) num den C ω D p).mass u : ℝ) * margin A B t u v := by
  cases p
  · simp only [briefs, briefs.side, Brief.add, Pi.add_apply]
    push_cast
    rw [brief_flow ha hb num den e hd ht, brief_flow ha hb num den e hd ht, ← mul_add, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun u _ => by simp only [brief]; ring
  · exact brief_flow ha hb num den e hd ht _ _ v
  · exact brief_flow ha hb num den e hd ht _ _ v

lemma briefs_sq (hd : 0 < den e) {t : ℝ} (ht : t = num e / den e) (v : Kind R) :
    (((briefs (gap a b) num den C ω D p).sq e v : ℤ) : ℝ) =
      (2 * den e) ^ 2 * ∑ u, ((briefs (gap a b) num den C ω D p).wide u : ℝ) * margin A B t u v ^ 2 := by
  cases p
  · simp only [briefs, briefs.side, Brief.add, Pi.add_apply]
    push_cast
    rw [brief_sq ha hb num den e hd ht, brief_sq ha hb num den e hd ht, ← mul_add, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun u _ => by simp only [brief]; ring
  · exact brief_sq ha hb num den e hd ht _ _ v
  · exact brief_sq ha hb num den e hd ht _ _ v

end meaning

/-! ### Sums over a part of the sample -/

/-- Sum over the households of a part. -/
noncomputable def saga (C : ℕ) (D : Bool → Roll R) (f : List (Kind R) → ℝ) : Part → ℝ
  | .whole => tale C (D true) f + tale C (D false) f
  | .yes => tale C (D true) f
  | .no => tale C (D false) f

section saga
variable {C : ℕ} {D : Bool → Roll R} (p : Part)

lemma saga_le {f g : List (Kind R) → ℝ} (h : ∀ x, f x ≤ g x) : saga C D f p ≤ saga C D g p := by
  cases p
  · exact add_le_add (tale_le h) (tale_le h)
  · exact tale_le h
  · exact tale_le h

lemma saga_mul (c : ℝ) (f : List (Kind R) → ℝ) : saga C D (fun x => c * f x) p = c * saga C D f p := by
  cases p
  · simp only [saga, tale_mul]; ring
  · exact tale_mul c f
  · exact tale_mul c f

lemma saga_sum {J : Type*} (s : Finset J) (f : J → List (Kind R) → ℝ) :
    saga C D (fun x => ∑ v ∈ s, f v x) p = ∑ v ∈ s, saga C D (f v) p := by
  cases p <;> simp only [saga, tale_sum, sum_add_distrib]

lemma across_cast (f : Bool → ℤ) : ((across f p : ℤ) : ℝ) = match p with
    | .whole => (f true : ℝ) + f false
    | .yes => (f true : ℝ)
    | .no => (f false : ℝ) := by cases p <;> simp [across]

lemma saga_size (hD : ∀ c, Sorted C (D c)) (w : ℕ → ℝ) (f : List (Kind R) → ℝ) (F : List (ℕ × List (Kind R)) → ℤ)
    (hF : ∀ l, (F l : ℝ) = (l.map fun r => (r.1 : ℝ) * f r.2).sum) :
    saga C D (fun x => w x.length * f x) p = ∑ j ∈ range (C + 1), w j * (across (fun c => F (D c j)) p : ℤ) := by
  cases p <;> simp only [saga, tale_size (hD _), across_cast, hF, mul_add, sum_add_distrib]

lemma weigh_cast {D : Roll R} (hD : Sorted C D) (w : ℕ → ℕ) (v : Kind R) :
    ((weigh C w D v : ℤ) : ℝ) = tale C D fun x => (w x.length : ℝ) * x.count v := by
  rw [tale_size hD (fun j => (w j : ℝ)) fun x => (x.count v : ℝ), weigh]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1; exact List.map_congr_left fun r _ => by simp only [Function.comp]; push_cast; ring

variable {num den : Bool → ℤ} {ω : ℕ → ℕ} {κ : Fin R → Fin R → ℤ}

lemma briefs_mass (hD : ∀ c, Sorted C (D c)) (v : Kind R) : (((briefs κ num den C ω D p).mass v : ℤ) : ℝ) =
    saga C D (fun x => (ω x.length : ℝ) * x.count v) p := by
  cases p <;> simp [briefs, briefs.side, Brief.add, brief, saga, weigh_cast (hD _)]

lemma briefs_wide (hD : ∀ c, Sorted C (D c)) (v : Kind R) : (((briefs κ num den C ω D p).wide v : ℤ) : ℝ) =
    saga C D (fun x => ((ω x.length ^ 2 * x.length : ℕ) : ℝ) * x.count v) p := by
  cases p <;> simp [briefs, briefs.side, Brief.add, brief, saga, weigh_cast (hD _)]

lemma foldl_sum {T : Type*} (f : T → ℤ) (l : List T) : ∀ s : ℤ, l.foldl (fun s r => s + f r) s = s + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons r l ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

lemma heat_cast (F : Kind R → ℤ) (l : List (ℕ × List (Kind R))) :
    ((heat F l : ℤ) : ℝ) = (l.map fun r => (r.1 : ℝ) * ((r.2.map fun v => (F v : ℝ)).sum) ^ 2).sum := by
  rw [heat, foldl_sum fun r : ℕ × List (Kind R) => (r.1 : ℤ) * r.2.foldl (fun s v => s + F v) 0 ^ 2]
  rw [zero_add, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, foldl_sum F]
  push_cast
  rw [zero_add, List.map_map]; rfl

lemma many_cast (l : List (ℕ × List (Kind R))) :
    ((many l : ℤ) : ℝ) = (l.map fun r => (r.1 : ℝ) * (1:ℝ)).sum := by
  rw [many, foldl_sum fun r : ℕ × List (Kind R) => (r.1 : ℤ), zero_add, Int.cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun r _ => by simp

end saga

lemma crew_sum {Ω : Type*} {C : ℕ} {D : Fin K → Bool → Roll R} {n : Fin K → Bool → ℕ} {kin : Ω → List (Kind R)}
    {X : People n → Ω} (hL : ∀ g c, Lists C (D g c) fun i => kin (X ⟨g, c, i⟩)) (g : Fin K) (p : Part)
    (f : List (Kind R) → ℝ) : ∑ i, f (kin (X (seat n g p i))) = saga C (D g) f p := by
  cases p
  · change ∑ i : Σ c : Bool, Fin (n g c), f (kin (X ⟨g, i⟩)) = _
    rw [Fintype.sum_sigma, Fintype.sum_bool, saga, ← (hL g true).sum, ← (hL g false).sum]
  · exact (hL g true).sum f
  · exact (hL g false).sum f

/-! ### The program is right -/

lemma list_sum_comm {T J : Type*} (s : Finset J) (f : T → J → ℝ) (l : List T) :
    (l.map fun u => ∑ j ∈ s, f u j).sum = ∑ j ∈ s, (l.map fun u => f u j).sum := by
  induction l with
  | nil => simp
  | cons u l ih => rw [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]; simp

section links
variable {Ω : Type*} {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q} {C : ℕ} {D : Fin K → Bool → Roll R}
  {n : Fin K → Bool → ℕ} {kin : Ω → List (Kind R)} {X : People n → Ω} {ω : ℕ → ℕ} {num den : Bool → ℤ}

/-- The summary of a part. -/
abbrev Sum' (a b : Fin R → Fin q) (num den : Bool → ℤ) (C : ℕ) (ω : ℕ → ℕ) (D : Fin K → Bool → Roll R)
    (g : Fin K) (p : Part) : Brief R := briefs (gap a b) num den C ω (D g) p

/-- The flow as a real number. -/
noncomputable def fl (y : Brief R) (den : Bool → ℤ) (e : Bool) (v : Kind R) : ℝ := y.flow e v / (2 * den e)

variable (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
  (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ)) (hD : ∀ g c, Sorted C (D g c))
  (hL : ∀ g c, Lists C (D g c) fun i => kin (X ⟨g, c, i⟩)) {e : Bool} (hd : 0 < den e) {t : ℝ}
  (ht : t = num e / den e)

include hD hL in
/-- Sum of `ω` times a member sum. -/
lemma crew_members (g : Fin K) (p : Part) (f : Kind R → ℝ) :
    ∑ i, ω (kin (X (seat n g p i))).length * ((kin (X (seat n g p i))).map f).sum =
      ∑ u, ((Sum' a b num den C ω D g p).mass u : ℝ) * f u := by
  rw [crew_sum hL g p fun x => ω x.length * (x.map f).sum]
  have e1 : (fun x : List (Kind R) => (ω x.length : ℝ) * (x.map f).sum) =
      fun x => ∑ u, f u * ((ω x.length : ℝ) * x.count u) := funext fun x => by
    rw [list_sum_count, mul_sum]; exact sum_congr rfl fun u _ => by ring
  rw [e1, saga_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [saga_mul, Sum', briefs_mass p (hD g)]; ring

include ha hb hD hL hd ht in
lemma toward_total (g : Fin K) (p : Part) (v : Kind R) :
    ∑ i, toward (margin A B t) ω v (kin (X (seat n g p i))) = fl (Sum' a b num den C ω D g p) den e v := by
  have := crew_members (a := a) (b := b) (num := num) (den := den) (ω := ω) hD hL g p fun u => margin A B t u v
  have hd' : (den e : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [toward]
  rw [this, fl, briefs_flow ha hb _ _ hd ht]
  field_simp

include ha hb hD hL hd ht in
lemma joint_total (g : Fin K) (p : Part) (y : List (Kind R)) :
    ∑ i, joint (margin A B t) ω (kin (X (seat n g p i))) y =
      ω y.length * (y.map (fl (Sum' a b num den C ω D g p) den e)).sum := by
  simp only [joint]
  rw [← mul_sum, ← list_sum_comm]
  congr 2
  exact List.map_congr_left fun v _ => toward_total ha hb hD hL hd ht g p v

lemma joint_symm (x y : List (Kind R)) : joint (margin A B t) ω x y = joint (margin A B t) ω y x := by
  rw [joint_count, joint_count]
  simp only [toward, list_sum_count, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [margin_swap A B t u v]; ring

include ha hb hD hL hd ht in
lemma joint_total' (g : Fin K) (p : Part) (x : List (Kind R)) :
    ∑ j, joint (margin A B t) ω x (kin (X (seat n g p j))) =
      ω x.length * (x.map (fl (Sum' a b num den C ω D g p) den e)).sum := by
  rw [← joint_total ha hb hD hL hd ht g p x]
  exact sum_congr rfl fun j _ => joint_symm _ _

lemma list_sq_le (f : Kind R → ℝ) (l : List (Kind R)) :
    (l.map f).sum ^ 2 ≤ l.length * (l.map fun v => f v ^ 2).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    set s := (l.map f).sum
    set T := (l.map fun v => f v ^ 2).sum
    set m : ℝ := (l.length : ℝ)
    have m0 : 0 ≤ m := Nat.cast_nonneg _
    have T0 : 0 ≤ T := List.sum_nonneg fun x hx => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact sq_nonneg _
    rcases m0.eq_or_lt with h | h
    · rw [← h] at ih ⊢
      have : s = 0 := by nlinarith [sq_nonneg s]
      rw [this]; linarith
    · have k : 2 * f v * s ≤ m * f v ^ 2 + T := by
        have h1 : 0 ≤ (m * f v - s) ^ 2 / m := by positivity
        have h2 : (m * f v - s) ^ 2 / m = m * f v ^ 2 - 2 * f v * s + s ^ 2 / m := by field_simp; ring
        have h3 : s ^ 2 / m ≤ T := by rw [div_le_iff₀ h]; linarith
        linarith
      nlinarith

include ha hb hD hL hd ht in
lemma toward_squares (g : Fin K) (p : Part) (v : Kind R) :
    ∑ i, toward (margin A B t) ω v (kin (X (seat n g p i))) ^ 2 ≤
      ((Sum' a b num den C ω D g p).sq e v : ℝ) / (2 * den e) ^ 2 := by
  have hd' : (den e : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [crew_sum hL g p fun x => toward (margin A B t) ω v x ^ 2]
  have e1 : ∀ x : List (Kind R), toward (margin A B t) ω v x ^ 2 ≤
      ∑ u, margin A B t u v ^ 2 * (((ω x.length ^ 2 * x.length : ℕ) : ℝ) * x.count u) := fun x => by
    have := mul_le_mul_of_nonneg_left (list_sq_le (fun u => margin A B t u v) x) (sq_nonneg (ω x.length : ℝ))
    rw [toward, mul_pow]
    refine this.trans (le_of_eq ?_)
    rw [list_sum_count, mul_sum, mul_sum]
    push_cast
    exact sum_congr rfl fun u _ => by ring
  refine (saga_le p e1).trans (le_of_eq ?_)
  rw [saga_sum, Sum', briefs_sq ha hb _ _ hd ht, mul_div_cancel_left₀ _ (by positivity)]
  refine sum_congr rfl fun u _ => ?_
  rw [saga_mul, briefs_wide p (hD g)]; ring

include hL in
lemma crew_weighted (hD : ∀ g c, Sorted C (D g c)) (g : Fin K) (p : Part) (w : ℕ → ℝ) (F : Kind R → ℤ) (c : ℝ) :
    ∑ i, w (kin (X (seat n g p i))).length *
        (ω (kin (X (seat n g p i))).length * ((kin (X (seat n g p i))).map fun v => (F v : ℝ) / c).sum) ^ 2 =
      (∑ j ∈ range (C + 1), w j * ω j ^ 2 * (across (fun h => heat F (D g h j)) p : ℤ)) / c ^ 2 := by
  rw [crew_sum hL g p fun x => w x.length * (ω x.length * (x.map fun v => (F v : ℝ) / c).sum) ^ 2, sum_div]
  have e1 : (fun x : List (Kind R) => w x.length * (ω x.length * (x.map fun v => (F v : ℝ) / c).sum) ^ 2) =
      fun x => (w x.length * ω x.length ^ 2 / c ^ 2) * ((x.map fun v => (F v : ℝ)).sum) ^ 2 := funext fun x => by
    have : (x.map fun v => (F v : ℝ) / c).sum = (x.map fun v => (F v : ℝ)).sum / c := by
      simp only [div_eq_mul_inv]; rw [List.sum_map_mul_right]
    rw [this]; ring
  rw [e1, saga_size p (hD g) (fun j => w j * ω j ^ 2 / c ^ 2) _ (heat F) (heat_cast F)]
  exact sum_congr rfl fun j _ => by ring

include hL in
lemma crew_sizes (hD : ∀ g c, Sorted C (D g c)) (g : Fin K) (p : Part) (w : ℕ → ℝ) :
    ∑ i, w (kin (X (seat n g p i))).length =
      ∑ j ∈ range (C + 1), w j * (across (fun h => many (D g h j)) p : ℤ) := by
  rw [crew_sum hL g p fun x => w x.length]
  have e1 : (fun x : List (Kind R) => w x.length) = fun x => w x.length * (1:ℝ) := funext fun x => by ring
  rw [e1, saga_size p (hD g) w (fun _ => 1) many many_cast]

include ha hb hD hL hd ht in
lemma pair_squares (g h : Fin K) (p p' : Part) :
    ∑ i, ∑ j, joint (margin A B t) ω (kin (X (seat n g p i))) (kin (X (seat n h p' j))) ^ 2 ≤
      (∑ v, ((Sum' a b num den C ω D g p).wide v : ℝ) * (Sum' a b num den C ω D h p').sq e v) / (2 * den e) ^ 2 := by
  let F : Kind R → ℝ := fun v => ((Sum' a b num den C ω D h p').sq e v : ℝ) / (2 * den e) ^ 2
  have e1 : ∀ x : List (Kind R), ∑ j, joint (margin A B t) ω x (kin (X (seat n h p' j))) ^ 2 ≤
      ω x.length ^ 2 * x.length * (x.map F).sum := fun x => by
    have s1 : ∀ j, joint (margin A B t) ω x (kin (X (seat n h p' j))) ^ 2 ≤ ω x.length ^ 2 * x.length *
        (x.map fun v => toward (margin A B t) ω v (kin (X (seat n h p' j))) ^ 2).sum := fun j => by
      rw [joint_symm, joint, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (list_sq_le _ x) (sq_nonneg _)
    refine (sum_le_sum fun j _ => s1 j).trans ?_
    rw [← mul_sum, ← list_sum_comm]
    refine mul_le_mul_of_nonneg_left (List.sum_le_sum fun v _ => ?_) (by positivity)
    exact toward_squares ha hb hD hL hd ht h p' v
  refine (sum_le_sum fun i _ => e1 _).trans (le_of_eq ?_)
  rw [crew_sum hL g p fun x => ω x.length ^ 2 * x.length * (x.map F).sum]
  have e2 : (fun x : List (Kind R) => (ω x.length : ℝ) ^ 2 * x.length * (x.map F).sum) =
      fun x => ∑ v, F v * (((ω x.length ^ 2 * x.length : ℕ) : ℝ) * x.count v) := funext fun x => by
    rw [list_sum_count, mul_sum]; push_cast; exact sum_congr rfl fun u _ => by ring
  rw [e2, saga_sum, sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [saga_mul, Sum', briefs_wide p (hD g)]; simp only [F]; ring

include hL in
lemma crew_square (hD : ∀ g c, Sorted C (D g c)) (g : Fin K) (p : Part) (w : ℕ → ℝ) (y : Brief R) (e : Bool) (M : ℝ) :
    ∑ i, w (kin (X (seat n g p i))).length *
        (-(ω (kin (X (seat n g p i))).length * ((kin (X (seat n g p i))).map (fl y den e)).sum) / M) ^ 2 =
      (∑ j ∈ range (C + 1), w j * ω j ^ 2 * (across (fun h => heat (y.flow e) (D g h j)) p : ℤ)) /
        (2 * den e * M) ^ 2 := by
  have := crew_weighted (X := X) (ω := ω) hL hD g p w (y.flow e) (2 * den e)
  rw [mul_pow, ← div_div, ← this, sum_div]
  exact sum_congr rfl fun i _ => by
    rw [show fl y den e = fun v => (y.flow e v : ℝ) / (2 * den e) from rfl]; ring

end links

/-- Upper bound for a pair of groups, from the summaries `y`. -/
def cap (C : ℕ) (ω : ℕ → ℕ) (den : Bool → ℤ) (n : Fin K → Bool → ℕ) (P : Bool → Fin K → Fin K → Knob)
    (D : Fin K → Bool → Roll R) (y : Fin K → Part → Brief R) (e : Bool) (g h : Fin K) : ℚ :=
  lid C ω (den e) (P e g h) (partSize n g (sideA g h)) (partSize n h (sideB g h)) (y g (sideA g h))
    (y h (sideB g h)) e (fun j => across (fun c => heat ((y h (sideB g h)).flow e) (D g c j)) (sideA g h))
    (fun j => across (fun c => heat ((y g (sideA g h)).flow e) (D h c j)) (sideB g h))

/-- The whole check in terms of the summaries `y`. -/
def Passing (C : ℕ) (ω : ℕ → ℕ) (num den : Bool → ℤ) (top : ℚ) (n : Fin K → Bool → ℕ)
    (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (D : Fin K → Bool → Roll R)
    (y : Fin K → Part → Brief R) (cnt : Fin K → Bool → ℕ → ℤ) (r : ℚ) (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Prop :=
  (0 ≤ r ∧ r ≤ 1) ∧ (∀ i, 0 ≤ d i) ∧ (∀ e, 0 < den e) ∧ (∀ g c, Sorted C (D g c)) ∧
  (∀ e g, Clears top (den e) (G e g) (partSize n g .whole) (y g .whole) e) ∧
  (∀ e g h, g ≤ h → Rests C ω top (num e / den e) (den e) (G e g).m (P e g h) (partSize n g (sideA g h))
    (partSize n h (sideB g h)) (y g (sideA g h)) (y h (sideB g h)) e
    (fun j => across (fun c => cnt h c j) (sideB g h)) ((y h (sideB g h)).crest e)) ∧
  ∀ g h, g ≤ h → (1 - r) * cap C ω den n P D y false g h + r * cap C ω den n P D y true g h ≤ -∑ i, d i * L g i * L h i

lemma pull_cast (M : ℕ) (θ a κ x : ℚ) : ((pull (M : ℚ) θ a κ x : ℚ) : ℝ) = pull (M : ℝ) θ a κ x := by
  simp only [pull]; push_cast [curb_cast]; rfl

lemma push_cast' (N : ℕ) (θ ζ a x : ℚ) : ((push (N : ℚ) θ ζ a x : ℚ) : ℝ) = push (N : ℝ) θ ζ a x := by
  simp only [push]; push_cast [curb_cast]; rfl

section sound
variable {Ω : Type*} [Fintype Ω] {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q} {C : ℕ}
  {D : Fin K → Bool → Roll R} {n : Fin K → Bool → ℕ} {kin : Ω → List (Kind R)} {X : People n → Ω} {ω : ℕ → ℕ}
  {num den : Bool → ℤ} {top δ : ℚ} {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate}

omit [Fintype Ω] in
/-- A sample that passes the check in whole numbers and fractions passes the check of the theorem. -/
theorem passing_sound (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
    (htop : ∀ x, (bulk ω (kin x) : ℚ) ≤ top)
    (hP : Suits n top (fun e => (num e / den e : ℚ)) P G δ)
    (hL : ∀ g c, Lists C (D g c) fun i => kin (X ⟨g, c, i⟩)) {r : ℚ} {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ}
    (h : Passing C ω num den top n P G D (Sum' a b num den C ω D) (fun g c j => many (D g c j)) r L d) :
    Approves A B kin ω X top (fun e => (num e / den e : ℚ)) P G r L d := by
  obtain ⟨hr, hd0, hden, hD, hc, hs, hg⟩ := h
  obtain ⟨hT, hG, -⟩ := hP
  have ht : ∀ e, (((num e / den e : ℚ) : ℚ) : ℝ) = (num e : ℝ) / den e := fun e => by push_cast; rfl
  have cap_eq : ∀ e g h, g ≤ h → ((cap C ω den n P D (Sum' a b num den C ω D) e g h : ℚ) : ℝ) =
      roof A B kin ω X ((num e / den e : ℚ) : ℚ) (P e g h) g h := fun e g h hgh => by
    obtain ⟨hN, hM, hF⟩ := hT e g h hgh
    set N := partSize n g (sideA g h) with hNd
    set M := partSize n h (sideB g h) with hMd
    set x := Sum' a b num den C ω D g (sideA g h) with hx
    set y := Sum' a b num den C ω D h (sideB g h) with hy
    set c := P e g h
    let k : Ω → Ω → ℝ := fun u v => -joint (margin A B ((num e / den e : ℚ) : ℚ)) ω (kin u) (kin v)
    let U : Crew n g (sideA g h) → Ω := fun i => X (seat n g (sideA g h) i)
    let V : Crew n h (sideB g h) → Ω := fun j => X (seat n h (sideB g h) j)
    have row : ∀ u : Ω, ∑ j, k u (V j) = -(ω (kin u).length * ((kin u).map (fl y den e)).sum) := fun u => by
      simp only [k, sum_neg_distrib]
      rw [joint_total' ha hb hD hL (hden e) (ht e)]
    have col : ∀ v : Ω, ∑ i, k (U i) v = -(ω (kin v).length * ((kin v).map (fl x den e)).sum) := fun v => by
      simp only [k, sum_neg_distrib]
      rw [joint_total ha hb hD hL (hden e) (ht e)]
    have p1 : pairMean k U V = -((∑ v, (x.mass v : ℝ) * y.flow e v) / (2 * den e * M * N)) := by
      rw [pairMean]
      simp only [row, crew_card]
      rw [← sum_div, sum_neg_distrib, crew_members (a := a) (b := b) (num := num) (den := den) hD hL, neg_div, neg_div]
      congr 1
      simp only [fl]
      rw [div_div, sum_div, sum_div]
      exact sum_congr rfl fun v _ => by simp only [div_eq_mul_inv, mul_inv]; ring
    have p2 : leftSized (fun u => push (N : ℝ) c.θ c.ζ c.a₁ (bulk ω (kin u))) k U V =
        (∑ j ∈ range (C + 1), push (N : ℝ) c.θ c.ζ c.a₁ (ω j * j : ℕ) * ω j ^ 2 *
          (across (fun c => heat (y.flow e) (D g c j)) (sideA g h) : ℤ)) / (2 * den e * M) ^ 2 / N := by
      rw [leftSized]
      simp only [row, crew_card]
      rw [← crew_square (X := X) (ω := ω) (den := den) hL hD g (sideA g h)
        (fun j => push (N : ℝ) c.θ c.ζ c.a₁ (ω j * j : ℕ)) y e M]
      rfl
    have p3 : rightSized (fun u => pull (M : ℝ) c.θ c.a₂ c.κ (bulk ω (kin u))) k U V =
        (∑ j ∈ range (C + 1), pull (M : ℝ) c.θ c.a₂ c.κ (ω j * j : ℕ) * ω j ^ 2 *
          (across (fun c => heat (x.flow e) (D h c j)) (sideB g h) : ℤ)) / (2 * den e * N) ^ 2 / M := by
      rw [rightSized]
      simp only [col, crew_card]
      rw [← crew_square (X := X) (ω := ω) (den := den) hL hD h (sideB g h)
        (fun j => pull (M : ℝ) c.θ c.a₂ c.κ (ω j * j : ℕ)) x e N]
      rfl
    have rf : roof A B kin ω X ((num e / den e : ℚ) : ℚ) c g h = (c.l - (c.θ * pairMean k U V -
        leftSized (fun u => push (N : ℝ) c.θ c.ζ c.a₁ (bulk ω (kin u))) k U V -
          rightSized (fun u => pull (M : ℝ) c.θ c.a₂ c.κ (bulk ω (kin u))) k U V)) / c.θ := rfl
    have hθ : (c.θ : ℝ) ≠ 0 := by exact_mod_cast hF.θ_pos.ne'
    have lf : ((cap C ω den n P D (Sum' a b num den C ω D) e g h : ℚ) : ℝ) =
        (∑ v, (x.mass v : ℝ) * y.flow e v) / (2 * den e * M * N) +
          ((∑ j ∈ range (C + 1), push (N : ℝ) c.θ c.ζ c.a₁ (ω j * j : ℕ) * ω j ^ 2 *
              (across (fun c => heat (y.flow e) (D g c j)) (sideA g h) : ℤ)) / ((2 * den e * M) ^ 2 * N) +
            (∑ j ∈ range (C + 1), pull (M : ℝ) c.θ c.a₂ c.κ (ω j * j : ℕ) * ω j ^ 2 *
              (across (fun c => heat (x.flow e) (D h c j)) (sideB g h) : ℤ)) / ((2 * den e * N) ^ 2 * M) +
              c.l) / c.θ := by
      rw [cap, lid]; push_cast [push_cast', pull_cast]; rfl
    rw [lf, rf, p1, p2, p3, div_div _ _ (N : ℝ), div_div _ _ (M : ℝ)]
    generalize (∑ v, (x.mass v : ℝ) * y.flow e v) / (2 * den e * M * N) = s1
    generalize (∑ j ∈ range (C + 1), push (N : ℝ) c.θ c.ζ c.a₁ (ω j * j : ℕ) * ω j ^ 2 *
              (across (fun c => heat (y.flow e) (D g c j)) (sideA g h) : ℤ) : ℝ) / ((2 * den e * M) ^ 2 * N) = s2
    generalize (∑ j ∈ range (C + 1), pull (M : ℝ) c.θ c.a₂ c.κ (ω j * j : ℕ) * ω j ^ 2 *
              (across (fun c => heat (x.flow e) (D h c j)) (sideB g h) : ℤ) : ℝ) / ((2 * den e * N) ^ 2 * M) = s3
    generalize (c.θ : ℝ) = θ at hθ ⊢
    field_simp
    ring
  refine ⟨hr, hd0, fun e g v => ?_, fun e g h hgh => ⟨?_, ?_⟩, fun g h hgh => ?_⟩
  · -- the test of `m`
    obtain ⟨-, h2, h3, h4, -, h6⟩ := hG e g
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hc e g v)
    have hn : (0:ℝ) < partSize n g .whole := by exact_mod_cast h6
    have hθ : (0:ℝ) < (G e g).θ := by exact_mod_cast h2
    have hd' : (0:ℝ) < den e := by exact_mod_cast hden e
    have top0 : 0 ≤ (G e g).a * top := by
      by_cases hΩ : Nonempty Ω
      · obtain ⟨x⟩ := hΩ
        exact mul_nonneg h3 ((Nat.cast_nonneg _).trans (htop x))
      · exact absurd ⟨X ⟨g, if h : 0 < n g true then ⟨true, ⟨0, h⟩⟩ else ⟨false, ⟨0, by
          have : 0 < n g true + n g false := h6
          omega⟩⟩⟩⟩ hΩ
    have c0 : 0 ≤ curb (((G e g).a : ℝ) * top) := le_trans (by norm_num)
      (curb_ge (by exact_mod_cast top0) (by exact_mod_cast h4))
    rw [toward_total ha hb hD hL (hden e) (ht e)]
    have sq := toward_squares (ω := ω) ha hb hD hL (hden e) (ht e) (X := X) g .whole v
    have sq' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sq hn.le)
      (by positivity : 0 ≤ curb (((G e g).a : ℝ) * top) * ((G e g).θ:ℝ) ^ 2 / partSize n g .whole)
    push_cast [curb_cast] at h0
    have e1 : |fl (Sum' a b num den C ω D g .whole) den e v / (partSize n g .whole : ℝ)| =
        |((Sum' a b num den C ω D g .whole).flow e v : ℝ)| / (2 * den e * partSize n g .whole) := by
      rw [fl, div_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * den e * partSize n g .whole)]
    rw [e1]
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl sq') hθ.le)) ?_
    rw [div_div]
    exact h0
  · -- the second sample is calm
    obtain ⟨hN, hM, hF⟩ := hT e g h hgh
    have hM' : (0:ℝ) < partSize n h (sideB g h) := by exact_mod_cast hM
    have hd' : (0:ℝ) < den e := by exact_mod_cast hden e
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hs e g h hgh).1
    set y := Sum' a b num den C ω D h (sideB g h) with hy
    refine ⟨(y.crest e : ℝ) / (2 * den e * partSize n h (sideB g h)), fun u => ?_, ?_⟩
    · simp only [sum_neg_distrib, crew_card]
      rw [joint_total' ha hb hD hL (hden e) (ht e), abs_div, abs_neg, abs_of_pos hM', abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have := abs_list_sum (fl y den e) (c := (y.crest e : ℝ) / (2 * den e)) (fun v => by
        rw [fl, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * den e)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (y.flow e v).natAbs ≤ y.crest e := le_sup (f := fun v => (y.flow e v).natAbs) (mem_univ v)
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast this) (kin u)
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (ω (kin u).length))
      rw [div_le_iff₀ hM']
      refine this.trans (le_of_eq ?_)
      rw [bulk]; push_cast; field_simp
    · have sz := crew_sizes (X := X) hL hD h (sideB g h) fun j =>
        pull (partSize n h (sideB g h) : ℝ) (P e g h).θ (P e g h).a₂ (P e g h).κ (ω j * j : ℕ) * ((ω j * j : ℕ) : ℝ) ^ 2
      rw [crew_card]
      have e2 : ∑ j, tug (n := n) kin ω (P e g h) g h (X (seat n h (sideB g h) j)) *
          (bulk ω (kin (X (seat n h (sideB g h) j))) : ℝ) ^ 2 = _ := sz
      rw [e2]
      push_cast [pull_cast] at h0 ⊢
      exact h0
  · -- the mean square
    obtain ⟨hN, hM, hF⟩ := hT e g h hgh
    have hM' : (0:ℝ) < partSize n h (sideB g h) := by exact_mod_cast hM
    have hN' : (0:ℝ) < partSize n g (sideA g h) := by exact_mod_cast hN
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hs e g h hgh).2
    have hF' := hF.cast
    have κ1 : (0:ℝ) < 1 - (P e g h).κ := by linarith [hF'.κ_lt]
    set η' : ℝ := pull (partSize n h (sideB g h) : ℝ) (P e g h).θ (P e g h).a₂ (P e g h).κ top with hη'
    have le1 : ∀ u : Ω, tug (n := n) kin ω (P e g h) g h u ≤ η' := fun u => by
      have b1 : (bulk ω (kin u) : ℝ) ≤ top := by exact_mod_cast htop u
      have := curb_mono (mul_nonneg hF'.a₂_nonneg (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left b1 hF'.a₂_nonneg) hF'.a₂_lt
      rw [tug, hη', pull, pull]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (sq_nonneg _)) (by positivity)
    have η0 : 0 ≤ η' := by
      have : Nonempty (Crew n g (sideA g h)) := Fintype.card_pos_iff.mp (by rw [crew_card]; exact hN)
      obtain ⟨i⟩ := this
      have b1 : ((bulk ω (kin (X (seat n g (sideA g h) i))) : ℕ) : ℝ) ≤ top := by exact_mod_cast htop _
      have : (0:ℝ) ≤ curb (((P e g h).a₂:ℝ) * top) := le_trans (by norm_num)
        (curb_ge (mul_nonneg hF'.a₂_nonneg ((Nat.cast_nonneg _).trans b1)) hF'.a₂_lt)
      rw [hη', pull]; positivity
    have sq := pair_squares (ω := ω) ha hb hD hL (hden e) (ht e) (X := X) g h (sideA g h) (sideB g h)
    rw [pairSized]
    simp only [neg_sq, crew_card]
    rw [← sum_div, div_div]
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (le1 _) (sq_nonneg _)) (by positivity)) ?_
    simp only [← mul_sum]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq η0) (by positivity)) ?_
    push_cast [pull_cast] at h0
    refine le_trans (le_of_eq ?_) h0
    rw [mul_div_assoc', div_div, ← mul_assoc]
  · -- the certificate
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hg g h hgh)
    push_cast [cap_eq _ g h hgh] at h0
    push_cast
    exact h0

end sound

/-! ### The program -/

/-- A stored summary. -/
structure Folio (R : ℕ) where
  mass : Page R
  wide : Page R
  flow₀ : Page R
  flow₁ : Page R
  sq₀ : Page R
  sq₁ : Page R

def Folio.open (f : Folio R) : Brief R :=
  ⟨f.mass.at, f.wide.at, fun e => if e then f.flow₁.at else f.flow₀.at, fun e => if e then f.sq₁.at else f.sq₀.at⟩

def Folio.of (b : Brief R) : Folio R :=
  ⟨Page.of b.mass, Page.of b.wide, Page.of (b.flow false), Page.of (b.flow true), Page.of (b.sq false), Page.of (b.sq true)⟩

lemma Folio.open_of (b : Brief R) : (Folio.of b).open = b := by
  obtain ⟨m, w, f, s⟩ := b
  simp only [Folio.of, Folio.open, Page.at_of, Brief.mk.injEq, true_and]
  constructor <;> funext e <;> cases e <;> rfl

/-- The summary of one half, with every sum over partners computed once. -/
def Folio.half (κ κ2 : Fin R → Fin R → ℤ) (num den : Bool → ℤ) (M W : Page R) : Folio R :=
  let f := Page.of (flux κ M.at)
  let g := Page.of (flux κ W.at)
  let s := Page.of (flux κ2 W.at)
  let m := (rest M.at true, rest M.at false)
  let w := (rest W.at true, rest W.at false)
  let fl (e : Bool) := Page.of fun v => den e * f.at v - 2 * num e * if v.2 then m.1 else m.2
  let sq (e : Bool) := Page.of fun v => den e ^ 2 * s.at v - 4 * den e * num e * g.at v +
    4 * num e ^ 2 * if v.2 then w.1 else w.2
  ⟨M, W, fl false, fl true, sq false, sq true⟩

lemma Folio.half_open (κ : Fin R → Fin R → ℤ) (num den : Bool → ℤ) (M W : Page R) :
    (Folio.half κ (fun z z' => κ z z' ^ 2) num den M W).open = brief κ num den M.at W.at := by
  have pick : ∀ (F : Bool → ℤ) (o : Bool), (if o then F true else F false) = F o := fun F o => by cases o <;> rfl
  simp only [Folio.half, Folio.open, Page.at_of, brief, pick (rest M.at), pick (rest W.at), Brief.mk.injEq, true_and]
  constructor <;> funext e <;> cases e <;> rfl

instance (C : ℕ) (D : Roll R) : Decidable (Sorted C D) := by unfold Sorted; infer_instance
instance (top : ℚ) (den : ℤ) (c : Gate) (n : ℕ) (x : Brief R) (e : Bool) : Decidable (Clears top den c n x e) := by
  unfold Clears; infer_instance
instance (C : ℕ) (ω : ℕ → ℕ) (top t : ℚ) (den : ℤ) (m : ℚ) (c : Knob) (N M : ℕ) (x y : Brief R) (e : Bool)
    (cy : ℕ → ℤ) (crest : ℕ) : Decidable (Rests C ω top t den m c N M x y e cy crest) := by
  unfold Rests; infer_instance
instance (C : ℕ) (ω : ℕ → ℕ) (num den : Bool → ℤ) (top : ℚ) (n : Fin K → Bool → ℕ)
    (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (D : Fin K → Bool → Roll R)
    (y : Fin K → Part → Brief R) (cnt : Fin K → Bool → ℕ → ℤ) (r : ℚ) (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) :
    Decidable (Passing C ω num den top n P G D y cnt r L d) := by
  unfold Passing; infer_instance
instance (m top N M θ ζ a₁ a₂ κ s Λ : ℚ) : Decidable (Fitted m top N M θ ζ a₁ a₂ κ s Λ) :=
  decidable_of_iff (0 < θ ∧ 0 < ζ ∧ 0 ≤ a₁ ∧ a₁ * top < 1 ∧ 0 ≤ a₂ ∧ a₂ * top < 1 ∧ κ < 1 ∧ Λ ≤ a₁ * N ∧
      θ * m ≤ a₂ * M ∧ 4 * curb (a₁ * top) * (1 + 1 / ζ) * s ≤ κ * N)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
instance (n : Fin K → Bool → ℕ) (top : ℚ) (t : Bool → ℚ) (P : Bool → Fin K → Fin K → Knob)
    (G : Bool → Fin K → Gate) (δ : ℚ) : Decidable (Suits n top t P G δ) := by unfold Suits; infer_instance

/-- The program: tables are computed once, then the check is evaluated. -/
def admits (a b : Fin R → Fin q) (C : ℕ) (ω : ℕ → ℕ) (num den : Bool → ℤ) (top : ℚ) (n : Fin K → Bool → ℕ)
    (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (D : Fin K → Bool → Roll R) (r : ℚ)
    (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Bool :=
  let k := keep fun z => keep fun z' => gap a b z z'
  let k2 := keep fun z => keep fun z' => gap a b z z' ^ 2
  let T := keep fun g : Fin K =>
    let y := Folio.half (fun z z' => k[z][z']) (fun z z' => k2[z][z']) num den (pour C ω (D g true))
      (pour C (fun j => ω j ^ 2 * j) (D g true))
    let x := Folio.half (fun z z' => k[z][z']) (fun z z' => k2[z][z']) num den (pour C ω (D g false))
      (pour C (fun j => ω j ^ 2 * j) (D g false))
    (Folio.of (y.open.add x.open), y, x)
  let many' := keep fun g : Fin K => keep fun j : Fin (C + 1) => (many (D g true j), many (D g false j))
  decide (Passing C ω num den top n P G D (fun g p => match p with
      | .whole => T[g].1.open
      | .yes => T[g].2.1.open
      | .no => T[g].2.2.open)
    (fun g o j => if h : j < C + 1 then (let u := many'[g][(⟨j, h⟩ : Fin (C + 1))]; if o then u.1 else u.2)
      else many (D g o j)) r L d)

/-- The program is right. -/
theorem admits_sound (a b : Fin R → Fin q) {C : ℕ} {ω : ℕ → ℕ} {num den : Bool → ℤ} {top : ℚ} {n : Fin K → Bool → ℕ}
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {D : Fin K → Bool → Roll R} {r : ℚ}
    {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ} (h : admits a b C ω num den top n P G D r L d = true) :
    Passing C ω num den top n P G D (Sum' a b num den C ω D) (fun g c j => many (D g c j)) r L d := by
  have := of_decide_eq_true h
  simp only [keep_get, Folio.half_open, Folio.open_of, pour_at] at this
  convert this using 2 with g c
  · funext p; cases p <;> rfl
  · funext o j
    split_ifs <;> simp_all

/-- **The program certifies the populations.** Households are drawn from each group; with probability at least `1 - δ`
every certificate that the program admits for the sample is true for all blends of the populations. -/
theorem admitted_household {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q}
    {C : ℕ} {n : Fin K → Bool → ℕ} {kin : Ω → List (Kind R)} {ω : ℕ → ℕ} {num den : Bool → ℤ} {top δ : ℚ}
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {p : Fin K → Ω → ℝ} {S : Fin K → ℝ}
    (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
    (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) (hp : ∀ g, IsBlend (p g)) (hS : Peoples A ω kin p S)
    (S0 : ∀ g, 0 < S g) (htop : ∀ x, (bulk ω (kin x) : ℚ) ≤ top)
    (hP : Suits n top (fun e => (num e / den e : ℚ)) P G δ) :
    1 - (δ : ℝ) ≤ prob (fun i : People n => p i.1) fun X =>
      ∀ D : Fin K → Bool → Roll R, (∀ g c, Lists C (D g c) fun i => kin (X ⟨g, c, i⟩)) →
        ∀ r L d, admits a b C ω num den top n P G D r L d = true →
          ∀ w, IsBlend w → 0 < A.prev w → A.prev w < 1 →
            B.auroc w - A.auroc w ≤ (1 - r) * (num false / den false : ℚ) + r * (num true / den true : ℚ) := by
  classical
  have main := household_certificate hpos hneg hp hS S0 htop (fun e => (num e / den e : ℚ)) P G hP
  refine le_trans main ?_
  refine prob_mono (p := fun i : People n => p i.1) (fun i => hp i.1) ?_
  intro X hX D hD r L d h
  have s := passing_sound ha hb htop hP hD (admits_sound a b h)
  exact hX r L d s

end BlendAudit
