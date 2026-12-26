import BlendAudit.WeightedFloor
import BlendAudit.HouseholdCheck

/-!
# A program for samples with survey weights

A household is a list of people with whole weights, and households stand in classes `0 … C` by total weight. Every
constant that depends on the weight of a household is taken at the upper edge of its class, which is safe because the constants
grow with the weight. `licenses_sound` says that the program accepts only samples that satisfy the check of
`household_certificate` for the households with copies.
-/

open Finset

namespace BlendAudit

variable {K R q : ℕ}

/-- A household with weights. -/
abbrev Band (R : ℕ) := List (Kind R × ℕ)

/-- Households with their counts, by class. -/
abbrev Stock (R : ℕ) := ℕ → List (ℕ × Band R)

/-! ### Sums over a stock -/

/-- Sum over all households; the function may depend on the class. -/
def yarn (C : ℕ) (D : Stock R) (f : ℕ → Band R → ℝ) : ℝ :=
  ∑ j ∈ range (C + 1), ((D j).map fun r => (r.1 : ℝ) * f j r.2).sum

/-- Every household stands in a class with a large enough edge. -/
def Filed (C : ℕ) (edge : ℕ → ℕ) (D : Stock R) : Prop := ∀ j < C + 1, ∀ r ∈ D j, load r.2 ≤ edge j

/-- The stock lists exactly the households `x`. -/
def Holds (C : ℕ) (D : Stock R) {I : Type*} [Fintype I] (x : I → Band R) : Prop :=
  univ.val.map x = ∑ j ∈ range (C + 1), ((D j).map fun r => Multiset.replicate r.1 r.2).sum

lemma Holds.sum {C : ℕ} {D : Stock R} {I : Type*} [Fintype I] {x : I → Band R} (h : Holds C D x)
    (f : Band R → ℝ) : ∑ i, f (x i) = yarn C D fun _ => f := by
  let φ : Multiset (Band R) →+ ℝ :=
    { toFun := fun m => (m.map f).sum, map_zero' := by simp, map_add' := fun a b => by simp }
  have e := congrArg φ h
  rw [map_sum] at e
  have l : φ (univ.val.map x) = ∑ i, f (x i) := by
    change (Multiset.map f (univ.val.map x)).sum = _
    rw [Multiset.map_map]; rfl
  rw [← l, e, yarn]
  refine sum_congr rfl fun j _ => ?_
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  change (Multiset.map f (Multiset.replicate r.1 r.2)).sum = _
  rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

lemma yarn_le {C : ℕ} {D : Stock R} {f g : ℕ → Band R → ℝ} (h : ∀ j < C + 1, ∀ r ∈ D j, f j r.2 ≤ g j r.2) :
    yarn C D f ≤ yarn C D g := by
  refine sum_le_sum fun j hj => ?_
  refine List.sum_le_sum fun r hr => ?_
  exact mul_le_mul_of_nonneg_left (h j (mem_range.mp hj) r hr) (Nat.cast_nonneg _)

lemma yarn_mul {C : ℕ} {D : Stock R} (c : ℝ) (f : ℕ → Band R → ℝ) :
    yarn C D (fun j x => c * f j x) = c * yarn C D f := by
  rw [yarn, yarn, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1; exact List.map_congr_left fun r _ => by ring

lemma yarn_sum {C : ℕ} {D : Stock R} {J : Type*} (s : Finset J) (f : J → ℕ → Band R → ℝ) :
    yarn C D (fun j x => ∑ v ∈ s, f v j x) = ∑ v ∈ s, yarn C D (f v) := by
  simp only [yarn]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← list_sum_comm]
  congr 1; exact List.map_congr_left fun r _ => by rw [mul_sum]

lemma yarn_out {C : ℕ} {D : Stock R} (w : ℕ → ℝ) (f : Band R → ℝ) :
    yarn C D (fun j x => w j * f x) = ∑ j ∈ range (C + 1), w j * ((D j).map fun r => (r.1 : ℝ) * f r.2).sum := by
  refine sum_congr rfl fun j _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun r _ => by ring

/-! ### Counts -/

/-- Weight with label `v` in a household. -/
def held (x : Band R) (v : Kind R) : ℤ := (x.map fun u => if u.1 = v then (u.2 : ℤ) else 0).sum

lemma held_cast (x : Band R) (v : Kind R) : ((held x v : ℤ) : ℝ) = (swell x).count v := by
  rw [swell_count, held, Int.cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun u _ => by simp only [Function.comp]; split_ifs <;> simp

/-- Total weight with each label; households of weight `s` count `c s` times. -/
def gather (C : ℕ) (c : ℕ → ℕ) (D : Stock R) (v : Kind R) : ℤ :=
  ∑ j ∈ range (C + 1), ((D j).map fun r => (r.1 : ℤ) * (c (load r.2) * held r.2 v)).sum

def Page.addBand (S : Page R) (c : ℤ) (x : Band R) : Page R := x.foldl (fun S u => S.bump u.1 (c * u.2)) S

lemma Page.at_addBand (c : ℤ) (x : Band R) (v : Kind R) :
    ∀ S : Page R, (S.addBand c x).at v = S.at v + c * held x v := by
  induction x with
  | nil => simp [Page.addBand, held]
  | cons u x ih =>
    intro S
    have := ih (S.bump u.1 (c * u.2))
    rw [Page.addBand, List.foldl_cons]
    rw [Page.addBand] at this
    rw [this, Page.at_bump, held, held, List.map_cons, List.sum_cons]
    by_cases h : u.1 = v
    · simp [h]; ring
    · simp [h]

/-- The same by one pass through the stock. -/
def trawl (C : ℕ) (c : ℕ → ℕ) (D : Stock R) : Page R :=
  (List.range (C + 1)).foldl
    (fun S j => (D j).foldl (fun S r => S.addBand (r.1 * c (load r.2)) r.2) S) (Page.of fun _ => 0)

lemma trawl_at (C : ℕ) (c : ℕ → ℕ) (D : Stock R) : (trawl C c D).at = gather C c D := by
  funext v
  have one : ∀ (l : List (ℕ × Band R)) (S : Page R),
      (l.foldl (fun S r => S.addBand (r.1 * c (load r.2)) r.2) S).at v =
        S.at v + (l.map fun r => (r.1 : ℤ) * (c (load r.2) * held r.2 v)).sum := fun l => by
    induction l with
    | nil => simp
    | cons r l ih =>
      intro S
      rw [List.foldl_cons, ih, Page.at_addBand, List.map_cons, List.sum_cons]; ring
  have two : ∀ m : ℕ, ((List.range m).foldl
      (fun S j => (D j).foldl (fun S r => S.addBand (r.1 * c (load r.2)) r.2) S) (Page.of fun _ => 0)).at v =
        ∑ j ∈ range m, ((D j).map fun r => (r.1 : ℤ) * (c (load r.2) * held r.2 v)).sum := fun m => by
    induction m with
    | zero => simp [Page.at_of]
    | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, one, ih, sum_range_succ]
  exact two (C + 1)

/-- Summary of a part of the sample from one group. -/
def reports (κ : Fin R → Fin R → ℤ) (num den : Bool → ℤ) (C : ℕ) (D : Bool → Stock R) : Part → Brief R
  | .whole => (side true).add (side false)
  | .yes => side true
  | .no => side false
where side (c : Bool) : Brief R := brief κ num den (gather C (fun _ => 1) (D c)) (gather C id (D c))

/-- Sum over the households of a class of the squared weighted sum of `F` over the members. -/
def glow (F : Kind R → ℤ) (l : List (ℕ × Band R)) : ℤ :=
  l.foldl (fun s r => s + r.1 * r.2.foldl (fun s u => s + u.2 * F u.1) 0 ^ 2) 0

/-- Sum of the squared weights of the households of a class. -/
def heft (l : List (ℕ × Band R)) : ℤ := l.foldl (fun s r => s + r.1 * (load r.2 : ℤ) ^ 2) 0

lemma glow_cast (F : Kind R → ℤ) (l : List (ℕ × Band R)) :
    ((glow F l : ℤ) : ℝ) = (l.map fun r => (r.1 : ℝ) * (((swell r.2).map fun v => (F v : ℝ)).sum) ^ 2).sum := by
  rw [glow, foldl_sum fun r : ℕ × Band R => (r.1 : ℤ) * r.2.foldl (fun s u => s + u.2 * F u.1) 0 ^ 2]
  rw [zero_add, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, foldl_sum fun u : Kind R × ℕ => (u.2 : ℤ) * F u.1]
  rw [swell_sum, Int.cast_mul, Int.cast_pow, zero_add, Int.cast_list_sum, List.map_map, Int.cast_natCast]
  congr 3
  exact List.map_congr_left fun u _ => by simp

lemma heft_cast (l : List (ℕ × Band R)) : ((heft l : ℤ) : ℝ) = (l.map fun r => (r.1 : ℝ) * (load r.2 : ℝ) ^ 2).sum := by
  rw [heft, foldl_sum fun r : ℕ × Band R => (r.1 : ℤ) * (load r.2 : ℤ) ^ 2, zero_add, Int.cast_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun r _ => by simp

/-! ### Sums over a part of the sample -/

/-- Sum over the households of a part. -/
noncomputable def skein (C : ℕ) (D : Bool → Stock R) (f : ℕ → Band R → ℝ) : Part → ℝ
  | .whole => yarn C (D true) f + yarn C (D false) f
  | .yes => yarn C (D true) f
  | .no => yarn C (D false) f

section skein
variable {C : ℕ} {D : Bool → Stock R} (p : Part)

lemma skein_le {f g : ℕ → Band R → ℝ} (h : ∀ c, ∀ j < C + 1, ∀ r ∈ D c j, f j r.2 ≤ g j r.2) :
    skein C D f p ≤ skein C D g p := by
  cases p
  · exact add_le_add (yarn_le (h true)) (yarn_le (h false))
  · exact yarn_le (h true)
  · exact yarn_le (h false)

lemma skein_mul (c : ℝ) (f : ℕ → Band R → ℝ) : skein C D (fun j x => c * f j x) p = c * skein C D f p := by
  cases p
  · simp only [skein, yarn_mul]; ring
  · exact yarn_mul c f
  · exact yarn_mul c f

lemma skein_sum {J : Type*} (s : Finset J) (f : J → ℕ → Band R → ℝ) :
    skein C D (fun j x => ∑ v ∈ s, f v j x) p = ∑ v ∈ s, skein C D (f v) p := by
  cases p <;> simp only [skein, yarn_sum, sum_add_distrib]

lemma skein_out (w : ℕ → ℝ) (f : Band R → ℝ) (F : List (ℕ × Band R) → ℤ)
    (hF : ∀ l, (F l : ℝ) = (l.map fun r => (r.1 : ℝ) * f r.2).sum) :
    skein C D (fun j x => w j * f x) p = ∑ j ∈ range (C + 1), w j * (across (fun c => F (D c j)) p : ℤ) := by
  cases p <;> simp only [skein, yarn_out, across_cast, hF, mul_add, sum_add_distrib]

lemma gather_cast {D : Stock R} (c : ℕ → ℕ) (v : Kind R) :
    ((gather C c D v : ℤ) : ℝ) = yarn C D fun _ x => (c (load x) : ℝ) * (swell x).count v := by
  rw [gather, yarn]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [List.map_map]
  congr 1; exact List.map_congr_left fun r _ => by simp only [Function.comp]; push_cast [held_cast]; ring

variable {num den : Bool → ℤ} {κ : Fin R → Fin R → ℤ}

lemma reports_mass (v : Kind R) : (((reports κ num den C D p).mass v : ℤ) : ℝ) =
    skein C D (fun _ x => ((swell x).count v : ℝ)) p := by
  cases p <;> simp [reports, reports.side, Brief.add, brief, skein, gather_cast]

lemma reports_wide (v : Kind R) : (((reports κ num den C D p).wide v : ℤ) : ℝ) =
    skein C D (fun _ x => (load x : ℝ) * (swell x).count v) p := by
  cases p <;> simp [reports, reports.side, Brief.add, brief, skein, gather_cast]

end skein

section meaning
variable {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q}
  (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
  (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
  {num den : Bool → ℤ} {C : ℕ} (D : Bool → Stock R) (p : Part) {e : Bool}

include ha hb

lemma reports_flow (hd : 0 < den e) {t : ℝ} (ht : t = num e / den e) (v : Kind R) :
    (((reports (gap a b) num den C D p).flow e v : ℤ) : ℝ) =
      2 * den e * ∑ u, ((reports (gap a b) num den C D p).mass u : ℝ) * margin A B t u v := by
  cases p
  · simp only [reports, reports.side, Brief.add, Pi.add_apply]
    push_cast
    rw [brief_flow ha hb num den e hd ht, brief_flow ha hb num den e hd ht, ← mul_add, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun u _ => by simp only [brief]; ring
  · exact brief_flow ha hb num den e hd ht _ _ v
  · exact brief_flow ha hb num den e hd ht _ _ v

lemma reports_sq (hd : 0 < den e) {t : ℝ} (ht : t = num e / den e) (v : Kind R) :
    (((reports (gap a b) num den C D p).sq e v : ℤ) : ℝ) =
      (2 * den e) ^ 2 * ∑ u, ((reports (gap a b) num den C D p).wide u : ℝ) * margin A B t u v ^ 2 := by
  cases p
  · simp only [reports, reports.side, Brief.add, Pi.add_apply]
    push_cast
    rw [brief_sq ha hb num den e hd ht, brief_sq ha hb num den e hd ht, ← mul_add, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun u _ => by simp only [brief]; ring
  · exact brief_sq ha hb num den e hd ht _ _ v
  · exact brief_sq ha hb num den e hd ht _ _ v

end meaning

/-! ### Links to the sample -/

/-- The weight of a copy. -/
abbrev unit : ℕ → ℕ := fun _ => 1

section links
variable {Ω : Type*} {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q} {C : ℕ} {D : Fin K → Bool → Stock R}
  {n : Fin K → Bool → ℕ} {kin : Ω → Band R} {X : People n → Ω} {num den : Bool → ℤ}

/-- The summary of a part. -/
abbrev Tot (a b : Fin R → Fin q) (num den : Bool → ℤ) (C : ℕ) (D : Fin K → Bool → Stock R)
    (g : Fin K) (p : Part) : Brief R := reports (gap a b) num den C (D g) p

lemma gang_sum (hL : ∀ g c, Holds C (D g c) fun i => kin (X ⟨g, c, i⟩)) (g : Fin K) (p : Part)
    (f : Band R → ℝ) : ∑ i, f (kin (X (seat n g p i))) = skein C (D g) (fun _ => f) p := by
  cases p
  · change ∑ i : Σ c : Bool, Fin (n g c), f (kin (X ⟨g, i⟩)) = _
    rw [Fintype.sum_sigma, Fintype.sum_bool, skein, ← (hL g true).sum, ← (hL g false).sum]
  · exact (hL g true).sum f
  · exact (hL g false).sum f

variable (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
  (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
  (hL : ∀ g c, Holds C (D g c) fun i => kin (X ⟨g, c, i⟩)) {e : Bool} (hd : 0 < den e) {t : ℝ}
  (ht : t = num e / den e)

lemma toward_unit (k : Kind R → Kind R → ℝ) (v : Kind R) (x : List (Kind R)) :
    toward k unit v x = (x.map fun u => k u v).sum := by rw [toward, Nat.cast_one, one_mul]

lemma joint_unit (k : Kind R → Kind R → ℝ) (x y : List (Kind R)) :
    joint k unit x y = (y.map fun v => toward k unit v x).sum := by rw [joint, Nat.cast_one, one_mul]

include hL in
lemma gang_members (g : Fin K) (p : Part) (f : Kind R → ℝ) :
    ∑ i, ((swell (kin (X (seat n g p i)))).map f).sum = ∑ u, ((Tot a b num den C D g p).mass u : ℝ) * f u := by
  rw [gang_sum hL g p fun x => ((swell x).map f).sum]
  have e1 : (fun (_ : ℕ) (x : Band R) => ((swell x).map f).sum) =
      fun _ x => ∑ u, f u * ((swell x).count u : ℝ) := funext fun _ => funext fun x => by
    rw [list_sum_count]; exact sum_congr rfl fun u _ => by ring
  rw [e1, skein_sum p univ fun u _ x => f u * ((swell x).count u : ℝ)]
  refine sum_congr rfl fun u _ => ?_
  rw [skein_mul p (f u) fun _ x => ((swell x).count u : ℝ), Tot, reports_mass]; ring

include hL in
lemma gang_wide (g : Fin K) (p : Part) (f : Kind R → ℝ) :
    ∑ i, (load (kin (X (seat n g p i))) : ℝ) * ((swell (kin (X (seat n g p i)))).map f).sum =
      ∑ u, ((Tot a b num den C D g p).wide u : ℝ) * f u := by
  rw [gang_sum hL g p fun x => (load x : ℝ) * ((swell x).map f).sum]
  have e1 : (fun (_ : ℕ) (x : Band R) => (load x : ℝ) * ((swell x).map f).sum) =
      fun _ x => ∑ u, f u * ((load x : ℝ) * (swell x).count u) := funext fun _ => funext fun x => by
    rw [list_sum_count, mul_sum]; exact sum_congr rfl fun u _ => by ring
  rw [e1, skein_sum p univ fun u _ x => f u * ((load x : ℝ) * (swell x).count u)]
  refine sum_congr rfl fun u _ => ?_
  rw [skein_mul p (f u) fun _ x => (load x : ℝ) * (swell x).count u, Tot, reports_wide]; ring

include ha hb hL hd ht in
lemma toward_sum (g : Fin K) (p : Part) (v : Kind R) :
    ∑ i, toward (margin A B t) unit v (swell (kin (X (seat n g p i)))) = fl (Tot a b num den C D g p) den e v := by
  have := gang_members (a := a) (b := b) (num := num) (den := den) hL g p fun u => margin A B t u v
  have hd' : (den e : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [toward_unit]
  rw [this, fl, reports_flow ha hb _ _ hd ht]
  field_simp

include ha hb hL hd ht in
lemma joint_sum (g : Fin K) (p : Part) (y : List (Kind R)) :
    ∑ i, joint (margin A B t) unit (swell (kin (X (seat n g p i)))) y =
      (y.map (fl (Tot a b num den C D g p) den e)).sum := by
  simp only [joint_unit]
  rw [← list_sum_comm]
  congr 1
  exact List.map_congr_left fun v _ => toward_sum ha hb hL hd ht g p v

include ha hb hL hd ht in
lemma joint_sum' (g : Fin K) (p : Part) (x : List (Kind R)) :
    ∑ j, joint (margin A B t) unit x (swell (kin (X (seat n g p j)))) =
      (x.map (fl (Tot a b num den C D g p) den e)).sum := by
  rw [← joint_sum ha hb hL hd ht g p x]
  exact sum_congr rfl fun j _ => joint_symm _ _

include ha hb hL hd ht in
lemma toward_sqs (g : Fin K) (p : Part) (v : Kind R) :
    ∑ i, toward (margin A B t) unit v (swell (kin (X (seat n g p i)))) ^ 2 ≤
      ((Tot a b num den C D g p).sq e v : ℝ) / (2 * den e) ^ 2 := by
  have hd' : (den e : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e1 : ∀ x : Band R, toward (margin A B t) unit v (swell x) ^ 2 ≤
      load x * ((swell x).map fun u => margin A B t u v ^ 2).sum := fun x => by
    rw [toward_unit, ← swell_length]; exact list_sq_le (fun u => margin A B t u v) _
  refine (sum_le_sum fun i _ => e1 _).trans (le_of_eq ?_)
  rw [gang_wide (a := a) (b := b) (num := num) (den := den) hL, reports_sq ha hb _ _ hd ht,
    mul_div_cancel_left₀ _ (by positivity)]

include ha hb hL hd ht in
lemma pair_sqs (g h : Fin K) (p p' : Part) :
    ∑ i, ∑ j, joint (margin A B t) unit (swell (kin (X (seat n g p i)))) (swell (kin (X (seat n h p' j)))) ^ 2 ≤
      (∑ v, ((Tot a b num den C D g p).wide v : ℝ) * (Tot a b num den C D h p').sq e v) / (2 * den e) ^ 2 := by
  let F : Kind R → ℝ := fun v => ((Tot a b num den C D h p').sq e v : ℝ) / (2 * den e) ^ 2
  have e1 : ∀ x : Band R, ∑ j, joint (margin A B t) unit (swell x) (swell (kin (X (seat n h p' j)))) ^ 2 ≤
      load x * ((swell x).map F).sum := fun x => by
    have s1 : ∀ j, joint (margin A B t) unit (swell x) (swell (kin (X (seat n h p' j)))) ^ 2 ≤ load x *
        ((swell x).map fun v => toward (margin A B t) unit v (swell (kin (X (seat n h p' j)))) ^ 2).sum := fun j => by
      rw [joint_symm, joint_unit, ← swell_length]
      exact list_sq_le _ _
    refine (sum_le_sum fun j _ => s1 j).trans ?_
    rw [← mul_sum, ← list_sum_comm]
    refine mul_le_mul_of_nonneg_left (List.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
    exact toward_sqs ha hb hL hd ht h p' v
  refine (sum_le_sum fun i _ => e1 _).trans (le_of_eq ?_)
  rw [gang_wide (a := a) (b := b) (num := num) (den := den) hL, sum_div]
  exact sum_congr rfl fun v _ => by simp only [F]; ring

include hL in
/-- Weighted squares: the factor of a household is at most the factor `w j` of its class. -/
lemma gang_square (g : Fin K) (p : Part) {φ : Band R → ℝ} {w : ℕ → ℝ}
    (hw : ∀ c, ∀ j < C + 1, ∀ r ∈ D g c j, φ r.2 ≤ w j) (y : Brief R) (e : Bool) (M : ℝ) :
    ∑ i, φ (kin (X (seat n g p i))) * (-((swell (kin (X (seat n g p i)))).map (fl y den e)).sum / M) ^ 2 ≤
      (∑ j ∈ range (C + 1), w j * (across (fun h => glow (y.flow e) (D g h j)) p : ℤ)) / (2 * den e * M) ^ 2 := by
  rw [gang_sum hL g p fun x => φ x * (-((swell x).map (fl y den e)).sum / M) ^ 2]
  have e0 : ∀ x : Band R, (-((swell x).map (fl y den e)).sum / M) ^ 2 =
      (1 / (2 * den e * M) ^ 2) * ((swell x).map fun v => (y.flow e v : ℝ)).sum ^ 2 := fun x => by
    have : ((swell x).map (fl y den e)).sum = ((swell x).map fun v => (y.flow e v : ℝ)).sum / (2 * den e) := by
      rw [show fl y den e = fun v => (y.flow e v : ℝ) * (2 * (den e : ℝ))⁻¹ from funext fun v => div_eq_mul_inv _ _,
        List.sum_map_mul_right, div_eq_mul_inv]
    rw [this]; ring
  have e1 := skein_out (C := C) (D := D g) p w (fun x => ((swell x).map fun v => (y.flow e v : ℝ)).sum ^ 2) (glow (y.flow e))
    (glow_cast _)
  rw [← e1, div_eq_mul_one_div, mul_comm, ← skein_mul]
  refine skein_le p fun c j hj r hr => ?_
  rw [e0]
  have := mul_le_mul_of_nonneg_right (hw c j hj r hr) (by positivity :
    0 ≤ (1 / (2 * den e * M) ^ 2) * ((swell r.2).map fun v => (y.flow e v : ℝ)).sum ^ 2)
  linarith

include hL in
lemma gang_heft (g : Fin K) (p : Part) {φ : Band R → ℝ} {w : ℕ → ℝ}
    (hw : ∀ c, ∀ j < C + 1, ∀ r ∈ D g c j, φ r.2 ≤ w j) :
    ∑ i, φ (kin (X (seat n g p i))) * (load (kin (X (seat n g p i))) : ℝ) ^ 2 ≤
      ∑ j ∈ range (C + 1), w j * (across (fun h => heft (D g h j)) p : ℤ) := by
  rw [gang_sum hL g p fun x => φ x * (load x : ℝ) ^ 2, ← skein_out (D := D g) p w (fun x => (load x : ℝ) ^ 2) heft heft_cast]
  exact skein_le p fun c j hj r hr => mul_le_mul_of_nonneg_right (hw c j hj r hr) (sq_nonneg _)

end links

/-! ### The check -/

/-- Upper confidence bound in exact fractions. -/
def brim (C : ℕ) (edge : ℕ → ℕ) (den : ℤ) (c : Knob) (N M : ℕ) (x y : Brief R) (e : Bool) (hx hy : ℕ → ℤ) : ℚ :=
  (∑ v, x.mass v * y.flow e v : ℤ) / (2 * den * M * N) +
    ((∑ j ∈ range (C + 1), push (N : ℚ) c.θ c.ζ c.a₁ (edge j) * hx j) / ((2 * den * M) ^ 2 * N) +
      (∑ j ∈ range (C + 1), pull (M : ℚ) c.θ c.a₂ c.κ (edge j) * hy j) / ((2 * den * N) ^ 2 * M) + c.l) / c.θ

/-- The ranges in exact fractions. -/
def Quiet (C : ℕ) (edge : ℕ → ℕ) (top t : ℚ) (den : ℤ) (m : ℚ) (c : Knob) (N M : ℕ) (x y : Brief R) (e : Bool)
    (cy : ℕ → ℤ) (crest : ℕ) : Prop :=
  c.θ * (crest / (2 * den * M)) + 2 * (1 + |t|) * m *
    ((∑ j ∈ range (C + 1), pull (M : ℚ) c.θ c.a₂ c.κ (edge j) * cy j) / M) ≤ c.Λ ∧
  pull (M : ℚ) c.θ c.a₂ c.κ top * (∑ v, x.wide v * y.sq e v : ℤ) / ((2 * den) ^ 2 * M * N) ≤ c.s

/-- Upper bound for a pair of groups, from the summaries `y`. -/
def hood (C : ℕ) (edge : ℕ → ℕ) (den : Bool → ℤ) (n : Fin K → Bool → ℕ) (P : Bool → Fin K → Fin K → Knob)
    (D : Fin K → Bool → Stock R) (y : Fin K → Part → Brief R) (e : Bool) (g h : Fin K) : ℚ :=
  brim C edge (den e) (P e g h) (partSize n g (sideA g h)) (partSize n h (sideB g h)) (y g (sideA g h))
    (y h (sideB g h)) e (fun j => across (fun c => glow ((y h (sideB g h)).flow e) (D g c j)) (sideA g h))
    (fun j => across (fun c => glow ((y g (sideA g h)).flow e) (D h c j)) (sideB g h))

/-- The whole check in terms of the summaries `y`. -/
def Licensed (C : ℕ) (edge : ℕ → ℕ) (num den : Bool → ℤ) (top : ℚ) (n : Fin K → Bool → ℕ)
    (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (D : Fin K → Bool → Stock R)
    (y : Fin K → Part → Brief R) (sqs : Fin K → Bool → ℕ → ℤ) (r : ℚ) (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Prop :=
  (0 ≤ r ∧ r ≤ 1) ∧ (∀ i, 0 ≤ d i) ∧ (∀ e, 0 < den e) ∧ (∀ j < C + 1, (edge j : ℚ) ≤ top) ∧
  (∀ g c, Filed C edge (D g c)) ∧
  (∀ e g, Clears top (den e) (G e g) (partSize n g .whole) (y g .whole) e) ∧
  (∀ e g h, g ≤ h → Quiet C edge top (num e / den e) (den e) (G e g).m (P e g h) (partSize n g (sideA g h))
    (partSize n h (sideB g h)) (y g (sideA g h)) (y h (sideB g h)) e
    (fun j => across (fun c => sqs h c j) (sideB g h)) ((y h (sideB g h)).crest e)) ∧
  ∀ g h, g ≤ h → (1 - r) * hood C edge den n P D y false g h + r * hood C edge den n P D y true g h ≤
    -∑ i, d i * L g i * L h i

lemma curb_edge {a x y top : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (xy : x ≤ y) (yt : y ≤ top) (h : a * top < 1) :
    curb (a * x) ≤ curb (a * y) :=
  curb_mono (mul_nonneg a0 x0) (mul_le_mul_of_nonneg_left xy a0) ((mul_le_mul_of_nonneg_left yt a0).trans_lt h)

section sound
variable {Ω : Type*} {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q} {C : ℕ} {edge : ℕ → ℕ}
  {D : Fin K → Bool → Stock R} {n : Fin K → Bool → ℕ} {kin : Ω → Band R} {X : People n → Ω}
  {num den : Bool → ℤ} {top δ : ℚ} {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate}

/-- The bound of the program is at least the bound of the theorem. -/
lemma roof_le_hood (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
    (hP : Suits n top (fun e => (num e / den e : ℚ)) P G δ) (hL : ∀ g c, Holds C (D g c) fun i => kin (X ⟨g, c, i⟩))
    (hden : ∀ e, 0 < den e) (ht : ∀ j < C + 1, (edge j : ℚ) ≤ top) (hD : ∀ g c, Filed C edge (D g c))
    (e : Bool) (g h : Fin K) (hgh : g ≤ h) :
    roof A B (fun x => swell (kin x)) unit X ((num e / den e : ℚ) : ℚ) (P e g h) g h ≤
      ((hood C edge den n P D (Tot a b num den C D) e g h : ℚ) : ℝ) := by
  obtain ⟨hN, hM, hF⟩ := hP.1 e g h hgh
  have hF' := hF.cast
  have te : (((num e / den e : ℚ) : ℚ) : ℝ) = (num e : ℝ) / den e := by push_cast; rfl
  set N := partSize n g (sideA g h) with hNd
  set M := partSize n h (sideB g h) with hMd
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  set x := Tot a b num den C D g (sideA g h) with hx
  set y := Tot a b num den C D h (sideB g h) with hy
  set c := P e g h
  have κ1 : (0:ℝ) < 1 - c.κ := by linarith [hF'.κ_lt]
  have ζ0 : (0:ℝ) < c.ζ := hF'.ζ_pos
  have ht' : ∀ j < C + 1, (edge j : ℝ) ≤ top := fun j hj => by exact_mod_cast ht j hj
  let k : Ω → Ω → ℝ := fun u v => -joint (margin A B ((num e / den e : ℚ) : ℚ)) unit (swell (kin u)) (swell (kin v))
  let U : Crew n g (sideA g h) → Ω := fun i => X (seat n g (sideA g h) i)
  let V : Crew n h (sideB g h) → Ω := fun j => X (seat n h (sideB g h) j)
  have row : ∀ u : Ω, ∑ j, k u (V j) = -((swell (kin u)).map (fl y den e)).sum := fun u => by
    simp only [k, sum_neg_distrib]
    rw [joint_sum' ha hb hL (hden e) te]
  have col : ∀ v : Ω, ∑ i, k (U i) v = -((swell (kin v)).map (fl x den e)).sum := fun v => by
    simp only [k, sum_neg_distrib]
    rw [joint_sum ha hb hL (hden e) te]
  have p1 : pairMean k U V = -((∑ v, (x.mass v : ℝ) * y.flow e v) / (2 * den e * M * N)) := by
    rw [pairMean]
    simp only [row, crew_card]
    rw [← sum_div, sum_neg_distrib, gang_members (a := a) (b := b) (num := num) (den := den) hL, neg_div, neg_div]
    congr 1
    simp only [fl]
    rw [div_div, sum_div, sum_div]
    exact sum_congr rfl fun v _ => by simp only [div_eq_mul_inv, mul_inv]; ring
  have p2 : leftSized (fun u => push (N : ℝ) c.θ c.ζ c.a₁ (bulk unit (swell (kin u)))) k U V ≤
      (∑ j ∈ range (C + 1), push (N : ℝ) c.θ c.ζ c.a₁ (edge j) *
        (across (fun c => glow (y.flow e) (D g c j)) (sideA g h) : ℤ)) / (2 * den e * M) ^ 2 / N := by
    rw [leftSized]
    simp only [row, crew_card, bulk_swell]
    refine div_le_div_of_nonneg_right ?_ N0.le
    refine gang_square (X := X) (kin := kin) hL g (sideA g h) (φ := fun x => push (N : ℝ) c.θ c.ζ c.a₁ (load x))
      (w := fun j => push (N : ℝ) c.θ c.ζ c.a₁ (edge j)) (fun o j hj r hr => ?_) y e M
    have := curb_edge hF'.a₁_nonneg (Nat.cast_nonneg _) (Nat.cast_le.mpr (hD g o j hj r hr)) (ht' j hj) hF'.a₁_lt
    simp only [push]
    gcongr
  have p3 : rightSized (fun u => pull (M : ℝ) c.θ c.a₂ c.κ (bulk unit (swell (kin u)))) k U V ≤
      (∑ j ∈ range (C + 1), pull (M : ℝ) c.θ c.a₂ c.κ (edge j) *
        (across (fun c => glow (x.flow e) (D h c j)) (sideB g h) : ℤ)) / (2 * den e * N) ^ 2 / M := by
    rw [rightSized]
    simp only [col, crew_card, bulk_swell]
    refine div_le_div_of_nonneg_right ?_ M0.le
    refine gang_square (X := X) (kin := kin) hL h (sideB g h) (φ := fun x => pull (M : ℝ) c.θ c.a₂ c.κ (load x))
      (w := fun j => pull (M : ℝ) c.θ c.a₂ c.κ (edge j)) (fun o j hj r hr => ?_) x e N
    have := curb_edge hF'.a₂_nonneg (Nat.cast_nonneg _) (Nat.cast_le.mpr (hD h o j hj r hr)) (ht' j hj) hF'.a₂_lt
    simp only [pull]
    gcongr
  have rf : roof A B (fun x => swell (kin x)) unit X ((num e / den e : ℚ) : ℚ) c g h = (c.l - (c.θ * pairMean k U V -
      leftSized (fun u => push (N : ℝ) c.θ c.ζ c.a₁ (bulk unit (swell (kin u)))) k U V -
        rightSized (fun u => pull (M : ℝ) c.θ c.a₂ c.κ (bulk unit (swell (kin u)))) k U V)) / c.θ := rfl
  have hθ : (0:ℝ) < c.θ := hF'.θ_pos
  have lf : ((hood C edge den n P D (Tot a b num den C D) e g h : ℚ) : ℝ) =
      (∑ v, (x.mass v : ℝ) * y.flow e v) / (2 * den e * M * N) +
        ((∑ j ∈ range (C + 1), push (N : ℝ) c.θ c.ζ c.a₁ (edge j) *
            (across (fun c => glow (y.flow e) (D g c j)) (sideA g h) : ℤ)) / ((2 * den e * M) ^ 2 * N) +
          (∑ j ∈ range (C + 1), pull (M : ℝ) c.θ c.a₂ c.κ (edge j) *
            (across (fun c => glow (x.flow e) (D h c j)) (sideB g h) : ℤ)) / ((2 * den e * N) ^ 2 * M) + c.l) / c.θ := by
    rw [hood, brim]; push_cast [push_cast', pull_cast]; rfl
  rw [div_div] at p2 p3
  rw [lf, rf, p1, div_le_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne']
  linarith

/-- A sample that passes the check in whole numbers and fractions passes the check of the theorem. -/
theorem licensed_sound (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
    (htop : ∀ x, (load (kin x) : ℚ) ≤ top)
    (hP : Suits n top (fun e => (num e / den e : ℚ)) P G δ)
    (hL : ∀ g c, Holds C (D g c) fun i => kin (X ⟨g, c, i⟩)) {r : ℚ} {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ}
    (h : Licensed C edge num den top n P G D (Tot a b num den C D) (fun g c j => heft (D g c j)) r L d) :
    Approves A B (fun x => swell (kin x)) unit X top (fun e => (num e / den e : ℚ)) P G r L d := by
  obtain ⟨hr, hd0, hden, hedge, hD, hc, hs, hg⟩ := h
  have hP' := hP
  obtain ⟨hT, hG, -⟩ := hP
  have te : ∀ e, (((num e / den e : ℚ) : ℚ) : ℝ) = (num e : ℝ) / den e := fun e => by push_cast; rfl
  have he' : ∀ j < C + 1, (edge j : ℝ) ≤ top := fun j hj => by exact_mod_cast hedge j hj
  refine ⟨hr, hd0, fun e g v => ?_, fun e g h hgh => ⟨?_, ?_⟩, fun g h hgh => ?_⟩
  · -- the test of `m`
    obtain ⟨-, h2, h3, h4, -, h6⟩ := hG e g
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hc e g v)
    have hn : (0:ℝ) < partSize n g .whole := by exact_mod_cast h6
    have hθ : (0:ℝ) < (G e g).θ := by exact_mod_cast h2
    have hd' : (0:ℝ) < den e := by exact_mod_cast hden e
    have top0 : 0 ≤ (G e g).a * top := mul_nonneg h3 ((Nat.cast_nonneg _).trans (hedge 0 (Nat.succ_pos _)))
    have c0 : 0 ≤ curb (((G e g).a : ℝ) * top) := le_trans (by norm_num)
      (curb_ge (by exact_mod_cast top0) (by exact_mod_cast h4))
    rw [toward_sum ha hb hL (hden e) (te e)]
    have sq := toward_sqs ha hb hL (hden e) (te e) (X := X) g .whole v
    have sq' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sq hn.le)
      (by positivity : 0 ≤ curb (((G e g).a : ℝ) * top) * ((G e g).θ:ℝ) ^ 2 / partSize n g .whole)
    push_cast [curb_cast] at h0
    have e1 : |fl (Tot a b num den C D g .whole) den e v / (partSize n g .whole : ℝ)| =
        |((Tot a b num den C D g .whole).flow e v : ℝ)| / (2 * den e * partSize n g .whole) := by
      rw [fl, div_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * den e * partSize n g .whole)]
    rw [e1]
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl sq') hθ.le)) ?_
    rw [div_div]
    exact h0
  · -- the second sample is calm
    obtain ⟨hN, hM, hF⟩ := hT e g h hgh
    have hF' := hF.cast
    have hM' : (0:ℝ) < partSize n h (sideB g h) := by exact_mod_cast hM
    have hd' : (0:ℝ) < den e := by exact_mod_cast hden e
    have κ1 : (0:ℝ) < 1 - (P e g h).κ := by linarith [hF'.κ_lt]
    have m0 : (0:ℝ) ≤ (G e g).m := by exact_mod_cast (hG e g).1
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hs e g h hgh).1
    set y := Tot a b num den C D h (sideB g h) with hy
    refine ⟨(y.crest e : ℝ) / (2 * den e * partSize n h (sideB g h)), fun u => ?_, ?_⟩
    · simp only [sum_neg_distrib, crew_card]
      rw [joint_sum' ha hb hL (hden e) (te e), abs_div, abs_neg, abs_of_pos hM']
      have := abs_list_sum (fl y den e) (c := (y.crest e : ℝ) / (2 * den e)) (fun v => by
        rw [fl, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * den e)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (y.flow e v).natAbs ≤ y.crest e := le_sup (f := fun v => (y.flow e v).natAbs) (mem_univ v)
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast this) (swell (kin u))
      rw [div_le_iff₀ hM', bulk_swell, ← swell_length]
      refine this.trans (le_of_eq ?_)
      field_simp
    · have sz := gang_heft (X := X) (kin := kin) hL h (sideB g h)
        (φ := fun x => pull (partSize n h (sideB g h) : ℝ) (P e g h).θ (P e g h).a₂ (P e g h).κ (load x))
        (w := fun j => pull (partSize n h (sideB g h) : ℝ) (P e g h).θ (P e g h).a₂ (P e g h).κ (edge j))
        fun o j hj r hr => by
          have := curb_edge hF'.a₂_nonneg (Nat.cast_nonneg _) (Nat.cast_le.mpr (hD h o j hj r hr)) (he' j hj) hF'.a₂_lt
          simp only [pull]
          gcongr
      rw [crew_card]
      simp only [tug, bulk_swell]
      push_cast [pull_cast] at h0 ⊢
      refine le_trans ?_ h0
      have b0 : (0:ℝ) ≤ 2 * (1 + |(num e : ℝ) / den e|) * (G e g).m := by positivity
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sz hM'.le) b0
      linarith
  · -- the mean square
    obtain ⟨hN, hM, hF⟩ := hT e g h hgh
    have hM' : (0:ℝ) < partSize n h (sideB g h) := by exact_mod_cast hM
    have hN' : (0:ℝ) < partSize n g (sideA g h) := by exact_mod_cast hN
    have h0 := (Rat.cast_le (K := ℝ)).mpr (hs e g h hgh).2
    have hF' := hF.cast
    have κ1 : (0:ℝ) < 1 - (P e g h).κ := by linarith [hF'.κ_lt]
    set η' : ℝ := pull (partSize n h (sideB g h) : ℝ) (P e g h).θ (P e g h).a₂ (P e g h).κ top with hη'
    have b1 : ∀ u, (load (kin u) : ℝ) ≤ top := fun u => by exact_mod_cast htop u
    have le1 : ∀ u : Ω, tug (n := n) (fun x => swell (kin x)) unit (P e g h) g h u ≤ η' := fun u => by
      have := curb_edge hF'.a₂_nonneg (Nat.cast_nonneg _) (b1 u) le_rfl hF'.a₂_lt
      rw [tug, bulk_swell, hη', pull, pull]
      gcongr
    have η0 : 0 ≤ η' := by
      have t0 : (0:ℝ) ≤ top := (Nat.cast_nonneg _).trans (he' 0 (Nat.succ_pos _))
      have : (0:ℝ) ≤ curb (((P e g h).a₂:ℝ) * top) := le_trans (by norm_num)
        (curb_ge (mul_nonneg hF'.a₂_nonneg t0) hF'.a₂_lt)
      rw [hη', pull]; positivity
    have sq := pair_sqs ha hb hL (hden e) (te e) (X := X) g h (sideA g h) (sideB g h)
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
    have r0 : (0:ℝ) ≤ r := by exact_mod_cast hr.1
    have r1 : (0:ℝ) ≤ 1 - r := by have : (r:ℝ) ≤ 1 := by exact_mod_cast hr.2
                                  linarith
    have f0 := mul_le_mul_of_nonneg_left (roof_le_hood ha hb hP' hL hden hedge hD false g h hgh) r1
    have f1 := mul_le_mul_of_nonneg_left (roof_le_hood ha hb hP' hL hden hedge hD true g h hgh) r0
    push_cast at h0 f0 f1 ⊢
    linarith

end sound

/-! ### The program -/

instance (C : ℕ) (edge : ℕ → ℕ) (D : Stock R) : Decidable (Filed C edge D) := by unfold Filed; infer_instance
instance (C : ℕ) (edge : ℕ → ℕ) (top t : ℚ) (den : ℤ) (m : ℚ) (c : Knob) (N M : ℕ) (x y : Brief R) (e : Bool)
    (cy : ℕ → ℤ) (crest : ℕ) : Decidable (Quiet C edge top t den m c N M x y e cy crest) := by
  unfold Quiet; infer_instance
instance (C : ℕ) (edge : ℕ → ℕ) (num den : Bool → ℤ) (top : ℚ) (n : Fin K → Bool → ℕ)
    (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (D : Fin K → Bool → Stock R)
    (y : Fin K → Part → Brief R) (sqs : Fin K → Bool → ℕ → ℤ) (r : ℚ) (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) :
    Decidable (Licensed C edge num den top n P G D y sqs r L d) := by
  unfold Licensed; infer_instance

/-- The program: tables are computed once, then the check is evaluated. -/
def licenses (a b : Fin R → Fin q) (C : ℕ) (edge : ℕ → ℕ) (num den : Bool → ℤ) (top : ℚ) (n : Fin K → Bool → ℕ)
    (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (D : Fin K → Bool → Stock R) (r : ℚ)
    (L : Fin K → Fin K → ℚ) (d : Fin K → ℚ) : Bool :=
  let k := keep fun z => keep fun z' => gap a b z z'
  let k2 := keep fun z => keep fun z' => gap a b z z' ^ 2
  let T := keep fun g : Fin K =>
    let y := Folio.half (fun z z' => k[z][z']) (fun z z' => k2[z][z']) num den (trawl C (fun _ => 1) (D g true))
      (trawl C id (D g true))
    let x := Folio.half (fun z z' => k[z][z']) (fun z z' => k2[z][z']) num den (trawl C (fun _ => 1) (D g false))
      (trawl C id (D g false))
    (Folio.of (y.open.add x.open), y, x)
  let sqs := keep fun g : Fin K => keep fun j : Fin (C + 1) => (heft (D g true j), heft (D g false j))
  decide (Licensed C edge num den top n P G D (fun g p => match p with
      | .whole => T[g].1.open
      | .yes => T[g].2.1.open
      | .no => T[g].2.2.open)
    (fun g o j => if h : j < C + 1 then
        (let u := sqs[g][(⟨j, h⟩ : Fin (C + 1))]; if o then u.1 else u.2)
      else heft (D g o j)) r L d)

/-- The program is right. -/
theorem licenses_sound (a b : Fin R → Fin q) {C : ℕ} {edge : ℕ → ℕ} {num den : Bool → ℤ} {top : ℚ} {n : Fin K → Bool → ℕ}
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {D : Fin K → Bool → Stock R} {r : ℚ}
    {L : Fin K → Fin K → ℚ} {d : Fin K → ℚ} (h : licenses a b C edge num den top n P G D r L d = true) :
    Licensed C edge num den top n P G D (Tot a b num den C D) (fun g c j => heft (D g c j)) r L d := by
  have := of_decide_eq_true h
  simp only [keep_get, Folio.half_open, Folio.open_of, trawl_at] at this
  convert this using 2 with g c
  · funext p; cases p <;> rfl
  · funext o j
    split_ifs <;> simp_all

/-- **The program certifies the weighted populations.** Households are drawn from each group; no household has a total weight
above `top`. With probability at least `1 - δ` every certificate that the program accepts for the sample is true for all
blends of the populations in which each person counts with their weight. -/
theorem licensed_weighted {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A B : Score (Fin K) (Fin R)} {a b : Fin R → Fin q}
    {C : ℕ} {n : Fin K → Bool → ℕ} {kin : Ω → Band R} {edge : ℕ → ℕ} {num den : Bool → ℤ} {top δ : ℚ}
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {p : Fin K → Ω → ℝ} {S : Fin K → ℝ}
    (ha : ∀ u v, credit (A.x u) (A.x v) = (half (a u) (a v) : ℝ))
    (hb : ∀ u v, credit (B.x u) (B.x v) = (half (b u) (b v) : ℝ))
    (hpos : A.pos = B.pos) (hneg : A.neg = B.neg) (hp : ∀ g, IsBlend (p g)) (hS : Folks A kin p S)
    (S0 : ∀ g, 0 < S g) (htop : ∀ x, (load (kin x) : ℚ) ≤ top)
    (hP : Suits n top (fun e => (num e / den e : ℚ)) P G δ) :
    1 - (δ : ℝ) ≤ prob (fun i : People n => p i.1) fun X =>
      ∀ D : Fin K → Bool → Stock R, (∀ g c, Holds C (D g c) fun i => kin (X ⟨g, c, i⟩)) →
        ∀ r L d, licenses a b C edge num den top n P G D r L d = true →
          ∀ w, IsBlend w → 0 < A.prev w → A.prev w < 1 →
            B.auroc w - A.auroc w ≤ (1 - r) * (num false / den false : ℚ) + r * (num true / den true : ℚ) := by
  classical
  have main := household_certificate hpos hneg hp hS.peoples S0 (fun x => by rw [bulk_swell]; exact htop x)
    (fun e => (num e / den e : ℚ)) P G hP
  refine le_trans main ?_
  refine prob_mono (p := fun i : People n => p i.1) (fun i => hp i.1) ?_
  intro X hX D hD r L d h
  have s := licensed_sound ha hb htop hP hD (licenses_sound a b h)
  exact hX r L d s

end BlendAudit
