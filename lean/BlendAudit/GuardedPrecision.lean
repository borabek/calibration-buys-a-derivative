import BlendAudit.MissingPrecision

/-!
# Missing people inside the certificate

People that a survey does not reach add, in every group, at most the share `ε` to the positives and to the negatives. For average precision the worst places are known:
positives at the first value of `B`, negatives at the first value of `A`. So these people are put into the sample. Every household gets two extra members, `ε` times its
positives at the first value of `B` and at a new last value of `A`, and `ε` times its negatives at the first value of `A` and at a new last value of `B`. A bound `t` for these
households gives `t + 2 ε / (1 + ε)` for the population with any missing people.
-/

open Finset

namespace BlendAudit

variable {K J R n q m : ℕ}

/-- Mass of the negatives. -/
def negatives (μ : Fin R × Bool → ℝ) : ℝ := ∑ z, μ (z, false)

/-- The population with the extra people at the kinds `zA` and `zB`. -/
noncomputable def guarded (ε : ℝ) (zA zB : Fin R) (μ : Fin R × Bool → ℝ) (v : Fin R × Bool) : ℝ :=
  μ v + ((if v = (zA, true) then ε * positives μ else 0) + if v = (zB, false) then ε * negatives μ else 0)

lemma guarded_mix (ε : ℝ) (zA zB : Fin R) (ν : Fin K → Fin R × Bool → ℝ) (w : Fin K → ℝ) :
    mixOf (fun g => guarded ε zA zB (ν g)) w = guarded ε zA zB (mixOf ν w) := by
  have swap : ∀ o : Bool, ∑ z, mixOf ν w (z, o) = ∑ g, w g * ∑ z, ν g (z, o) := fun o => by
    simp only [mixOf, mul_sum]; exact sum_comm
  funext v
  have pull : ∀ (P : Prop) [Decidable P] (f : Fin K → ℝ), ∑ g, w g * (if P then ε * f g else 0) = if P then ε * ∑ g, w g * f g else 0 := fun P _ f => by
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    · simp
  have e : ∀ g, w g * guarded ε zA zB (ν g) v = w g * ν g v + (w g * (if v = (zA, true) then ε * ∑ z, ν g (z, true) else 0) +
      w g * (if v = (zB, false) then ε * ∑ z, ν g (z, false) else 0)) := fun g => by
    rw [guarded, positives, negatives]; ring
  rw [guarded, positives, negatives, swap, swap]
  change ∑ g, w g * guarded ε zA zB (ν g) v = _
  simp only [e, sum_add_distrib, pull]
  rfl

lemma guarded_nonneg {ε : ℝ} (e0 : 0 ≤ ε) (zA zB : Fin R) {μ : Fin R × Bool → ℝ} (h : ∀ v, 0 ≤ μ v) (v : Fin R × Bool) :
    0 ≤ guarded ε zA zB μ v := by
  have h1 : 0 ≤ positives μ := sum_nonneg fun z _ => h _
  have h2 : 0 ≤ negatives μ := sum_nonneg fun z _ => h _
  have h3 := h v
  rw [guarded]; split_ifs <;> positivity

lemma guarded_positives (ε : ℝ) (zA zB : Fin R) (μ : Fin R × Bool → ℝ) : positives (guarded ε zA zB μ) = (1 + ε) * positives μ := by
  have : positives (guarded ε zA zB μ) = positives μ + ε * positives μ := by
    conv_lhs => rw [positives]
    simp [guarded, sum_add_distrib, positives]
  rw [this]; ring

lemma atValue_guarded (c : Fin R → Fin n) (ε : ℝ) (zA zB : Fin R) (μ : Fin R × Bool → ℝ) :
    (atValue c (guarded ε zA zB μ) true = fun s => atValue c μ true s + if s = c zA then ε * positives μ else 0) ∧
      atValue c (guarded ε zA zB μ) false = fun s => atValue c μ false s + if s = c zB then ε * negatives μ else 0 := by
  have go : ∀ (o : Bool) (z₀ : Fin R) (x : ℝ) (s : Fin n), ∑ z, (if c z = s then (if z = z₀ then x else 0) else 0) = if s = c z₀ then x else 0 := fun o z₀ x s => by
    rw [sum_eq_single z₀ (fun z _ hz => by simp [hz]) (by simp)]
    by_cases h : c z₀ = s
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right fun h' : s = c z₀ => h h'.symm]
  have add : ∀ x y : ℝ, ∀ P : Prop, ∀ _ : Decidable P, (if P then x + y else 0) = (if P then x else 0) + if P then y else 0 := fun x y P _ => by split_ifs <;> simp
  constructor
  · funext s; simp only [atValue, guarded, add, sum_add_distrib, Prod.mk.injEq, and_true, Bool.true_eq_false, and_false, ite_false, ite_self, sum_const_zero, add_zero]
    rw [go true]
  · funext s; simp only [atValue, guarded, add, sum_add_distrib, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, ite_false, ite_self, sum_const_zero, zero_add]
    rw [go false]

lemma cum_point (s₀ : Fin n) (x : ℝ) (k : ℕ) : cum (fun s : Fin n => if s = s₀ then x else 0) k = if s₀.val < k then x else 0 := by
  rw [cum, sum_eq_single s₀ (fun s _ hs => by simp [hs]) (by simp)]
  simp

/-- **Average precision with missing people inside**, one population. The population puts no mass at the levels `a zA` and `b zB` or above. -/
theorem precision_guarded (a b : Fin R → Fin n) {zA zB : Fin R} (hA : (b zA).val = 0) (hB : (a zB).val = 0)
    {μ κ : Fin R × Bool → ℝ} (h0 : ∀ v, 0 ≤ μ v) (k0 : ∀ v, 0 ≤ κ v) (free : ∀ v, μ v ≠ 0 → a v.1 < a zA ∧ b v.1 < b zB)
    (p0 : 0 < positives μ) {ε : ℝ} (e0 : 0 ≤ ε) (hp : positives κ ≤ ε * positives μ) (hn : negatives κ ≤ ε * negatives μ) :
    avgPrecision b (fun v => μ v + κ v) - avgPrecision a (fun v => μ v + κ v) ≤
      avgPrecision b (guarded ε zA zB μ) - avgPrecision a (guarded ε zA zB μ) + 2 * (ε / (1 + ε)) := by
  have at0 : ∀ (c : Fin R → Fin n) {ρ : Fin R × Bool → ℝ}, (∀ v, 0 ≤ ρ v) → ∀ o s, 0 ≤ atValue c ρ o s := fun c ρ h o s =>
    sum_nonneg fun z _ => by split_ifs <;> simp [h]
  have tot : ∀ c : Fin R → Fin n, ∑ s, atValue c μ true s = positives μ := fun c => sum_atValue c μ true
  have ep : positives (fun v => μ v + κ v) = positives μ + positives κ := by simp only [positives, ← sum_add_distrib]
  have q0 : 0 ≤ positives κ := sum_nonneg fun z _ => k0 _
  have n0 : 0 ≤ negatives μ := sum_nonneg fun z _ => h0 _
  set p := positives μ with hpdef
  set A := positives κ
  set x := ε * p with hx
  set c := ε * negatives μ with hc
  have x0 : 0 ≤ x := mul_nonneg e0 p0.le
  have c0 : 0 ≤ c := mul_nonneg e0 n0
  let X := ∑ s, atValue b μ true s * ((cum (atValue b μ true) (s.val + 1) + x) / (cum (atValue b μ true) (s.val + 1) + x + cum (atValue b μ false) (s.val + 1)))
  let Y := ∑ s, atValue a μ true s * (cum (atValue a μ true) (s.val + 1) / (cum (atValue a μ true) (s.val + 1) + cum (atValue a μ false) (s.val + 1) + c))
  have zb : ∀ s, ¬ s < b zB → atValue b μ true s = 0 := fun s hs => sum_eq_zero fun z _ => by
    split_ifs with h
    · by_contra hne; exact hs (h ▸ (free _ hne).2)
    · rfl
  have za : ∀ s, ¬ s < a zA → atValue a μ true s = 0 := fun s hs => sum_eq_zero fun z _ => by
    split_ifs with h
    · by_contra hne; exact hs (h ▸ (free _ hne).1)
    · rfl
  -- the new people cannot do better for `B`
  have s1 : tiedNum (fun s => atValue b μ true s + atValue b κ true s) (fun s => atValue b μ false s + atValue b κ false s) ≤ X + A := by
    rw [← show ∑ s, atValue b κ true s = A from sum_atValue b κ true, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have h1 := endPrec_le_one (P := fun s => atValue b μ true s + atValue b κ true s) (N := fun s => atValue b μ false s + atValue b κ false s)
      (fun s => add_nonneg (at0 b h0 true s) (at0 b k0 true s)) (fun s => add_nonneg (at0 b h0 false s) (at0 b k0 false s)) s
    rw [add_mul]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left h1 (at0 b k0 true s)).trans (mul_one _).le)
    rcases (at0 b h0 true s).eq_or_lt with z | pos
    · simp [← z]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    rw [endPrec, cum_add (atValue b μ true) (atValue b κ true), cum_add (atValue b μ false) (atValue b κ false)]
    have U0 := pos.trans_le (single_le_cum (at0 b h0 true) s)
    have V0 := cum_nonneg (at0 b h0 false) (s.val + 1)
    have A0 := cum_nonneg (at0 b k0 true) (s.val + 1)
    have B0 := cum_nonneg (at0 b k0 false) (s.val + 1)
    have le : cum (atValue b κ true) (s.val + 1) ≤ x := (cum_le_sum (at0 b k0 true) _).trans (by rw [sum_atValue]; exact hp)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr le) V0, mul_nonneg (add_nonneg U0.le x0) B0]
  -- and not worse for `A`
  have s2 : Y ≤ tiedNum (fun s => atValue a μ true s + atValue a κ true s) (fun s => atValue a μ false s + atValue a κ false s) := by
    refine sum_le_sum fun s _ => ?_
    have pos' : 0 ≤ endPrec (fun s => atValue a μ true s + atValue a κ true s) (fun s => atValue a μ false s + atValue a κ false s) s := by
      rw [endPrec]
      have h1 := cum_nonneg (b := fun s => atValue a μ true s + atValue a κ true s) (fun s => add_nonneg (at0 a h0 true s) (at0 a k0 true s)) (s.val + 1)
      have h2 := cum_nonneg (b := fun s => atValue a μ false s + atValue a κ false s) (fun s => add_nonneg (at0 a h0 false s) (at0 a k0 false s)) (s.val + 1)
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (at0 a k0 true s)) pos')
    rcases (at0 a h0 true s).eq_or_lt with z | pos
    · simp [← z]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    rw [endPrec, cum_add (atValue a μ true) (atValue a κ true), cum_add (atValue a μ false) (atValue a κ false)]
    have U0 := pos.trans_le (single_le_cum (at0 a h0 true) s)
    have V0 := cum_nonneg (at0 a h0 false) (s.val + 1)
    have A0 := cum_nonneg (at0 a k0 true) (s.val + 1)
    have B0 := cum_nonneg (at0 a k0 false) (s.val + 1)
    have le : cum (atValue a κ false) (s.val + 1) ≤ c := (cum_le_sum (at0 a k0 false) _).trans (by rw [sum_atValue]; exact hn)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg U0.le (sub_nonneg.mpr le), mul_nonneg A0 V0, mul_nonneg A0 c0]
  -- the extra members of the sample
  obtain ⟨bt, bf⟩ := atValue_guarded b ε zA zB μ
  obtain ⟨at', af⟩ := atValue_guarded a ε zA zB μ
  have pt0 : ∀ (s₀ : Fin n) {y : ℝ}, 0 ≤ y → ∀ s, 0 ≤ (if s = s₀ then y else 0 : ℝ) := fun s₀ y hy s => by split_ifs <;> simp [hy]
  have s3 : X ≤ tiedNum (atValue b (guarded ε zA zB μ) true) (atValue b (guarded ε zA zB μ) false) := by
    rw [bt, bf]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : s < b zB
    swap
    · rw [zb s hs, zero_mul]
      refine mul_nonneg (add_nonneg (at0 b h0 true s) (pt0 _ x0 s)) ?_
      rw [endPrec]
      have h1 := cum_nonneg (b := fun s => atValue b μ true s + if s = b zA then x else 0) (fun s => add_nonneg (at0 b h0 true s) (pt0 _ x0 s)) (s.val + 1)
      have h2 := cum_nonneg (b := fun s => atValue b μ false s + if s = b zB then c else 0) (fun s => add_nonneg (at0 b h0 false s) (pt0 _ c0 s)) (s.val + 1)
      positivity
    have e : endPrec (fun s => atValue b μ true s + if s = b zA then x else 0) (fun s => atValue b μ false s + if s = b zB then c else 0) s =
        (cum (atValue b μ true) (s.val + 1) + x) / (cum (atValue b μ true) (s.val + 1) + x + cum (atValue b μ false) (s.val + 1)) := by
      have i1 : (b zA).val < s.val + 1 := by omega
      have i2 : ¬ (b zB).val < s.val + 1 := by have : s.val < (b zB).val := hs; omega
      rw [endPrec, cum_add (atValue b μ true) (fun s => if s = b zA then x else 0), cum_add (atValue b μ false) (fun s => if s = b zB then c else 0),
        cum_point, cum_point, ite_eq_left i1, ite_eq_right i2, add_zero]
    rw [e]
    refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pt0 _ x0 s)) ?_
    have h1 := cum_nonneg (at0 b h0 true) (s.val + 1)
    have h2 := cum_nonneg (at0 b h0 false) (s.val + 1)
    positivity
  have s4 : tiedNum (atValue a (guarded ε zA zB μ) true) (atValue a (guarded ε zA zB μ) false) ≤ Y + x := by
    rw [at', af, ← show ∑ s : Fin n, (if s = a zA then x else 0) = x by simp, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have h1 := endPrec_le_one (P := fun s => atValue a μ true s + if s = a zA then x else 0) (N := fun s => atValue a μ false s + if s = a zB then c else 0)
      (fun s => add_nonneg (at0 a h0 true s) (pt0 _ x0 s)) (fun s => add_nonneg (at0 a h0 false s) (pt0 _ c0 s)) s
    rw [add_mul]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left h1 (pt0 _ x0 s)).trans (mul_one _).le)
    by_cases hs : s < a zA
    swap
    · rw [za s hs, zero_mul, zero_mul]
    have i1 : ¬ (a zA).val < s.val + 1 := by have : s.val < (a zA).val := hs; omega
    have i2 : (a zB).val < s.val + 1 := by omega
    rw [endPrec, cum_add (atValue a μ true) (fun s => if s = a zA then x else 0), cum_add (atValue a μ false) (fun s => if s = a zB then c else 0),
      cum_point, cum_point, ite_eq_right i1, ite_eq_left i2, add_zero, add_assoc]
  have X1 : X ≤ p := by
    rw [← tot b]
    refine sum_le_sum fun s _ => mul_le_of_le_one_right (at0 b h0 true s) ?_
    have h1 := cum_nonneg (at0 b h0 true) (s.val + 1)
    have h2 := cum_nonneg (at0 b h0 false) (s.val + 1)
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have Y0 : 0 ≤ Y := sum_nonneg fun s _ => by
    have h1 := cum_nonneg (at0 a h0 true) (s.val + 1)
    have h2 := cum_nonneg (at0 a h0 false) (s.val + 1)
    have h3 := at0 a h0 true s
    positivity
  simp only [avgPrecision, atValue_add, ep, guarded_positives]
  rw [← hpdef]
  set Tb := tiedNum (fun s => atValue b μ true s + atValue b κ true s) fun s => atValue b μ false s + atValue b κ false s
  set Ta := tiedNum (fun s => atValue a μ true s + atValue a κ true s) fun s => atValue a μ false s + atValue a κ false s
  set Gb := tiedNum (atValue b (guarded ε zA zB μ) true) (atValue b (guarded ε zA zB μ) false)
  set Ga := tiedNum (atValue a (guarded ε zA zB μ) true) (atValue a (guarded ε zA zB μ) false)
  have p1 : 0 < p + A := by positivity
  have p2 : (1 + ε) * p = p + x := by rw [hx]; ring
  have p3 : 0 < p + x := by positivity
  have u1 : Tb / (p + A) - Ta / (p + A) ≤ (X - Y + x) / (p + x) := by
    rw [← sub_div, div_le_div_iff₀ p1 p3]
    have h1 : Tb - Ta ≤ X - Y + A := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 p3.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p - (X - Y) by linarith)]
  have u2 : (X - Y + x) / (p + x) ≤ (Gb - Ga + 2 * x) / (p + x) := div_le_div_of_nonneg_right (by linarith) p3.le
  have u3 : (Gb - Ga + 2 * x) / (p + x) = Gb / (p + x) - Ga / (p + x) + 2 * (ε / (1 + ε)) := by
    have : ε / (1 + ε) = x / (p + x) := by
      rw [← p2, hx]; have := p0.ne'; have : (1 + ε) ≠ 0 := by positivity
      field_simp
    rw [this]; ring
  rw [p2]; linarith

section main
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : Fin K → Bool → ℕ} {d : Ω → Fin (R + R) → ℝ}
  {Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ} {M : Fin K → Ω → ℝ} {S : Fin K → ℝ} {ν : Fin K → Fin R × Bool → ℝ}
  {C : ℝ} {δ : ℚ} {W : (People n → Ω) → ℝ}

/-- A household with its two extra members, in units of `1 / N`. -/
noncomputable def withGuards (N ε : ℝ) (zA zB : Fin R) (d : Ω → Fin (R + R) → ℝ) (x : Ω) (v : Fin (R + R)) : ℝ :=
  N * guarded ε zA zB (fun u => d x ((kindOf R).symm u)) (kindOf R v)

omit [DecidableEq Ω] in
/-- The survey with the extra members satisfies the same assumptions, for the population with the extra people. -/
theorem Design.withGuards {top top' : ℚ} (h : Design d Q M S ν top C W) {N ε : ℝ} (N0 : 0 < N) (e0 : 0 ≤ ε) (zA zB : Fin R) (ht : N * (1 + ε) * top ≤ top') :
    Design (withGuards N ε zA zB d) Q M (fun g => N * S g) (fun g => guarded ε zA zB (ν g)) top' C W := by
  have sums : ∀ (o : Bool) g, ∑ x, M g x * ∑ z, d x ((kindOf R).symm (z, o)) = S g * ∑ z, ν g (z, o) := fun o g => by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have := h.shows g ((kindOf R).symm (z, o))
    rwa [Equiv.apply_symm_apply] at this
  refine ⟨h.tame, fun x v => mul_nonneg N0.le (guarded_nonneg e0 _ _ (fun u => h.weight x _) _), fun g v => ?_, fun g => mul_pos N0 (h.factor g),
    fun g => guarded_nonneg e0 _ _ (h.pop g), fun x => ?_, h.joint, h.near⟩
  · have base := h.shows g v
    have sp := sums true g
    have sn := sums false g
    have split : ∀ x, M g x * BlendAudit.withGuards N ε zA zB d x v = N * (M g x * d x v) +
        ((if kindOf R v = (zA, true) then N * ε * (M g x * ∑ z, d x ((kindOf R).symm (z, true))) else 0) +
          if kindOf R v = (zB, false) then N * ε * (M g x * ∑ z, d x ((kindOf R).symm (z, false))) else 0) := fun x => by
      simp only [BlendAudit.withGuards, guarded, positives, negatives, Equiv.symm_apply_apply]
      split_ifs <;> ring
    rw [crowdOf] at base ⊢
    simp only [split, sum_add_distrib, ← mul_sum, base, guarded, positives, negatives]
    split_ifs <;> simp only [← mul_sum, sp, sn, sum_const_zero] <;> ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (h.cap x) (by positivity : 0 ≤ N * (1 + ε))).trans ht)
    have two : ∀ f : Fin R × Bool → ℝ, ∑ v, f (kindOf R v) = ∑ z, f (z, true) + ∑ z, f (z, false) := fun f => by
      rw [(kindOf R).sum_comp f, Fintype.sum_prod_type, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => Fintype.sum_bool _
    have e1 : heftOf d x = ∑ z, d x ((kindOf R).symm (z, true)) + ∑ z, d x ((kindOf R).symm (z, false)) := by
      rw [heftOf, ← two fun u => d x ((kindOf R).symm u)]
      exact sum_congr rfl fun v _ => by rw [Equiv.symm_apply_apply]
    have e2 : heftOf (BlendAudit.withGuards N ε zA zB d) x = N * ∑ v, guarded ε zA zB (fun u => d x ((kindOf R).symm u)) (kindOf R v) := by
      rw [heftOf, mul_sum]; rfl
    rw [e2, two (guarded ε zA zB fun u => d x ((kindOf R).symm u)), e1]
    simp [guarded, sum_add_distrib, positives, negatives]
    ring

/-- **Average precision for every choice of the missing people.** The sample holds the households with their extra members. -/
theorem guarded_precision (o : Outline K (q + q)) (p : Lens K m (R + R)) {x y : Slope q} (hx : ∀ i, 0 < x.c i ∧ 0 < x.f i)
    (hy : ∀ i, 0 < y.c i ∧ 0 < y.f i) (a b : Fin R → Fin q) {top : ℚ} (hD : Design d Q M S ν top C W) (δ0 : 0 ≤ C * δ)
    {N ε : ℝ} (N0 : 0 < N) (e0 : 0 ≤ ε) {zA zB : Fin R} (hA : (b zA).val = 0) (hB : (a zB).val = 0) (ht : N * (1 + ε) * top ≤ o.top)
    (free : ∀ g v, ν g v ≠ 0 → a v.1 < a zA ∧ b v.1 < b zB) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.precision x y a b) (withGuards N ε zA zB d) X D →
      (o.precision x y a b).ruling p.glass δ D r L e ς = true →
      ∀ κ : Fin K → Fin R × Bool → ℝ, (∀ g v, 0 ≤ κ g v) → (∀ g, positives (κ g) ≤ ε * positives (ν g)) → (∀ g, negatives (κ g) ≤ ε * negatives (ν g)) →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
        avgPrecision b (mixOf (fun g v => ν g v + κ g v) w) - avgPrecision a (mixOf (fun g v => ν g v + κ g v) w) ≤
          (1 - r) * o.t false + r * o.t true + 2 * (ε / (1 + ε)) := by
  refine (design_precision o p hx hy a b (hD.withGuards N0 e0 zA zB ht) δ0).trans (chance_mono hD.joint.1 fun X h D r L e ς hX hv κ κ0 hp hn w w0 p0 => ?_)
  have swap : ∀ (ρ : Fin K → Fin R × Bool → ℝ) (o : Bool), ∑ z, mixOf ρ w (z, o) = ∑ g, w g * ∑ z, ρ g (z, o) := fun ρ o => by
    simp only [mixOf, mul_sum]; exact sum_comm
  have h1 := h D r L e ς hX hv w w0 (by rw [guarded_mix, guarded_positives]; positivity)
  rw [guarded_mix] at h1
  have split : mixOf (fun g v => ν g v + κ g v) w = fun v => mixOf ν w v + mixOf κ w v := by
    funext v; simp only [mixOf, mul_add, sum_add_distrib]
  have h2 := precision_guarded a b (zA := zA) (zB := zB) hA hB (μ := mixOf ν w) (κ := mixOf κ w)
    (fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (hD.pop g v)) (fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (κ0 g v))
    (fun v hv => by
      obtain ⟨g, _, hg⟩ := exists_ne_zero_of_sum_ne_zero hv
      exact free g v (right_ne_zero_of_mul hg)) p0 e0
    (by rw [positives, positives, swap, swap, mul_sum]
        exact sum_le_sum fun g _ => by have := mul_le_mul_of_nonneg_left (hp g) (w0 g); rw [positives, positives] at this; linarith)
    (by rw [negatives, negatives, swap, swap, mul_sum]
        exact sum_le_sum fun g _ => by have := mul_le_mul_of_nonneg_left (hn g) (w0 g); rw [negatives, negatives] at this; linarith)
  rw [split]; linarith

end main
end BlendAudit
