import BlendAudit.DesignCheck
import BlendAudit.DrawsRun
import BlendAudit.Coverage

/-!
# Certificates from samples without replacement

`design_rank` and `design_precision` say what an accepted file proves when the sample is drawn without replacement inside strata, or by any
other tame law. The strata and the rates do not occur in the program. `design_covered` adds the people that the survey does not reach.
-/

open Finset

namespace BlendAudit

variable {K J R q m : ℕ}

/-- What the plan states about the squares. -/
structure Lens (K m Z : ℕ) where
  w : ℕ
  φ : Fin m → Fin Z → ℤ
  z : Bool → Fin m → ℤ
  Λ : ℕ
  ref : Fin K → Fin m → ℚ
  U : Fin m → Fin K → Gate
  W : Bool → Fin K → Gate

/-- The combinations, rounded up. -/
def Lens.lift {Z : ℕ} (o : Lens K m Z) (e : Bool) : Vector (Vector ℤ Z) K :=
  keep fun g => keep fun v => ⌈(∑ i, 2 * o.z e i * o.ref g i * o.φ i v) / o.Λ⌉

def Lens.glass {Z : ℕ} (o : Lens K m Z) : Glass K m Z :=
  let T := (o.lift true, o.lift false)
  let S (x : Vector (Vector ℤ Z) K) : Vector ℚ K := keep fun g => ((univ.sup fun v : Fin Z => (x[g][v]).natAbs : ℕ) : ℚ) / o.w
  let N := (S T.1, S T.2)
  { w := o.w
    φ := o.φ
    z := o.z
    Λ := o.Λ
    ref := o.ref
    τ := fun e g v => if e then T.1[g][v] else T.2[g][v]
    U := o.U
    W := o.W
    B := fun e g => if e then N.1[g] else N.2[g] }

/-- The plan is in order. -/
def Setup.Ready {Z : ℕ} (s : Setup K J Z) (l : Glass K m Z) (δ : ℚ) : Prop :=
  s.Sane ∧ (∀ e, 0 ≤ s.B e) ∧ l.Sound s ∧ Suited s.top s.B s.P s.G s.H l.mirror δ

instance {Z : ℕ} (s : Setup K J Z) (l : Glass K m Z) (δ : ℚ) : Decidable (s.Ready l δ) := by unfold Setup.Ready; infer_instance

/-- The whole run: the plan is in order and the sample passes. -/
def Setup.ruling {Z : ℕ} (s : Setup K J Z) (l : Glass K m Z) (δ : ℚ) (D : Fin K → Bool → Shelf Z) (r : ℚ) (L : Fin K → Fin K → ℚ)
    (d ς : Fin K → ℚ) : Bool := decide (s.Ready l δ) && s.affirms l D r L d ς

section main
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : Fin K → Bool → ℕ} {d : Ω → Fin (R + R) → ℝ}
  {Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ} {M : Fin K → Ω → ℝ} {S : Fin K → ℝ} {ν : Fin K → Fin R × Bool → ℝ}
  {C : ℝ} {δ : ℚ} {W : (People n → Ω) → ℝ}

/-- **What is assumed about the survey.** `d x v` is the true total weight of the members of kind `v` of the household `x`. The sample of
group `g` has a tame law, the groups are independent, and the expected masses of the sample are proportional to the population `ν g`, with an
unknown factor. No household has a total weight above `top`. The true law `W` gives no sample more than `C` times this probability. -/
structure Design (d : Ω → Fin (R + R) → ℝ) (Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ) (M : Fin K → Ω → ℝ)
    (S : Fin K → ℝ) (ν : Fin K → Fin R × Bool → ℝ) (top : ℚ) (C : ℝ) (W : (People n → Ω) → ℝ) : Prop where
  tame : ∀ g, TameLaw (Q g) (M g)
  weight : ∀ x v, 0 ≤ d x v
  shows : ∀ g v, crowdOf d (M g) v = S g * ν g (kindOf R v)
  factor : ∀ g, 0 < S g
  pop : ∀ g v, 0 ≤ ν g v
  cap : ∀ x, heftOf d x ≤ top
  joint : IsBlend W
  near : ∀ X, W X ≤ C * wholeLaw Q X

/-- The blend of the group populations over the kinds in a row. -/
def rowMix (ν : Fin K → Fin R × Bool → ℝ) (w : Fin K → ℝ) (v : Fin (R + R)) : ℝ := mixOf ν w (kindOf R v)

/-- The common part. -/
theorem design_common (s : Setup K J (R + R)) (l : Glass K m (R + R)) (hD : Design d Q M S ν s.top C W) (hr : s.Ready l δ) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' s d X D → s.ruling l δ D r L e ς = true → (0 ≤ r ∧ r ≤ 1) ∧
      (∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) →
        (1 - r) * kernelSum (s.k false) (rowMix ν w) (rowMix ν w) + r * kernelSum (s.k true) (rowMix ν w) (rowMix ν w) ≤ 0) ∧
      ∀ j g, ∑ v, ν g (kindOf R v) * s.h j v ≤ 0 := by
  obtain ⟨hs, hB, hl, hP⟩ := hr
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hs.2.2.1
  have main := design_certificate hD.tame hD.weight hD.cap (k := s.k) (b := s.B)
    (fun e u v => by
      have := (Rat.cast_le (K := ℝ)).mpr (hs.2.2.2.2.1 e u v)
      push_cast at this
      rw [Setup.k, abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact this)
    (fun e u v => by simp only [Setup.k]; rw [hs.2.2.2.1]) (f := s.h)
    (fun j v => by
      have : (|(s.f j v : ℤ)| : ℝ) ≤ s.u := by exact_mod_cast hs.2.2.2.2.2.1 j v
      rw [Setup.h, abs_div, abs_of_pos hu, div_le_one hu]; exact this) (glass_above hs hl) hP
  refine chance_tilted (whole_blend hD.tame).2 hD.joint.2 hD.near (main.trans (chance_mono (whole_blend hD.tame).1 ?_))
  rintro X hX D r L e ς ⟨y, hL, hy⟩ ha
  have ha' : s.affirms l D r L e ς = true := by
    simp only [Setup.ruling, Bool.and_eq_true] at ha; exact ha.2
  have a := affirms_sound s ha'
  obtain ⟨h1, h2⟩ := hX _ (endorses_sound hL hD.weight hy hD.cap hP hl.1.1 hB a)
  have mix : ∀ w : Fin K → ℝ, rowMix ν w = mixOf (fun g => crowdOf d (M g)) fun g => w g / S g := fun w => by
    funext v
    simp only [rowMix, mixOf]
    refine sum_congr rfl fun g _ => ?_
    have := (hD.factor g).ne'
    rw [hD.shows]; field_simp
  refine ⟨a.2.2.1, fun w w0 => ?_, fun j g => ?_⟩
  · rw [mix, pairing_mix, pairing_mix]
    exact h1 (fun g => w g / S g) fun g => div_nonneg (w0 g) (hD.factor g).le
  · have := h2 j g
    simp only [hD.shows, mul_assoc] at this
    rw [← mul_sum] at this
    exact nonpos_of_mul_nonpos_right this (hD.factor g)

lemma ready_of {Z : ℕ} {s : Setup K J Z} {l : Glass K m Z} {D : Fin K → Bool → Shelf Z} {r : ℚ} {L : Fin K → Fin K → ℚ} {e ς : Fin K → ℚ}
    (h : s.ruling l δ D r L e ς = true) : s.Ready l δ := by
  simp only [Setup.ruling, Bool.and_eq_true] at h; exact of_decide_eq_true h.1

omit [Fintype Ω] [DecidableEq Ω] in
lemma chance_all {Ω' : Type*} [Fintype Ω'] {W : Ω' → ℝ} (hW : IsBlend W) {x : ℝ} (hx : 0 ≤ x) {E : Ω' → Prop} (h : ∀ X, E X) :
    1 - x ≤ chance W E := by
  classical
  simp only [chance, h, ite_true, hW.2]; linarith

/-- **AUROC from a sample without replacement.** The files that the program accepts are true on every blend, with
probability at least `1 - C δ`. -/
theorem design_rank (o : Outline K 0) (p : Lens K m (R + R)) (a b : Fin R → Fin q) (hD : Design d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.rank a b) d X D → (o.rank a b).ruling p.glass δ D r L e ς = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) → 0 < ∑ z, mixOf ν w (z, false) →
        rankScore b (mixOf ν w) - rankScore a (mixOf ν w) ≤ (1 - r) * o.t false + r * o.t true := by
  by_cases hr : (o.rank a b).Ready p.glass δ
  swap
  · exact chance_all hD.joint δ0 fun X D r L e ς _ h => (hr (ready_of h)).elim
  refine (design_common (o.rank a b) p.glass hD hr).trans (chance_mono hD.joint.1 fun X h D r L e ς hX hv w w0 p0 n0 => ?_)
  have hq : (0:ℝ) < (o.rank a b).q := by exact_mod_cast hr.1.2.1
  obtain ⟨⟨r0, r1⟩, h1, -⟩ := h D r L e ς hX hv
  have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - r := by
    have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
    linarith
  have μ0 : ∀ v, 0 ≤ mixOf ν w v := fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (hD.pop g v)
  have le : ∀ e, ∑ z, ∑ z', mixOf ν w (z, true) * mixOf ν w (z', false) *
      ((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) - o.t e) ≤
        kernelSum ((o.rank a b).k e) (rowMix ν w) (rowMix ν w) := fun e => by
    rw [← rank_form, ← pairing_code (kindOf R)]
    refine pairing_mono (fun u v => ?_) fun v => μ0 _
    have := (Rat.cast_le (K := ℝ)).mpr (rank_fits o a b e u v)
    push_cast at this
    rw [Setup.k, le_div_iff₀ hq]; exact this
  have b0 := mul_le_mul_of_nonneg_left (le false) r1'
  have b1 := mul_le_mul_of_nonneg_left (le true) r0'
  refine rank_of_form p0 n0 (le_trans (le_of_eq ?_) ((add_le_add b0 b1).trans (h1 w w0)))
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring

/-- **Average precision from a sample without replacement.** -/
theorem design_precision (o : Outline K (q + q)) (p : Lens K m (R + R)) {x y : Slope q} (hx : ∀ i, 0 < x.c i ∧ 0 < x.f i)
    (hy : ∀ i, 0 < y.c i ∧ 0 < y.f i) (a b : Fin R → Fin q) (hD : Design d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.precision x y a b) d X D →
      (o.precision x y a b).ruling p.glass δ D r L e ς = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
        avgPrecision b (mixOf ν w) - avgPrecision a (mixOf ν w) ≤ (1 - r) * o.t false + r * o.t true := by
  by_cases hr : (o.precision x y a b).Ready p.glass δ
  swap
  · exact chance_all hD.joint δ0 fun X D r L e ς _ h => (hr (ready_of h)).elim
  refine (design_common (o.precision x y a b) p.glass hD hr).trans
    (chance_mono hD.joint.1 fun X h D r L e ς hX hv w w0 p0 => ?_)
  set s := o.precision x y a b with hsdef
  have hq : (0:ℝ) < s.q := by exact_mod_cast hr.1.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hr.1.2.2.1
  obtain ⟨gx, gy, hk, fx, fy⟩ := precision_fits o hx hy a b
  obtain ⟨⟨r0, r1⟩, h1, h2⟩ := h D r L e ς hX hv
  have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - r := by
    have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
    linarith
  have μ0 : ∀ v, 0 ≤ mixOf ν w v := fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (hD.pop g v)
  have e0 : 0 < against (mixOf ν w) fun _ => 1 := by
    refine p0.trans_le ?_
    rw [against, Fintype.sum_prod_type, positives]
    refine sum_le_sum fun z _ => ?_
    rw [Fintype.sum_bool]; linarith [μ0 (z, false)]
  have share : ∀ (j : Fin (q + q)) (f : ℚ) (c : Fin R → Fin q) (i : Fin q),
      (∀ v, (f - flagged c i (kindOf R v)) * s.u ≤ s.f j v) →
        (f : ℝ) * (against (mixOf ν w) fun _ => 1) ≤ against (mixOf ν w) (flagged c i) := fun j f c i hj => by
    have one : ∀ g, ∑ v, ν g v * (f - flagged c i v) ≤ 0 := fun g => by
      refine le_trans ?_ (h2 j g)
      rw [← (kindOf R).sum_comp]
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hD.pop g _)
      have := (Rat.cast_le (K := ℝ)).mpr (hj v)
      push_cast [cast_flagged] at this
      rw [Setup.h, le_div_iff₀ hu]; exact this
    have all : ∑ v, mixOf ν w v * (f - flagged c i v) ≤ 0 := by
      have : ∑ v, mixOf ν w v * ((f:ℝ) - flagged c i v) = ∑ g, w g * ∑ v, ν g v * (f - flagged c i v) := by
        simp only [mixOf, sum_mul, mul_sum]
        rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun v _ => by ring
      rw [this]; exact sum_nonpos fun g _ => mul_nonpos_of_nonneg_of_nonpos (w0 g) (one g)
    simp only [mul_sub, sum_sub_distrib] at all
    simp only [against, mul_one, mul_sum]
    have e : ∑ v, (f:ℝ) * mixOf ν w v = ∑ v, mixOf ν w v * f := sum_congr rfl fun v _ => mul_comm _ _
    rw [e]; linarith
  have le : ∀ e, kernelSum (precKernel x y a b (o.t e : ℝ)) (mixOf ν w) (mixOf ν w) ≤
      kernelSum (s.k e) (rowMix ν w) (rowMix ν w) := fun e => by
    rw [← pairing_code (kindOf R)]
    refine pairing_mono (fun u v => ?_) fun v => μ0 _
    have := (Rat.cast_le (K := ℝ)).mpr (hk e u v)
    push_cast [cast_prec] at this
    rw [Setup.k, le_div_iff₀ hq]; exact this
  have b0 := mul_le_mul_of_nonneg_left (le false) r1'
  have b1 := mul_le_mul_of_nonneg_left (le true) r0'
  refine precision_of_form gx gy e0 p0 (fun i => share _ _ a i (fx i)) (fun i => share _ _ b i (fy i)) ?_
  refine le_trans (le_of_eq ?_) ((add_le_add b0 b1).trans (h1 w w0))
  rw [← pairing_scale, ← pairing_scale, ← pairing_add]
  congr 1; funext u v
  simp only [precKernel]; ring

/-- **AUROC with missing people.** In every group the people that the certified population leaves out, `κ g`, add at most the share `ε` to the
positives and to the negatives. Nothing else is assumed about them. -/
theorem design_covered (o : Outline K 0) (p : Lens K m (R + R)) (a b : Fin R → Fin q) (hD : Design d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ)
    {κ : Fin K → Fin R × Bool → ℝ} (κ0 : ∀ g v, 0 ≤ κ g v) {ε : ℝ} (e0 : 0 ≤ ε)
    (hp : ∀ g, positives (κ g) ≤ ε * positives (ν g)) (hn : ∀ g, ∑ z, κ g (z, false) ≤ ε * ∑ z, ν g (z, false)) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.rank a b) d X D → (o.rank a b).ruling p.glass δ D r L e ς = true →
      (1 - r) * o.t false + r * o.t true ≤ (1:ℝ) →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) → 0 < ∑ z, mixOf ν w (z, false) →
        rankScore b (mixOf (fun g v => ν g v + κ g v) w) - rankScore a (mixOf (fun g v => ν g v + κ g v) w) ≤
          1 - (1 - ((1 - r) * o.t false + r * o.t true)) / (1 + ε) ^ 2 :=
  (design_rank o p a b hD δ0).trans (chance_mono hD.joint.1 fun _ h D r L e ς hX hv t1 _ w0 p0 n0 =>
    blend_missing a b hD.pop κ0 e0 t1 hp hn (h D r L e ς hX hv) w0 p0 n0)

end main

/-! ### Simple random samples inside strata -/

section strata
variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- **The design of a survey.** From stratum `t` with the list `h t` of `N t` units, `n t` units are drawn without replacement, independently between the
strata. The law of the whole sample is tame, whatever the strata and the rates `n t / N t` are. -/
theorem tame_survey {N n : T → ℕ} (h : ∀ t, Fin (N t) → V) (hn : ∀ t, n t ≤ N t) :
    TameLaw (joined fun t => shuffled (h t) (hn t)) fun v => ∑ t, (n t : ℝ) / N t * #{j | h t j = v} :=
  tame_strata fun t => tame_shuffled (h t) (hn t)

omit [DecidableEq V] in
/-- The names of the places in the sample do not matter. -/
theorem tame_relabel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B) {Q : (A → V) → ℝ} {M : V → ℝ}
    (h : TameLaw Q M) : TameLaw (fun x : B → V => Q fun i => x (e i)) M := by
  have move : ∀ f : (A → V) → ℝ, ∑ x : B → V, f (fun i => x (e i)) = ∑ x, f x := fun f =>
    (Equiv.arrowCongr e (Equiv.refl V)).symm.sum_comp f
  refine ⟨⟨fun x => h.law.1 _, (move Q).trans h.law.2⟩, h.pos, fun φ h0 => ?_⟩
  refine le_trans (le_of_eq ?_) (h.tame φ h0)
  rw [← move fun x => Q x * ∏ i, φ (x i)]
  exact sum_congr rfl fun x _ => by rw [e.prod_comp fun j => φ (x j)]

end strata
end BlendAudit
