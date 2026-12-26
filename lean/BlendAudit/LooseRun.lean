import BlendAudit.LooseCertificate
import BlendAudit.DesignRun

/-!
# Certificates from samples in bunches

`bunch_rank` and `bunch_precision` say what an accepted file proves when the households are drawn in bunches of at most `B`, for example by a systematic
sample with a random start for every run of at most `B` sampled households, or by a sample of small areas.
-/

open Finset

namespace BlendAudit

variable {K J R q m : ℕ}

/-- The whole run for bunches of at most `B`: the run of `Setup.ruling`, and the error budget with a fraction `ρ` that is at least `exp (-1 / B)`. -/
def Setup.bunchRuling {Z : ℕ} (s : Setup K J Z) (l : Glass K m Z) (δ ρ : ℚ) (B : ℕ) (D : Fin K → Bool → Shelf Z) (r : ℚ)
    (L : Fin K → Fin K → ℚ) (d ς : Fin K → ℚ) : Bool :=
  decide (Rooted ρ B ∧ spent ρ s.P s.G s.H l.mirror ≤ δ) && s.ruling l δ D r L d ς

lemma bunch_rules {Z : ℕ} {s : Setup K J Z} {l : Glass K m Z} {δ ρ : ℚ} {B : ℕ} {D : Fin K → Bool → Shelf Z} {r : ℚ} {L : Fin K → Fin K → ℚ}
    {e ς : Fin K → ℚ} (h : s.bunchRuling l δ ρ B D r L e ς = true) : s.ruling l δ D r L e ς = true := by
  simp only [Setup.bunchRuling, Bool.and_eq_true] at h; exact h.2

lemma bunch_ready {Z : ℕ} {s : Setup K J Z} {l : Glass K m Z} {δ ρ : ℚ} {B : ℕ} {D : Fin K → Bool → Shelf Z} {r : ℚ} {L : Fin K → Fin K → ℚ}
    {e ς : Fin K → ℚ} (h : s.bunchRuling l δ ρ B D r L e ς = true) : s.Ready l δ ∧ Rooted ρ B ∧ spent ρ s.P s.G s.H l.mirror ≤ δ := by
  refine ⟨ready_of (bunch_rules h), ?_⟩
  simp only [Setup.bunchRuling, Bool.and_eq_true] at h; exact of_decide_eq_true h.1

section main
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : Fin K → Bool → ℕ} {d : Ω → Fin (R + R) → ℝ}
  {Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ} {M : Fin K → Ω → ℝ} {S : Fin K → ℝ} {ν : Fin K → Fin R × Bool → ℝ}
  {C : ℝ} {δ ρ : ℚ} {B : ℕ} {W : (People n → Ω) → ℝ}

/-- **What is assumed about a survey drawn in bunches.** As in `Design`, but the sample of each group has a loose law: it consists of bunches of at most `D`
households, with any dependence inside a bunch. -/
structure Bunched (D : ℕ) (d : Ω → Fin (R + R) → ℝ) (Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ) (M : Fin K → Ω → ℝ)
    (S : Fin K → ℝ) (ν : Fin K → Fin R × Bool → ℝ) (top : ℚ) (C : ℝ) (W : (People n → Ω) → ℝ) : Prop where
  size : 0 < D
  loose : ∀ g, LooseLaw D (Q g) (M g)
  weight : ∀ x v, 0 ≤ d x v
  shows : ∀ g v, crowdOf d (M g) v = S g * ν g (kindOf R v)
  factor : ∀ g, 0 < S g
  pop : ∀ g v, 0 ≤ ν g v
  cap : ∀ x, heftOf d x ≤ top
  joint : IsBlend W
  near : ∀ X, W X ≤ C * wholeLaw Q X

omit [DecidableEq Ω] in
lemma bunched_cap {D : ℕ} {top : ℚ} (h : Bunched D d Q M S ν top C W) : IsBlend (wholeLaw Q) := loose_whole h.loose

/-- The common part. -/
theorem bunch_common (s : Setup K J (R + R)) (l : Glass K m (R + R)) (hD : Bunched B d Q M S ν s.top C W) (hr : s.Ready l δ) (hρ : Rooted ρ B)
    (hε : spent ρ s.P s.G s.H l.mirror ≤ δ) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' s d X D → s.ruling l δ D r L e ς = true → (0 ≤ r ∧ r ≤ 1) ∧
      (∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) →
        (1 - r) * kernelSum (s.k false) (rowMix ν w) (rowMix ν w) + r * kernelSum (s.k true) (rowMix ν w) (rowMix ν w) ≤ 0) ∧
      ∀ j g, ∑ v, ν g (kindOf R v) * s.h j v ≤ 0 := by
  obtain ⟨hs, hB, hl, hP⟩ := hr
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hs.2.2.1
  have main := loose_certificate hD.size hD.loose hD.weight hD.cap (k := s.k) (b := s.B)
    (fun e u v => by
      have := (Rat.cast_le (K := ℝ)).mpr (hs.2.2.2.2.1 e u v)
      push_cast at this
      rw [Setup.k, abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact this)
    (fun e u v => by simp only [Setup.k]; rw [hs.2.2.2.1]) (f := s.h)
    (fun j v => by
      have : (|(s.f j v : ℤ)| : ℝ) ≤ s.u := by exact_mod_cast hs.2.2.2.2.2.1 j v
      rw [Setup.h, abs_div, abs_of_pos hu, div_le_one hu]; exact this) (glass_above hs hl) hP hρ hε
  refine chance_tilted (bunched_cap hD).2 hD.joint.2 hD.near (main.trans (chance_mono (bunched_cap hD).1 ?_))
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

/-- **AUROC from a sample in bunches.** The files that the program accepts are true on every blend, with
probability at least `1 - C δ`. -/
theorem bunch_rank (o : Outline K 0) (p : Lens K m (R + R)) (a b : Fin R → Fin q) (hD : Bunched B d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.rank a b) d X D → (o.rank a b).bunchRuling p.glass δ ρ B D r L e ς = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) → 0 < ∑ z, mixOf ν w (z, false) →
        rankScore b (mixOf ν w) - rankScore a (mixOf ν w) ≤ (1 - r) * o.t false + r * o.t true := by
  by_cases hr : (o.rank a b).Ready p.glass δ ∧ Rooted ρ B ∧ spent ρ (o.rank a b).P (o.rank a b).G (o.rank a b).H p.glass.mirror ≤ δ
  swap
  · exact chance_all hD.joint δ0 fun X D r L e ς _ h => (hr (bunch_ready h)).elim
  refine (bunch_common (o.rank a b) p.glass hD hr.1 hr.2.1 hr.2.2).trans (chance_mono hD.joint.1 fun X h D r L e ς hX hv w w0 p0 n0 => ?_)
  have hq : (0:ℝ) < (o.rank a b).q := by exact_mod_cast hr.1.1.2.1
  obtain ⟨⟨r0, r1⟩, h1, -⟩ := h D r L e ς hX (bunch_rules hv)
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

/-- **Average precision from a sample in bunches.** -/
theorem bunch_precision (o : Outline K (q + q)) (p : Lens K m (R + R)) {x y : Slope q} (hx : ∀ i, 0 < x.c i ∧ 0 < x.f i)
    (hy : ∀ i, 0 < y.c i ∧ 0 < y.f i) (a b : Fin R → Fin q) (hD : Bunched B d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.precision x y a b) d X D →
      (o.precision x y a b).bunchRuling p.glass δ ρ B D r L e ς = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
        avgPrecision b (mixOf ν w) - avgPrecision a (mixOf ν w) ≤ (1 - r) * o.t false + r * o.t true := by
  by_cases hr : (o.precision x y a b).Ready p.glass δ ∧ Rooted ρ B ∧ spent ρ (o.precision x y a b).P (o.precision x y a b).G (o.precision x y a b).H p.glass.mirror ≤ δ
  swap
  · exact chance_all hD.joint δ0 fun X D r L e ς _ h => (hr (bunch_ready h)).elim
  refine (bunch_common (o.precision x y a b) p.glass hD hr.1 hr.2.1 hr.2.2).trans
    (chance_mono hD.joint.1 fun X h D r L e ς hX hv w w0 p0 => ?_)
  set s := o.precision x y a b with hsdef
  have hq : (0:ℝ) < s.q := by exact_mod_cast hr.1.1.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hr.1.1.2.2.1
  obtain ⟨gx, gy, hk, fx, fy⟩ := precision_fits o hx hy a b
  obtain ⟨⟨r0, r1⟩, h1, h2⟩ := h D r L e ς hX (bunch_rules hv)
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
theorem bunch_covered (o : Outline K 0) (p : Lens K m (R + R)) (a b : Fin R → Fin q) (hD : Bunched B d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ)
    {κ : Fin K → Fin R × Bool → ℝ} (κ0 : ∀ g v, 0 ≤ κ g v) {ε : ℝ} (e0 : 0 ≤ ε)
    (hp : ∀ g, positives (κ g) ≤ ε * positives (ν g)) (hn : ∀ g, ∑ z, κ g (z, false) ≤ ε * ∑ z, ν g (z, false)) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.rank a b) d X D → (o.rank a b).bunchRuling p.glass δ ρ B D r L e ς = true →
      (1 - r) * o.t false + r * o.t true ≤ (1:ℝ) →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) → 0 < ∑ z, mixOf ν w (z, false) →
        rankScore b (mixOf (fun g v => ν g v + κ g v) w) - rankScore a (mixOf (fun g v => ν g v + κ g v) w) ≤
          1 - (1 - ((1 - r) * o.t false + r * o.t true)) / (1 + ε) ^ 2 :=
  (bunch_rank o p a b hD δ0).trans (chance_mono hD.joint.1 fun _ h D r L e ς hX hv t1 _ w0 p0 n0 =>
    blend_missing a b hD.pop κ0 e0 t1 hp hn (h D r L e ς hX hv) w0 p0 n0)

end main

end BlendAudit
