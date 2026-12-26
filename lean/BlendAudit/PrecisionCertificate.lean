import BlendAudit.DrawsCheck
import BlendAudit.PrecisionForm

/-!
# Certificates for average precision and for the AUROC

The program of `DrawsCheck` with the pair functions of the two scores. The sample may come from draws with different laws,
that depend on each other up to a factor `C`, and the weights in the file may be off by a fixed share. The conclusion holds for every blend.
-/

open Finset

namespace BlendAudit

variable {K R q : ℕ}

/-! ### The AUROC as a pair function -/

/-- AUROC of the score `a` on a population of kinds; ties count one half. A larger value of `a` is a higher score. -/
noncomputable def rankScore (a : Fin R → Fin q) (μ : Fin R × Bool → ℝ) : ℝ :=
  (∑ z, ∑ z', μ (z, true) * μ (z', false) * (half (a z) (a z') : ℚ)) / (positives μ * ∑ z, μ (z, false))

/-- The pair function: `B` minus `A` against the bound `t`, for one positive and one negative. -/
def rankKernel (a b : Fin R → Fin q) (t : ℚ) (u v : Fin R × Bool) : ℚ :=
  if u.2 = true ∧ v.2 = false then (half (b u.1) (b v.1) - half (a u.1) (a v.1) - t) / 2
  else if u.2 = false ∧ v.2 = true then (half (b v.1) (b u.1) - half (a v.1) (a u.1) - t) / 2 else 0

lemma rank_form (a b : Fin R → Fin q) (t : ℚ) (μ : Fin R × Bool → ℝ) :
    kernelSum (fun u v => ((rankKernel a b t u v : ℚ) : ℝ)) μ μ =
      ∑ z, ∑ z', μ (z, true) * μ (z', false) * ((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) - t) := by
  have e : kernelSum (fun u v => ((rankKernel a b t u v : ℚ) : ℝ)) μ μ =
      ∑ z, ∑ z', μ (z, true) * μ (z', false) * (((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) - t) / 2) +
      ∑ z, ∑ z', μ (z, false) * μ (z', true) * (((half (b z') (b z) : ℚ) - (half (a z') (a z) : ℚ) - t) / 2) := by
    simp only [kernelSum, Fintype.sum_prod_type, Fintype.sum_bool, rankKernel]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    exact sum_congr rfl fun z' _ => by push_cast; simp
  have sw : ∑ z, ∑ z', μ (z, false) * μ (z', true) * (((half (b z') (b z) : ℚ) - (half (a z') (a z) : ℚ) - t : ℝ) / 2) =
      ∑ z, ∑ z', μ (z, true) * μ (z', false) * (((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) - t) / 2) := by
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
  rw [e, sw, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun z' _ => by ring

lemma rank_of_form {a b : Fin R → Fin q} {t : ℝ} {μ : Fin R × Bool → ℝ} (p0 : 0 < positives μ) (n0 : 0 < ∑ z, μ (z, false))
    (h : ∑ z, ∑ z', μ (z, true) * μ (z', false) * ((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) - t) ≤ 0) :
    rankScore b μ - rankScore a μ ≤ t := by
  rw [rankScore, rankScore, ← sub_div, div_le_iff₀ (mul_pos p0 n0), positives, sum_mul_sum, mul_sum]
  rw [← sub_nonpos]
  refine le_trans (le_of_eq ?_) h
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z' _ => by ring

/-! ### Kinds as numbers -/

/-- Kinds in a row: first the positives, then the negatives. -/
def kindOf (R : ℕ) : Fin (R + R) ≃ Fin R × Bool :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans ((Equiv.boolProdEquivSum _).symm.trans (Equiv.prodComm _ _)))

/-- The blend of the group populations. -/
def mixOf {V : Type*} (ν : Fin K → V → ℝ) (w : Fin K → ℝ) (v : V) : ℝ := ∑ g, w g * ν g v

lemma pairing_mix {V : Type*} [Fintype V] (k : V → V → ℝ) (ν : Fin K → V → ℝ) (w : Fin K → ℝ) :
    kernelSum k (mixOf ν w) (mixOf ν w) = ∑ g, ∑ h, w g * w h * kernelSum k (ν g) (ν h) := by
  have e : ∀ u v, mixOf ν w u * mixOf ν w v * k u v = ∑ g, ∑ h, w g * w h * (ν g u * ν h v * k u v) := fun u v => by
    rw [mixOf, mixOf, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun h _ => by ring
  simp only [kernelSum, e]
  calc _ = ∑ u, ∑ g, ∑ v, ∑ h, w g * w h * (ν g u * ν h v * k u v) := sum_congr rfl fun u _ => sum_comm
    _ = ∑ g, ∑ u, ∑ v, ∑ h, w g * w h * (ν g u * ν h v * k u v) := sum_comm
    _ = ∑ g, ∑ h, ∑ u, ∑ v, w g * w h * (ν g u * ν h v * k u v) := by
        refine sum_congr rfl fun g _ => ?_
        symm
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
    _ = _ := by simp only [mul_sum]

lemma pairing_code (E : Fin (R + R) ≃ Fin R × Bool) (k : Fin R × Bool → Fin R × Bool → ℝ) (μ ν : Fin R × Bool → ℝ) :
    kernelSum (fun u v => k (E u) (E v)) (fun u => μ (E u)) (fun v => ν (E v)) = kernelSum k μ ν := by
  simp only [kernelSum]
  rw [← E.sum_comp]
  exact sum_congr rfl fun u _ => by rw [← E.sum_comp]

lemma pairing_mono {V : Type*} [Fintype V] {k k' : V → V → ℝ} (h : ∀ u v, k u v ≤ k' u v) {μ : V → ℝ} (h0 : ∀ v, 0 ≤ μ v) :
    kernelSum k μ μ ≤ kernelSum k' μ μ :=
  sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h u v) (mul_nonneg (h0 u) (h0 v))

lemma ite_le_ite {E E' : Prop} [Decidable E] [Decidable E'] {x : ℝ} (hx : 0 ≤ x) (h : E → E') :
    (if E then x else 0) ≤ if E' then x else 0 := by
  by_cases h1 : E
  · simp [h1, h h1]
  · rw [ite_eq_right h1]; split_ifs <;> simp [hx]

/-! ### What the program must be given -/

/-- The tables lie above the pair functions of the AUROC. -/
def FitsRank {J : ℕ} (s : Setup K J (R + R)) (a b : Fin R → Fin q) (t : Bool → ℚ) : Prop :=
  ∀ e u v, rankKernel a b (t e) (kindOf R u) (kindOf R v) * s.q ≤ s.κ e u v

/-- The tables lie above the pair functions of average precision, and the linear functions above `f` minus the flagged share. -/
def FitsPrecision (s : Setup K (q + q) (R + R)) (x y : Slope q) (a b : Fin R → Fin q) (t : Bool → ℚ) : Prop :=
  (∀ i, 0 < x.c i ∧ 0 < x.f i) ∧ (∀ i, 0 < y.c i ∧ 0 < y.f i) ∧
  (∀ e u v, precKernel x y a b (t e) (kindOf R u) (kindOf R v) * s.q ≤ s.κ e u v) ∧
  (∀ i v, (x.f i - flagged a i (kindOf R v)) * s.u ≤ s.f (Fin.castAdd q i) v) ∧
  ∀ i v, (y.f i - flagged b i (kindOf R v)) * s.u ≤ s.f (Fin.natAdd q i) v

section cast
variable {n : ℕ}

lemma cast_flagged (a : Fin R → Fin n) (i : Fin n) (v : Fin R × Bool) : ((flagged a i v : ℚ) : ℝ) = flagged a i v := by
  simp only [flagged]; split_ifs <;> simp

lemma cast_hit (a : Fin R → Fin n) (i : Fin n) (v : Fin R × Bool) : ((hit a i v : ℚ) : ℝ) = hit a i v := by
  simp only [hit]; split_ifs <;> simp

lemma cast_found (a : Fin R → Fin n) (i : Fin n) (v : Fin R × Bool) : ((found a i v : ℚ) : ℝ) = found a i v := by
  simp only [found]; split_ifs <;> simp

lemma cast_piece (x : Slope n) (g : ℚ) (a : Fin R → Fin n) (u v : Fin R × Bool) :
    ((x.piece g a u v : ℚ) : ℝ) = x.piece (g:ℝ) a u v := by
  simp only [Slope.piece, Slope.line, Slope.dev]
  push_cast [cast_hit, cast_found, cast_flagged]
  rfl

lemma cast_prec (x y : Slope n) (a b : Fin R → Fin n) (t : ℚ) (u v : Fin R × Bool) :
    ((precKernel x y a b t u v : ℚ) : ℝ) = precKernel x y a b (t:ℝ) u v := by
  have e : ∀ o : Bool, (((if o then 1 else 0 : ℚ)) : ℝ) = if o then 1 else 0 := fun o => by cases o <;> simp
  simp only [precKernel]
  push_cast [cast_piece, e]
  rfl

end cast

/-! ### The certificates -/

section main
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {J : ℕ} {n : Fin K → Bool → ℕ} {d : Ω → Fin (R + R) → ℝ}
  {p : People n → Ω → ℝ} {S : Fin K → Bool → ℝ} {ν : Fin K → Fin R × Bool → ℝ} {C : ℝ} {δ : ℚ}

/-- **What is assumed about the survey.** Unit `i` is a household with law `p i`; `d x v` is the true total weight of its members of kind `v`.
In each group both halves of the sample represent the population `ν g`, up to unknown factors. No household has a total
weight above `top`. The sample has a law `Q` that gives no sample more than `C` times its probability under independent draws. -/
structure Survey (d : Ω → Fin (R + R) → ℝ) (p : People n → Ω → ℝ) (S : Fin K → Bool → ℝ) (ν : Fin K → Fin R × Bool → ℝ)
    (top : ℚ) (C : ℝ) (Q : (People n → Ω) → ℝ) : Prop where
  law : ∀ i, IsBlend (p i)
  weight : ∀ x v, 0 ≤ d x v
  shows : Shows d p S fun g v => ν g (kindOf R v)
  factor : ∀ g c, 0 < S g c
  pop : ∀ g v, 0 ≤ ν g v
  cap : ∀ x, heftOf d x ≤ top
  joint : IsBlend Q
  near : ∀ X, Q X ≤ C * ∏ i, p i (X i)

/-- The program accepts some file that agrees with the sample `X`, with weights that are off by the allowed share at most. -/
def Accepted (s : Setup K J (R + R)) (d : Ω → Fin (R + R) → ℝ) (X : People n → Ω) (r : ℚ) : Prop :=
  ∃ (y : People n → Pack (R + R)) (D : Fin K → Bool → Shelf (R + R)) (L : Fin K → Fin K → ℚ) (t : Fin K → ℚ),
    (∀ g c, Covers s.C (D g c) fun i => y ⟨g, c, i⟩) ∧
    (∀ i, Near (s.ρ : ℝ) (fun v => (stamp (y i) v : ℝ)) (d (X i))) ∧ s.accepts D r L t = true

open Classical in
/-- The common part: the program certifies the forms and the linear functions. -/
theorem survey_certificate {s : Setup K J (R + R)} {Q : (People n → Ω) → ℝ} (hS : Survey d p S ν s.top C Q)
    (hs : s.Sane) (hP : Keeps s.top s.B s.P s.G s.H δ) :
    1 - C * δ ≤ ∑ X, if (∀ r, Accepted s d X r → (0 ≤ r ∧ r ≤ 1) ∧
      (∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) →
        (1 - r) * kernelSum (s.k false) (mixOf (fun g v => ν g (kindOf R v)) w) (mixOf (fun g v => ν g (kindOf R v)) w) +
          r * kernelSum (s.k true) (mixOf (fun g v => ν g (kindOf R v)) w) (mixOf (fun g v => ν g (kindOf R v)) w) ≤ 0) ∧
      ∀ j g, ∑ v, ν g (kindOf R v) * s.h j v ≤ 0) then Q X else 0 := by
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hs.2.2.1
  have main := draws_certificate hS.law hS.weight hS.shows hS.factor (fun g v => hS.pop g _) hS.cap (k := s.k) (b := s.B)
    (fun e u v => by
      have := (Rat.cast_le (K := ℝ)).mpr (hs.2.2.2.2.1 e u v)
      push_cast at this
      rw [Setup.k, abs_div, abs_of_pos hq, div_le_iff₀ hq]; exact this)
    (fun e u v => by simp only [Setup.k]; rw [hs.2.2.2.1]) (f := s.h)
    (fun j v => by
      have : (|(s.f j v : ℤ)| : ℝ) ≤ s.u := by exact_mod_cast hs.2.2.2.2.2.1 j v
      rw [Setup.h, abs_div, abs_of_pos hu, div_le_one hu]; exact this) hP
  refine prob_tilted hS.law hS.joint.2 hS.near (main.trans (prob_mono hS.law ?_))
  rintro X hX r ⟨y, D, L, t, hL, hy, ha⟩
  have g := passes_sound hL hS.weight hy hS.cap hP (ledger_sound s ha)
  obtain ⟨h1, h2⟩ := hX r L t g
  refine ⟨g.1, fun w w0 => ?_, h2⟩
  rw [pairing_mix, pairing_mix]; exact h1 w w0

omit [Fintype Ω] [DecidableEq Ω] in
lemma mix_code (w : Fin K → ℝ) (u : Fin (R + R)) :
    mixOf (fun g v => ν g (kindOf R v)) w u = mixOf ν w (kindOf R u) := rfl

open Classical in
/-- **AUROC.** With probability at least `1 - C δ`, every accepted certificate is true on every blend. -/
theorem rank_certificate {s : Setup K J (R + R)} {Q : (People n → Ω) → ℝ} (hS : Survey d p S ν s.top C Q)
    (hs : s.Sane) (hP : Keeps s.top s.B s.P s.G s.H δ) {a b : Fin R → Fin q} {t : Bool → ℚ} (hk : FitsRank s a b t) :
    1 - C * δ ≤ ∑ X, if (∀ r, Accepted s d X r → ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
      0 < ∑ z, mixOf ν w (z, false) →
        rankScore b (mixOf ν w) - rankScore a (mixOf ν w) ≤ (1 - r) * t false + r * t true) then Q X else 0 := by
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  refine (survey_certificate hS hs hP).trans (sum_le_sum fun X _ => ite_le_ite (hS.joint.1 X) fun h r hr w w0 p0 n0 => ?_)
  obtain ⟨⟨r0, r1⟩, h1, -⟩ := h r hr
  have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - r := by have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
                                 linarith
  have μ0 : ∀ v, 0 ≤ mixOf ν w v := fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (hS.pop g v)
  have le : ∀ e, ∑ z, ∑ z', mixOf ν w (z, true) * mixOf ν w (z', false) *
      ((half (b z) (b z') : ℚ) - (half (a z) (a z') : ℚ) - t e) ≤
        kernelSum (s.k e) (mixOf (fun g v => ν g (kindOf R v)) w) (mixOf (fun g v => ν g (kindOf R v)) w) := fun e => by
    rw [← rank_form, ← pairing_code (kindOf R)]
    refine pairing_mono (fun u v => ?_) fun v => μ0 _
    have := (Rat.cast_le (K := ℝ)).mpr (hk e u v)
    push_cast at this
    rw [Setup.k, le_div_iff₀ hq]; exact this
  have b0 := mul_le_mul_of_nonneg_left (le false) r1'
  have b1 := mul_le_mul_of_nonneg_left (le true) r0'
  refine rank_of_form p0 n0 (le_trans (le_of_eq ?_) ((add_le_add b0 b1).trans (h1 w w0)))
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring

open Classical in
/-- **Average precision.** With probability at least `1 - C δ`, every accepted certificate is true on every blend. -/
theorem precision_certificate {s : Setup K (q + q) (R + R)} {Q : (People n → Ω) → ℝ} (hS : Survey d p S ν s.top C Q)
    (hs : s.Sane) (hP : Keeps s.top s.B s.P s.G s.H δ) {x y : Slope q} {a b : Fin R → Fin q} {t : Bool → ℚ}
    (hk : FitsPrecision s x y a b t) :
    1 - C * δ ≤ ∑ X, if (∀ r, Accepted s d X r → ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
        avgPrecision b (mixOf ν w) - avgPrecision a (mixOf ν w) ≤ (1 - r) * t false + r * t true) then Q X else 0 := by
  have hq : (0:ℝ) < s.q := by exact_mod_cast hs.2.1
  have hu : (0:ℝ) < s.u := by exact_mod_cast hs.2.2.1
  obtain ⟨gx, gy, hk, fx, fy⟩ := hk
  refine (survey_certificate hS hs hP).trans (sum_le_sum fun X _ => ite_le_ite (hS.joint.1 X) fun h r hr w w0 p0 => ?_)
  obtain ⟨⟨r0, r1⟩, h1, h2⟩ := h r hr
  have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - r := by have : (r:ℝ) ≤ 1 := by exact_mod_cast r1
                                 linarith
  have μ0 : ∀ v, 0 ≤ mixOf ν w v := fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (hS.pop g v)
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
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hS.pop g _)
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
  have le : ∀ e, kernelSum (precKernel x y a b (t e : ℝ)) (mixOf ν w) (mixOf ν w) ≤
      kernelSum (s.k e) (mixOf (fun g v => ν g (kindOf R v)) w) (mixOf (fun g v => ν g (kindOf R v)) w) := fun e => by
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

end main
end BlendAudit
