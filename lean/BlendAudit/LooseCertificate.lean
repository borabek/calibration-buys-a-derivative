import BlendAudit.LooseBound
import BlendAudit.DesignCertificate

/-!
# A certificate from samples in bunches

The check of the sample is the one of `DesignCertificate`. Only the error budget changes: with bunches of at most `D` units a bound with the number `l` fails
with probability at most `exp (-l / D)`. The program uses a fraction `ρ` with `ρ ^ D ≥ exp (-1)` and adds up `ρ ^ l`.
-/

open Finset

namespace BlendAudit

variable {K : ℕ} {I J V Ω : Type*} [Fintype I] [Fintype J] [Fintype V] [Fintype Ω]

/-- `ρ` is at least `exp (-1 / D)`. -/
def Rooted (ρ : ℚ) (D : ℕ) : Prop := 0 ≤ ρ ∧ (3678794412 / 10000000000 : ℚ) ≤ ρ ^ D

instance (ρ : ℚ) (D : ℕ) : Decidable (Rooted ρ D) := by unfold Rooted; infer_instance

lemma Rooted.above {ρ : ℚ} {D : ℕ} (h : Rooted ρ D) (hD : 0 < D) : Real.exp (-1 / D) ≤ (ρ:ℝ) := by
  have D0 : (0:ℝ) < D := by exact_mod_cast hD
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h2
  refine le_of_pow_le_pow_left₀ hD.ne' (by exact_mod_cast h.1) ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ D0.ne']
  exact (Real.exp_neg_one_lt_d9.le.trans (by norm_num)).trans h2

/-- The error probability that the plan spends. -/
def spent (ρ : ℚ) (P : Bool → Fin K → Fin K → Knob) (G : Bool → Fin K → Gate) (H : J → Fin K → Gate) (o : Mirror K I V) : ℚ :=
  ∑ e, ∑ g, ∑ h, (if g < h then ρ ^ (P e g h).l else 0) + ∑ e, ∑ g, ρ ^ (G e g).l + ∑ j, ∑ g, ρ ^ (H j g).l +
    2 * ∑ i, ∑ g, ρ ^ (o.U i g).l + ∑ e, ∑ g, ρ ^ (o.W e g).l

section theorems
variable {D : ℕ} {n : Fin K → Bool → ℕ} {d : Ω → V → ℝ} {Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ}
  {M : Fin K → Ω → ℝ} {top : ℚ}

/-- The law of the whole sample: the groups are independent. -/
lemma loose_whole (hQ : ∀ g, LooseLaw D (Q g) (M g)) : IsBlend (wholeLaw Q) := joined_blend fun g => (hQ g).law

lemma loose_rise (hD : 0 < D) (hQ : ∀ g, LooseLaw D (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top) {h : V → ℝ} {b : ℚ}
    (hh : ∀ v, |h v| ≤ b) (c : Gate) (hc : c.Good top b) (g : Fin K) :
    chance (wholeLaw Q) (fun X => rise d X h top c g ≤ ∑ v, crowdOf d (M g) v * h v) ≤ Real.exp (-(c.l : ℝ) / D) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast h1
  have := loose_single hD hQ g (k := fun x => -valueOn h d x) (σ := heftOf d) (b := b) (top := top) (θ := c.θ)
    (a := c.a) hθ (by exact_mod_cast h2) (fun x => sum_nonneg fun v _ => d0 x v) ht (by exact_mod_cast h3)
    (fun x => by rw [abs_neg]; exact valueOn_abs hh d0 x) (by exact_mod_cast h4) c.l
  refine (chance_mono (loose_whole hQ).1 fun X hX => ?_).trans this
  simp only [mul_neg, sum_neg_distrib, neg_sq, crowd_linear]
  rw [rise] at hX
  have l2 : (c.l + curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 * ∑ i, valueOn h d (X (seat n g .whole i)) ^ 2) / c.θ ≤
    ∑ v, crowdOf d (M g) v * h v - ∑ i, valueOn h d (X (seat n g .whole i)) := by linarith
  rw [div_le_iff₀ hθ] at l2
  change _ ≤ -((c.θ:ℝ) * ∑ i, valueOn h d (X (seat n g .whole i))) -
    curb ((c.a:ℝ) * top) * (c.θ:ℝ) ^ 2 * ∑ i, valueOn h d (X (seat n g .whole i)) ^ 2
  linarith

lemma loose_lift (hD : 0 < D) (hQ : ∀ g, LooseLaw D (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top) {k : V → V → ℝ} {b : ℚ}
    (hk : ∀ u v, |k u v| ≤ b) (c : Gate) (hc : c.Good top b) (g : Fin K) (hq : ¬ Serene d (M g) k c.m) :
    chance (wholeLaw Q) (fun X => Lifts d X k top c g) ≤ Real.exp (-(c.l : ℝ) / D) := by
  rw [Serene] at hq
  push Not at hq
  obtain ⟨v, hv⟩ := hq
  have go : ∀ ε : ℝ, |ε| = 1 → (c.m:ℝ) < ∑ u, crowdOf d (M g) u * (ε * k u v) →
      chance (wholeLaw Q) (fun X => Lifts d X k top c g) ≤ Real.exp (-(c.l : ℝ) / D) := fun ε hε hlt => by
    refine (chance_mono (loose_whole hQ).1 fun X hX => ?_).trans (loose_rise hD hQ d0 ht (h := fun u => ε * k u v) (b := b)
      (fun u => by rw [abs_mul, hε, one_mul]; exact hk u v) c hc g)
    refine le_trans ?_ hlt.le
    have ε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
    have s0 : ∀ x, valueOn (fun u => ε * k u v) d x = ε * facing k d v x := fun x => by
      rw [valueOn, facing, mul_sum]; exact sum_congr rfl fun u _ => by ring
    have s1 : ∀ x, (ε * facing k d v x) ^ 2 = facing k d v x ^ 2 := fun x => by rw [mul_pow, ε2, one_mul]
    simp only [rise, s0, s1]
    rw [← mul_sum]
    refine le_trans (add_le_add_left ?_ _) (hX v)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hε, one_mul]
  have pull : ∀ ε : ℝ, ∑ u, crowdOf d (M g) u * (ε * k u v) = ε * ∑ u, crowdOf d (M g) u * k u v := fun ε => by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  rcases lt_abs.mp hv with h | h
  · exact go 1 (by simp) (by rw [pull, one_mul]; exact h)
  · exact go (-1) (by simp) (by rw [pull, neg_one_mul]; exact h)

lemma loose_meet [DecidableEq Ω] (hD : 0 < D) (hQ : ∀ g, LooseLaw D (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v) (ht : ∀ x, heftOf d x ≤ top)
    {k : V → V → ℝ} {b : ℝ} (hk : ∀ u v, |k u v| ≤ b) (m : ℚ) (c : Knob) (g h : Fin K) (hgh : g < h) (hm : 0 ≤ m)
    (hT : Fitted m top 1 1 c.θ c.ζ c.a₁ c.a₂ c.κ c.s c.Λ) (hq : Serene d (M g) k m) :
    chance (wholeLaw Q) (fun X => Stays d X k b m c g h ∧ ceil d X k c g h ≤
      kernelSum k (crowdOf d (M g)) (crowdOf d (M h))) ≤ Real.exp (-(c.l : ℝ) / D) := by
  have hθ : (0:ℝ) < c.θ := by exact_mod_cast hT.θ_pos
  have hT' := hT.cast
  push_cast at hT'
  have eA : sideA g h = .whole := by simp [sideA, hgh.ne]
  have eB : sideB g h = .whole := by simp [sideB, hgh.ne]
  have := loose_tail hD hQ (t := g) (t' := h) hgh.ne' (k := fun x y => -meeting k d x y) (σ := heftOf d) (b := b) (m := m)
    (top := top) (by exact_mod_cast hm) (fun x => sum_nonneg fun v _ => d0 x v) ht
    (fun x y => by rw [abs_neg]; exact meeting_abs hk d0 _ _)
    (fun y => by
      simp only [mul_neg, sum_neg_distrib, abs_neg]
      have e : ∑ x, M g x * meeting k d x y = valueOn (fun v => ∑ u, crowdOf d (M g) u * k u v) d y := by
        simp only [valueOn, ← crowd_linear d (M g), mul_sum, meeting]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by
          simp only [facing, mul_sum]; exact sum_congr rfl fun u _ => by ring
      rw [e]; exact valueOn_abs hq d0 y)
    hT' (η := lure d c) (fun x => rfl) c.l
  refine (chance_mono (loose_whole hQ).1 fun X hX => ?_).trans this
  obtain ⟨h1, h2⟩ := hX
  refine ⟨?_, ?_⟩
  · unfold Stays at h1
    generalize sideA g h = p at h1 eA
    generalize sideB g h = p' at h1 eB
    subst eA; subst eB
    exact h1
  · unfold ceil at h2
    generalize sideA g h = p at h2 eA
    generalize sideB g h = p' at h2 eB
    subst eA; subst eB
    rw [div_le_iff₀ hθ] at h2
    simp only [mul_neg, sum_neg_distrib, crowd_meeting]
    change _ ≤ drawGauge (c.θ:ℝ) (fun x => push 1 c.θ c.ζ c.a₁ (heftOf d x)) (lure d c) (fun x y => -meeting k d x y)
      (fun i => X (seat n g .whole i)) (fun j => X (seat n h .whole j))
    linarith

/-- **A certificate from samples in bunches.** With probability at least `1 - ε`, whenever the check of the sample is passed, the form
is not positive on any blend, and the linear functions are not positive in any group. -/
theorem loose_certificate [DecidableEq Ω] (hD : 0 < D) (hQ : ∀ g, LooseLaw D (Q g) (M g)) (d0 : ∀ x v, 0 ≤ d x v)
    (ht : ∀ x, heftOf d x ≤ top) {k : Bool → V → V → ℝ} {b : Bool → ℚ}
    (hk : ∀ e u v, |k e u v| ≤ b e) (sym : ∀ e u v, k e u v = k e v u) {f : J → V → ℝ} (hf : ∀ j v, |f j v| ≤ 1)
    {P : Bool → Fin K → Fin K → Knob} {G : Bool → Fin K → Gate} {H : J → Fin K → Gate} {o : Mirror K I V} (ho : o.Above k)
    {δ ρ ε : ℚ} (hP : Suited top b P G H o δ) (hρ : Rooted ρ D) (hε : spent ρ P G H o ≤ ε) :
    1 - (ε : ℝ) ≤ chance (wholeLaw Q) fun X => ∀ c : Tally K I, Admits d X k b f top P G H o c →
      (∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) →
        (1 - c.r) * ∑ g, ∑ h, w g * w h * kernelSum (k false) (crowdOf d (M g)) (crowdOf d (M h)) +
          c.r * ∑ g, ∑ h, w g * w h * kernelSum (k true) (crowdOf d (M g)) (crowdOf d (M h)) ≤ 0) ∧
      ∀ j g, ∑ v, crowdOf d (M g) v * f j v ≤ 0 := by
  classical
  obtain ⟨hT, hG, hH, hU, hW, -⟩ := hP
  have hδ := hε
  rw [spent] at hδ
  obtain ⟨o1, o2, o3⟩ := ho
  have hB := loose_whole hQ
  set ν : Fin K → V → ℝ := fun g => crowdOf d (M g) with hν
  have ν0 : ∀ g v, 0 ≤ ν g v := fun g v => sum_nonneg fun x _ => mul_nonneg ((hQ g).pos x) (d0 x v)
  have F1 : ∀ i v, |((o.F i v : ℚ) : ℝ)| ≤ ((1:ℚ) : ℝ) := fun i v => by rw [Rat.cast_one]; exact o1 i v
  have F2 : ∀ i v, |-((o.F i v : ℚ) : ℝ)| ≤ ((1:ℚ) : ℝ) := fun i v => by rw [abs_neg]; exact F1 i v
  have f1 : ∀ j v, |f j v| ≤ ((1:ℚ) : ℝ) := fun j v => by rw [Rat.cast_one]; exact hf j v
  let Bad₁ : Bool × Fin K × Fin K → (People n → Ω) → Prop := fun j X => j.2.1 < j.2.2 ∧
    Serene d (M j.2.1) (k j.1) (G j.1 j.2.1).m ∧
    Stays d X (k j.1) (b j.1) (G j.1 j.2.1).m (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ∧
    ceil d X (k j.1) (P j.1 j.2.1 j.2.2) j.2.1 j.2.2 ≤ kernelSum (k j.1) (ν j.2.1) (ν j.2.2)
  let Bad₂ : Bool × Fin K → (People n → Ω) → Prop := fun j X =>
    ¬ Serene d (M j.2) (k j.1) (G j.1 j.2).m ∧ Lifts d X (k j.1) top (G j.1 j.2) j.2
  let Bad₃ : J × Fin K → (People n → Ω) → Prop := fun j X => rise d X (f j.1) top (H j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * f j.1 v
  let Bad₄ : I × Fin K → (People n → Ω) → Prop := fun j X =>
    rise d X (fun v => o.F j.1 v) top (o.U j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * o.F j.1 v
  let Bad₅ : I × Fin K → (People n → Ω) → Prop := fun j X =>
    rise d X (fun v => -o.F j.1 v) top (o.U j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * -o.F j.1 v
  let Bad₆ : Bool × Fin K → (People n → Ω) → Prop := fun j X =>
    rise d X (fun v => o.T j.1 j.2 v) top (o.W j.1 j.2) j.2 ≤ ∑ v, ν j.2 v * o.T j.1 j.2 v
  have e1 : ∀ l : ℕ, Real.exp (-(l:ℝ) / D) ≤ (ρ:ℝ) ^ l := fun l => by
    have : Real.exp (-(l:ℝ) / D) = Real.exp (-1 / D) ^ l := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (hρ.above hD) l
  have ρ0 : (0:ℝ) ≤ ρ := by exact_mod_cast hρ.1
  have one : ∀ j, chance (wholeLaw Q) (Bad₁ j) ≤
      if j.2.1 < j.2.2 then (ρ:ℝ) ^ (P j.1 j.2.1 j.2.2).l else 0 := by
    rintro ⟨e, g, h⟩
    by_cases hgh : g < h
    · rw [ite_eq_left hgh]
      by_cases hq : Serene d (M g) (k e) (G e g).m
      · exact (chance_mono hB.1 fun X hX => hX.2.2).trans
          ((loose_meet hD hQ d0 ht (hk e) _ (P e g h) g h hgh (hG e g).1 (hT e g h hgh) hq).trans (e1 _))
      · rw [chance_none fun X hX => hq hX.2.1]; positivity
    · rw [ite_eq_right hgh, chance_none fun X hX => hgh hX.1]
  have two : ∀ j, chance (wholeLaw Q) (Bad₂ j) ≤ (ρ:ℝ) ^ (G j.1 j.2).l := by
    rintro ⟨e, g⟩
    by_cases hq : Serene d (M g) (k e) (G e g).m
    · rw [chance_none fun X hX => hX.1 hq]; positivity
    · exact (chance_mono hB.1 fun X hX => hX.2).trans ((loose_lift hD hQ d0 ht (hk e) (G e g) (hG e g).2 g hq).trans (e1 _))
  have three : ∀ j, chance (wholeLaw Q) (Bad₃ j) ≤ (ρ:ℝ) ^ (H j.1 j.2).l := fun j =>
    (loose_rise hD hQ d0 ht (f1 j.1) _ (hH j.1 j.2) j.2).trans (e1 _)
  have four : ∀ j, chance (wholeLaw Q) (Bad₄ j) ≤ (ρ:ℝ) ^ (o.U j.1 j.2).l := fun j =>
    (loose_rise hD hQ d0 ht (F1 j.1) _ (hU j.1 j.2) j.2).trans (e1 _)
  have five : ∀ j, chance (wholeLaw Q) (Bad₅ j) ≤ (ρ:ℝ) ^ (o.U j.1 j.2).l := fun j =>
    (loose_rise hD hQ d0 ht (F2 j.1) _ (hU j.1 j.2) j.2).trans (e1 _)
  have six : ∀ j, chance (wholeLaw Q) (Bad₆ j) ≤ (ρ:ℝ) ^ (o.W j.1 j.2).l := fun j =>
    (loose_rise hD hQ d0 ht (fun v => (o2 j.1 j.2 v).2) _ (hW j.1 j.2) j.2).trans (e1 _)
  let Bad : (People n → Ω) → Prop := fun X =>
    ((((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ∨ (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X) ∨ ∃ j, Bad₆ j X
  have total : chance (wholeLaw Q) Bad ≤ ε := by
    have u1 := (chance_exists hB.1 Bad₁).trans (sum_le_sum fun j _ => one j)
    have u2 := (chance_exists hB.1 Bad₂).trans (sum_le_sum fun j _ => two j)
    have u3 := (chance_exists hB.1 Bad₃).trans (sum_le_sum fun j _ => three j)
    have u4 := (chance_exists hB.1 Bad₄).trans (sum_le_sum fun j _ => four j)
    have u5 := (chance_exists hB.1 Bad₅).trans (sum_le_sum fun j _ => five j)
    have u6 := (chance_exists hB.1 Bad₆).trans (sum_le_sum fun j _ => six j)
    have v1 := chance_or hB.1 (fun X => ∃ j, Bad₁ j X) fun X => ∃ j, Bad₂ j X
    have v2 := chance_or hB.1 (fun X => (∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) fun X => ∃ j, Bad₃ j X
    have v3 := chance_or hB.1 (fun X => ∃ j, Bad₄ j X) fun X => ∃ j, Bad₅ j X
    have v4 := chance_or hB.1 (fun X => ((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X)
      fun X => (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X
    have v5 := chance_or hB.1 (fun X => (((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ∨
      (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X) fun X => ∃ j, Bad₆ j X
    have hδ' := (Rat.cast_le (K := ℝ)).mpr hδ
    simp only [Fintype.sum_prod_type] at u1 u2 u3 u4 u5 u6
    push_cast [apply_ite (Rat.cast (K := ℝ))] at hδ'
    change chance (wholeLaw Q) (fun X => (((((∃ j, Bad₁ j X) ∨ ∃ j, Bad₂ j X) ∨ ∃ j, Bad₃ j X) ∨
      (∃ j, Bad₄ j X) ∨ ∃ j, Bad₅ j X) ∨ ∃ j, Bad₆ j X)) ≤ ε
    linarith
  have good := chance_not hB.2 Bad
  refine le_trans (by rw [good]; linarith) (chance_mono hB.1 (E := fun X => ¬ Bad X) fun X hX c hC => ?_)
  obtain ⟨⟨r0, r1⟩, hd, hς, ho, hl, hs, hA, hhi, hlo, hoff, hdiag⟩ := hC
  simp only [Bad, not_or] at hX
  obtain ⟨⟨⟨⟨no1, no2⟩, no3⟩, no4, no5⟩, no6⟩ := hX
  refine ⟨fun w w0 => ?_, fun j g => ?_⟩
  swap
  · rcases hl j g with h | h
    · exact sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (ν0 g v) (h v)
    · by_contra hh
      refine no3 ⟨(j, g), le_trans ?_ (not_le.mp hh).le⟩
      exact h
  have calm : ∀ e g, Serene d (M g) (k e) (G e g).m := fun e g => by
    by_contra h; exact no2 ⟨(e, g), h, ho e g⟩
  have r0' : (0:ℝ) ≤ c.r := by exact_mod_cast r0
  have r1' : (0:ℝ) ≤ 1 - c.r := by
    have : (c.r:ℝ) ≤ 1 := by exact_mod_cast r1
    linarith
  let D' : Fin K → Fin K → ℝ := fun g h => ∑ i, (c.D i : ℝ) * c.L g i * c.L h i
  let E : Fin K → Fin K → ℝ := fun g h => (1 - c.r) * kernelSum (k false) (ν g) (ν h) + c.r * kernelSum (k true) (ν g) (ν h)
  have pair_sym : ∀ e g h, kernelSum (k e) (ν g) (ν h) = kernelSum (k e) (ν h) (ν g) := fun e g h => by
    rw [kernelSum, kernelSum, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [sym e v u]; ring
  have off : ∀ g h, g < h → E g h ≤ -D' g h := fun g h hgh => by
    have base : ∀ e, kernelSum (k e) (ν g) (ν h) ≤ ceil d X (k e) (P e g h) g h := fun e => by
      by_contra h'
      exact no1 ⟨(e, g, h), hgh, calm e g, hs e g h hgh, (not_le.mp h').le⟩
    have b0 := mul_le_mul_of_nonneg_left (base false) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true) r0'
    have := hoff g h hgh
    simp only [E, D']; linarith
  have diag : ∀ g, E g g ≤ -D' g g := fun g => by
    have base : ∀ e, kernelSum (k e) (ν g) (ν g) ≤ c.peak o e g := fun e => by
      refine (mirror_form o e (o3 e) (ν0 g)).trans (peak_le o c e g (hς g) ?_ (fun i => ?_) fun i => ?_)
      · have : ¬ Bad₆ (e, g) X := fun h => no6 ⟨_, h⟩
        have up : ∑ v, ν g v * (o.tilt e g v : ℝ) ≤ ∑ v, ν g v * (o.T e g v : ℝ) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (o2 e g v).1 (ν0 g v)
        refine le_trans (le_of_eq ?_) (up.trans ((not_le.mp this).le.trans (hA e g)))
        simp only [Mirror.tilt]
        push_cast
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
      · have : ¬ Bad₄ (i, g) X := fun h => no4 ⟨_, h⟩
        exact (not_le.mp this).le.trans (hhi i g)
      · have : ¬ Bad₅ (i, g) X := fun h => no5 ⟨_, h⟩
        refine le_trans (le_of_eq ?_) ((not_le.mp this).le.trans (hlo i g))
        simp only [mul_neg, sum_neg_distrib]
    have b0 := mul_le_mul_of_nonneg_left (base false) r1'
    have b1 := mul_le_mul_of_nonneg_left (base true) r0'
    have := (Rat.cast_le (K := ℝ)).mpr (hdiag g)
    push_cast at this
    simp only [E, D']; linarith
  have all : ∀ g h, E g h ≤ -D' g h := fun g h => by
    rcases lt_trichotomy g h with hgh | hgh | hgh
    · exact off g h hgh
    · subst hgh; exact diag g
    · refine (le_of_eq ?_).trans ((off h g hgh).trans (le_of_eq ?_))
      · simp only [E]; rw [pair_sym false g h, pair_sym true g h]
      · exact congrArg Neg.neg (sum_congr rfl fun i _ => by ring)
  have gram := gram_nonneg (L := c.L) hd w
  have e2 : (1 - (c.r:ℝ)) * ∑ g, ∑ h, w g * w h * kernelSum (k false) (ν g) (ν h) +
      c.r * ∑ g, ∑ h, w g * w h * kernelSum (k true) (ν g) (ν h) = ∑ g, ∑ h, w g * w h * E g h := by
    simp only [mul_sum, ← sum_add_distrib, E]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  rw [e2]
  refine (sum_le_sum fun g _ => sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (all g h) (mul_nonneg (w0 g) (w0 h))).trans ?_
  simp only [mul_neg, sum_neg_distrib]
  exact neg_nonpos.mpr gram

end theorems
end BlendAudit
