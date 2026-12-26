import BlendAudit.DesignRun

/-!
# Missing people and average precision

New people add at most the share `ε` to the positives, and negatives of mass at most `η` times the positives, in every group. A bound `t` for the
difference in average precision becomes `t + 2 ε + spill ε + spill η` with `spill x = x log (1 + 1 / x)`.
-/

open Finset

namespace BlendAudit

variable {K J R n q m : ℕ}

/-- The most that a mass `x` in front of a list of mass one can cost. -/
noncomputable def spill (x : ℝ) : ℝ := x * Real.log (1 + 1 / x)

/-- A sum over the values against a logarithm. -/
lemma sum_log {P : Fin n → ℝ} (h0 : ∀ s, 0 ≤ P s) {a : ℝ} (a0 : 0 < a) :
    ∑ s, P s / (cum P (s + 1) + a) ≤ Real.log ((∑ s, P s + a) / a) := by
  have step : ∀ s : Fin n, P s / (cum P (s + 1) + a) ≤ Real.log (cum P (s.val + 1) + a) - Real.log (cum P s.val + a) := fun s => by
    have y0 : 0 < cum P s.val + a := by linarith [cum_nonneg h0 s.val]
    have x0 : 0 < cum P (s.val + 1) + a := by linarith [cum_nonneg h0 (s.val + 1)]
    have := Real.one_sub_inv_le_log_of_pos (div_pos x0 y0)
    rw [Real.log_div x0.ne' y0.ne', inv_div] at this
    refine le_trans (le_of_eq ?_) this
    have e := cum_succ (b := P) s
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq x0.ne']
    linarith
  refine (sum_le_sum fun s _ => step s).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => Real.log (cum P (k + 1) + a) - Real.log (cum P k + a)) n,
    sum_range_sub fun k => Real.log (cum P k + a), cum_zero, cum_top, zero_add, ← Real.log_div]
  · have := sum_nonneg fun s (_ : s ∈ univ) => h0 s
    positivity
  · exact a0.ne'

lemma sum_spill {P : Fin n → ℝ} (h0 : ∀ s, 0 ≤ P s) (p0 : 0 < ∑ s, P s) {x : ℝ} (x0 : 0 < x) :
    ∑ s, P s * (x * ∑ s, P s) / (cum P (s + 1) + x * ∑ s, P s) ≤ (∑ s, P s) * spill x := by
  set p := ∑ s, P s
  have := mul_le_mul_of_nonneg_left (sum_log h0 (mul_pos x0 p0)) (mul_pos x0 p0).le
  rw [mul_sum] at this
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => by ring)) (this.trans (le_of_eq ?_))
  have e : (p + x * p) / (x * p) = 1 + 1 / x := by field_simp; ring
  rw [spill, e]; ring

lemma ratio_more {U V A B a : ℝ} (U0 : 0 < U) (V0 : 0 ≤ V) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h : A ≤ a) :
    (U + A) / (U + A + (V + B)) ≤ U / (U + V) + a / (U + a) := by
  have a0 := A0.trans h
  have h1 : (U + A) / (U + A + (V + B)) ≤ (U + a) / (U + a + V) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) V0, mul_nonneg (add_nonneg U0.le a0) B0]
  refine h1.trans ?_
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg a0 V0, mul_nonneg (mul_nonneg a0 V0) U0.le, mul_nonneg (mul_nonneg a0 V0) a0, mul_nonneg (mul_nonneg a0 V0) V0,
    mul_nonneg a0 U0.le, mul_nonneg (mul_nonneg a0 U0.le) U0.le, mul_nonneg (mul_nonneg a0 U0.le) a0, mul_pos U0 U0]

lemma ratio_less {U V A B c : ℝ} (U0 : 0 < U) (V0 : 0 ≤ V) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h : B ≤ c) :
    U / (U + V) - c / (U + c) ≤ (U + A) / (U + A + (V + B)) := by
  have c0 := B0.trans h
  have h1 : U / (U + V + c) ≤ (U + A) / (U + A + (V + B)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg U0.le (sub_nonneg.mpr h), mul_nonneg A0 V0, mul_nonneg A0 c0]
  refine le_trans ?_ h1
  rw [sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg c0 V0, mul_nonneg (mul_nonneg c0 V0) U0.le, mul_nonneg (mul_nonneg c0 V0) c0, mul_nonneg (mul_nonneg c0 V0) V0,
    mul_nonneg c0 U0.le, mul_nonneg (mul_nonneg c0 U0.le) U0.le, mul_nonneg (mul_nonneg c0 U0.le) c0, mul_pos U0 U0]

section tied
variable {P N A B : Fin n → ℝ} {ε η : ℝ}

lemma cum_le_sum {P : Fin n → ℝ} (h0 : ∀ s, 0 ≤ P s) (k : ℕ) : cum P k ≤ ∑ s, P s := by
  rw [cum]; exact sum_le_sum fun s _ => by split_ifs <;> simp [h0]

lemma single_le_cum {P : Fin n → ℝ} (h0 : ∀ s, 0 ≤ P s) (s : Fin n) : P s ≤ cum P (s + 1) := by
  have := cum_succ (b := P) s; linarith [cum_nonneg h0 s.val]

lemma endPrec_le_one (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (s : Fin n) : endPrec P N s ≤ 1 := by
  rw [endPrec]
  exact div_le_one_of_le₀ (by linarith [cum_nonneg hN (s.val + 1)]) (by linarith [cum_nonneg hN (s.val + 1), cum_nonneg hP (s.val + 1)])

/-- The sum with new people is at most the old one plus the new positives and the spill. -/
lemma tied_more (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s) (p0 : 0 < ∑ s, P s) (e0 : 0 < ε)
    (h : ∑ s, A s ≤ ε * ∑ s, P s) :
    tiedNum (fun s => P s + A s) (fun s => N s + B s) ≤ tiedNum P N + (∑ s, P s) * (ε + spill ε) := by
  have one : ∀ s, (P s + A s) * endPrec (fun s => P s + A s) (fun s => N s + B s) s ≤
      P s * endPrec P N s + P s * (ε * ∑ s, P s) / (cum P (s + 1) + ε * ∑ s, P s) + A s := fun s => by
    have h1 := endPrec_le_one (P := fun s => P s + A s) (N := fun s => N s + B s) (fun s => add_nonneg (hP s) (hA s))
      (fun s => add_nonneg (hN s) (hB s)) s
    have h2 := mul_le_mul_of_nonneg_left h1 (hA s)
    rw [add_mul]
    refine add_le_add ?_ (h2.trans (mul_one _).le)
    rcases (hP s).eq_or_lt with z | pos
    · simp [← z]
    rw [mul_div_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    rw [endPrec, endPrec, cum_add P A, cum_add N B]
    exact ratio_more (pos.trans_le (single_le_cum hP s)) (cum_nonneg hN _) (cum_nonneg hA _) (cum_nonneg hB _) ((cum_le_sum hA _).trans h)
  refine (sum_le_sum fun s _ => one s).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have := sum_spill hP p0 e0
  rw [tiedNum]; linarith

/-- The sum with new people is at least the old one minus the spill of the new negatives. -/
lemma tied_less (hP : ∀ s, 0 ≤ P s) (hN : ∀ s, 0 ≤ N s) (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s) (p0 : 0 < ∑ s, P s) (e0 : 0 < η)
    (h : ∑ s, B s ≤ η * ∑ s, P s) :
    tiedNum P N - (∑ s, P s) * spill η ≤ tiedNum (fun s => P s + A s) (fun s => N s + B s) := by
  have one : ∀ s, P s * endPrec P N s - P s * (η * ∑ s, P s) / (cum P (s + 1) + η * ∑ s, P s) ≤
      (P s + A s) * endPrec (fun s => P s + A s) (fun s => N s + B s) s := fun s => by
    have pos' : 0 ≤ endPrec (fun s => P s + A s) (fun s => N s + B s) s := by
      rw [endPrec]
      have h1 := cum_nonneg (b := fun s => P s + A s) (fun s => add_nonneg (hP s) (hA s)) (s.val + 1)
      have h2 := cum_nonneg (b := fun s => N s + B s) (fun s => add_nonneg (hN s) (hB s)) (s.val + 1)
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hA s)) pos')
    rcases (hP s).eq_or_lt with z | pos
    · simp [← z]
    rw [mul_div_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    rw [endPrec, endPrec, cum_add P A, cum_add N B]
    exact ratio_less (pos.trans_le (single_le_cum hP s)) (cum_nonneg hN _) (cum_nonneg hA _) (cum_nonneg hB _) ((cum_le_sum hB _).trans h)
  refine le_trans ?_ (sum_le_sum fun s _ => one s)
  rw [sum_sub_distrib]
  have := sum_spill hP p0 e0
  rw [tiedNum]; linarith

end tied

lemma atValue_add (a : Fin R → Fin n) (μ κ : Fin R × Bool → ℝ) (o : Bool) :
    atValue a (fun v => μ v + κ v) o = fun s => atValue a μ o s + atValue a κ o s := by
  funext s; simp only [atValue, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp

lemma sum_atValue (a : Fin R → Fin n) (μ : Fin R × Bool → ℝ) (o : Bool) : ∑ s, atValue a μ o s = ∑ z, μ (z, o) := by
  simp only [atValue]; rw [sum_comm]; exact sum_congr rfl fun z _ => by simp

/-- **Average precision with missing people**, one population. -/
theorem precision_missing (a b : Fin R → Fin n) {μ κ : Fin R × Bool → ℝ} (h0 : ∀ v, 0 ≤ μ v) (k0 : ∀ v, 0 ≤ κ v)
    (p0 : 0 < positives μ) {ε η : ℝ} (e0 : 0 < ε) (n0 : 0 < η) (hp : positives κ ≤ ε * positives μ)
    (hn : ∑ z, κ (z, false) ≤ η * positives μ) :
    avgPrecision b (fun v => μ v + κ v) - avgPrecision a (fun v => μ v + κ v) ≤
      avgPrecision b μ - avgPrecision a μ + 2 * ε + spill ε + spill η := by
  have at0 : ∀ (c : Fin R → Fin n) {ρ : Fin R × Bool → ℝ}, (∀ v, 0 ≤ ρ v) → ∀ o s, 0 ≤ atValue c ρ o s := fun c ρ h o s =>
    sum_nonneg fun z _ => by split_ifs <;> simp [h]
  have tot : ∀ c : Fin R → Fin n, ∑ s, atValue c μ true s = positives μ := fun c => sum_atValue c μ true
  have ep : positives (fun v => μ v + κ v) = positives μ + positives κ := by simp only [positives, ← sum_add_distrib]
  have q0 : 0 ≤ positives κ := sum_nonneg fun z _ => k0 _
  have up := tied_more (at0 b h0 true) (at0 b h0 false) (at0 b k0 true) (at0 b k0 false) (by rw [tot]; exact p0) e0
    (by rw [tot, sum_atValue]; exact hp)
  have lo := tied_less (at0 a h0 true) (at0 a h0 false) (at0 a k0 true) (at0 a k0 false) (by rw [tot]; exact p0) n0
    (by rw [tot, sum_atValue]; exact hn)
  rw [tot] at up lo
  simp only [avgPrecision, atValue_add, ep]
  set p := positives μ
  set p' := p + positives κ
  have p1 : 0 < p' := by positivity
  have pp : p ≤ p' := le_add_of_nonneg_right q0
  have T0 : ∀ (c : Fin R → Fin n) {ρ ρ' : Fin n → ℝ}, (∀ s, 0 ≤ ρ s) → (∀ s, 0 ≤ ρ' s) → 0 ≤ tiedNum ρ ρ' := fun _ ρ ρ' h h' =>
    sum_nonneg fun s _ => mul_nonneg (h s) (by
      rw [endPrec]; have := cum_nonneg h (s.val + 1); have := cum_nonneg h' (s.val + 1); positivity)
  have b0 := T0 b (fun s => add_nonneg (at0 b h0 true s) (at0 b k0 true s)) fun s => add_nonneg (at0 b h0 false s) (at0 b k0 false s)
  have a0 := T0 a (fun s => add_nonneg (at0 a h0 true s) (at0 a k0 true s)) fun s => add_nonneg (at0 a h0 false s) (at0 a k0 false s)
  have a1 : tiedNum (atValue a μ true) (atValue a μ false) ≤ p := by
    rw [← tot a]; exact sum_le_sum fun s _ => mul_le_of_le_one_right (at0 a h0 true s) (endPrec_le_one (at0 a h0 true) (at0 a h0 false) s)
  set Tb := tiedNum (atValue b μ true) (atValue b μ false)
  set Ta := tiedNum (atValue a μ true) (atValue a μ false)
  set Tb' := tiedNum (fun s => atValue b μ true s + atValue b κ true s) fun s => atValue b μ false s + atValue b κ false s
  set Ta' := tiedNum (fun s => atValue a μ true s + atValue a κ true s) fun s => atValue a μ false s + atValue a κ false s
  have u1 : Tb' / p' ≤ Tb / p + (ε + spill ε) := by
    refine (div_le_div_of_nonneg_left b0 p0 pp).trans ?_
    rw [div_le_iff₀ p0, add_mul, div_mul_cancel₀ _ p0.ne']; linarith
  have l1 : Ta / p - spill η - ε ≤ Ta' / p' := by
    rw [le_div_iff₀ p1]
    have s1 : (Ta / p) * p = Ta := div_mul_cancel₀ _ p0.ne'
    have r1 : Ta / p ≤ 1 := (div_le_one p0).mpr a1
    rcases le_total (Ta / p - spill η - ε) 0 with neg | pos
    · exact (mul_nonpos_of_nonpos_of_nonneg neg p1.le).trans a0
    · have x1 : Ta / p - spill η - ε ≤ 1 := by
        have : 0 ≤ spill η := mul_nonneg n0.le (Real.log_nonneg (by have : 0 < 1 / η := by positivity
                                                                    linarith))
        linarith
      have k1 : (Ta / p - spill η - ε) * positives κ ≤ ε * p := (mul_le_of_le_one_left q0 x1).trans hp
      have : (Ta / p - spill η - ε) * p' = Ta - p * spill η - ε * p + (Ta / p - spill η - ε) * positives κ := by
        simp only [p']; rw [mul_add, sub_mul, sub_mul, s1]; ring
      rw [this]; linarith
  linarith

/-- **Every blend.** The shares are bounded in every group. -/
theorem blend_missing_precision (a b : Fin R → Fin n) {ν κ : Fin K → Fin R × Bool → ℝ} (h0 : ∀ g v, 0 ≤ ν g v) (k0 : ∀ g v, 0 ≤ κ g v)
    {ε η : ℝ} (e0 : 0 < ε) (n0 : 0 < η) (hp : ∀ g, positives (κ g) ≤ ε * positives (ν g)) (hn : ∀ g, ∑ z, κ g (z, false) ≤ η * positives (ν g))
    {w : Fin K → ℝ} (w0 : ∀ g, 0 ≤ w g) (p0 : 0 < positives (mixOf ν w)) :
    avgPrecision b (mixOf (fun g v => ν g v + κ g v) w) - avgPrecision a (mixOf (fun g v => ν g v + κ g v) w) ≤
      avgPrecision b (mixOf ν w) - avgPrecision a (mixOf ν w) + 2 * ε + spill ε + spill η := by
  have split : mixOf (fun g v => ν g v + κ g v) w = fun v => mixOf ν w v + mixOf κ w v := by
    funext v; simp only [mixOf, mul_add, sum_add_distrib]
  have swap : ∀ (ρ : Fin K → Fin R × Bool → ℝ) (o : Bool), ∑ z, mixOf ρ w (z, o) = ∑ g, w g * ∑ z, ρ g (z, o) := fun ρ o => by
    simp only [mixOf, mul_sum]; exact sum_comm
  have bound : ∀ (o : Bool) (x : ℝ), (∀ g, ∑ z, κ g (z, o) ≤ x * positives (ν g)) → ∑ z, mixOf κ w (z, o) ≤ x * positives (mixOf ν w) := by
    intro o x h
    rw [positives, swap κ o, swap ν true, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have := mul_le_mul_of_nonneg_left (h g) (w0 g)
    simp only [positives] at this
    linarith
  rw [split]
  exact precision_missing a b (fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (h0 g v))
    (fun v => sum_nonneg fun g _ => mul_nonneg (w0 g) (k0 g v)) p0 e0 n0 (bound true ε hp) (bound false η hn)

section main
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : Fin K → Bool → ℕ} {d : Ω → Fin (R + R) → ℝ}
  {Q : ∀ g : Fin K, ((Σ c : Bool, Fin (n g c)) → Ω) → ℝ} {M : Fin K → Ω → ℝ} {S : Fin K → ℝ} {ν : Fin K → Fin R × Bool → ℝ}
  {C : ℝ} {δ : ℚ} {W : (People n → Ω) → ℝ}

/-- **The certificate for average precision with missing people.** -/
theorem precision_covered (o : Outline K (q + q)) (p : Lens K m (R + R)) {x y : Slope q} (hx : ∀ i, 0 < x.c i ∧ 0 < x.f i)
    (hy : ∀ i, 0 < y.c i ∧ 0 < y.f i) (a b : Fin R → Fin q) (hD : Design d Q M S ν o.top C W) (δ0 : 0 ≤ C * δ)
    {κ : Fin K → Fin R × Bool → ℝ} (κ0 : ∀ g v, 0 ≤ κ g v) {ε η : ℝ} (e0 : 0 < ε) (n0 : 0 < η)
    (hp : ∀ g, positives (κ g) ≤ ε * positives (ν g)) (hn : ∀ g, ∑ z, κ g (z, false) ≤ η * positives (ν g)) :
    1 - C * δ ≤ chance W fun X => ∀ D r L e ς, Lists' (o.precision x y a b) d X D → (o.precision x y a b).ruling p.glass δ D r L e ς = true →
      ∀ w : Fin K → ℝ, (∀ g, 0 ≤ w g) → 0 < positives (mixOf ν w) →
        avgPrecision b (mixOf (fun g v => ν g v + κ g v) w) - avgPrecision a (mixOf (fun g v => ν g v + κ g v) w) ≤
          (1 - r) * o.t false + r * o.t true + 2 * ε + spill ε + spill η :=
  (design_precision o p hx hy a b hD δ0).trans (chance_mono hD.joint.1 fun _ h D r L e ς hX hv w w0 p0 => by
    have h1 := h D r L e ς hX hv w w0 p0
    have h2 := blend_missing_precision a b hD.pop κ0 e0 n0 hp hn w0 p0
    linarith)

end main
end BlendAudit
