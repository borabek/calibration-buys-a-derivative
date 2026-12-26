import BlendAudit.SecondCut

/-!
# Below one third

Cutting once at shifted levels costs `1 / (6 m²)`. Some second cut always costs less by a fixed share, so `m + 3` groups come closer to any blend than one cut can.
The same constant enters the bound on the hidden win: `(1 - 10⁻⁹) / (3 (k - 3)²)` for `k ≥ 4` groups at any outcome rates.
-/

open Finset MeasureTheory

namespace BlendAudit

section law
variable {ι S : Type*} [Fintype ι] [Fintype S] {x : S → ℝ} {β : ι → S → ℝ} {m : ℕ} {w : ι → ℝ} {T : ℝ} {Z : (ι → ℝ) → ℝ}

/-- What is left for one shift of the levels. -/
theorem Loss.shift (hb : ∀ g s, 0 ≤ β g s) (h1 : ∀ g, ∑ s, β g s = 1) (hm : 1 ≤ m) (hw : IsBlend w) (hZ : Loss x β m w T Z) {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (h0 : 0 < η) (h2 : η ≤ 1)
    {ϑ : ℝ} (t0 : 0 ≤ ϑ) (t1 : ϑ < 1) :
    η ^ 2 / 4 ≤ (3 + 6 * η + 24 * η / δ) * ((itg fun t => hump (height x β m w t - ϑ)) - T) + 48 * η * (itg fun t => nearEnd (4 * δ) (Int.fract (height x β m w t - ϑ))) +
      3 * η ^ 2 * itg fun t => nearEnd η (Int.fract (height x β m w t - ϑ)) := by
  classical
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨n, π, v, p0, p1, hv, mean, side⟩ := one_cut hb h1 hm t0 t1 (fun j => ϑ + j) (fun j => by simp) w hw
  let c : ℝ → ℤ := fun t => ⌊height x β m w t - ϑ⌋
  have fl : ∀ t, ϑ + c t ≤ height x β m w t := fun t => by linarith [Int.floor_le (height x β m w t - ϑ)]
  have fl' : ∀ t, height x β m w t ≤ ϑ + (c t + 1 : ℤ) := fun t => by push_cast; linarith [Int.lt_floor_add_one (height x β m w t - ϑ)]
  have mc : Measurable c := Int.measurable_floor.comp ((height_nice x β m w).1.sub measurable_const)
  have cb : ∀ t, -1 ≤ c t ∧ c t ≤ m := fun t => by
    have := height_mem (x := x) (m := m) hb h1 hw t
    constructor
    · exact Int.le_floor.2 (by push_cast; linarith)
    · have : (c t : ℝ) ≤ m := by linarith [fl t]
      exact_mod_cast this
  have lo : ∀ a t, 0 ≤ height x β m (v a) t - (ϑ + c t) := fun a t => sub_nonneg.2 ((side a (c t) t).1 (fl t))
  have hi : ∀ a t, height x β m (v a) t - (ϑ + c t) ≤ 1 := fun a t => by
    have := (side a (c t + 1) t).2 (fl' t); push_cast at this; linarith
  have card_up : ∀ s r : ℝ, (univ.filter fun i => x i ≤ s).card ≤ (univ.filter fun i => x i ≤ r).card → ∀ a, height x β m (v a) s ≤ height x β m (v a) r := fun s r h a =>
    mul_le_mul_of_nonneg_left (upto_of_card (mix_nonneg hb (hv a).1.1) h) (Nat.cast_nonneg m)
  let F : Frame (Fin n) :=
    { π := π, f := fun a t => height x β m (v a) t - (ϑ + c t), c := c, N := m + 5
      π_nonneg := fun a => (p0 a).le, π_sum := p1
      nice := fun a => by
        refine ⟨(height_nice x β m (v a)).1.sub (measurable_const.add ((measurable_from_top (f := fun z : ℤ => (z:ℝ))).comp mc)), 1, fun t => ?_⟩
        rw [abs_of_nonneg (lo a t)]; exact hi a t
      nonneg := lo, le_one := hi, cell := mc
      small := fun t => by
        have := cb t
        have : |c t| ≤ m := abs_le.2 ⟨by omega, by omega⟩
        omega
      first := fun P hP => by
        obtain ⟨s, hs, H⟩ := (measure fun s : ℝ => (univ.filter fun i => x i ≤ s).card).wf.has_min P hP
        have H1 : ∀ r ∈ P, (univ.filter fun i => x i ≤ s).card ≤ (univ.filter fun i => x i ≤ r).card := fun r hr => not_lt.1 (H r hr)
        refine ⟨s, hs, fun r hr hc a => ?_⟩
        have := card_up s r (H1 r hr) a
        simp only [hc]; linarith
      last := fun P hP => by
        obtain ⟨s, hs, H⟩ := (measure fun s : ℝ => Fintype.card S - (univ.filter fun i => x i ≤ s).card).wf.has_min P hP
        refine ⟨s, hs, fun r hr hc a => ?_⟩
        have k : Fintype.card S - (univ.filter fun i => x i ≤ s).card ≤ Fintype.card S - (univ.filter fun i => x i ≤ r).card := not_lt.1 (H r hr)
        have k1 := card_le_univ (univ.filter fun i => x i ≤ s); have k2 := card_le_univ (univ.filter fun i => x i ≤ r)
        have := card_up r s (by omega) a
        simp only [hc]; linarith }
  have yF : ∀ t, F.y t = height x β m w t - (ϑ + c t) := fun t => by
    show ∑ a, π a * (height x β m (v a) t - (ϑ + c t)) = _
    simp only [mul_sub, sum_sub_distrib, height_sum π v w mean, ← sum_mul, p1, one_mul]
  have yf : ∀ t, F.y t = Int.fract (height x β m w t - ϑ) := fun t => by rw [yF, Int.fract]; ring
  have cost : F.cost = itg fun t => hump (height x β m w t - ϑ) := itg_congr fun t => by rw [yf]; rfl
  have few : ∀ a, T ≤ Z (v a) := fun a => hZ.sparse _ (hv a).1 (hv a).2
  -- one cut
  have pure : F.blur ≤ F.cost - T := by
    have a := hZ.mean (Fin n) π v w (fun a => (p0 a).le) p1 (fun a => (hv a).1) hw mean
    have b : T ≤ ∑ a, π a * Z (v a) := by
      calc T = ∑ a, π a * T := by rw [← sum_mul, p1, one_mul]
        _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (few a) (p0 a).le
    have d := F.two_cuts F.π F.f p1 F.nice fun _ => rfl
    have e : ∀ a, (itg fun t => (F.f a t - F.y t) ^ 2) = itg fun t => (height x β m (v a) t - height x β m w t) ^ 2 := fun a => itg_congr fun t => by
      rw [yF]; show (height x β m (v a) t - (ϑ + c t) - _) ^ 2 = _; ring
    simp only [e] at d
    change ∑ a, π a * _ + F.blur = _ at d
    linarith [hZ.zero]
  have ne := edge_nice F.y_nice (4 * δ)
  -- moving single levels
  have levels := F.gain_levels (T := T) hδ (fun a => Z ((3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w)) (by
      have bl : ∀ a, IsBlend ((3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w) := fun a =>
        ⟨fun i => by simpa using add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 4) ((hv a).1.1 i)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4) (hw.1 i)), by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, (hv a).1.2, hw.2]; norm_num⟩
      have a := hZ.mean (Fin n) π (fun a => (3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w) w (fun a => (p0 a).le) p1 bl hw fun g => by
        have : ∀ a, π a * ((3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w) g = 3 / 4 * (π a * v a g) + π a * (1 / 4 * w g) := fun a => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [sum_congr rfl fun a _ => this a, sum_add_distrib, ← mul_sum, mean, ← sum_mul, p1]; ring
      refine a.trans ?_
      have e : ∀ a, (itg fun t => (F.soft a t - F.y t) ^ 2) = itg fun t => (height x β m ((3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w) t - height x β m w t) ^ 2 := fun a => itg_congr fun t => by
        rw [Frame.soft, yF, height_comb]; show (3 / 4 * (height x β m (v a) t - (ϑ + c t)) + _ - _) ^ 2 = _; ring
      simp only [e]; change _ ≤ ∑ a, π a * _; linarith [hZ.zero]) fun a σ s1 s2 => by
    have bl : IsBlend ((3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w) :=
      ⟨fun i => by simpa using add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 4) ((hv a).1.1 i)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4) (hw.1 i)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, (hv a).1.2, hw.2]; norm_num⟩
    have ns := F.soft_nice a
    refine hZ.recut hb h1 hm t0 t1 (fun j => ϑ + j + δ * σ j) (fun j => ?_) _ bl
      ((ns.mul ((Nice.const 1).sub ns)).add (((Nice.const δ).mul (((F.cell_nice fun j => σ (j + 1)).mul ns).sub ((F.cell_nice σ).mul ((Nice.const 1).sub ns)))).add ((Nice.const _).mul ne))) fun t => ?_
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      rcases s1 j with h | h | h <;> rw [h] <;> norm_num <;> linarith
    · have hh : height x β m ((3 / 4 : ℝ) • v a + (1 / 4 : ℝ) • w) t = ϑ + c t + F.soft a t := by
        rw [Frame.soft, yF, height_comb]; show _ = _ + (3 / 4 * (height x β m (v a) t - (ϑ + c t)) + _); ring
      have f0 := lo a t; have f1 := hi a t; have y0 := F.y_nonneg t; have y1 := F.y_le t
      have sd : F.soft a t = 3 / 4 * (height x β m (v a) t - (ϑ + c t)) + 1 / 4 * F.y t := rfl
      have e0 : 0 ≤ nearEnd (4 * δ) (F.y t) := by unfold nearEnd; split_ifs <;> norm_num
      rw [hh]
      change ∃ i j : ℤ, _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ F.soft a t * (1 - F.soft a t) + (δ * (σ (c t + 1) * F.soft a t - σ (c t) * (1 - F.soft a t)) + 2 * δ * nearEnd (4 * δ) (F.y t))
      set h := F.soft a t
      set y := F.y t
      have hy : y ≤ 4 * h := by linarith
      have hy' : 1 - y ≤ 4 * (1 - h) := by linarith
      have h01 : 0 ≤ h := by linarith
      have h11 : h ≤ 1 := by linarith
      have pr : σ (c t) * σ (c t + 1) = 0 := by
        by_cases z : σ (c t) = 0
        · rw [z, zero_mul]
        · rw [s2 _ z, mul_zero]
      by_cases c1 : δ * σ (c t) ≤ h
      · by_cases c2 : h ≤ 1 + δ * σ (c t + 1)
        · refine ⟨c t, c t + 1, by linarith, by push_cast; linarith, ?_⟩
          push_cast
          have : (ϑ + c t + h - (ϑ + c t + δ * σ (c t))) * (ϑ + (c t + 1) + δ * σ (c t + 1) - (ϑ + c t + h)) =
              h * (1 - h) + δ * (σ (c t + 1) * h - σ (c t) * (1 - h)) - δ ^ 2 * (σ (c t) * σ (c t + 1)) := by ring
          rw [this, pr]; nlinarith [mul_nonneg hδ.le e0]
        · push Not at c2
          have sm : σ (c t + 1) = -1 := by
            rcases s1 (c t + 1) with z | z | z
            · rw [z] at c2; linarith
            · rw [z] at c2; linarith
            · exact z
          have sc : σ (c t) = 0 := by rw [sm] at pr; linarith
          have sn : σ (c t + 1 + 1) = 0 := s2 _ (by rw [sm]; norm_num)
          have ed : 1 ≤ nearEnd (4 * δ) y := by
            unfold nearEnd; rw [sm] at c2
            rw [ite_eq_left (show 1 - 4 * δ < y by linarith)]; split_ifs <;> norm_num
          refine ⟨c t + 1, c t + 1 + 1, by rw [sm] at c2 ⊢; push_cast; linarith, by rw [sn]; push_cast; linarith, ?_⟩
          rw [sn, sm, sc]; push_cast
          nlinarith [mul_nonneg (sub_nonneg.2 h11) (by linarith : 0 ≤ 2 - h), mul_le_mul_of_nonneg_left ed hδ.le]
      · push Not at c1
        have sm : σ (c t) = 1 := by
          rcases s1 (c t) with z | z | z
          · rw [z] at c1; linarith
          · exact z
          · rw [z] at c1; linarith
        have sc : σ (c t + 1) = 0 := by rw [sm] at pr; linarith
        have sn : σ (c t - 1) = 0 := by
          by_contra z; have := s2 _ z; rw [sub_add_cancel, sm] at this; norm_num at this
        have ed : 1 ≤ nearEnd (4 * δ) y := by
          unfold nearEnd; rw [sm] at c1
          rw [ite_eq_left (show y < 4 * δ by linarith)]; split_ifs <;> norm_num
        refine ⟨c t - 1, c t, by rw [sn]; push_cast; linarith, by linarith, ?_⟩
        rw [sn, sm, sc]; push_cast
        nlinarith [mul_le_mul_of_nonneg_left ed hδ.le, mul_nonneg h01 h01]
  -- three cells at once
  have triples := F.gain_triples (T := T) h0 h2 (fun a b => Z ((1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b)) (by
      have bl : ∀ a b, IsBlend ((1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b) := fun a b =>
        ⟨fun i => by simpa using add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) ((hv a).1.1 i)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) ((hv b).1.1 i)), by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, (hv a).1.2, (hv b).1.2]; norm_num⟩
      have a := hZ.mean (Fin n × Fin n) (fun p => π p.1 * π p.2) (fun p => (1 / 2 : ℝ) • v p.1 + (1 / 2 : ℝ) • v p.2) w (fun p => mul_nonneg (p0 _).le (p0 _).le)
        (by rw [Fintype.sum_prod_type]; simp only [← mul_sum, p1, mul_one]) (fun p => bl _ _) hw fun g => by
          rw [Fintype.sum_prod_type]
          have := Frame.pair_sum π π (fun a => v a g / 2) (fun a => v a g / 2) 0 p1 p1
          have e1 : ∑ a, π a * (v a g / 2) = w g / 2 := by rw [← mean g, sum_div]; exact sum_congr rfl fun a _ => by ring
          rw [e1] at this
          calc _ = ∑ a, ∑ b, π a * π b * (v a g / 2 + v b g / 2 + 0) := sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            _ = _ := by rw [this]; ring
      simp only [Fintype.sum_prod_type] at a
      have e : ∀ a b, (itg fun t => (F.mid a b t - F.y t) ^ 2) = itg fun t => (height x β m ((1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b) t - height x β m w t) ^ 2 := fun a b => itg_congr fun t => by
        rw [Frame.mid, yF, height_comb]; show ((height x β m (v a) t - (ϑ + c t) + (height x β m (v b) t - (ϑ + c t))) / 2 - _) ^ 2 = _; ring
      simp only [e]; change ∑ a, ∑ b, π a * π b * _ ≤ ∑ a, ∑ b, π a * π b * _; linarith [hZ.zero]) fun a b χ s1 s2 => by
    have bl : IsBlend ((1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b) :=
      ⟨fun i => by simpa using add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) ((hv a).1.1 i)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) ((hv b).1.1 i)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, (hv a).1.2, (hv b).1.2]; norm_num⟩
    have na := F.nice a; have nb := F.nice b
    have co := fun a => (Nice.const 1).sub (F.nice a)
    have nm : Nice (F.mid a b) := by
      have e : F.mid a b = fun t => 1 / 2 * (F.f a t + F.f b t) := by funext t; rw [Frame.mid]; ring
      rw [e]; exact (Nice.const _).mul (na.add nb)
    have q1 : Nice (F.part1 a b) := (Nice.const _).sub ((co a).add nb)
    have q2 : Nice (F.part2 a b) := (Nice.const _).sub (na.add (co b))
    have q3 : Nice (F.part3 a b) := (Nice.const _).sub ((co a).add nb)
    have ex : ∀ i, χ i = 0 ∨ χ (i + 1) = 0 := fun i => by
      by_cases z : χ i = 0
      · exact .inl z
      · exact .inr (s2 _ z).1
    refine hZ.recut hb h1 hm t0 t1 (fun j => ϑ + j - (χ (j - 1) + χ (j - 2)) / 2) (fun j => ?_) _ bl
      ((nm.mul ((Nice.const 1).sub nm)).sub ((((F.cell_nice χ).mul q1).add ((F.cell_nice fun j => χ (j - 1)).mul q2)).add ((F.cell_nice fun j => χ (j - 2)).mul q3))) fun t => ?_
    · have k := ex (j - 2)
      rw [show j - 2 + 1 = j - 1 by ring] at k
      rw [show ϑ + (j:ℝ) - (χ (j - 1) + χ (j - 2)) / 2 - (ϑ + j) = -((χ (j - 1) + χ (j - 2)) / 2) by ring, abs_neg]
      rcases k with k | k <;> rw [k]
      · rcases s1 (j - 1) with h | h <;> rw [h] <;> norm_num
      · rcases s1 (j - 2) with h | h <;> rw [h] <;> norm_num
    · have hh : height x β m ((1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b) t = ϑ + c t + F.mid a b t := by
        rw [Frame.mid, height_comb]; show _ = _ + (height x β m (v a) t - (ϑ + c t) + (height x β m (v b) t - (ϑ + c t))) / 2; ring
      have f0 := F.nonneg a t; have f1 := F.le_one a t; have g0 := F.nonneg b t; have g1 := F.le_one b t
      rw [hh]
      change ∃ i j : ℤ, _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ F.mid a b t * (1 - F.mid a b t) - (χ (c t) * F.part1 a b t + χ (c t - 1) * F.part2 a b t + χ (c t - 2) * F.part3 a b t)
      simp only [Frame.part1, Frame.part2, Frame.part3]
      have hd : F.mid a b t = (F.f a t + F.f b t) / 2 := rfl
      set h := F.mid a b t
      set p := F.f a t
      set q := F.f b t
      set z := c t
      have i1 : z + 1 - 1 = z := by ring
      have i2 : z + 1 - 2 = z - 1 := by ring
      have i3 : z + 2 - 1 = z + 1 := by ring
      have i4 : z + 2 - 2 = z := by ring
      rcases s1 z with u | u
      · rcases s1 (z - 1) with u' | u'
        · refine ⟨z, z + 1, ?_, ?_, ?_⟩
          · rcases s1 (z - 2) with u'' | u'' <;> rw [u', u''] <;> linarith
          · rw [i1, i2, u, u']; push_cast; linarith
          · rw [i1, i2, u, u']; push_cast
            rcases s1 (z - 2) with u'' | u'' <;> rw [u''] <;> nlinarith
        · have n1 : χ (z + 1) = 0 := by have := (s2 (z - 1) (by rw [u']; norm_num)).2; rwa [show z - 1 + 2 = z + 1 by ring] at this
          have n2 : χ (z - 2) = 0 := by
            by_contra k; have := (s2 _ k).1; rw [show z - 2 + 1 = z - 1 by ring, u'] at this; norm_num at this
          by_cases l : h ≤ 1 / 2
          · refine ⟨z, z + 1, ?_, ?_, ?_⟩
            · rw [u', n2]; linarith
            · rw [i1, i2, u, u']; push_cast; linarith
            · rw [i1, i2, u, u', n2]; push_cast; nlinarith
          · push Not at l
            refine ⟨z + 1, z + 2, ?_, ?_, ?_⟩
            · rw [i1, i2, u, u']; push_cast; linarith
            · rw [i3, i4, u, n1]; push_cast; linarith
            · rw [i1, i2, i3, i4, u, u', n1, n2]; push_cast; nlinarith
      · have n1 : χ (z + 1) = 0 := (s2 z (by rw [u]; norm_num)).1
        have n2 : χ (z - 1) = 0 := by
          by_contra k; have := (s2 _ k).1; rw [show z - 1 + 1 = z by ring, u] at this; norm_num at this
        have n3 : χ (z - 2) = 0 := by
          by_contra k; have := (s2 _ k).2; rw [show z - 2 + 2 = z by ring, u] at this; norm_num at this
        by_cases l : h ≤ 1 / 2
        · refine ⟨z, z + 1, ?_, ?_, ?_⟩
          · rw [n2, n3]; linarith
          · rw [i1, i2, u, n2]; push_cast; linarith
          · rw [i1, i2, u, n2, n3]; push_cast; nlinarith
        · push Not at l
          refine ⟨z + 1, z + 2, ?_, ?_, ?_⟩
          · rw [i1, i2, u, n2]; push_cast; linarith
          · rw [i3, i4, u, n1]; push_cast; linarith
          · rw [i1, i2, i3, i4, u, n1, n2, n3]; push_cast; nlinarith
  have all := F.gain_all hδ h0 h2 pure levels triples
  simp only [cost, yf] at all
  exact all

end law

/-! ### The mean over all shifts -/

/-- Some shift is at least as good as the mean, for every function of the fractional part. -/
lemma exists_shift_fract {f : ℝ → ℝ} (hf : Measurable f) {Ψ : ℝ → ℝ} (hΨ : Nice Ψ) :
    ∃ ϑ, 0 ≤ ϑ ∧ ϑ < 1 ∧ (itg fun t => Ψ (Int.fract (f t - ϑ))) ≤ itg Ψ := by
  obtain ⟨mΨ, C, hC⟩ := hΨ
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hm : Measurable (Function.uncurry fun ϑ t : ℝ => Ψ (Int.fract (f t - ϑ))) :=
    mΨ.comp (measurable_fract.comp ((hf.comp measurable_snd).sub measurable_fst))
  have hi : Integrable (Function.uncurry fun ϑ t : ℝ => Ψ (Int.fract (f t - ϑ))) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC _)
  obtain ⟨ϑ, h⟩ := exists_le_integral hi.integral_prod_left
  have per : Function.Periodic (fun y => Ψ (Int.fract y)) 1 := fun y => by simp
  have one : ∀ y : ℝ, ∫ ϑ in (0:ℝ)..1, Ψ (Int.fract (y - ϑ)) = itg Ψ := fun y => by
    rw [intervalIntegral.integral_comp_sub_left (fun z => Ψ (Int.fract z)) y]
    have := per.intervalIntegral_add_eq (y - 1) 0
    rw [sub_add_cancel, zero_add] at this
    rw [sub_zero, this, itg, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    show Ψ (Int.fract y) = _
    rw [Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
  have e : ∫ ϑ, ∫ t, Ψ (Int.fract (f t - ϑ)) ∂μ ∂μ = itg Ψ := by
    rw [integral_integral_swap hi]
    have : ∀ t, ∫ ϑ, Ψ (Int.fract (f t - ϑ)) ∂μ = itg Ψ := fun t => by rw [← one (f t), intervalIntegral.integral_of_le zero_le_one]
    simp [this]
  refine ⟨Int.fract ϑ, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have pe : ∀ t, Ψ (Int.fract (f t - Int.fract ϑ)) = Ψ (Int.fract (f t - ϑ)) := fun t => by
    have : f t - Int.fract ϑ = f t - ϑ + (⌊ϑ⌋ : ℤ) := by rw [Int.fract]; ring
    rw [this, Int.fract_add_intCast]
  simp only [pe]
  rw [itg, intervalIntegral.integral_of_le zero_le_one, ← e]
  exact h

lemma itg_edge {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : itg (nearEnd e) = 2 * e := by
  have a : itg (fun y => if y < e then (1:ℝ) else 0) = e := by
    have : ∀ᵐ y : ℝ, y ∈ Set.uIoc (0:ℝ) 1 → (if y < e then (1:ℝ) else 0) = 1 - step e y := by
      refine Filter.Eventually.of_forall fun y _ => ?_
      unfold step
      rcases lt_or_ge y e with h | h
      · simp [h, not_le.2 h]
      · simp [h, not_lt.2 h]
    rw [itg, intervalIntegral.integral_congr_ae this, intervalIntegral.integral_sub (Nice.const 1).integrable (Nice.step e).integrable, integral_step h0 h1]; simp
  have b : itg (fun y => if 1 - e < y then (1:ℝ) else 0) = e := by
    have : ∀ᵐ y : ℝ, y ∈ Set.uIoc (0:ℝ) 1 → (if 1 - e < y then (1:ℝ) else 0) = step (1 - e) y := by
      have : ∀ᵐ y : ℝ, y ≠ 1 - e := by simp [ae_iff]
      filter_upwards [this] with y hy _
      unfold step
      rcases lt_trichotomy (1 - e) y with h | h | h
      · simp [h, h.le]
      · exact absurd h.symm hy
      · simp [not_lt.2 h.le, not_le.2 h]
    rw [itg, intervalIntegral.integral_congr_ae this, integral_step (by linarith) (by linarith)]; ring
  have nid : Nice fun y : ℝ => if y < e then (1:ℝ) else 0 := Nice.ite (measurableSet_lt measurable_id measurable_const) (Nice.const 1) (Nice.const 0)
  have nid' : Nice fun y : ℝ => if 1 - e < y then (1:ℝ) else 0 := Nice.ite (measurableSet_lt measurable_const measurable_id) (Nice.const 1) (Nice.const 0)
  have := itg_add nid nid'
  rw [a, b] at this
  change itg (nearEnd e) = _ at this
  rw [this]; ring

section law
variable {ι S : Type*} [Fintype ι] [Fintype S] {x : S → ℝ} {β : ι → S → ℝ} {m : ℕ} {w : ι → ℝ} {T : ℝ} {Z : (ι → ℝ) → ℝ}

/-- **The second cut gains.** A comparison in which every blend of `m + 3` groups loses at least `T` has `T` below `1/6` by a fixed share. -/
theorem Loss.lt (hb : ∀ g s, 0 ≤ β g s) (h1 : ∀ g, ∑ s, β g s = 1) (hm : 1 ≤ m) (hw : IsBlend w) (hZ : Loss x β m w T Z) : T < (1 - 1 / 10 ^ 9) / 6 := by
  let δ : ℝ := 34 / 10 ^ 7
  let η : ℝ := 1 / 50
  let K : ℝ := 3 + 6 * η + 24 * η / δ
  have mf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have ny : Nice fun y : ℝ => Int.fract y := ⟨mf, 1, fun y => by rw [abs_of_nonneg (Int.fract_nonneg y)]; exact (Int.fract_lt_one y).le⟩
  have me : ∀ e, Nice (nearEnd e) := fun e => (Nice.ite (measurableSet_lt measurable_id measurable_const) (Nice.const 1) (Nice.const 0)).add
    (Nice.ite (measurableSet_lt measurable_const measurable_id) (Nice.const 1) (Nice.const 0))
  have nh : Nice hump := ⟨measurable_hump, 1, fun y => abs_le.2 ⟨by linarith [(hump_bounds y).1], (hump_bounds y).2⟩⟩
  have nΨ : Nice fun y => K * hump y + 48 * η * nearEnd (4 * δ) y + 3 * η ^ 2 * nearEnd η y := (((Nice.const _).mul nh).add ((Nice.const _).mul (me _))).add ((Nice.const _).mul (me _))
  obtain ⟨ϑ, t0, t1, avg⟩ := exists_shift_fract (height_nice x β m w).1 nΨ
  have one := hZ.shift hb h1 hm hw (δ := δ) (η := η) (by norm_num [δ]) (by norm_num [δ]) (by norm_num [η]) (by norm_num [η]) t0 t1
  have nU : ∀ {g : ℝ → ℝ}, Nice g → Nice fun t => g (Int.fract (height x β m w t - ϑ)) := fun {g} hg => by
    obtain ⟨a, C, hC⟩ := hg
    exact ⟨a.comp (mf.comp ((height_nice x β m w).1.sub measurable_const)), C, fun t => hC _⟩
  have hf : ∀ y : ℝ, hump (Int.fract y) = hump y := fun y => by simp [hump]
  rw [itg_add (((Nice.const _).mul (nU nh)).add ((Nice.const _).mul (nU (me _)))) ((Nice.const _).mul (nU (me _))), itg_add ((Nice.const _).mul (nU nh)) ((Nice.const _).mul (nU (me _))),
    itg_mul, itg_mul, itg_mul, itg_add (((Nice.const _).mul nh).add ((Nice.const _).mul (me _))) ((Nice.const _).mul (me _)), itg_add ((Nice.const _).mul nh) ((Nice.const _).mul (me _)),
    itg_mul, itg_mul, itg_mul, itg_edge (by norm_num [δ]) (by norm_num [δ]), itg_edge (by norm_num [η]) (by norm_num [η]), show itg hump = 1 / 6 from integral_hump] at avg
  simp only [hf] at avg
  have fin : η ^ 2 / 4 ≤ K * (1 / 6 - T) + 48 * η * (2 * (4 * δ)) + 3 * η ^ 2 * (2 * η) := by
    change _ ≤ K * (_ - T) + _ + _ at one; linarith
  simp only [K, δ, η] at fin
  norm_num at fin ⊢
  linarith

end law

/-! ### Two comparisons -/

section two
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- The mean of squares is the square of the mean and the mean squared distance. -/
lemma itg_spread {A : Type*} [Fintype A] (π : A → ℝ) (p1 : ∑ a, π a = 1) {φ : A → ℝ → ℝ} {ψ : ℝ → ℝ} (nφ : ∀ a, Nice (φ a)) (nψ : Nice ψ) (mean : ∀ t, ∑ a, π a * φ a t = ψ t) :
    ∑ a, π a * itg (fun t => φ a t * φ a t) = itg (fun t => ψ t * ψ t) + ∑ a, π a * itg fun t => (φ a t - ψ t) ^ 2 := by
  have n2 : ∀ a, Nice fun t => (φ a t - ψ t) ^ 2 := fun a => by simpa only [sq] using ((nφ a).sub nψ).mul ((nφ a).sub nψ)
  have e : ∀ a, itg (fun t => φ a t * φ a t) = itg (fun t => (φ a t - ψ t) ^ 2) + itg (fun t => 2 * (φ a t * ψ t)) - itg (fun t => ψ t * ψ t) := fun a => by
    rw [← itg_add (n2 a) ((Nice.const 2).mul ((nφ a).mul nψ)), ← itg_sub ((n2 a).add ((Nice.const 2).mul ((nφ a).mul nψ))) (nψ.mul nψ)]
    exact itg_congr fun t => by ring
  have c : ∑ a, π a * itg (fun t => 2 * (φ a t * ψ t)) = 2 * itg fun t => ψ t * ψ t := by
    have : ∀ a, π a * itg (fun t => 2 * (φ a t * ψ t)) = itg fun t => 2 * ψ t * (π a * φ a t) := fun a => by rw [← itg_mul]; exact itg_congr fun t => by ring
    rw [sum_congr rfl fun a _ => this a, ← itg_sum _ fun a _ => ((Nice.const 2).mul nψ).mul ((Nice.const _).mul (nφ a)), ← itg_mul]
    exact itg_congr fun t => by rw [← mul_sum, mean]; ring
  simp only [e, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, c, ← sum_mul, p1]; ring

lemma itg_sq_le {g : ℝ → ℝ} (ng : Nice g) : itg g ^ 2 ≤ itg fun t => g t ^ 2 := by
  have n2 : Nice fun t => g t ^ 2 := by simpa only [sq] using ng.mul ng
  have := itg_nonneg (f := fun t => (g t - itg g) ^ 2) fun t => sq_nonneg _
  have e : itg (fun t => (g t - itg g) ^ 2) = itg (fun t => g t ^ 2) - 2 * itg g * itg g + itg g ^ 2 := by
    have : ∀ t, (g t - itg g) ^ 2 = g t ^ 2 - 2 * itg g * g t + itg g ^ 2 := fun t => by ring
    rw [itg_congr this, itg_add (n2.sub ((Nice.const _).mul ng)) (Nice.const _), itg_sub n2 ((Nice.const _).mul ng), itg_mul, itg_const]
  rw [e] at this; linarith

lemma upto_sum (x : S → ℝ) (β : ι → S → ℝ) {A : Type*} [Fintype A] (π : A → ℝ) (v : A → ι → ℝ) (u : ι → ℝ) (h : ∀ g, ∑ a, π a * v a g = u g) (t : ℝ) :
    ∑ a, π a * upto x (mix β (v a)) t = upto x (mix β u) t := by
  simpa [height] using height_sum (x := x) (β := β) (m := 1) π v u h t

/-- **Below one sixth.** For groups with distribution functions on `[0,1]`, some blend of `m + 3` groups comes closer to a given blend, in squared distance, than any bound from a single cut. -/
theorem quantise_below (x : S → ℝ) (β : ι → S → ℝ) (hb : ∀ g s, 0 ≤ β g s) (h1 : ∀ g, ∑ s, β g s = 1) (m : ℕ) (hm : 1 ≤ m) (w : ι → ℝ) (hw : IsBlend w) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ m + 3 ∧ lawDist x (mix β v) (mix β w) < (1 - 1 / 10 ^ 9) / (6 * (m:ℝ) ^ 2) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  by_contra hno
  push Not at hno
  have key := Loss.lt (T := (1 - 1 / 10 ^ 9) / 6) (Z := fun u => itg fun t => (height x β m u t - height x β m w t) ^ 2) hb h1 hm hw
    { zero := by simp [itg_const]
      mean := fun A _ π v u _ p1 _ _ mean => by
        have n : ∀ z, Nice fun t => height x β m z t - height x β m w t := fun z => (height_nice x β m z).sub (height_nice x β m w)
        have := itg_spread π p1 (φ := fun a t => height x β m (v a) t - height x β m w t) (ψ := fun t => height x β m u t - height x β m w t) (fun a => n _) (n _) fun t => by
          simp only [mul_sub, sum_sub_distrib, height_sum π v u mean, ← sum_mul, p1, one_mul]
        simp only [sub_sub_sub_cancel_right, ← sq] at this
        exact this.le
      sparse := fun u hu hc => by
        have e : (itg fun t => (height x β m u t - height x β m w t) ^ 2) = (m:ℝ) ^ 2 * lawDist x (mix β u) (mix β w) := by
          rw [lawDist, ← itg, ← itg_mul]; exact itg_congr fun t => by simp only [height]; ring
        have := hno u hu hc
        rw [div_le_iff₀ (by positivity)] at this
        rw [e, div_le_iff₀ (by norm_num)]; linarith }
  exact lt_irrefl _ key

/-- The hidden win at outcome rate `1/2`. -/
lemma below_half (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : -(1 / 2) ≤ D) (w : ι → ℝ) (hw : IsBlend w) (half : B.prev w = 1 / 2)
    (H : ∀ v, IsBlend v → (supp v).card ≤ m + 3 → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D) : B.auroc w - A.auroc w ≤ D + (1 - 1 / 10 ^ 9) / (3 * (m:ℝ) ^ 2) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have hprev : ∀ v, A.prev v = B.prev v := fun v => sum_congr rfl fun g _ => by rw [hAB g]
  let fA := fun v : ι → ℝ => upto A.toScore.x (mix A.toScore.β v)
  let fB := fun v : ι → ℝ => upto B.toScore.x (mix B.toScore.β v)
  have nA : ∀ v, Nice (fA v) := fun v => nice_upto _ _
  have nB : ∀ v, Nice (fB v) := fun v => nice_upto _ _
  let J := fun v : ι → ℝ => energy B.toScore.x (mix B.toScore.β v) - energy A.toScore.x (mix A.toScore.β v) - 2 * D * (itg (fA v) - itg (fA v) ^ 2)
  have eM : ∀ v, IsBlend v → itg (fA v) = 1 - B.prev v := fun v hv => by rw [← hprev]; exact mean_upto A hv
  have few : ∀ v, IsBlend v → (supp v).card ≤ m + 3 → J v ≤ 0 := fun v hv hc => by
    obtain ⟨b0, b1, b2⟩ := energy_le_rate B hv
    obtain ⟨a0, -, -⟩ := energy_le_rate A hv
    have r0 : 0 ≤ B.prev v := sum_nonneg fun g _ => mul_nonneg (hv.1 g) (B.rate_nonneg g)
    have r1 : B.prev v ≤ 1 := by
      rw [← sub_nonneg, B.one_sub_prev hv]
      exact sum_nonneg fun g _ => mul_nonneg (hv.1 g) (sum_nonneg fun s _ => B.neg_nonneg g s)
    simp only [J, eM v hv]
    rcases r0.lt_or_eq with p0 | p0
    · rcases r1.lt_or_eq with p1 | p1
      · have top := H v hv hc p0 p1
        rw [win_energy A B hv (hprev v) rfl p0 p1, div_le_iff₀ (by have := mul_pos p0 (sub_pos.2 p1); linarith)] at top
        nlinarith
      · rw [p1] at b2 ⊢; nlinarith
    · rw [← p0] at b1 ⊢; nlinarith
  have key := Loss.lt (x := B.toScore.x) (β := B.toScore.β) (T := (m:ℝ) ^ 2 * J w) (Z := fun u => (m:ℝ) ^ 2 * (J w - J u)) (w := w) B.toScore.β_nonneg B.toScore.mass hm hw
    { zero := by simp
      sparse := fun u hu hc => mul_le_mul_of_nonneg_left (by linarith [few u hu hc]) (sq_nonneg _)
      mean := fun C _ π v u π0 p1 hv hu mean => by
        have sB := itg_spread π p1 (φ := fun a => fB (v a)) (ψ := fB u) (fun a => nB _) (nB _) (upto_sum _ _ π v u mean)
        have sA := itg_spread π p1 (φ := fun a => fA (v a)) (ψ := fA u) (fun a => nA _) (nA _) (upto_sum _ _ π v u mean)
        have lin : ∀ f : (ι → ℝ) → ℝ → ℝ, (∀ z, Nice (f z)) → (∀ t, ∑ a, π a * f (v a) t = f u t) → ∑ a, π a * itg (f (v a)) = itg (f u) := fun f nf h => by
          rw [← funext h, itg_sum _ fun a _ => (Nice.const _).mul (nf _)]; exact sum_congr rfl fun a _ => (itg_mul _ _).symm
        have lB := lin fB nB (upto_sum _ _ π v u mean)
        have lA := lin fA nA (upto_sum _ _ π v u mean)
        have eB : ∀ z, energy B.toScore.x (mix B.toScore.β z) = itg (fB z) - itg fun t => fB z t * fB z t := fun z => itg_sub (nB z) ((nB z).mul (nB z))
        have eA : ∀ z, energy A.toScore.x (mix A.toScore.β z) = itg (fA z) - itg fun t => fA z t * fA z t := fun z => itg_sub (nA z) ((nA z).mul (nA z))
        have var : ∑ a, π a * itg (fA (v a)) ^ 2 = itg (fA u) ^ 2 + ∑ a, π a * (itg (fA (v a)) - itg (fA u)) ^ 2 := by
          have : ∀ a, π a * (itg (fA (v a)) - itg (fA u)) ^ 2 = π a * itg (fA (v a)) ^ 2 - 2 * itg (fA u) * (π a * itg (fA (v a))) + π a * itg (fA u) ^ 2 := fun a => by ring
          rw [sum_congr rfl fun a _ => this a, sum_add_distrib, sum_sub_distrib, ← mul_sum, lA, ← sum_mul, p1]; ring
        have cs : ∑ a, π a * (itg (fA (v a)) - itg (fA u)) ^ 2 ≤ ∑ a, π a * itg fun t => (fA (v a) t - fA u t) ^ 2 := sum_le_sum fun a _ => by
          refine mul_le_mul_of_nonneg_left ?_ (π0 a)
          rw [← itg_sub (nA _) (nA _)]; exact itg_sq_le ((nA _).sub (nA _))
        have v0 : 0 ≤ ∑ a, π a * (itg (fA (v a)) - itg (fA u)) ^ 2 := sum_nonneg fun a _ => mul_nonneg (π0 a) (sq_nonneg _)
        have eJ : ∑ a, π a * J (v a) = J u - ∑ a, π a * (itg fun t => (fB (v a) t - fB u t) ^ 2) + ∑ a, π a * (itg fun t => (fA (v a) t - fA u t) ^ 2) + 2 * D * ∑ a, π a * (itg (fA (v a)) - itg (fA u)) ^ 2 := by
          have : ∀ a, π a * J (v a) = π a * itg (fB (v a)) - π a * (itg fun t => fB (v a) t * fB (v a) t) - π a * itg (fA (v a)) + π a * (itg fun t => fA (v a) t * fA (v a) t) -
              2 * D * (π a * itg (fA (v a))) + 2 * D * (π a * itg (fA (v a)) ^ 2) := fun a => by simp only [J, eA, eB]; ring
          rw [sum_congr rfl fun a _ => this a, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sB, sA, lB, lA, var]
          simp only [J, eA, eB]; ring
        have dist : ∀ a, (itg fun t => (height B.toScore.x B.toScore.β m (v a) t - height B.toScore.x B.toScore.β m u t) ^ 2) = (m:ℝ) ^ 2 * itg fun t => (fB (v a) t - fB u t) ^ 2 := fun a => by
          rw [← itg_mul]; exact itg_congr fun t => by simp only [height, fB]; ring
        have e1 : ∑ a, π a * ((m:ℝ) ^ 2 * (J w - J (v a))) = (m:ℝ) ^ 2 * (J w - ∑ a, π a * J (v a)) := by
          have : ∀ a, π a * ((m:ℝ) ^ 2 * (J w - J (v a))) = (m:ℝ) ^ 2 * (π a * J w - π a * J (v a)) := fun a => by ring
          rw [sum_congr rfl fun a _ => this a, ← mul_sum, sum_sub_distrib, ← sum_mul, p1, one_mul]
        have e2 : ∑ a, π a * (itg fun t => (height B.toScore.x B.toScore.β m (v a) t - height B.toScore.x B.toScore.β m u t) ^ 2) = (m:ℝ) ^ 2 * ∑ a, π a * itg fun t => (fB (v a) t - fB u t) ^ 2 := by
          simp only [dist]; rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
        rw [e1, e2, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [eJ]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * D) v0] }
  have win := win_energy A B hw ((hprev w).trans half) half (by norm_num) (by norm_num)
  have eJ : J w = 1 / 2 * (B.auroc w - A.auroc w - D) := by
    simp only [J, eM w hw, half]; rw [win]; ring
  rw [eJ] at key
  have : B.auroc w - A.auroc w - D ≤ (1 - 1 / 10 ^ 9) / (3 * (m:ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- **The hidden win, below one third.** If `B` wins by at most `D` on every blend of at most `k ≥ 4` groups, then on every blend by at most `D + (1 - 10⁻⁹) / (3 (k - 3)²)`. No outcome rate enters. -/
theorem hidden_win_below (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 4 ≤ k) {D : ℝ}
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < B.prev v → B.prev v < 1 → B.auroc v - A.auroc v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) : B.auroc w - A.auroc w ≤ D + (1 - 1 / 10 ^ 9) / (3 * ((k:ℝ) - 3) ^ 2) := by
  have hD := bound_ge A B hAB k (by omega) H w hw h0 h1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  refine at_one_half A B hAB H (fun A' B' hAB' u hu half H' => ?_) w hw h0 h1
  have := below_half A' B' hAB' m (by omega) hD u hu half H'
  push_cast; rwa [add_sub_cancel_right]

/-- **The gap, below one third.** -/
theorem gap_below (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) (k : ℕ) (hk : 4 ≤ k)
    (w : ι → ℝ) (hw : IsBlend w) (h0 : 0 < B.prev w) (h1 : B.prev w < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, IsBlend v ∧ (supp v).card ≤ k ∧ 0 < B.prev v ∧ B.prev v < 1 ∧ B.auroc w - A.auroc w ≤ B.auroc v - A.auroc v + (1 - 1 / 10 ^ 9) / (3 * ((k:ℝ) - 3) ^ 2) + ε := by
  by_contra hno
  push Not at hno
  have := hidden_win_below A B hAB k hk (D := B.auroc w - A.auroc w - (1 - 1 / 10 ^ 9) / (3 * ((k:ℝ) - 3) ^ 2) - ε) (fun v a b p q => by linarith [hno v a b p q]) w hw h0 h1
  linarith

end two
end BlendAudit
