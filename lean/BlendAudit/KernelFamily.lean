import BlendAudit.KernelAtoms

/-!
# The hidden win of the lattice family
-/

open Finset MeasureTheory
open scoped Real

namespace BlendAudit

variable {d : ℕ} {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ}

/-- Whole-number shifts: the corner, and one lattice point for each group. -/
def shift (d M P : ℕ) : Option (Fin d → Fin M) → Fin d → ℤ
  | none => fun _ => P
  | some q => fun i => (q i : ℕ) + 1

/-- Whole-number places of the atoms. -/
def spot (d M P : ℕ) : Atom (Fin d → Fin M) → Fin d → ℤ
  | none => 0
  | some (o, true) => shift d M P o
  | some (o, false) => -shift d M P o

lemma shift_pos {M P : ℕ} (hP : 0 < P) (o i) : 0 < shift d M P o i := by
  cases o <;> simp only [shift] <;> omega

lemma shift_inj (hd : 1 ≤ d) {M P : ℕ} (hMP : M < P) : Function.Injective (shift d M P) := by
  intro o o' e
  have e0 := congrFun e ⟨0, hd⟩
  cases o with
  | none => cases o' with
    | none => rfl
    | some q => have := (q ⟨0, hd⟩).2; simp only [shift] at e0; omega
  | some q => cases o' with
    | none => have := (q ⟨0, hd⟩).2; simp only [shift] at e0; omega
    | some q' => congr 1; ext i; have := congrFun e i; simp only [shift] at this; omega

lemma spot_inj (hd : 1 ≤ d) {M P : ℕ} (hMP : M < P) : Function.Injective (spot d M P) := by
  have hP : 0 < P := by omega
  intro s s' e
  have e0 := congrFun e ⟨0, hd⟩
  rcases s with _ | ⟨o, _ | _⟩ <;> rcases s' with _ | ⟨o', _ | _⟩ <;> simp only [spot, Pi.zero_apply, Pi.neg_apply] at e0 e
  · rfl
  · have := shift_pos (M := M) hP o' ⟨0, hd⟩; omega
  · have := shift_pos (M := M) hP o' ⟨0, hd⟩; omega
  · have := shift_pos (M := M) hP o ⟨0, hd⟩; omega
  · rw [shift_inj hd hMP (neg_injective e)]
  · have := shift_pos (M := M) hP o' ⟨0, hd⟩; have := shift_pos (M := M) hP o ⟨0, hd⟩; omega
  · have := shift_pos (M := M) hP o ⟨0, hd⟩; omega
  · have := shift_pos (M := M) hP o' ⟨0, hd⟩; have := shift_pos (M := M) hP o ⟨0, hd⟩; omega
  · rw [shift_inj hd hMP e]

/-- A family with a hidden win. All means are equal, all values are in the cube, and B never wins on a blend of at most `k` groups. -/
lemma family (h : Spectrum σ c₁ c₂ κ) (c0 : 0 < c₁) (c2 : 0 < c₂) (hd : 1 ≤ d) (σ0 : 0 < σ) {G r : ℝ} (hG : 0 < G) (corner : G ≤ kern κ fun _ => 1)
    (near : ∀ z, ‖z‖ ≤ r → kern κ z ≤ G / 16) (r4 : r ≤ 1 / 4) {M P k : ℕ} (hM : 1 ≤ M) (hMP : M < P) (hr : (M:ℝ) / (2 * P) ≤ r) (hk : 1 ≤ k) (hn : 2 * k ≤ M ^ d)
    {e₀ : ℝ} (e0 : 0 < e₀) (e1 : 2 * e₀ * (8 * d ^ 2 * c₂) ≤ G / 16) (e2 : e₀ * (2 * (2 * d ^ 2 * c₂) + G / 16) ≤ G / 16) :
    ∃ (x : Atom (Fin d → Fin M) → Fin d → ℝ) (β α : (Fin d → Fin M) → Atom (Fin d → Fin M) → ℝ), (∀ s i, 0 ≤ x s i ∧ x s i ≤ 1) ∧
      (∀ g s, 0 ≤ β g s ∧ 0 ≤ α g s) ∧ (∀ g, ∑ s, β g s = 1 ∧ ∑ s, α g s = 1) ∧ (∀ g i, ∑ s, β g s * x s i = 1 / 2 ∧ ∑ s, α g s * x s i = 1 / 2) ∧
      (∀ v, IsBlend v → (supp v).card ≤ k → energyOf κ x β v - energyOf κ x α v ≤ 0) ∧
      ∃ w, IsBlend w ∧ c₁ * (1 + 2 * π * P) ^ (-(2 * σ)) * (4 * π * P) ^ d * (e₀ ^ 2 / (4 * (M:ℝ) ^ d)) ≤ energyOf κ x β w - energyOf κ x α w := by
  classical
  have P0 : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set a : ℝ := 1 / (2 * P) with ha
  have a0 : 0 < a := by positivity
  let ι := Fin d → Fin M
  let Y : Option ι → Fin d → ℝ := fun o => a • fun i => (shift d M P o i : ℝ)
  let x : Atom ι → Fin d → ℝ := place Y
  let K : Atom ι → Atom ι → ℝ := fun s t => kern κ (x s - x t)
  have Yn : Y none = fun _ => 1 / 2 := by ext i; simp only [Y, shift, Pi.smul_apply, smul_eq_mul, ha]; push_cast; field_simp
  have Y1 : ∀ q i, 0 ≤ Y (some q) i ∧ Y (some q) i ≤ r := fun q i => by
    have hq : ((q i : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (q i).2
    simp only [Y, shift, Pi.smul_apply, smul_eq_mul]; push_cast
    refine ⟨by positivity, le_trans ?_ hr⟩
    calc a * (((q i : ℕ) : ℝ) + 1) ≤ a * M := by gcongr
      _ = _ := by rw [ha]; ring
  have Yh : ∀ o i, 0 ≤ Y o i ∧ Y o i ≤ 1 / 2 := fun o i => by
    cases o with
    | none => rw [Yn]; norm_num
    | some q => exact ⟨(Y1 q i).1, (Y1 q i).2.trans (by linarith)⟩
  have cube : ∀ s i, 0 ≤ x s i ∧ x s i ≤ 1 := fun s i => by
    rcases s with _ | ⟨o, _ | _⟩
    · simp only [x, place]; norm_num
    · have := Yh o i; simp only [x, place]; constructor <;> linarith
    · have := Yh o i; simp only [x, place]; constructor <;> linarith
  have Ksym : ∀ s t, K s t = K t s := fun s t => by simp only [K]; rw [← kern_neg, neg_sub]
  have Kb : ∀ s t, |K s t| ≤ 2 * d ^ 2 * c₂ := fun s t => by
    have n : ‖x s - x t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      have := cube s i; have := cube t i; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    rw [abs_of_nonneg (h.kern_nonneg c0 _)]
    simpa using h.kern_le c0 hd le_rfl n
  have b0 : 0 ≤ 2 * (d:ℝ) ^ 2 * c₂ := by positivity
  let om : Atom ι → ℝ := cornerLaw (1 / 4)
  let η : ι → Atom ι → ℝ := fun q s => pairLaw q s - om s
  have om0 : ∀ s, 0 ≤ om s := fun s => by rcases s with _ | ⟨_ | _, _⟩ <;> simp only [om, cornerLaw] <;> norm_num
  have pi0 : ∀ (q : ι) s, 0 ≤ pairLaw q s := fun q s => by
    rcases s with _ | ⟨_ | _, _⟩ <;> simp only [pairLaw] <;> first | exact le_rfl | (split_ifs <;> norm_num)
  have oms : ∑ s, om s = 1 := by have := corner_sum (ι := ι) (1 / 4) fun _ => 1; simp only [mul_one] at this; rw [this]; norm_num
  have pis : ∀ q : ι, ∑ s, pairLaw q s = 1 := fun q => by have := pair_sum q fun _ => 1; simp only [mul_one] at this; rw [this]; norm_num
  have ηs : ∀ q, ∑ s, η q s = 0 := fun q => by simp only [η, sum_sub_distrib, pis, oms, sub_self]
  have ηa : ∀ q, ∑ s, |η q s| ≤ 2 := fun q => by
    calc _ ≤ ∑ s, (pairLaw q s + om s) := sum_le_sum fun s _ => by rw [abs_le]; have := om0 s; have := pi0 q s; simp only [η]; constructor <;> linarith
      _ = _ := by rw [sum_add_distrib, pis, oms]; norm_num
  -- the energies
  set kh := kern κ (Y none) with hkh
  set kd := kern κ (Y none + Y none) with hkd
  have kd1 : G ≤ kd := by
    have : Y none + Y none = fun _ => 1 := by rw [Yn]; ext i; simp only [Pi.add_apply]; norm_num
    rw [hkd, this]; exact corner
  have kh0 : 0 ≤ kh := h.kern_nonneg c0 _
  have hh : ∀ p, crossForm K (cornerLaw p) (cornerLaw p) = 4 * p * (1 - 2 * p) * kh + 2 * p ^ 2 * kd := fun p => corner_energy Y p
  have ho : crossForm K om om = kh / 2 + kd / 8 := by simp only [om]; rw [hh]; ring
  let u : ι → ℝ := fun q => -crossForm K om (η q)
  let R : ι → ι → ℝ := fun q q' => -crossForm K (η q) (η q')
  have uval : ∀ q, u q = kh / 2 + kd / 8 - crossForm K om (pairLaw q) := fun q => by
    have : crossForm K om (pairLaw q) = crossForm K om (η q) + crossForm K om om := by
      rw [← crossForm_add_right]; congr 1; ext s; simp only [η]; ring
    simp only [u]; rw [this, ho]; ring
  have pe : ∀ q, crossForm K om (pairLaw q) = kern κ (Y (some q)) / 2 + (kern κ (Y none - Y (some q)) + kern κ (Y none + Y (some q))) / 4 := fun q => pair_energy Y q
  have lo : ∀ q, G / 16 ≤ u q := fun q => by
    have n : ‖Y (some q)‖ ≤ r := (pi_norm_le_iff_of_nonneg ((Y1 q ⟨0, hd⟩).1.trans (Y1 q ⟨0, hd⟩).2)).2 fun i => by rw [Real.norm_of_nonneg (Y1 q i).1]; exact (Y1 q i).2
    have two := h.kern_two c0 hd (Y none) (Y (some q))
    have nn := near _ n
    rw [uval, pe]; linarith
  have kbd : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 → kern κ z ≤ 2 * d ^ 2 * c₂ := fun z hz => by simpa using h.kern_le c0 hd le_rfl hz
  have hi : ∀ q, u q ≤ 2 * d ^ 2 * c₂ := fun q => by
    have a1 : kh ≤ 2 * d ^ 2 * c₂ := kbd _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by rw [Yn]; norm_num)
    have a2 : kd ≤ 2 * d ^ 2 * c₂ := kbd _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by rw [Yn, Pi.add_apply]; norm_num)
    have a3 : 0 ≤ crossForm K om (pairLaw q) := by
      rw [pe]; have := h.kern_nonneg c0 (Y (some q)); have := h.kern_nonneg c0 (Y none - Y (some q)); have := h.kern_nonneg c0 (Y none + Y (some q)); positivity
    rw [uval]; linarith
  have hR : ∀ q q', |R q q'| ≤ 8 * d ^ 2 * c₂ := fun q q' => by
    simp only [R]; rw [abs_neg]; exact (crossForm_abs K Kb b0 _ _ (ηa q) (ηa q')).trans_eq (by ring)
  obtain ⟨t, w, ht, hw, wt, base, gapv⟩ := balance R (fun q q' => by simp only [R]; rw [crossForm_symm K Ksym]) u (by positivity : 0 < G / 16) e0 lo hi hR e1 e2
  let β : ι → Atom ι → ℝ := fun q s => om s + t q * η q s
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  have cN : Fintype.card ι = M ^ d := by simp [ι]
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have enB : ∀ v : ι → ℝ, ∑ q, v q = 1 → energyOf κ x β v = crossForm K om om - (2 * ∑ q, v q * t q * u q + ∑ q, ∑ q', (v q * t q) * (v q' * t q') * R q q') := fun v hv => by
    have mix : ∀ s, ∑ q, v q * β q s = om s + ∑ q, (v q * t q) * η q s := fun s => by
      simp only [β, mul_add, sum_add_distrib]; rw [← sum_mul, hv, one_mul]; congr 1; exact sum_congr rfl fun q _ => by ring
    have : energyOf κ x β v = crossForm K (fun s => om s + ∑ q, (v q * t q) * η q s) (fun s => om s + ∑ q, (v q * t q) * η q s) := by
      simp only [energyOf, crossForm, mix, K]
    rw [this, crossForm_expand K Ksym]
    simp only [u, R, mul_neg, sum_neg_distrib]; ring
  -- the gap
  set gap := c₁ * (1 + 2 * π * P) ^ (-(2 * σ)) * (4 * π * P) ^ d * (e₀ ^ 2 / (4 * (M:ℝ) ^ d)) with hgap
  have key : ∀ v, IsBlend v → (supp v).card ≤ k → energyOf κ x β v + gap ≤ energyOf κ x β w := fun v hv hc => by
    let δ : ι → ℝ := fun q => v q * t q - e₀ / N
    let ν : Atom ι → ℝ := fun s => ∑ q, δ q * η q s
    have ν0 : ∑ s, ν s = 0 := by simp only [ν]; rw [sum_comm]; simp only [← mul_sum, ηs, mul_zero, sum_const_zero]
    have lat := h.lattice c0 hd σ0 a0 (fun _ => 1 / 2) (spot d M P) (spot_inj hd hMP) x (fun s => by
      rcases s with _ | ⟨o, _ | _⟩ <;> ext i <;> simp [x, place, spot, Y] <;> ring) ν ν0
    have quad : ∑ q, ∑ q', δ q * δ q' * R q q' = -∑ s, ∑ t, ν s * ν t * kern κ (x s - x t) := by
      have := crossForm_sums K Ksym δ η
      simp only [R, mul_neg, sum_neg_distrib]; rw [← this]; rfl
    have νq : ∀ q b, ν (some (some q, b)) = δ q / 2 := fun q b => by
      simp only [ν, η, om, pairLaw, cornerLaw, sub_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]; ring
    have sq1 : ∑ q, δ q ^ 2 / 2 ≤ ∑ s, ν s ^ 2 := by
      rw [sum_atom]; simp only [νq]
      have : ∑ q, δ q ^ 2 / 2 = ∑ q, ((δ q / 2) ^ 2 + (δ q / 2) ^ 2) := sum_congr rfl fun q _ => by ring
      rw [this]; linarith [sq_nonneg (ν none), sq_nonneg (ν (some (none, true))), sq_nonneg (ν (some (none, false)))]
    have sq2 : e₀ ^ 2 / (2 * N) ≤ ∑ q, δ q ^ 2 := by
      have sub : ∑ q ∈ (supp v)ᶜ, δ q ^ 2 ≤ ∑ q, δ q ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have val : ∑ q ∈ (supp v)ᶜ, δ q ^ 2 = ((supp v)ᶜ.card : ℝ) * (e₀ / N) ^ 2 := by
        rw [← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun q hq => ?_
        have : v q = 0 := by by_contra e; exact (mem_compl.1 hq) (by simp [supp, e])
        simp only [δ, this]; ring
      have many : N / 2 ≤ ((supp v)ᶜ.card : ℝ) := by
        have c := card_compl_add_card (supp v)
        have : Fintype.card ι ≤ 2 * (supp v)ᶜ.card := by rw [← cN] at hn; omega
        have : N ≤ 2 * ((supp v)ᶜ.card : ℝ) := by rw [hN]; exact_mod_cast this
        linarith
      calc _ = N / 2 * (e₀ / N) ^ 2 := by field_simp
        _ ≤ ((supp v)ᶜ.card : ℝ) * (e₀ / N) ^ 2 := by gcongr
        _ ≤ _ := by rw [← val]; exact sub
    have gv := gapv v hv.2
    have pa : π / a = 2 * π * P := by rw [ha]; field_simp
    have pa2 : 2 * π / a = 4 * π * P := by rw [ha]; field_simp; ring
    rw [pa, pa2] at lat
    have co : 0 ≤ c₁ * (1 + 2 * π * P) ^ (-(2 * σ)) * (4 * π * P) ^ d := by positivity
    have s3 : e₀ ^ 2 / (4 * (M:ℝ) ^ d) ≤ ∑ s, ν s ^ 2 := by
      refine le_trans ?_ sq1
      have : (M:ℝ) ^ d = N := by rw [hN, cN]; push_cast; rfl
      rw [← sum_div, this]
      calc _ = e₀ ^ 2 / (2 * N) / 2 := by ring
        _ ≤ _ := by gcongr
    have g1 : gap ≤ ∑ q, ∑ q', δ q * δ q' * R q q' := by rw [quad]; exact (mul_le_mul_of_nonneg_left s3 co).trans lat
    rw [enB v hv.2, enB w hw.2]
    simp only [δ] at g1; linarith
  have en0 : ∀ v : ι → ℝ, IsBlend v → 0 ≤ energyOf κ x β v := fun v hv => by
    have m0 : ∀ q s, 0 ≤ β q s := fun q s => by
      have e : β q s = (1 - t q) * om s + t q * pairLaw q s := by simp only [β, η]; ring
      rw [e]; exact add_nonneg (mul_nonneg (by linarith [(ht q).2]) (om0 s)) (mul_nonneg (ht q).1.le (pi0 q s))
    exact sum_nonneg fun s _ => sum_nonneg fun s' _ => mul_nonneg (mul_nonneg (sum_nonneg fun q _ => mul_nonneg (hv.1 q) (m0 q s)) (sum_nonneg fun q _ => mul_nonneg (hv.1 q) (m0 q s'))) (h.kern_nonneg c0 _)
  have wide : gap ≤ energyOf κ x β w := by
    let q₀ : ι := fun _ => ⟨0, hM⟩
    have hs : IsBlend (Pi.single q₀ (1:ℝ)) := ⟨fun i => by by_cases e : i = q₀ <;> simp [e], by simp⟩
    have cs : (supp (Pi.single q₀ (1:ℝ))).card ≤ k := by
      have : supp (Pi.single q₀ (1:ℝ)) ⊆ {q₀} := fun i hi => by by_contra e; simp [supp, Pi.single_apply] at hi e; exact e hi
      exact (card_le_card this).trans (by simpa using hk)
    linarith [key _ hs cs, en0 _ hs]
  have gap0 : 0 ≤ gap := by positivity
  have top : energyOf κ x β w ≤ crossForm K om om := by
    rw [enB w hw.2]; have : 2 * (∑ q, w q * t q * u q + (∑ q, ∑ q', (w q * t q) * (w q' * t q') * R q q') / 2) = 2 * ∑ q, w q * t q * u q + ∑ q, ∑ q', (w q * t q) * (w q' * t q') * R q q' := by ring
    linarith
  -- a constant law with the energy of the best small blend
  obtain ⟨p, hp, ep⟩ : ∃ p ∈ Set.Icc (0:ℝ) (1 / 4), crossForm K (cornerLaw p) (cornerLaw p) = energyOf κ x β w - gap := by
    have c : ContinuousOn (fun p : ℝ => crossForm K (cornerLaw p) (cornerLaw p)) (Set.Icc 0 (1 / 4)) := by simp only [hh]; fun_prop
    have iv := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1 / 4) c
    obtain ⟨p, hp, e⟩ := iv (show energyOf κ x β w - gap ∈ Set.Icc _ _ from ⟨by simp only [hh]; norm_num; linarith, by linarith⟩)
    exact ⟨p, hp, e⟩
  let α : ι → Atom ι → ℝ := fun _ => cornerLaw p
  have enA : ∀ v : ι → ℝ, ∑ q, v q = 1 → energyOf κ x α v = energyOf κ x β w - gap := fun v hv => by
    rw [← ep]; simp only [energyOf, α, ← sum_mul, hv, one_mul]; rfl
  have half : ∀ (p : ℝ) i, ∑ s, cornerLaw p s * x s i = 1 / 2 := fun p i => by rw [corner_sum]; simp only [x, place]; ring
  have half' : ∀ (q : ι) i, ∑ s, pairLaw q s * x s i = 1 / 2 := fun q i => by rw [pair_sum]; simp only [x, place]; ring
  refine ⟨x, β, α, cube, fun q s => ⟨?_, ?_⟩, fun q => ⟨?_, ?_⟩, fun q i => ⟨?_, half p i⟩, fun v hv hc => ?_, w, hw, ?_⟩
  · have e : β q s = (1 - t q) * om s + t q * pairLaw q s := by simp only [β, η]; ring
    rw [e]; exact add_nonneg (mul_nonneg (by linarith [(ht q).2]) (om0 s)) (mul_nonneg (ht q).1.le (pi0 q s))
  · rcases s with _ | ⟨_ | _, _⟩ <;> simp only [α, cornerLaw] <;> linarith [hp.1, hp.2]
  · have e : ∑ s, β q s = ∑ s, om s + t q * ∑ s, η q s := by simp only [β, sum_add_distrib, mul_sum]
    rw [e, oms, ηs]; ring
  · have := corner_sum (ι := ι) p fun _ => 1; simp only [mul_one] at this; simp only [α]; rw [this]; ring
  · have e : ∀ s, β q s * x s i = om s * x s i + t q * (pairLaw q s * x s i - om s * x s i) := fun s => by simp only [β, η]; ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_sub_distrib]; rw [half' q i, half (1 / 4) i]; ring
  · rw [enA v hv.2]; linarith [key v hv hc]
  · rw [enA w hw.2]; linarith

end BlendAudit
