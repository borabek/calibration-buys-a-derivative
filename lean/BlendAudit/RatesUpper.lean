import BlendAudit.ScaleRound
import BlendAudit.RatesDraw

/-!
# Any event rates: the upper bound

At every visit the events are weighted so that half of the mass of the blend are events. Then a group can be heavy only where the score is close to one end, and there the pieces of the line are short.
The hidden win over `J` visits is at most `C J log J / k²` and at most `1 / (2 k)`, whatever the event rates are.
-/

open Finset MeasureTheory Module

namespace BlendAudit

/-! ### Pieces that get shorter towards one end -/

section nodes
variable {ι S : Type*} [Fintype ι] [Fintype S] (x : S → ℝ) (γ : ι → S → ℝ)

/-- What a number of pieces must do: no group is heavy on a long piece. -/
def Nodes (I : ℕ) (e : ℕ → ℝ) : Prop := Monotone e ∧ e 0 = 0 ∧ e (I + 1) = 1 ∧ (∀ i < I + 1, 0 < e (i + 1) - e i) ∧
  ∀ g, ∀ i < I + 1, (e (i + 1) - e i) * ∑ s, pieceOf x (γ g) (e i) (e (i + 1) - e i) s ≤ max 1 ((∑ s, γ g s) / 2 ^ I)

variable {x γ}

lemma piece_total (hγ : ∀ g s, 0 ≤ γ g s) (g : ι) (a l : ℝ) : ∑ s, pieceOf x (γ g) a l s ≤ ∑ s, γ g s :=
  sum_le_sum fun s _ => by unfold pieceOf; split_ifs; exacts [le_rfl, hγ g s]

/-- Pieces for laws with few people near one. -/
lemma nodes_top (hγ : ∀ g s, 0 ≤ γ g s) (hx : ∀ s, x s ≤ 1) (h : ∀ g, ∑ s, (1 - x s) * γ g s ≤ 1) (I : ℕ) : ∃ e, Nodes x γ I e := by
  let e : ℕ → ℝ := fun i => if i ≤ I then 1 - (1 / 2) ^ i else 1
  have a1 : ∀ i ≤ I, e i = 1 - (1 / 2) ^ i := fun i hi => by simp [e, hi]
  have a2 : e (I + 1) = 1 := by simp [e]
  have gap : ∀ i, i < I → e (i + 1) - e i = (1 / 2) ^ (i + 1) := fun i hi => by rw [a1 _ hi, a1 _ hi.le, pow_succ]; ring
  have gap' : e (I + 1) - e I = (1 / 2) ^ I := by rw [a2, a1 _ le_rfl]; ring
  have pos : ∀ i < I + 1, 0 < e (i + 1) - e i := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [gap i h]; positivity
    · rw [h, gap']; positivity
  refine ⟨e, monotone_nat_of_le_succ fun i => ?_, by simp [e], a2, pos, fun g i hi => ?_⟩
  · by_cases hi : i < I + 1
    · linarith [pos i hi]
    · have e1 : e i = 1 := ite_eq_right (by omega)
      have e2 : e (i + 1) = 1 := ite_eq_right (by omega)
      rw [e1, e2]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · refine le_max_of_le_left ?_
      have ei : e i + (e (i + 1) - e i) = 1 - (1 / 2) ^ (i + 1) := by rw [add_sub_cancel, a1 _ hi]
      rw [gap i hi] at ei ⊢
      rw [mul_sum]
      refine (sum_le_sum fun s _ => ?_).trans (h g)
      unfold pieceOf
      split_ifs with c
      · rw [ei] at c; exact mul_le_mul_of_nonneg_right (by linarith [c.2]) (hγ g s)
      · rw [mul_zero]; exact mul_nonneg (sub_nonneg.2 (hx s)) (hγ g s)
    · refine le_max_of_le_right ?_
      rw [hi, gap']
      calc _ ≤ (1 / 2 : ℝ) ^ I * ∑ s, γ g s := mul_le_mul_of_nonneg_left (piece_total hγ g _ _) (by positivity)
        _ = _ := by rw [one_div, inv_pow]; ring

/-- Pieces for laws with few people near zero. -/
lemma nodes_bottom (hγ : ∀ g s, 0 ≤ γ g s) (hx : ∀ s, 0 ≤ x s) (h : ∀ g, ∑ s, x s * γ g s ≤ 1) (I : ℕ) : ∃ e, Nodes x γ I e := by
  let e : ℕ → ℝ := fun i => if i = 0 then 0 else (1 / 2) ^ (I + 1 - i)
  have a0 : e 0 = 0 := by simp [e]
  have a1 : ∀ i, e (i + 1) = (1 / 2) ^ (I - i) := fun i => by simp only [e, Nat.succ_ne_zero, ite_false]; congr 1; omega
  have gap : ∀ i, i < I → e (i + 1 + 1) - e (i + 1) = (1 / 2) ^ (I - i) := fun i hi => by
    rw [a1, a1, show I - i = I - (i + 1) + 1 by omega, pow_succ]; ring
  have pos : ∀ i < I + 1, 0 < e (i + 1) - e i := fun i hi => by
    rcases i with _ | i
    · rw [a1, a0, sub_zero]; positivity
    · rw [gap i (by omega)]; positivity
  refine ⟨e, monotone_nat_of_le_succ fun i => ?_, a0, by rw [a1]; simp, pos, fun g i hi => ?_⟩
  · by_cases hi : i < I + 1
    · linarith [pos i hi]
    · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      rw [a1, a1, show I - i = 0 by omega, show I - (i + 1) = 0 by omega]
  · rcases i with _ | i
    · refine le_max_of_le_right ?_
      rw [a1, a0, sub_zero, Nat.sub_zero]
      calc _ ≤ (1 / 2 : ℝ) ^ I * ∑ s, γ g s := mul_le_mul_of_nonneg_left (piece_total hγ g _ _) (by positivity)
        _ = _ := by rw [one_div, inv_pow]; ring
    · refine le_max_of_le_left ?_
      rw [gap i (by omega), mul_sum]
      refine (sum_le_sum fun s _ => ?_).trans (h g)
      unfold pieceOf
      split_ifs with c
      · rw [a1] at c; exact mul_le_mul_of_nonneg_right c.1.le (hγ g s)
      · rw [mul_zero]; exact mul_nonneg (hx s) (hγ g s)

end nodes

/-! ### Weighted events -/

section weigh
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

namespace Model

/-- The factor that brings the event rate `p` to one half. -/
noncomputable def odds (p : ℝ) : ℝ := (1 - p) / p

/-- The law of the score when events and other people are weighted so that both have mass one half at the event rate `p`. -/
noncomputable def even (M : Model ι S) (p : ℝ) (g : ι) (s : S) : ℝ := M.pos g s / (2 * p) + M.neg g s / (2 * (1 - p))

variable (M : Model ι S) {p : ℝ} (p0 : 0 < p) (p1 : p < 1)
include p0 p1

lemma odds_pos : 0 < odds p := div_pos (sub_pos.2 p1) p0

lemma even_nonneg (g : ι) (s : S) : 0 ≤ M.even p g s := by
  have := sub_pos.2 p1; have := M.pos_nonneg g s; have := M.neg_nonneg g s; unfold even; positivity

lemma even_tilt (g : ι) (s : S) : M.even p g s = M.weigh (odds p) g / (2 * (1 - p)) * (M.tilt (odds p) (odds_pos p0 p1)).toScore.β g s := by
  have a := (M.weigh_pos (odds_pos p0 p1) g).ne'
  have b := (sub_pos.2 p1).ne'
  show M.pos g s / (2 * p) + M.neg g s / (2 * (1 - p)) = _ * (odds p * M.pos g s / M.weigh (odds p) g + M.neg g s / M.weigh (odds p) g)
  have : M.weigh (odds p) g / (2 * (1 - p)) * (odds p * M.pos g s / M.weigh (odds p) g + M.neg g s / M.weigh (odds p) g) = (odds p * M.pos g s + M.neg g s) / (2 * (1 - p)) := by field_simp
  rw [this, odds]; field_simp

/-- The share of events in the weighted law is the new score. -/
lemma even_score (g : ι) (s : S) : tiltMap (odds p) (M.x s) * M.even p g s = M.pos g s / (2 * p) := by
  have cal := (M.tilt (odds p) (odds_pos p0 p1)).calibrated g s
  have a := (M.weigh_pos (odds_pos p0 p1) g).ne'
  have b := (sub_pos.2 p1).ne'
  rw [M.even_tilt p0 p1]
  change _ = tiltMap (odds p) (M.x s) * (M.tilt (odds p) (odds_pos p0 p1)).toScore.β g s at cal
  rw [mul_left_comm, ← cal]
  show _ * (odds p * M.pos g s / M.weigh (odds p) g) = _
  rw [odds] at *; field_simp

lemma even_mass (g : ι) : ∑ s, M.even p g s = (∑ s, M.pos g s) / (2 * p) + (1 - ∑ s, M.pos g s) / (2 * (1 - p)) := by
  have := M.mass g
  rw [sum_add_distrib] at this
  simp only [even, sum_add_distrib, ← sum_div]; rw [← this, add_sub_cancel_left]

lemma tilt_range (s : S) : 0 ≤ tiltMap (odds p) (M.x s) ∧ tiltMap (odds p) (M.x s) ≤ 1 := ⟨(M.tilt (odds p) (odds_pos p0 p1)).x_nonneg s, (M.tilt (odds p) (odds_pos p0 p1)).x_le_one s⟩

/-- **Pieces for a weighted score.** -/
lemma even_nodes (I : ℕ) : ∃ e, Nodes (fun s => tiltMap (odds p) (M.x s)) (M.even p) I e := by
  have q := sub_pos.2 p1
  rcases le_total p (1 / 2) with h | h
  · refine nodes_top (M.even_nonneg p0 p1) (fun s => (M.tilt_range p0 p1 s).2) (fun g => ?_) I
    have : ∀ s, (1 - tiltMap (odds p) (M.x s)) * M.even p g s = M.neg g s / (2 * (1 - p)) := fun s => by rw [sub_mul, one_mul, M.even_score p0 p1, even]; ring
    rw [sum_congr rfl fun s _ => this s, ← sum_div, div_le_one (by linarith)]
    have a := M.mass g; rw [sum_add_distrib] at a; linarith [M.rate_nonneg g]
  · refine nodes_bottom (M.even_nonneg p0 p1) (fun s => (M.tilt_range p0 p1 s).1) (fun g => ?_) I
    rw [sum_congr rfl fun s _ => M.even_score p0 p1 g s, ← sum_div, div_le_one (by linarith)]; linarith [M.rate_le_one g]

end Model

/-- The pairs won after weighting are the pairs won before, times a number. -/
lemma tilt_won (M : Model ι S) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {u v : ι → ℝ} (hu : IsBlend u) (bk : M.back (Model.odds p) u = v) (Z : ∑ g, u g / M.weigh (Model.odds p) g = 1 / (2 * (1 - p))) :
    (M.tilt (Model.odds p) (Model.odds_pos p0 p1)).won u = M.won v / (4 * (p * (1 - p))) := by
  have q := sub_pos.2 p1
  have c0 := Model.odds_pos p0 p1
  have cr : ∀ s t, credit ((M.tilt (Model.odds p) c0).x s) ((M.tilt (Model.odds p) c0).x t) = credit (M.x s) (M.x t) := fun s t => tilt_credit c0 (M.x_nonneg s) (M.x_le_one s) (M.x_nonneg t) (M.x_le_one t)
  have num : Model.odds p * (1 / (2 * (1 - p))) * (1 / (2 * (1 - p))) = 1 / (4 * (p * (1 - p))) := by rw [Model.odds]; field_simp; norm_num
  have e : ∀ P N c : ℝ, Model.odds p * (1 / (2 * (1 - p))) * P * (1 / (2 * (1 - p)) * N) * c = P * N * c / (4 * (p * (1 - p))) := fun P N c => by
    calc _ = Model.odds p * (1 / (2 * (1 - p))) * (1 / (2 * (1 - p))) * (P * N * c) := by ring
      _ = _ := by rw [num]; ring
  simp only [Model.won, M.tilt_pos_mix c0 hu, M.tilt_neg_mix c0 hu, bk, Z, cr, e, sum_div]

/-- The law of the weighted score on a blend. -/
lemma tilt_law (M : Model ι S) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {u v : ι → ℝ} (h : ∀ g, u g = v g * M.weigh (Model.odds p) g / (2 * (1 - p))) :
    mix (M.tilt (Model.odds p) (Model.odds_pos p0 p1)).toScore.β u = mix (M.even p) v := by
  funext s
  refine sum_congr rfl fun g _ => ?_
  rw [M.even_tilt p0 p1, h]; ring

/-- **The pairs won, read off the weighted laws.** This holds on every blend with event rate `p`. -/
lemma won_even (A : Model ι S) (B : Model ι T) (hAB : ∀ g, ∑ s, A.pos g s = ∑ s, B.pos g s) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {v : ι → ℝ} (hv : IsBlend v) (hp : B.prev v = p) :
    2 * (B.won v - A.won v) = 4 * (p * (1 - p)) * (energy (fun s => tiltMap (Model.odds p) (B.x s)) (mix (B.even p) v) - energy (fun s => tiltMap (Model.odds p) (A.x s)) (mix (A.even p) v)) := by
  have q := sub_pos.2 p1
  have c0 := Model.odds_pos p0 p1
  have same : ∀ g, A.weigh (Model.odds p) g = B.weigh (Model.odds p) g := fun g => by rw [A.weigh_eq, B.weigh_eq, hAB g]
  obtain ⟨u, hu'⟩ : ∃ u : ι → ℝ, ∀ g, u g = v g * B.weigh (Model.odds p) g / (2 * (1 - p)) := ⟨_, fun _ => rfl⟩
  have tot : ∑ g, v g * B.weigh (Model.odds p) g = 2 * (1 - p) := by
    have : ∀ g, v g * B.weigh (Model.odds p) g = v g + (Model.odds p - 1) * (v g * ∑ s, B.pos g s) := fun g => by rw [B.weigh_eq]; ring
    rw [sum_congr rfl fun g _ => this g, sum_add_distrib, ← mul_sum, hv.2]
    change 1 + (Model.odds p - 1) * B.prev v = _
    rw [hp, Model.odds]; field_simp; ring
  have hu : IsBlend u := ⟨fun g => by rw [hu']; exact div_nonneg (mul_nonneg (hv.1 g) (B.weigh_pos c0 g).le) (by linarith), by simp only [hu']; rw [← sum_div, tot]; exact div_self (by linarith)⟩
  have dv : ∀ g, u g / B.weigh (Model.odds p) g = v g / (2 * (1 - p)) := fun g => by have := (B.weigh_pos c0 g).ne'; rw [hu']; field_simp
  have Z : ∑ g, u g / B.weigh (Model.odds p) g = 1 / (2 * (1 - p)) := by rw [sum_congr rfl fun g _ => dv g, ← sum_div, hv.2]
  have back : B.back (Model.odds p) u = v := by
    funext g; rw [Model.back, Z, dv]; field_simp
  have ZA : ∑ g, u g / A.weigh (Model.odds p) g = 1 / (2 * (1 - p)) := by rw [← Z]; exact sum_congr rfl fun g _ => by rw [same]
  have backA : A.back (Model.odds p) u = v := by rw [← back]; funext g; simp only [Model.back, same]
  have key := won_energy (A.tilt (Model.odds p) c0) (B.tilt (Model.odds p) c0) (fun g => by simp only [Model.tilt, ← sum_div, ← mul_sum, same, hAB g]) hu
  rw [tilt_won B p0 p1 hu back Z, tilt_won A p0 p1 hu backA ZA, tilt_law B p0 p1 hu', tilt_law A p0 p1 fun g => by rw [hu', same]] at key
  have xB : (B.tilt (Model.odds p) c0).toScore.x = fun s => tiltMap (Model.odds p) (B.x s) := rfl
  have xA : (A.tilt (Model.odds p) c0).toScore.x = fun s => tiltMap (Model.odds p) (A.x s) := rfl
  rw [xB, xA] at key
  rw [← key]
  have pq := (mul_pos p0 q).ne'
  field_simp

end weigh

/-! ### The theorem -/

section main
variable {ι S T : Type*} [Fintype ι] [Fintype S] [Fintype T]

/-- A convex function that touches the energy difference at `x` and is above it by at most the squared distance. -/
lemma touching (xA : S → ℝ) (α : ι → S → ℝ) (xB : T → ℝ) (γ : ι → T → ℝ) (x : ι → ℝ) :
    ∃ G : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ G ∧ G x = energy xB (mix γ x) - energy xA (mix α x) ∧
      ∀ v, G v = energy xB (mix γ v) - energy xA (mix α v) + signedSq xB γ fun g => v g - x g := by
  let fA := fun v : ι → ℝ => upto xA (mix α v)
  let fB := fun v : ι → ℝ => upto xB (mix γ v)
  have nA : ∀ v, Nice (fA v) := fun v => nice_upto _ _
  have nB : ∀ v, Nice (fB v) := fun v => nice_upto _ _
  let c : (ι → ℝ) → ℝ → ℝ := fun v t => (fB v t - 2 * (fB v t * fB x t) + fB x t * fB x t) - (fA v t - fA v t * fA v t)
  have nc : ∀ v, Nice (c v) := fun v => (((nB v).sub ((Nice.const 2).mul ((nB v).mul (nB x)))).add ((nB x).mul (nB x))).sub ((nA v).sub ((nA v).mul (nA v)))
  have sq : ∀ v, ∫ t in (0:ℝ)..1, c v t = energy xB (mix γ v) - energy xA (mix α v) + signedSq xB γ fun g => v g - x g := fun v => by
    have nd : Nice fun t => signedAt xB γ t (fun g => v g - x g) * signedAt xB γ t fun g => v g - x g := (nice_signed xB γ _).mul (nice_signed xB γ _)
    rw [energy, energy, signedSq, ← intervalIntegral.integral_sub (nice_energy _ _).integrable (nice_energy _ _).integrable, ← intervalIntegral.integral_add ((nice_energy _ _).sub (nice_energy _ _)).integrable nd.integrable]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : signedAt xB γ t (fun g => v g - x g) = fB v t - fB x t := by
      show ∑ g, (v g - x g) * upto xB (γ g) t = _
      simp only [fB, upto_mix, sub_mul, sum_sub_distrib]
    simp only [this, c, fA, fB]; ring
  refine ⟨fun v => ∫ t in (0:ℝ)..1, c v t, ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩, ?_, sq⟩
  · simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((Nice.const a).mul (nc y)).integrable ((Nice.const b).mul (nc z)).integrable]
    refine intervalIntegral.integral_mono_on zero_le_one (nc _).integrable (((Nice.const a).mul (nc y)).add ((Nice.const b).mul (nc z))).integrable fun t _ => ?_
    have eB : fB (a • y + b • z) t = a * fB y t + b * fB z t := upto_comb ..
    have eA : fA (a • y + b • z) t = a * fA y t + b * fA z t := upto_comb ..
    simp only [c]; rw [eA, eB]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (fA y t - fA z t))]
  · show ∫ t in (0:ℝ)..1, c x t = _
    rw [sq]; simp [signedSq, signedAt]

/-- **Any event rates, with the shares of the visits.** `w` is the blend, `p j` its event rate at visit `j`, and `s j = m j √(p j (1 - p j))`.
Either `J ≤ 2^I`, or no group has more than `2^I` times the usual mass after the events are weighted. -/
theorem rates_shares {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    {k I : ℕ} (hk : 40 * (J * (I + 1)) ≤ k) {D : ℝ}
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, 0 < (B j).prev w ∧ (B j).prev w < 1) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w)
    (hI : J ≤ 2 ^ I ∨ ∀ j g, ∑ s, (B j).even ((B j).prev w) g s ≤ 2 ^ I) :
    pooled m B w - pooled m A w ≤ D + 75497472 * ((I + 1 : ℕ) * (∑ j, m j * √((B j).pairs w)) ^ 2 / ∑ j, m j ^ 2 * (B j).pairs w) / (k:ℝ) ^ 2 := by
  have hJ : 1 ≤ J := by
    by_contra h
    obtain rfl : J = 0 := by omega
    simp at N0
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  let p : Fin J → ℝ := fun j => (B j).prev w
  have pp : ∀ j, 0 < (B j).pairs w := fun j => mul_pos (rate j).1 (sub_pos.2 (rate j).2)
  let σ : Fin J → ℝ := fun j => m j * √((B j).pairs w)
  have σ0 : ∀ j, 0 ≤ σ j := fun j => mul_nonneg (m0 j) (Real.sqrt_nonneg _)
  have σ2 : ∀ j, σ j ^ 2 = m j ^ 2 * (B j).pairs w := fun j => by simp only [σ]; rw [mul_pow, Real.sq_sqrt (pp j).le]
  have σp : 0 < ∑ j, σ j := by
    refine lt_of_le_of_ne (sum_nonneg fun j _ => σ0 j) fun h => N0.ne' ?_
    have := (sum_eq_zero_iff_of_nonneg fun j _ => σ0 j).1 h.symm
    exact sum_eq_zero fun j hj => by rw [← σ2, this j hj]; ring
  have γ0 := fun j => (B j).even_nonneg (rate j).1 (rate j).2
  choose e he using fun j => (B j).even_nodes (rate j).1 (rate j).2 I
  let z : Fin J → ι → ℝ := fun j g => ∑ s, (B j).even (p j) g s
  have z0 : ∀ j g, 0 ≤ z j g := fun j g => sum_nonneg fun s _ => γ0 j g s
  let h : ι → ℝ := fun g => 1 + (∑ j, σ j * z j g) / (∑ j, σ j) + (∑ j, z j g) / J
  have h1 : ∀ g, 0 ≤ (∑ j, σ j * z j g) / ∑ j, σ j := fun g => div_nonneg (sum_nonneg fun j _ => mul_nonneg (σ0 j) (z0 j g)) σp.le
  have h2 : ∀ g, 0 ≤ (∑ j, z j g) / (J:ℝ) := fun g => div_nonneg (sum_nonneg fun j _ => z0 j g) J0.le
  let Q : Scales ι T J (I + 1) :=
    { x := fun j t => tiltMap (Model.odds (p j)) ((B j).x t), γ := fun j => (B j).even (p j), r := fun j g => ∑ s, (B j).pos g s, s := σ, e := e, h := h, p := p
      x_le := fun j t => ((B j).tilt_range (rate j).1 (rate j).2 t).2
      γ_nonneg := γ0, s_nonneg := σ0, s_pos := σp
      e_mono := fun j => (he j).1, e_zero := fun j => (he j).2.1, e_one := fun j => (he j).2.2.1, e_lt := fun j => (he j).2.2.2.1
      h_ge := fun g => by simp only [h]; linarith [h1 g, h2 g]
      piece := fun j g i hi => by
        refine ((he j).2.2.2.2 g i hi).trans (max_le (by simp only [h]; linarith [h1 g, h2 g]) ?_)
        rcases hI with hI | hI
        · have a : z j g / 2 ^ I ≤ (∑ j, z j g) / J := by
            have : (J:ℝ) ≤ 2 ^ I := by exact_mod_cast hI
            exact div_le_div₀ (sum_nonneg fun j _ => z0 j g) (single_le_sum (fun j _ => z0 j g) (mem_univ j)) J0 this
          change z j g / 2 ^ I ≤ h g
          simp only [h]; linarith [h1 g]
        · have a : z j g / 2 ^ I ≤ 1 := (div_le_one (by positivity)).2 (hI j g)
          change z j g / 2 ^ I ≤ h g
          simp only [h]; linarith [h1 g, h2 g]
      heavy := fun g => by
        have : (∑ j, σ j) * h g = (∑ j, σ j) * (1 + (∑ j, z j g) / J) + ∑ j, σ j * z j g := by simp only [h]; field_simp; ring
        change ∑ j, σ j * z j g ≤ (∑ j, σ j) * h g
        rw [this]; nlinarith [mul_nonneg σp.le (by linarith [h2 g] : 0 ≤ 1 + (∑ j, z j g) / (J:ℝ))]
      mean := fun v hv hp => by
        have zv : ∀ j, ∑ g, v g * z j g = 1 := fun j => by
          have a := (rate j).1.ne'; have b := (sub_pos.2 (rate j).2).ne'
          have : ∀ g, v g * z j g = (v g * ∑ s, (B j).pos g s) * (1 / (2 * p j) - 1 / (2 * (1 - p j))) + v g * (1 / (2 * (1 - p j))) := fun g => by
            simp only [z]; rw [(B j).even_mass (rate j).1 (rate j).2]; ring
          rw [sum_congr rfl fun g _ => this g, sum_add_distrib, ← sum_mul, ← sum_mul, hp j, hv.2]
          change (B j).prev w ≠ 0 at a; simp only [p]; field_simp; ring
        have a : ∑ g, v g * ((∑ j, σ j * z j g) / ∑ j, σ j) = 1 := by
          have : ∀ g, v g * ((∑ j, σ j * z j g) / ∑ j, σ j) = (∑ j, σ j * (v g * z j g)) / ∑ j, σ j := fun g => by rw [mul_div_assoc', mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
          rw [sum_congr rfl fun g _ => this g, ← sum_div, sum_comm]; simp only [← mul_sum, zv, mul_one]; exact div_self σp.ne'
        have b : ∑ g, v g * ((∑ j, z j g) / J) = 1 := by
          have : ∀ g, v g * ((∑ j, z j g) / (J:ℝ)) = (∑ j, v g * z j g) / J := fun g => by rw [mul_div_assoc', mul_sum]
          rw [sum_congr rfl fun g _ => this g, ← sum_div, sum_comm]; simp only [zv]; simp [J0.ne']
        simp only [h, mul_add, sum_add_distrib, a, b, mul_one, hv.2]; norm_num }
  let F : (ι → ℝ) → ℝ := fun v => 2 * (∑ j, m j ^ 2 * (B j).won v - ∑ j, m j ^ 2 * (A j).won v) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs v
  let ε : Fin J → (ι → ℝ) → ℝ := fun j v => energy (fun s => tiltMap (Model.odds (p j)) ((B j).x s)) (mix ((B j).even (p j)) v) - energy (fun s => tiltMap (Model.odds (p j)) ((A j).x s)) (mix ((A j).even (p j)) v)
  have okp : ∀ {v}, Q.Ok v → ∀ j, (B j).prev v = p j := fun hv j => hv.2 j
  have okN : ∀ {v}, Q.Ok v → ∑ j, m j ^ 2 * (B j).pairs v = ∑ j, m j ^ 2 * (B j).pairs w := fun hv => sum_congr rfl fun j _ => by rw [Model.pairs, okp hv j]; rfl
  have form : ∀ v, Q.Ok v → F v = ∑ j, 4 * σ j ^ 2 * ε j v - 2 * D * ∑ j, m j ^ 2 * (B j).pairs w := fun v hv => by
    simp only [F]; rw [okN hv]; congr 1
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := won_even (A j) (B j) (hAB j) (rate j).1 (rate j).2 hv.1 (okp hv j)
    rw [← mul_sub, mul_left_comm, this, σ2]; simp only [ε, Model.pairs, p]; ring
  have hF : ∀ x, Q.Ok x → ∃ G : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ G ∧ G x = F x ∧ ∀ v, Q.Ok v → G v ≤ F v + Q.dist v x := fun x hx => by
    choose G g1 g2 g3 using fun j => touching (fun s => tiltMap (Model.odds (p j)) ((A j).x s)) ((A j).even (p j)) (fun s => tiltMap (Model.odds (p j)) ((B j).x s)) ((B j).even (p j)) x
    refine ⟨fun v => ∑ j, 4 * σ j ^ 2 * G j v - 2 * D * ∑ j, m j ^ 2 * (B j).pairs w, ⟨convex_univ, fun y _ u _ a b ha hb hab => ?_⟩, ?_, fun v hv => ?_⟩
    · have : ∑ j, 4 * σ j ^ 2 * G j (a • y + b • u) ≤ a * ∑ j, 4 * σ j ^ 2 * G j y + b * ∑ j, 4 * σ j ^ 2 * G j u := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have := (g1 j).2 (Set.mem_univ y) (Set.mem_univ u) ha hb hab
        simp only [smul_eq_mul] at this
        calc _ ≤ 4 * σ j ^ 2 * (a * G j y + b * G j u) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      simp only [smul_eq_mul]
      obtain rfl : b = 1 - a := by linarith
      linarith
    · simp only [form x hx, g2]; rfl
    · refine le_of_eq ?_
      rw [form v hv, Scales.dist]
      simp only [g3, mul_add, sum_add_distrib]
      change ∑ j, 4 * σ j ^ 2 * ε j v + _ - _ = _ - _ + _; ring
  have k0 : (0:ℝ) < k := by exact_mod_cast (by have := Nat.mul_pos hJ (Nat.succ_pos I); rw [Nat.succ_eq_add_one] at this; omega : 0 < k)
  obtain ⟨v, hv, hc, le⟩ := Q.rounds hJ (Nat.succ_pos I) F hF hk w ⟨hw, fun j => rfl⟩
  have zero : F v ≤ 0 := pooled_nonpos m A B hAB hv.1 (H v hv.1 hc)
  rw [pooled_diff m A B hAB]
  have fw : F w = 2 * (∑ j, m j ^ 2 * (B j).won w - ∑ j, m j ^ 2 * (A j).won w) - 2 * D * ∑ j, m j ^ 2 * (B j).pairs w := rfl
  rw [div_le_iff₀ N0]
  have c : 150994944 * (((I + 1 : ℕ) : ℝ) * (∑ j, σ j) ^ 2) / (k:ℝ) ^ 2 = 2 * (75497472 * (((I + 1 : ℕ) : ℝ) * (∑ j, σ j) ^ 2 / ∑ j, m j ^ 2 * (B j).pairs w) / (k:ℝ) ^ 2 * ∑ j, m j ^ 2 * (B j).pairs w) := by
    have := N0.ne'; field_simp; norm_num
  change F w ≤ F v + 150994944 * (((I + 1 : ℕ) : ℝ) * (∑ j, σ j) ^ 2) / (k:ℝ) ^ 2 at le
  rw [c] at le
  change _ ≤ (D + 75497472 * (((I + 1 : ℕ) : ℝ) * (∑ j, σ j) ^ 2 / ∑ j, m j ^ 2 * (B j).pairs w) / (k:ℝ) ^ 2) * _
  linarith

/-- The bound with the number of visits, for any `I` that is large enough. -/
theorem rates_upper_of {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    {k I : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, 0 < (B j).prev w ∧ (B j).prev w < 1) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w)
    (hI : J ≤ 2 ^ I ∨ ∀ j g, ∑ s, (B j).even ((B j).prev w) g s ≤ 2 ^ I) :
    pooled m B w - pooled m A w ≤ D + min (75497472 * (J * (I + 1 : ℕ)) / (k:ℝ) ^ 2) (1 / (2 * (k:ℝ))) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have draw := rates_draw m A B hAB k hk hD H w hw N0
  rw [← min_add_add_left]
  refine le_min ?_ draw
  by_cases h : 40 * (J * (I + 1)) ≤ k
  · refine (rates_shares m m0 A B hAB h H w hw rate N0 hI).trans (add_le_add le_rfl ?_)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
    rw [div_le_iff₀ N0]
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin J))) (f := fun j => m j * √((B j).pairs w))
    have e : ∀ j, (m j * √((B j).pairs w)) ^ 2 = m j ^ 2 * (B j).pairs w := fun j => by
      have : 0 ≤ (B j).pairs w := (mul_pos (rate j).1 (sub_pos.2 (rate j).2)).le
      rw [mul_pow, Real.sq_sqrt this]
    simp only [e, card_univ, Fintype.card_fin] at cs
    calc _ ≤ ((I + 1 : ℕ) : ℝ) * (J * ∑ j, m j ^ 2 * (B j).pairs w) := mul_le_mul_of_nonneg_left cs (Nat.cast_nonneg _)
      _ = _ := by ring
  · refine draw.trans (add_le_add le_rfl ?_)
    have : (k:ℝ) ≤ 40 * (J * (I + 1 : ℕ)) := by exact_mod_cast (not_le.1 h).le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this k0.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) (I + 1))]

/-- **Any event rates.** The hidden win over `J` visits is at most `C J (1 + ⌈log₂ J⌉) / k²` and at most `1 / (2 k)`. No event rate enters. -/
theorem rates_upper {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, 0 < (B j).prev w ∧ (B j).prev w < 1) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w) :
    pooled m B w - pooled m A w ≤ D + min (75497472 * (J * (Nat.clog 2 J + 1 : ℕ)) / (k:ℝ) ^ 2) (1 / (2 * (k:ℝ))) :=
  rates_upper_of m m0 A B hAB hk hD H w hw rate N0 (.inl (Nat.le_pow_clog one_lt_two J))

/-- **Rates that are comparable at every visit.** If the odds of an event at a visit differ by a factor of at most `2^I` between groups, `I + 1` replaces the logarithm. The rates may be as small as one likes. -/
theorem rates_upper_odds {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    {k I : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (rate : ∀ j, 0 < (B j).prev w ∧ (B j).prev w < 1) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w)
    (odds : ∀ j g h, (∑ s, (B j).pos g s) * (1 - ∑ s, (B j).pos h s) ≤ 2 ^ I * ((∑ s, (B j).pos h s) * (1 - ∑ s, (B j).pos g s))) :
    pooled m B w - pooled m A w ≤ D + min (75497472 * (J * (I + 1 : ℕ)) / (k:ℝ) ^ 2) (1 / (2 * (k:ℝ))) := by
  refine rates_upper_of m m0 A B hAB hk hD H w hw rate N0 (.inr fun j g => ?_)
  obtain ⟨p0, p1⟩ := rate j
  have q := sub_pos.2 p1
  have one : (1:ℝ) ≤ 2 ^ I := one_le_pow₀ one_le_two
  have r0 := (B j).rate_nonneg; have r1 := (B j).rate_le_one
  have a : ∑ s, (B j).pos g s ≤ 2 ^ I * (B j).prev w := by
    calc _ = ∑ h, w h * ∑ s, (B j).pos g s := by rw [← sum_mul, hw.2, one_mul]
      _ ≤ ∑ h, w h * (2 ^ I * ∑ s, (B j).pos h s) := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by nlinarith [odds j g h, mul_nonneg (mul_nonneg (r0 g) (r0 h)) (sub_nonneg.2 one)]) (hw.1 h)
      _ = _ := by rw [Model.prev, mul_sum]; exact sum_congr rfl fun h _ => by ring
  have b : 1 - ∑ s, (B j).pos g s ≤ 2 ^ I * (1 - (B j).prev w) := by
    calc _ = ∑ h, w h * (1 - ∑ s, (B j).pos g s) := by rw [← sum_mul, hw.2, one_mul]
      _ ≤ ∑ h, w h * (2 ^ I * (1 - ∑ s, (B j).pos h s)) := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by
          nlinarith [odds j h g, mul_nonneg (mul_nonneg (sub_nonneg.2 (r1 g)) (sub_nonneg.2 (r1 h))) (sub_nonneg.2 one)]) (hw.1 h)
      _ = 2 ^ I * (∑ h, w h - ∑ h, w h * ∑ s, (B j).pos h s) := by rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun h _ => by ring
      _ = _ := by rw [hw.2]; rfl
  rw [(B j).even_mass p0 p1]
  have a' : (∑ s, (B j).pos g s) / (2 * (B j).prev w) ≤ 2 ^ I / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have b' : (1 - ∑ s, (B j).pos g s) / (2 * (1 - (B j).prev w)) ≤ 2 ^ I / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  linarith

/-- **Rates in a range.** If all event rates are in `[ρ, 1 - ρ]` and `1 ≤ ρ 2^I`, then `I + 1` replaces the logarithm. -/
theorem rates_upper_range {J : ℕ} (m : Fin J → ℝ) (m0 : ∀ j, 0 ≤ m j) (A : Fin J → Model ι S) (B : Fin J → Model ι T) (hAB : ∀ j g, ∑ s, (A j).pos g s = ∑ s, (B j).pos g s)
    {k I : ℕ} (hk : 1 ≤ k) {D ρ : ℝ} (hD : 0 ≤ D)
    (H : ∀ v, IsBlend v → (supp v).card ≤ k → 0 < ∑ j, m j ^ 2 * (B j).pairs v → pooled m B v - pooled m A v ≤ D)
    (w : ι → ℝ) (hw : IsBlend w) (N0 : 0 < ∑ j, m j ^ 2 * (B j).pairs w)
    (ρ0 : 0 < ρ) (hρ : 1 ≤ ρ * 2 ^ I) (range : ∀ j g, ρ ≤ ∑ s, (B j).pos g s ∧ ∑ s, (B j).pos g s ≤ 1 - ρ) :
    pooled m B w - pooled m A w ≤ D + min (75497472 * (J * (I + 1 : ℕ)) / (k:ℝ) ^ 2) (1 / (2 * (k:ℝ))) := by
  have lo : ∀ j, ρ ≤ (B j).prev w := fun j => by
    calc ρ = ∑ g, w g * ρ := by rw [← sum_mul, hw.2, one_mul]
      _ ≤ _ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (range j g).1 (hw.1 g)
  have hi : ∀ j, (B j).prev w ≤ 1 - ρ := fun j => by
    calc _ ≤ ∑ g, w g * (1 - ρ) := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (range j g).2 (hw.1 g)
      _ = _ := by rw [← sum_mul, hw.2, one_mul]
  refine rates_upper_of m m0 A B hAB hk hD H w hw (fun j => ⟨ρ0.trans_le (lo j), by linarith [hi j]⟩) N0 (.inr fun j g => ?_)
  have p0 := ρ0.trans_le (lo j)
  have q0 : 0 < 1 - (B j).prev w := by linarith [hi j]
  rw [(B j).even_mass p0 (by linarith)]
  have t : (0:ℝ) < 2 ^ I := by positivity
  have r := range j g
  have a' : (∑ s, (B j).pos g s) / (2 * (B j).prev w) ≤ 2 ^ I / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith [mul_le_mul_of_nonneg_right (lo j) t.le]
  have b' : (1 - ∑ s, (B j).pos g s) / (2 * (1 - (B j).prev w)) ≤ 2 ^ I / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith [mul_le_mul_of_nonneg_right (by linarith [hi j] : ρ ≤ 1 - (B j).prev w) t.le]
  linarith

end main
end BlendAudit
