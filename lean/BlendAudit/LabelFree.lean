import BlendAudit.SmallTools
import BlendAudit.SampleSize

/-!
# How many scores without labels are enough

Draw `n` scores for each group and each of two models. The estimated distribution function is close to the true one in mean square, with a bound that does not grow with the number of values.
The mean of the distance is at most `1 / (2 √n)`, and one draw moves it by at most `1 / n`. So McDiarmid's inequality gives the bound for all blends at once.
-/

open Finset MeasureTheory

namespace BlendAudit

/-! ### Mean square norm on the unit interval -/

/-- Mean square norm on `[0, 1]`. -/
noncomputable def rootSq (f : ℝ → ℝ) : ℝ := √(∫ t in (0:ℝ)..1, f t * f t)

lemma rootSq_nonneg (f : ℝ → ℝ) : 0 ≤ rootSq f := Real.sqrt_nonneg _

lemma sqInt_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ t in (0:ℝ)..1, f t * f t := intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_self_nonneg _

lemma rootSq_sq (f : ℝ → ℝ) : rootSq f ^ 2 = ∫ t in (0:ℝ)..1, f t * f t := Real.sq_sqrt (sqInt_nonneg f)

lemma inner_le_rootSq {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : ∫ t in (0:ℝ)..1, f t * g t ≤ rootSq f * rootSq g := by
  have a0 := rootSq_nonneg f; have b0 := rootSq_nonneg g
  have key : ∀ e : ℝ, 0 < e → ∫ t in (0:ℝ)..1, f t * g t ≤ (rootSq f + e) * (rootSq g + e) := fun e he => by
    set a := rootSq f + e with ha
    set b := rootSq g + e with hb
    have a1 : 0 < a := by linarith
    have b1 : 0 < b := by linarith
    have h : 0 ≤ ∫ t in (0:ℝ)..1, (b * f t - a * g t) * (b * f t - a * g t) := sqInt_nonneg fun t => b * f t - a * g t
    have e1 : ∫ t in (0:ℝ)..1, (b * f t - a * g t) * (b * f t - a * g t) = b ^ 2 * (∫ t in (0:ℝ)..1, f t * f t) - 2 * a * b * (∫ t in (0:ℝ)..1, f t * g t) + a ^ 2 * ∫ t in (0:ℝ)..1, g t * g t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (((Nice.const _).mul (hf.mul hf)).integrable) (((Nice.const _).mul (hf.mul hg)).integrable),
        ← intervalIntegral.integral_add ((((Nice.const _).mul (hf.mul hf)).sub ((Nice.const _).mul (hf.mul hg))).integrable) (((Nice.const _).mul (hg.mul hg)).integrable)]
      congr 1; funext t; ring
    rw [e1, ← rootSq_sq, ← rootSq_sq] at h
    have h1 : rootSq f ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ a0 (by linarith) 2
    have h2 : rootSq g ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ b0 (by linarith) 2
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    have ab : 0 < a * b := mul_pos a1 b1
    refine le_of_mul_le_mul_left ?_ ab
    nlinarith
  have lim : Filter.Tendsto (fun e : ℝ => (rootSq f + e) * (rootSq g + e)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((rootSq f + 0) * (rootSq g + 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at lim
  exact ge_of_tendsto lim (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => key e he)

lemma rootSq_add {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) : rootSq (fun t => f t + g t) ≤ rootSq f + rootSq g := by
  rw [rootSq, Real.sqrt_le_left (add_nonneg (rootSq_nonneg f) (rootSq_nonneg g))]
  have e : ∫ t in (0:ℝ)..1, (f t + g t) * (f t + g t) = (∫ t in (0:ℝ)..1, f t * f t) + 2 * (∫ t in (0:ℝ)..1, f t * g t) + ∫ t in (0:ℝ)..1, g t * g t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hf.mul hf).integrable (((Nice.const _).mul (hf.mul hg)).integrable),
      ← intervalIntegral.integral_add (((hf.mul hf).add ((Nice.const _).mul (hf.mul hg))).integrable) (hg.mul hg).integrable]
    congr 1; funext t; ring
  rw [e, ← rootSq_sq, ← rootSq_sq]
  nlinarith [inner_le_rootSq hf hg]

lemma rootSq_mul (c : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ) : rootSq (fun t => c * f t) = c * rootSq f := by
  have : ∀ t, c * f t * (c * f t) = c ^ 2 * (f t * f t) := fun t => by ring
  simp only [rootSq, this, intervalIntegral.integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma rootSq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Nice (f i)) (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) : rootSq (fun t => ∑ i ∈ s, w i * f i t) ≤ ∑ i ∈ s, w i * rootSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootSq]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    refine (rootSq_add ((Nice.const _).mul (hf a)) (Nice.sum s fun i _ => (Nice.const _).mul (hf i))).trans ?_
    rw [rootSq_mul _ (w0 a)]; linarith

lemma rootSq_le {f : ℝ → ℝ} (hf : Nice f) {c : ℝ} (hc : 0 ≤ c) (h : ∀ t, |f t| ≤ c) : rootSq f ≤ c := by
  rw [rootSq, Real.sqrt_le_left hc]
  have := intervalIntegral.integral_mono_on zero_le_one (hf.mul hf).integrable (Nice.const (c ^ 2)).integrable fun t _ => by
    have := h t; rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  simpa using this

/-! ### The energy of a blend -/

section
variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- Distribution functions that are close in mean square give close energies of all blends. -/
lemma energy_close_sq (x : S → ℝ) (β β' : ι → S → ℝ) {θ : ℝ} (h : ∀ g s, 0 ≤ β g s) (h' : ∀ g s, 0 ≤ β' g s) (m : ∀ g, ∑ s, β g s = 1) (m' : ∀ g, ∑ s, β' g s = 1)
    (n : ∀ g, rootSq (fun t => upto x (β' g) t - upto x (β g) t) ≤ θ) {w : ι → ℝ} (hw : IsBlend w) : |energy x (mix β' w) - energy x (mix β w)| ≤ θ := by
  have rng : ∀ (β : ι → S → ℝ), (∀ g s, 0 ≤ β g s) → (∀ g, ∑ s, β g s = 1) → ∀ t, 0 ≤ upto x (mix β w) t ∧ upto x (mix β w) t ≤ 1 := fun β h m t => by
    constructor
    · exact upto_nonneg (mix_nonneg h hw.1) t
    · refine (upto_le (mix_nonneg h hw.1) t).trans (le_of_eq ?_)
      exact (sum_comm).trans (by simp only [← mul_sum, m, mul_one]; exact hw.2)
  have nd : ∀ g, Nice fun t => upto x (β' g) t - upto x (β g) t := fun g => (nice_upto x _).sub (nice_upto x _)
  set f : ℝ → ℝ := fun t => upto x (mix β' w) t - upto x (mix β w) t with hf
  have fe : f = fun t => ∑ g, w g * (upto x (β' g) t - upto x (β g) t) := by
    funext t; simp only [hf, upto_mix, mul_sub, sum_sub_distrib]
  have fn : Nice f := (nice_upto x _).sub (nice_upto x _)
  have f2 : rootSq f ≤ θ := by
    rw [fe]; refine (rootSq_sum univ _ nd w hw.1).trans ?_
    calc _ ≤ ∑ g, w g * θ := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (n g) (hw.1 g)
      _ = θ := by rw [← sum_mul, hw.2, one_mul]
  let u : ℝ → ℝ := fun t => 1 - upto x (mix β' w) t - upto x (mix β w) t
  have un : Nice u := ((Nice.const 1).sub (nice_upto x _)).sub (nice_upto x _)
  have u1 : rootSq u ≤ 1 := rootSq_le un zero_le_one fun t => by
    obtain ⟨p0, p1⟩ := rng β' h' m' t; obtain ⟨q0, q1⟩ := rng β h m t
    exact abs_le.2 ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  have e : energy x (mix β' w) - energy x (mix β w) = ∫ t in (0:ℝ)..1, f t * u t := by
    unfold energy
    rw [← intervalIntegral.integral_sub (nice_energy x _).integrable (nice_energy x _).integrable]
    congr 1; funext t; simp only [f, u]; ring
  have b1 := inner_le_rootSq fn un
  have b2 := inner_le_rootSq ((Nice.const (-1)).mul fn) un
  have flip : rootSq (fun t => -1 * f t) = rootSq f := by unfold rootSq; congr 2; funext t; ring
  have flip2 : ∫ t in (0:ℝ)..1, -1 * f t * u t = -∫ t in (0:ℝ)..1, f t * u t := by rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
  rw [flip, flip2] at b2
  have c : rootSq f * rootSq u ≤ θ := (mul_le_of_le_one_right (rootSq_nonneg f) u1).trans f2
  rw [e]; exact abs_le.2 ⟨by linarith, by linarith⟩

end

/-! ### Draws -/

section draws
variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

/-- Shares of the values among `n` draws. -/
noncomputable def shareOf (ω : Fin n → S) (s : S) : ℝ := (∑ i, if ω i = s then (1:ℝ) else 0) / n

lemma shareOf_nonneg (ω : Fin n → S) (s : S) : 0 ≤ shareOf ω s := div_nonneg (sum_nonneg fun i _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

lemma shareOf_sum (hn : 0 < n) (ω : Fin n → S) (F : S → ℝ) : ∑ s, shareOf ω s * F s = (∑ i, F (ω i)) / n := by
  simp only [shareOf, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]; congr 1
  exact sum_congr rfl fun i _ => by simp

lemma shareOf_mass (hn : 0 < n) (ω : Fin n → S) : ∑ s, shareOf ω s = 1 := by
  have := shareOf_sum hn ω fun _ => 1
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this, div_self n0]

/-- Distance of the estimated distribution function from the true one. -/
noncomputable def offBy (x β : S → ℝ) (ω : Fin n → S) : ℝ := rootSq fun t => upto x (shareOf ω) t - upto x β t

lemma offBy_moves (hn : 0 < n) (x β : S → ℝ) {ω ω' : Fin n → S} {i : Fin n} (h : ∀ j, j ≠ i → ω j = ω' j) : offBy x β ω - offBy x β ω' ≤ 1 / n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have a : offBy x β ω ≤ rootSq (fun t => upto x (shareOf ω) t - upto x (shareOf ω') t) + offBy x β ω' := by
    refine le_trans (le_of_eq ?_) (rootSq_add ((nice_upto x _).sub (nice_upto x _)) ((nice_upto x _).sub (nice_upto x _)))
    unfold offBy; congr 1; funext t; ring
  have b : rootSq (fun t => upto x (shareOf ω) t - upto x (shareOf ω') t) ≤ 1 / n := by
    refine rootSq_le ((nice_upto x _).sub (nice_upto x _)) (by positivity) fun t => ?_
    have : upto x (shareOf ω) t - upto x (shareOf ω') t = (step (x (ω i)) t - step (x (ω' i)) t) / n := by
      unfold upto
      rw [shareOf_sum hn ω fun s => step (x s) t, shareOf_sum hn ω' fun s => step (x s) t, ← sub_div, ← sum_sub_distrib]
      congr 1
      refine sum_eq_single i (fun j _ hj => by rw [h j hj, sub_self]) fun h => absurd (mem_univ _) h
    rw [this, abs_div, abs_of_pos n0]
    refine div_le_div_of_nonneg_right ?_ n0.le
    unfold step; split_ifs <;> norm_num
  linarith

/-- The expected square of the distance. -/
lemma offBy_mean {I : Type*} [Fintype I] [DecidableEq I] {p : I → S → ℝ} (hp : ∀ i, IsBlend (p i)) (hn : 0 < n) (x β : S → ℝ) (c : Fin n → I) (hc : Function.Injective c) (hβ : ∀ i, p (c i) = β) :
    mean p (fun ω => offBy x β (fun i => ω (c i)) ^ 2) ≤ 1 / (4 * n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have bl : IsBlend β := hβ ⟨0, hn⟩ ▸ hp _
  let D : ℝ → S → ℝ := fun t s => step (x s) t - upto x β t
  have dn : ∀ s, Nice fun t => D t s := fun s => (Nice.step _).sub (nice_upto x β)
  have e1 : ∀ ω : I → S, offBy x β (fun i => ω (c i)) ^ 2 = ∫ t in (0:ℝ)..1, (∑ i, ∑ j, D t (ω (c i)) * D t (ω (c j))) / (n:ℝ) ^ 2 := fun ω => by
    rw [offBy, rootSq_sq]; congr 1; funext t
    have : upto x (shareOf fun i => ω (c i)) t - upto x β t = (∑ i, D t (ω (c i))) / n := by
      simp only [D, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold upto
      rw [shareOf_sum hn _ fun s => step (x s) t]; field_simp
    rw [this, div_mul_div_comm, sum_mul_sum, sq]
  have cen : ∀ t, ∑ s, β s * D t s = 0 := fun t => by simp only [D, mul_sub, sum_sub_distrib, ← sum_mul, bl.2]; unfold upto; ring
  have var : ∀ t, ∑ s, β s * (D t s * D t s) ≤ 1 / 4 := fun t => by
    have st : ∀ s, step (x s) t * step (x s) t = step (x s) t := fun s => by unfold step; split_ifs <;> norm_num
    have : ∑ s, β s * (D t s * D t s) = upto x β t - upto x β t ^ 2 := by
      have : ∀ s, β s * (D t s * D t s) = β s * step (x s) t - 2 * upto x β t * (β s * step (x s) t) + upto x β t ^ 2 * β s := fun s => by simp only [D]; linear_combination β s * st s
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, bl.2]; unfold upto; ring
    rw [this]; nlinarith [sq_nonneg (upto x β t - 1 / 2)]
  have two : ∀ t, ∑ i, ∑ j, mean p (fun ω => D t (ω (c i)) * D t (ω (c j))) ≤ n / 4 := fun t => by
    calc _ = ∑ i : Fin n, ∑ s, β s * (D t s * D t s) := sum_congr rfl fun i _ => by
          rw [sum_eq_single i (fun j _ hj => ?_) fun h => absurd (mem_univ _) h]
          · rw [mean_one hp (c i) fun s => D t s * D t s, hβ]
          · rw [mean_two hp (fun h => hj (hc h).symm) fun u v => D t u * D t v, hβ, hβ]
            refine sum_eq_zero fun u _ => ?_
            have : ∑ v, β v * (D t u * D t v) = D t u * ∑ v, β v * D t v := by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
            rw [this, cen, mul_zero, mul_zero]
      _ ≤ ∑ _i : Fin n, (1:ℝ) / 4 := sum_le_sum fun i _ => var t
      _ = _ := by simp; ring
  have nn : ∀ ω : I → S, Nice fun t => (∑ i, ∑ j, D t (ω (c i)) * D t (ω (c j))) / (n:ℝ) ^ 2 := fun ω => by
    have := (Nice.sum univ fun (i : Fin n) _ => Nice.sum univ fun (j : Fin n) _ => (dn (ω (c i))).mul (dn (ω (c j)))).mul (Nice.const (((n:ℝ) ^ 2)⁻¹))
    simpa only [div_eq_mul_inv] using this
  calc mean p (fun ω => offBy x β (fun i => ω (c i)) ^ 2)
      = ∫ t in (0:ℝ)..1, ∑ ω : I → S, (∏ i, p i (ω i)) * ((∑ i, ∑ j, D t (ω (c i)) * D t (ω (c j))) / (n:ℝ) ^ 2) := by
        rw [mean, intervalIntegral.integral_finsetSum fun ω _ => ((Nice.const _).mul (nn ω)).integrable]
        exact sum_congr rfl fun ω _ => by rw [e1, intervalIntegral.integral_const_mul]
    _ ≤ ∫ _t in (0:ℝ)..1, 1 / (4 * (n:ℝ)) := by
        refine intervalIntegral.integral_mono_on zero_le_one (Nice.sum univ fun ω _ => (Nice.const _).mul (nn ω)).integrable (Nice.const _).integrable fun t _ => ?_
        have : ∑ ω : I → S, (∏ i, p i (ω i)) * ((∑ i, ∑ j, D t (ω (c i)) * D t (ω (c j))) / (n:ℝ) ^ 2) = (∑ i, ∑ j, mean p (fun ω => D t (ω (c i)) * D t (ω (c j)))) / (n:ℝ) ^ 2 := by
          simp only [mean, ← mul_div_assoc, ← sum_div, mul_sum]
          congr 1; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
        rw [this]
        calc _ ≤ (n:ℝ) / 4 / (n:ℝ) ^ 2 := div_le_div_of_nonneg_right (two t) (by positivity)
          _ = _ := by field_simp
    _ = _ := by simp

end draws

/-- **Scores without labels, with probability.** Draw `n` scores for each of the groups and each of the two models. With probability at least `1 - δ` the estimated difference of the energies
is within `(1 + √(2 log (2 K / δ))) / √n` of the true one, for all blends of the `K` groups at once. -/
theorem label_free_draws {ι S : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype S] [DecidableEq S] {n : ℕ} (hn : 0 < n) (x : Bool → S → ℝ) (β : Bool → ι → S → ℝ) (hβ : ∀ b g, IsBlend (β b g)) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    1 - δ ≤ prob (fun i : Bool × ι × Fin n => β i.1 i.2.1) (fun ω => ∀ w, IsBlend w →
      |(energy (x true) (mix (fun g => shareOf fun i => ω (true, g, i)) w) - energy (x false) (mix (fun g => shareOf fun i => ω (false, g, i)) w))
        - (energy (x true) (mix (β true) w) - energy (x false) (mix (β false) w))| ≤ (1 + √(2 * Real.log (2 * Fintype.card ι / δ))) / √n) := by
  classical
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have K1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set p : Bool × ι × Fin n → S → ℝ := fun i => β i.1 i.2.1 with hp'
  have hp : ∀ i, IsBlend (p i) := fun i => hβ _ _
  set L := Real.log (2 * Fintype.card ι / δ) with hL
  have L0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ δ0]; linarith)
  have R0 := Real.sqrt_pos.2 n0
  set ε := √(L / (2 * n)) with hε
  set θ := 1 / (2 * √n) + ε with hθ
  let f : Bool × ι → (Bool × ι × Fin n → S) → ℝ := fun a ω => offBy (x a.1) (β a.1 a.2) fun i => ω (a.1, a.2, i)
  have f0 : ∀ a ω, 0 ≤ f a ω := fun a ω => rootSq_nonneg _
  have mf : ∀ a, mean p (f a) ≤ 1 / (2 * √n) := fun a => by
    have sq := offBy_mean hp hn (x a.1) (β a.1 a.2) (fun i => (a.1, a.2, i)) (fun i j h => by simpa using h) fun i => rfl
    have pt2 : ∀ ω, f a ω ≤ √n * f a ω ^ 2 + 1 / (4 * √n) := fun ω => by
      have : √n * f a ω ^ 2 + 1 / (4 * √n) - f a ω = (2 * √n * f a ω - 1) ^ 2 / (4 * √n) := by field_simp; ring
      have h : 0 ≤ (2 * √n * f a ω - 1) ^ 2 / (4 * √n) := by positivity
      linarith
    have := mean_mono hp pt2
    rw [mean_add, mean_mul, mean_const hp] at this
    refine this.trans ?_
    calc _ ≤ √n * (1 / (4 * n)) + 1 / (4 * √n) := by have := mul_le_mul_of_nonneg_left sq R0.le; linarith
      _ = 1 / (2 * √n) := by
        have s := Real.sq_sqrt n0.le
        have : √n * (1 / (4 * n)) = 1 / (4 * √n) := by nth_rewrite 2 [← s]; field_simp
        rw [this]; field_simp; norm_num
  have mv : ∀ a, Moves (f a) (fun i => if (i.1, i.2.1) = a then 1 / (n:ℝ) else 0) := fun a i ω ω' h => by
    show f a ω - f a ω' ≤ if (i.1, i.2.1) = a then 1 / (n:ℝ) else 0
    split_ifs with c
    · refine offBy_moves hn _ _ (i := i.2.2) fun j hj => h _ fun e => hj ?_
      rw [← e]
    · have : f a ω = f a ω' := by
        show offBy _ _ _ = offBy _ _ _
        congr 1; funext j; exact h _ fun e => c (by rw [← e])
      rw [this, sub_self]
  have sq : ∀ a : Bool × ι, ∑ i : Bool × ι × Fin n, (if (i.1, i.2.1) = a then 1 / (n:ℝ) else 0) ^ 2 ≤ 1 / n := fun a => by
    have : ∀ i : Bool × ι × Fin n, (if (i.1, i.2.1) = a then 1 / (n:ℝ) else 0) ^ 2 = if i.1 = a.1 then (if i.2.1 = a.2 then 1 / (n:ℝ) ^ 2 else 0) else 0 := fun i => by
      by_cases c1 : i.1 = a.1 <;> by_cases c2 : i.2.1 = a.2 <;> simp [Prod.ext_iff, c1, c2]
    simp only [this, Fintype.sum_prod_type]
    refine le_of_eq ?_
    simp; field_simp
  have tail : ∀ a, prob p (fun ω => ε ≤ f a ω - mean p (f a)) ≤ δ / (2 * Fintype.card ι) := fun a => by
    refine (mcdiarmid hp (mv a) (sq a) (by positivity) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    have es : ε ^ 2 = L / (2 * n) := Real.sq_sqrt (by positivity)
    rw [es]
    have : -(2 * (L / (2 * n)) / (1 / (n:ℝ))) = -L := by field_simp
    rw [this, Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  have bad : prob p (fun ω => ∃ a, ε ≤ f a ω - mean p (f a)) ≤ δ := by
    refine (prob_exists hp fun a ω => ε ≤ f a ω - mean p (f a)).trans ((sum_le_sum fun a _ => tail a).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; push_cast; field_simp
  have good := prob_not hp fun ω => ∃ a, ε ≤ f a ω - mean p (f a)
  have : 1 - δ ≤ prob p (fun ω => ¬ ∃ a, ε ≤ f a ω - mean p (f a)) := by linarith
  refine this.trans (prob_mono hp fun ω h w hw => ?_)
  have cl : ∀ a, f a ω ≤ θ := fun a => by
    by_contra c; exact h ⟨a, by have := mf a; push Not at c; linarith⟩
  have k1 := energy_close_sq (x true) (β true) (fun g => shareOf fun i => ω (true, g, i)) (fun g => (hβ _ g).1) (fun g => shareOf_nonneg _) (fun g => (hβ _ g).2) (fun g => shareOf_mass hn _) (fun g => cl (true, g)) hw
  have k2 := energy_close_sq (x false) (β false) (fun g => shareOf fun i => ω (false, g, i)) (fun g => (hβ _ g).1) (fun g => shareOf_nonneg _) (fun g => (hβ _ g).2) (fun g => shareOf_mass hn _) (fun g => cl (false, g)) hw
  have e : (1 + √(2 * L)) / √n = 2 * θ := by
    have : ε = √(2 * L) / (2 * √n) := by
      have s4 : √((2:ℝ) ^ 2 * n) = 2 * √n := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hε, show L / (2 * n) = 2 * L / (2 ^ 2 * n) by field_simp, Real.sqrt_div (by positivity), s4]
    rw [hθ, this]; field_simp
  rw [e]
  have a1 := abs_le.1 k1; have a2 := abs_le.1 k2
  exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

end BlendAudit
