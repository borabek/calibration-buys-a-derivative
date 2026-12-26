import BlendAudit.CommonPhase

/-!
# No common levels, for any number of groups

For every `k ≥ 2` there are equally spaced points for which no choice of `k` common levels allows a random blend of `k` groups with mean `w` to reach the constant of the conjecture.
-/

open Finset MeasureTheory

namespace BlendAudit
namespace Common

lemma all_of_turn {k : ℕ} (hk : 0 < k) {P : ℤ → Prop} (per : ∀ j, P j ↔ P (j + k)) (i : ℤ) (h : ∀ m : ℕ, m < k → P (m + i)) (j : ℤ) : P j := by
  have mul : ∀ (m : ℤ) (i : ℤ), P (i + m * k) ↔ P i := fun m i => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [show i + ((m:ℤ) + 1) * k = i + m * k + k by ring, ← per]; exact ih
    | pred m ih => rw [per, show i + (-(m:ℤ) - 1) * k + k = i + -(m:ℤ) * k by ring]; exact ih
  have p0 := Int.emod_nonneg (j - i) (by omega : (k:ℤ) ≠ 0)
  have p1 := Int.emod_lt_of_pos (j - i) (by omega : (0:ℤ) < k)
  have h := h ((j - i) % k).toNat (by omega)
  rw [Int.toNat_of_nonneg p0] at h
  have d : j = (j - i) % k + i + (j - i) / k * k := by have := Int.emod_add_mul_ediv (j - i) k; linarith
  rw [d, mul]; exact h

/-! ### From weights on a turn to the integers -/

section lift
variable {n : ℕ}

/-- The place of an integer on the circle. -/
def place (hn : 0 < n) (p : ℤ) : Fin n := ⟨(p % n).toNat, by have := Int.emod_nonneg p (by omega : (n:ℤ) ≠ 0); have := Int.emod_lt_of_pos p (by omega : (0:ℤ) < n); omega⟩

lemma place_fin (hn : 0 < n) (s : Fin n) : place hn ((s:ℕ):ℤ) = s := by
  have := s.2
  ext; show (((s:ℕ):ℤ) % n).toNat = s
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp

lemma place_add (hn : 0 < n) (p : ℤ) : place hn (p + n) = place hn p := by unfold place; simp

noncomputable def liftU (hn : 0 < n) (v : Fin n → ℝ) (p : ℤ) : ℝ := n * v (place hn p)
noncomputable def liftG (hn : 0 < n) (v : Fin n → ℝ) (p : ℤ) : ℝ := n * ((p / n : ℤ) + below v (place hn p))

lemma liftG_step (hn : 0 < n) {v : Fin n → ℝ} (one : ∑ i, v i = 1) (p : ℤ) : liftG hn v (p + 1) = liftG hn v p + liftU hn v p := by
  have p0 := Int.emod_nonneg p (by omega : (n:ℤ) ≠ 0)
  have p1 := Int.emod_lt_of_pos p (by omega : (0:ℤ) < n)
  have dm := Int.emod_add_mul_ediv p n
  have key : ((p + 1) / n : ℤ) + below v (place hn (p + 1)) = ((p / n : ℤ) : ℝ) + (below v (place hn p) + v (place hn p)) := by
    rw [← through_eq]
    by_cases c : p % n + 1 < n
    · have h : (p + 1) / (n:ℤ) = p / n ∧ (p + 1) % (n:ℤ) = p % n + 1 := by
        rw [Int.ediv_emod_unique (by omega)]; refine ⟨by linarith, by omega, c⟩
      rw [h.1]; congr 1
      refine sum_congr rfl fun i _ => ?_
      have : i < place hn (p + 1) ↔ i ≤ place hn p := by
        rw [Fin.lt_def, Fin.le_def]; show (i:ℕ) < ((p + 1) % n).toNat ↔ (i:ℕ) ≤ (p % n).toNat; rw [h.2]; omega
      simp only [this]
    · have h : (p + 1) / (n:ℤ) = p / n + 1 ∧ (p + 1) % (n:ℤ) = 0 := by
        rw [Int.ediv_emod_unique (by omega)]; refine ⟨?_, by omega, by omega⟩
        have : p % n = n - 1 := by omega
        rw [mul_add]; linarith
      have a : below v (place hn (p + 1)) = 0 := sum_eq_zero fun i _ => if_neg (by rw [Fin.lt_def]; show ¬ (i:ℕ) < ((p + 1) % n).toNat; rw [h.2]; simp)
      have b : through v (place hn p) = 1 := by
        rw [← one]; exact sum_congr rfl fun i _ => if_pos (by have := i.2; rw [Fin.le_def]; show (i:ℕ) ≤ (p % n).toNat; omega)
      rw [h.1, a, b]; push_cast; ring
  unfold liftG liftU; rw [key]; ring

lemma liftG_period (hn : 0 < n) (v : Fin n → ℝ) (p : ℤ) : liftG hn v (p + n) = liftG hn v p + n := by
  unfold liftG
  rw [place_add, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]; push_cast; ring

lemma liftG_fin (hn : 0 < n) (v : Fin n → ℝ) (s : Fin n) : liftG hn v ((s:ℕ):ℤ) = n * below v s := by
  have := s.2
  unfold liftG; rw [place_fin, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp

/-- Every sparse blend has a list of `k` points on each turn. -/
lemma exists_list {k : ℕ} (hk : 0 < k) (hn : 0 < n) (kn : k ≤ n) {v : Fin n → ℝ} (hv : IsBlend v) (hs : (supp v).card ≤ k) : ∃ g, Blend k n (liftU hn v) (liftG hn v) g := by
  obtain ⟨A, sub, hA⟩ := exists_superset_card_eq hs (by simpa using kn)
  let e := A.orderEmbOfFin hA
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨turn hk (n:ℤ) fun i => ((e i : ℕ) : ℤ), fun p => mul_nonneg n0.le (hv.1 _), liftG_step hn hv.2, liftG_period hn v, turn_mono hk ?_ ?_, turn_add hk _ _, fun p hp => ?_⟩
  · intro i j h; have := e.strictMono h; rw [Fin.lt_def] at this; show ((e i : ℕ) : ℤ) < (e j : ℕ); omega
  · intro i j; have := (e i).2; have := (e j).2; show ((e i : ℕ) : ℤ) < (e j : ℕ) + n; omega
  · have : place hn p ∈ A := sub (by simp only [supp, mem_filter, mem_univ, true_and]; exact fun c => hp (by unfold liftU; rw [c, mul_zero]))
    have : place hn p ∈ Set.range e := by rw [range_orderEmbOfFin]; exact this
    obtain ⟨i, hi⟩ := this
    refine ⟨(i:ℕ) + p / n * k, ?_⟩
    have il := i.2
    have h : ((i:ℕ) + p / n * k : ℤ) / (k:ℤ) = p / n ∧ ((i:ℕ) + p / n * k : ℤ) % (k:ℤ) = (i:ℕ) := by
      rw [Int.ediv_emod_unique (by omega)]; refine ⟨by ring, by omega, by omega⟩
    unfold turn; simp only [h.1, h.2, Int.toNat_natCast, Fin.eta, hi]
    have : (((place hn p : Fin n) : ℕ) : ℤ) = p % n := Int.toNat_of_nonneg (Int.emod_nonneg p (by omega))
    rw [this]; have := Int.emod_add_mul_ediv p n; push_cast; linarith

lemma sum_turn_eq (F : ℤ → ℝ) (hF : ∀ p, F (p + n) = F p) (o : ℤ) : ∑ p ∈ Ico o (o + n), F p = ∑ s : Fin n, F ((s:ℕ):ℤ) := by
  have base : ∑ p ∈ Ico (0:ℤ) (0 + n), F p = ∑ s : Fin n, F ((s:ℕ):ℤ) := by
    rw [Fin.sum_univ_eq_sum_range fun i => F i]
    refine (sum_bij (fun (i : ℕ) _ => (i:ℤ)) (fun i hi => ?_) (fun i _ i' _ h => by simpa using h) (fun p hp => ?_) fun i _ => rfl).symm
    · rw [mem_range] at hi; rw [mem_Ico]; omega
    · rw [mem_Ico] at hp; exact ⟨p.toNat, by rw [mem_range]; omega, by omega⟩
  have up : ∀ o : ℤ, ∑ p ∈ Ico (o + 1) (o + 1 + n), F p = ∑ p ∈ Ico o (o + n), F p := fun o => by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    have a : Ico o (o + n) = insert o (Ico (o + 1) (o + n)) := by ext x; simp only [mem_insert, mem_Ico]; omega
    have b : Ico (o + 1) (o + 1 + n) = insert (o + n) (Ico (o + 1) (o + n)) := by ext x; simp only [mem_insert, mem_Ico]; omega
    rw [a, b, sum_insert (by simp), sum_insert (by simp), hF]
  rw [← base]
  induction o using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [up]; exact ih
  | pred m ih => rw [← up, sub_add_cancel]; exact ih

/-- The squared distance to even weights, for any centre. -/
lemma lawVar_lift (hn : 0 < n) (v : Fin n → ℝ) (one : ∑ i, v i = 1) (o : ℤ) (t : ℝ) :
    (n:ℝ) ^ 3 * lawVar (below (evenLen n)) (mix (pointGroup n) v) (mix (pointGroup n) (evenLen n)) = ∑ p ∈ Ico o (o + n), (liftG hn v (p + 1) - (p + 1) - t) ^ 2 -
      n * (1 / n * ∑ s : Fin n, (liftG hn v ((s:ℕ) + 1) - ((s:ℕ) + 1)) - t) ^ 2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [sum_turn_eq _ (fun p => by rw [show p + (n:ℤ) + 1 = p + 1 + n by ring, liftG_period]; push_cast; ring), lawVar_points hn]
  have thr : ∀ s : Fin n, through (fun i => v i - evenLen n i) s = 1 / n * (liftG hn v ((s:ℕ) + 1) - ((s:ℕ) + 1)) := fun s => by
    have a : through (evenLen n) s = ((s:ℕ) + 1) / n := by
      unfold through evenLen
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : (univ.filter fun i : Fin n => i ≤ s) = Iic s := by ext; simp
      rw [this, Fin.card_Iic]; push_cast; ring
    rw [through_sub, a, liftG_step hn one, liftG_fin]
    unfold liftU; rw [place_fin, through_eq]; field_simp
  simp only [thr, mul_pow, ← mul_sum]
  push_cast
  set F : Fin n → ℝ := fun s => liftG hn v ((s:ℕ) + 1) - ((s:ℕ) + 1)
  have e : ∑ s, (F s - t) ^ 2 = ∑ s, F s ^ 2 - 2 * t * ∑ s, F s + n * t ^ 2 := by
    have : ∀ s, (F s - t) ^ 2 = F s ^ 2 - 2 * t * F s + t ^ 2 := fun s => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e]; field_simp; ring

/-- The height of a blend at a place and a share of its weight. -/
lemma count_lift (hn : 0 < n) {v : Fin n → ℝ} (one : ∑ i, v i = 1) (s : Fin n) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    count (liftU hn v) (liftG hn v) ((s:ℕ) + a) = n * heightIn (below (evenLen n)) (mix (pointGroup n) v) s a := by
  rw [heightIn_below (evenLen_pos hn), mix_point]
  have u : liftU hn v ((s:ℕ):ℤ) = n * v s := by unfold liftU; rw [place_fin]
  rcases a1.eq_or_lt with h | h
  · have e : ((s:ℕ):ℝ) + a = (((s:ℕ):ℤ) + 1 : ℤ) := by rw [h]; push_cast; ring
    rw [e, count_int, liftG_step hn one, liftG_fin, u, h]; ring
  · have f : ⌊((s:ℕ):ℝ) + a⌋ = ((s:ℕ):ℤ) := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have f' : Int.fract (((s:ℕ):ℝ) + a) = a := by unfold Int.fract; rw [f]; push_cast; ring
    unfold count; rw [f, f', liftG_fin, u]; ring

lemma count_period (hn : 0 < n) (v : Fin n → ℝ) (y : ℝ) : count (liftU hn v) (liftG hn v) (y + n) = count (liftU hn v) (liftG hn v) y + n := by
  unfold count
  rw [Int.floor_add_natCast, Int.fract_add_natCast, liftG_period]
  have : liftU hn v (⌊y⌋ + n) = liftU hn v ⌊y⌋ := by unfold liftU; rw [place_add]
  rw [this]; ring

lemma height_even (hn : 0 < n) (s : Fin n) (a : ℝ) : n * heightIn (below (evenLen n)) (mix (pointGroup n) (evenLen n)) s a = (s:ℕ) + a := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [heightIn_below (evenLen_pos hn), mix_point]
  have : below (evenLen n) s = (s:ℕ) / n := by
    unfold below evenLen
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun i : Fin n => i < s) = Iio s := by ext; simp
    rw [this, Fin.card_Iio]; ring
  rw [this]; unfold evenLen; field_simp

end lift

/-- Places and shares of `k` different levels on the circle, in order. -/
structure CircleLevels {k n : ℕ} (s : Fin k → Fin n) (a : Fin k → ℝ) : Prop where
  share : ∀ j, 0 ≤ a j ∧ a j ≤ 1
  mono : StrictMono fun j => ((s j : ℕ) : ℝ) + a j
  turn : ∀ i j, ((s i : ℕ) : ℝ) + a i < (s j : ℕ) + a j + n

/-- The blend `v` matches the levels: its difference to even weights is the same at all of them. -/
def MatchesCommon {k n : ℕ} (s : Fin k → Fin n) (a : Fin k → ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ c, ∀ j, heightIn (below (evenLen n)) (mix (pointGroup n) v) (s j) (a j) = heightIn (below (evenLen n)) (mix (pointGroup n) (evenLen n)) (s j) (a j) + c

set_option maxHeartbeats 1000000 in
/-- **The excess.** The main step, with explicit numbers: `β = f (1 - f)`. -/
lemma mean_excess {k q b n : ℕ} (hk : 0 < k) (hn : n = k * q + b) (hb : b ≤ k) {r δ η e : ℝ} (hr : (n:ℝ) = k * r) (δ0 : 0 < δ) (η0 : 0 < η) (η1 : η ≤ 1 / 2) (ηδ : 30 * η ≤ δ) (he : 10 * (k + 1) * e = η)
    (r4 : 4 ≤ r) (r1 : 100 * k ^ 2 ≤ e ^ 2 * r) (r2 : 6 * k ≤ δ * r) {s : Fin k → Fin n} {a : Fin k → ℝ} (H : CircleLevels s a) {T : Type*} [Fintype T] {ρ : T → ℝ} {V : T → Fin n → ℝ}
    (hV : IsDraw k (evenLen n) ρ V) (hm : ∀ t, MatchesCommon s a (V t)) (X : T → ℝ)
    (hX : ∀ t, X t = (n:ℝ) ^ 3 * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) - n * (r ^ 2 - 1) / 12) :
    k * r / 12 * (6 * (b / k * (1 - b / k)) - δ) ≤ ∑ t, ρ t * X t := by
  classical
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have r0 : 0 < r := by linarith
  have nr : (0:ℝ) < n := by rw [hr]; positivity
  have n0 : 0 < n := by exact_mod_cast nr
  have kn : k ≤ n := by have : (k:ℝ) ≤ n := by rw [hr]; nlinarith
                        exact_mod_cast this
  have e0 : 0 < e := by by_contra c; push Not at c; nlinarith
  have eη : 20 * e ≤ η := by nlinarith
  have e12 : e ≤ 1 / 2 := by linarith
  set β := (b:ℝ) / k * (1 - b / k) with hβ
  have β4 : β ≤ 1 / 4 := by rw [hβ]; nlinarith [sq_nonneg ((b:ℝ) / k - 1 / 2)]
  have β0 : 0 ≤ β := mul_nonneg (by positivity) (sub_nonneg.2 ((div_le_one k0).2 (by exact_mod_cast hb)))
  -- the levels on the integers
  set l : ℤ → ℝ := turn hk (n:ℝ) fun j => ((s j : ℕ) : ℝ) + a j with hl
  have L : Levels k n l := ⟨turn_mono hk H.mono H.turn, turn_add hk _ _⟩
  have fr : ∀ j, Int.fract (l (j + k)) = Int.fract (l j) := fun j => by rw [L.turn, Int.fract_add_natCast]
  have fl : ∀ j, ⌊l (j + k)⌋ = ⌊l j⌋ + n := fun j => by rw [L.turn, Int.floor_add_natCast]
  choose g hg using fun t => exists_list hk n0 kn (hV.sparse t).1 (hV.sparse t).2
  set u : T → ℤ → ℝ := fun t => liftU n0 (V t) with hu
  have M : ∀ t, ∃ c, Match (u t) (liftG n0 (V t)) l c := fun t => by
    obtain ⟨c, hc⟩ := hm t
    refine ⟨n * c, all_of_turn hk (fun j => ?_) 0 fun m hm => ?_⟩
    · rw [L.turn, count_period]; constructor <;> intro h <;> linarith
    · have : l ((m:ℤ) + 0) = ((s ⟨m, hm⟩ : ℕ) : ℝ) + a ⟨m, hm⟩ := by rw [add_zero, hl]; exact turn_fin hk _ _ ⟨m, hm⟩
      rw [this, count_lift n0 (hV.sparse t).1.2 _ (H.share _).1 (H.share _).2, hc, mul_add, height_even n0]
  choose c hc using M
  obtain ⟨tt, htt⟩ : ∃ tt : T → ℝ, ∀ t i, X t = excess k r (tt t) (liftG n0 (V t)) (fun j => g t (j + i)) := by
    refine ⟨fun t => 1 / n * ∑ s : Fin n, (liftG n0 (V t) ((s:ℕ) + 1) - ((s:ℕ) + 1)), fun t i => ?_⟩
    have h := lawVar_lift n0 (V t) (hV.sparse t).1.2 (g t (0 + i)) (1 / n * ∑ s : Fin n, (liftG n0 (V t) ((s:ℕ) + 1) - ((s:ℕ) + 1)))
    have h' := excess_eq ((hg t).shift i) hr (1 / n * ∑ s : Fin n, (liftG n0 (V t) ((s:ℕ) + 1) - ((s:ℕ) + 1)))
    rw [hX, h, h', sub_self]; ring
  have X0 : ∀ t, 0 ≤ X t := fun t => by
    rw [htt t 0]; exact sum_nonneg fun j _ => by have := ((hg t).shift 0).run_pos j; positivity
  have Eu : ∀ p, ∑ t, ρ t * u t p = 1 := fun p => by
    have : ∀ t, ρ t * u t p = n * (ρ t * V t (place n0 p)) := fun t => by simp only [hu, liftU]; ring
    simp only [this, ← mul_sum, hV.mean, evenLen]; field_simp
  have uper : ∀ t p, u t (p + n) = u t p := fun t p => by simp only [hu, liftU, place_add]
  have un : ∀ t p, 0 ≤ u t p ∧ u t p ≤ n := fun t p => by
    have b1 : V t (place n0 p) ≤ 1 := by rw [← (hV.sparse t).1.2]; exact single_le_sum (fun i _ => (hV.sparse t).1.1 i) (mem_univ _)
    have b0 := (hV.sparse t).1.1 (place n0 p)
    exact ⟨mul_nonneg nr.le b0, by simp only [hu, liftU]; nlinarith⟩
  set K := e ^ 2 * r ^ 3 / 6 with hK
  have Kb : 16 * k ^ 2 * r ^ 2 ≤ K := by
    have := mul_le_mul_of_nonneg_right r1 (sq_nonneg r); rw [hK]; nlinarith [sq_nonneg ((k:ℝ) * r)]
  have K0 : 0 < K := by positivity
  by_contra no
  push Not at no
  have small : ∑ t, ρ t * X t < k * r / 8 := by
    refine no.trans_le ?_
    have : (k:ℝ) * r / 12 * (6 * β - δ) ≤ k * r / 12 * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have tm : ∀ t, X t ≤ K → ∀ j, |run (g t) j - r| ≤ e * r ∧ |u t (g t j) - r| ≤ 3 * e * r := fun t h =>
    tame (hg t) r0 e0.le e12 (by have := htt t 0; simp only [add_zero] at this; rw [← this]; exact h) hk
  -- the weight of the points with a level inside
  set Y : T → ℝ := fun t => 2 / r * ∑ j ∈ range k, u t ⌊l j⌋ with hY
  have Y0 : ∀ t, 0 ≤ Y t := fun t => mul_nonneg (by positivity) (sum_nonneg fun j _ => (un t _).1)
  have EY : ∑ t, ρ t * Y t = 2 * k / r := by
    have : ∀ t, ρ t * Y t = 2 / r * ∑ j ∈ range k, ρ t * u t ⌊l j⌋ := fun t => by simp only [hY, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun t _ => this t, ← mul_sum, sum_comm, sum_congr rfl fun (j : ℕ) _ => Eu ⌊l (j:ℤ)⌋]; simp only [sum_const, card_range, nsmul_eq_mul]; ring
  have dirty : ∀ t, X t ≤ K → ¬ Clean (u t) l → 1 ≤ Y t := fun t h nc => by
    have : ¬ ∀ m : ℕ, m < k → (Int.fract (l ((m:ℤ) + 0)) ≠ 0 → u t ⌊l ((m:ℤ) + 0)⌋ = 0) := fun c =>
      nc (all_of_turn (P := fun j => Int.fract (l j) ≠ 0 → u t ⌊l j⌋ = 0) hk (fun j => by rw [fr, fl, uper]) 0 c)
    push Not at this
    obtain ⟨m, hm, -, hu0⟩ := this
    rw [add_zero] at hu0
    obtain ⟨i, hi⟩ := (hg t).used _ hu0
    have w := abs_le.1 (tm t h i).2
    rw [hi] at w
    have half : r / 2 ≤ u t ⌊l m⌋ := by nlinarith [w.1]
    have := single_le_sum (f := fun j : ℕ => u t ⌊l j⌋) (fun j _ => (un t _).1) (mem_range.2 hm)
    calc (1:ℝ) = 2 / r * (r / 2) := by field_simp
      _ ≤ Y t := mul_le_mul_of_nonneg_left (half.trans this) (by positivity)
  -- some clean blend has a small excess, so the levels are nearly even
  obtain ⟨t0, ht0, cl0⟩ : ∃ t, X t ≤ K ∧ Clean (u t) l := by
    by_contra none
    push Not at none
    have each : ∀ t, 1 ≤ X t / K + Y t := fun t => by
      rcases le_or_gt (X t) K with h | h
      · have := dirty t h (none t h); have := div_nonneg (X0 t) K0.le; linarith
      · have : 1 < X t / K := (one_lt_div K0).2 h
        linarith [Y0 t]
    have sum : (1:ℝ) ≤ (∑ t, ρ t * X t) / K + 2 * k / r := by
      rw [← EY, ← hV.law.2, sum_div, ← sum_add_distrib]
      exact sum_le_sum fun t _ => by have := mul_le_mul_of_nonneg_left (each t) (hV.law.1 t); calc _ = ρ t * 1 := (mul_one _).symm
                                                                                               _ ≤ _ := this
                                                                                               _ = _ := by ring
    have a1 : (∑ t, ρ t * X t) / K ≤ 1 / 4 := by
      rw [div_le_iff₀ K0]; nlinarith [mul_pos k0 r0, mul_le_mul k1 r4 (by norm_num) k0.le]
    have e2 : e ^ 2 ≤ 1 := by nlinarith
    have big : 100 * (k:ℝ) ^ 2 ≤ r := r1.trans ((mul_le_mul_of_nonneg_right e2 r0.le).trans (by rw [one_mul]))
    have a2 : 2 * (k:ℝ) / r ≤ 1 / 4 := by rw [div_le_iff₀ r0]; nlinarith
    linarith
  have ev : ∀ j, |l (j + 1) - l j - r| ≤ 3 * e * r := fun j => by
    obtain ⟨i, hi⟩ := (hg t0).cells hk L (hc t0) cl0
    rw [← (hi j).2.2]; exact (tm t0 ht0 _).2
  -- one phase
  obtain ⟨α, z, hz⟩ : ∃ (α : ℝ) (z : ℤ → ℤ), ∀ j, |l j - α - z j| ≤ η := by
    by_cases mid : ∃ j, η ≤ Int.fract (l j) ∧ Int.fract (l j) ≤ 1 - η
    · obtain ⟨j, lo, hi⟩ := mid
      obtain ⟨t, ut, hXt⟩ : ∃ t, u t ⌊l j⌋ ≠ 0 ∧ X t ≤ K := by
        by_contra none
        push Not at none
        have each : ∀ t, ρ t * (K / n * u t ⌊l j⌋) ≤ ρ t * X t := fun t => mul_le_mul_of_nonneg_left (by
          by_cases h : u t ⌊l j⌋ = 0
          · rw [h, mul_zero]; exact X0 t
          · calc K / n * u t ⌊l j⌋ ≤ K / n * n := mul_le_mul_of_nonneg_left (un t _).2 (by positivity)
              _ = K := by field_simp
              _ ≤ X t := (none t h).le) (hV.law.1 t)
        have := sum_le_sum fun t (_ : t ∈ univ) => each t
        have e1 : ∑ t, ρ t * (K / n * u t ⌊l j⌋) = K / n := by
          have : ∀ t, ρ t * (K / n * u t ⌊l j⌋) = K / n * (ρ t * u t ⌊l j⌋) := fun t => by ring
          simp only [this, ← mul_sum, Eu, mul_one]
        rw [e1, div_le_iff₀ nr] at this
        have : K < k * r / 8 * n := this.trans_lt (mul_lt_mul_of_pos_right small nr)
        rw [hr] at this; nlinarith [sq_nonneg ((k:ℝ) * r)]
      obtain ⟨i, hi'⟩ := (hg t).used _ ut
      have ph := fun m hm => ((hg t).shift i).phase (l := fun x => l (x + j)) (fun x => hc t (x + j)) r0 e0.le η0 he.le (fun x => ⟨by have := (tm t hXt (x + i)).1; unfold run at this ⊢; rwa [show x + i + 1 = x + 1 + i by ring] at this, (tm t hXt (x + i)).2⟩)
        (fun x => by have := ev (x + j); rwa [show x + j + 1 = x + 1 + j by ring] at this) (by show g t (0 + i) = ⌊l (0 + j)⌋; rw [zero_add, zero_add, hi']) (by rw [zero_add]; exact lo) (by rw [zero_add]; exact hi) m hm
      have all := all_of_turn (P := fun x => |Int.fract (l x) - Int.fract (l j)| ≤ η) hk (fun x => by rw [fr]) j (fun m hm => by have := ph m hm; simpa using this)
      refine ⟨Int.fract (l j), fun x => ⌊l x⌋, fun x => ?_⟩
      have := all x
      have e1 : l x - Int.fract (l j) - ⌊l x⌋ = Int.fract (l x) - Int.fract (l j) := by unfold Int.fract; ring
      rw [e1]; exact this
    · push Not at mid
      refine ⟨0, fun x => round (l x), fun x => ?_⟩
      rw [sub_zero, abs_sub_round_eq_min]
      rcases le_or_gt η (Int.fract (l x)) with h | h
      · exact (min_le_right _ _).trans (by linarith [mid x h])
      · exact (min_le_left _ _).trans h.le
  -- the bound for each blend, and the mean
  set C := (k:ℝ) * r / 2 * β - k * r * δ / 24 with hC
  have goal : (k:ℝ) * r / 12 * (6 * β - δ) = C - k * r * δ / 24 := by rw [hC]; ring
  have E0 : 0 ≤ ∑ t, ρ t * X t := sum_nonneg fun t _ => mul_nonneg (hV.law.1 t) (X0 t)
  have C0 : 0 < C := by have : 0 < (k:ℝ) * r * δ := by positivity
                        linarith
  have C8 : C ≤ k * r / 8 := by
    have := mul_le_mul_of_nonneg_left β4 (show 0 ≤ (k:ℝ) * r / 2 by positivity); have : 0 < (k:ℝ) * r * δ := by positivity
    linarith
  have CK : C ≤ K := by nlinarith [mul_le_mul k1 r4 (by norm_num) k0.le]
  have clean : ∀ t, X t ≤ K → Clean (u t) l → C ≤ X t := fun t h cl => by
    obtain ⟨i, hi⟩ := (hg t).clean_bound hk L (hc t) cl hn hb (t := tt t) hr r0 e0.le e12 η0 (by linarith) z hz fun i => by rw [← htt t i]; exact h
    rw [← htt t i] at hi
    refine le_trans ?_ hi
    have e1 : 2 * (k:ℝ) * (b / k) * (1 - b / k) = 2 * k * β := by rw [hβ]; ring
    rw [e1]
    have p1 := mul_le_mul_of_nonneg_left β4 k0.le
    have p2 := mul_nonneg η0.le (mul_nonneg k0.le β0)
    have p3 := mul_pos k0 η0
    have p4 := mul_le_mul_of_nonneg_left β4 p3.le
    have p5 := mul_le_mul_of_nonneg_left (show e ≤ η by linarith) k0.le
    have w1 : (1 - η) * (2 * k * β) - 4 * k * η ≤ k / 2 := by linarith
    have w2 : 2 * k * β - 9 / 2 * (k * η) ≤ (1 - η) * (2 * k * β) - 4 * k * η := by linarith
    have p6 := mul_le_mul_of_nonneg_left w1 e0.le
    have w3 : 2 * k * β - 5 * (k * η) ≤ (1 - e) * ((1 - η) * (2 * k * β) - 4 * k * η) := by
      set x := (1 - η) * (2 * k * β) - 4 * k * η
      linarith
    have w4 := mul_le_mul_of_nonneg_left w3 (show 0 ≤ r / 4 by positivity)
    have w5 : (k:ℝ) * r * (30 * η) ≤ k * r * δ := mul_le_mul_of_nonneg_left ηδ (by positivity)
    have w6 : (1 - e) * (r / 4) * ((1 - η) * (2 * k * β) - 4 * k * η) = r / 4 * ((1 - e) * ((1 - η) * (2 * k * β) - 4 * k * η)) := by ring
    rw [hC, w6]
    refine le_trans ?_ w4
    linarith
  have each : ∀ t, C * (1 - Y t) ≤ X t := fun t => by
    have := mul_nonneg C0.le (Y0 t)
    rcases le_or_gt (X t) K with h | h
    · by_cases cl : Clean (u t) l
      · linarith [clean t h cl]
      · have := mul_nonneg C0.le (sub_nonneg.2 (dirty t h cl)); linarith [X0 t]
    · linarith
  have fin : C * (1 - 2 * k / r) ≤ ∑ t, ρ t * X t := by
    have : C * (1 - 2 * k / r) = ∑ t, ρ t * (C * (1 - Y t)) := by
      have e1 : ∀ t, ρ t * (C * (1 - Y t)) = C * (ρ t - ρ t * Y t) := fun t => by ring
      simp only [e1, ← mul_sum, sum_sub_distrib, EY, hV.law.2]
    rw [this]; exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hV.law.1 t)
  have last : C * (2 * k / r) ≤ k ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_right C8 (by positivity)).trans (le_of_eq ?_); field_simp; norm_num
  have : (k:ℝ) * (6 * k) ≤ k * (δ * r) := mul_le_mul_of_nonneg_left r2 k0.le
  rw [goal] at no
  linarith

/-- **No common levels.** Take `n = kq + b` points at equal distances, with `b ≤ k`, and let `f = b / k`. For large `q` every random blend of at most `k` groups with mean `w` that matches any `k` common
levels has a mean squared distance of at least `(1 + (6 f (1 - f) - 1 - δ) k² / n²) / (12 k²)`. -/
theorem no_common_levels {k b : ℕ} (hk : 0 < k) (hb : b ≤ k) {δ : ℝ} (hδ : 0 < δ) : ∃ Q : ℕ, ∀ q ≥ Q, ∀ n, n = k * q + b → ∀ (s : Fin k → Fin n) (a : Fin k → ℝ), CircleLevels s a →
    ∀ (T : Type) [Fintype T] (ρ : T → ℝ) (V : T → Fin n → ℝ), IsDraw k (evenLen n) ρ V → (∀ t, MatchesCommon s a (V t)) →
      (1 + (6 * (b / k * (1 - b / k)) - 1 - δ) * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2)) ≤ ∑ t, ρ t * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set η := min (1 / 2) (δ / 30) with hη
  have η0 : 0 < η := lt_min (by norm_num) (by positivity)
  set e := η / (10 * (k + 1)) with he
  have e0 : 0 < e := by positivity
  obtain ⟨Q, hQ⟩ := exists_nat_ge (4 + 100 * k ^ 2 / e ^ 2 + 6 * k / δ)
  refine ⟨Q, fun q hq n hn s a H T _ ρ V hV hm => ?_⟩
  set r : ℝ := n / k with hr
  have nk : (n:ℝ) = k * r := by rw [hr]; field_simp
  have rq : (q:ℝ) ≤ r := by
    rw [hr, le_div_iff₀ k0, hn]; push_cast; have : (0:ℝ) ≤ b := by positivity
    linarith
  have Qq : (Q:ℝ) ≤ q := by exact_mod_cast hq
  have p1 : 0 ≤ 100 * (k:ℝ) ^ 2 / e ^ 2 := by positivity
  have p2 : 0 ≤ 6 * (k:ℝ) / δ := by positivity
  have r4 : 4 ≤ r := by linarith
  have h := mean_excess hk hn hb nk hδ η0 (min_le_left _ _) (by have := min_le_right (1 / 2) (δ / 30); linarith) (e := e) (by rw [he]; field_simp) r4
    (by have : 100 * (k:ℝ) ^ 2 / e ^ 2 ≤ r := by linarith
        rw [div_le_iff₀ (by positivity)] at this; linarith)
    (by have : 6 * (k:ℝ) / δ ≤ r := by linarith
        rw [div_le_iff₀ hδ] at this; linarith) H hV hm _ fun t => rfl
  have r0 : 0 < r := by linarith
  have e1 : ∀ t, ρ t * ((n:ℝ) ^ 3 * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) - n * (r ^ 2 - 1) / 12) =
      (n:ℝ) ^ 3 * (ρ t * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n))) - n * (r ^ 2 - 1) / 12 * ρ t := fun t => by ring
  simp only [e1, sum_sub_distrib, ← mul_sum, hV.law.2, mul_one] at h
  set E := ∑ t, ρ t * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n))
  have n3 : (0:ℝ) < (n:ℝ) ^ 3 := by rw [nk]; positivity
  refine le_of_mul_le_mul_left ?_ n3
  have e2 : (n:ℝ) ^ 3 * ((1 + (6 * (b / k * (1 - b / k)) - 1 - δ) * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2))) = n * (r ^ 2 - 1) / 12 + k * r / 12 * (6 * (b / k * (1 - b / k)) - δ) := by
    rw [nk]; field_simp; ring
  rw [e2]; linarith

/-- For `b = ⌊k / 2⌋` the factor exceeds one: for every `k ≥ 2` no choice of `k` common levels reaches the constant of the conjecture. -/
theorem no_common_levels_half {k : ℕ} (hk : 2 ≤ k) : ∃ Q : ℕ, ∀ q ≥ Q, ∀ n, n = k * q + k / 2 → ∀ (s : Fin k → Fin n) (a : Fin k → ℝ), CircleLevels s a →
    ∀ (T : Type) [Fintype T] (ρ : T → ℝ) (V : T → Fin n → ℝ), IsDraw k (evenLen n) ρ V → (∀ t, MatchesCommon s a (V t)) →
      (1 + 1 / 4 * (k ^ 2 / n ^ 2)) * (1 / (12 * k ^ 2)) ≤ ∑ t, ρ t * lawVar (below (evenLen n)) (mix (pointGroup n) (V t)) (mix (pointGroup n) (evenLen n)) := by
  obtain ⟨Q, hQ⟩ := no_common_levels (k := k) (b := k / 2) (by omega) (by omega) (δ := 1 / 12) (by norm_num)
  refine ⟨Q, fun q hq n hn s a H T _ ρ V hV hm => le_trans ?_ (hQ q hq n hn s a H T ρ V hV hm)⟩
  have k0 : (0:ℝ) < k := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (2:ℝ) / 9 ≤ ((k / 2 : ℕ) : ℝ) / k * (1 - ((k / 2 : ℕ) : ℝ) / k) := by
    have e : ((k / 2 : ℕ) : ℝ) / k * (1 - ((k / 2 : ℕ) : ℝ) / k) = ((k / 2 : ℕ) : ℝ) * (k - ((k / 2 : ℕ) : ℝ)) / k ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : (1:ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k / 2 by omega)
    rcases Nat.even_or_odd' k with ⟨m, h | h⟩
    · have : (k:ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show k = 2 * (k / 2) by omega)
      nlinarith
    · have : (k:ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = 2 * (k / 2) + 1 by omega)
      nlinarith
  have : 0 ≤ (k:ℝ) ^ 2 / n ^ 2 := by positivity
  nlinarith

end Common
end BlendAudit
