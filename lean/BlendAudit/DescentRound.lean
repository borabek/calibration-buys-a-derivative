import BlendAudit.CellFrame
import BlendAudit.TwoOrders
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rounding along directions that cost little

Many numbers between 0 and 1 are moved until few are left strictly between. Some linear conditions stay fixed. Among the free directions there is always one along which the squared error grows no faster than twice its diagonal part, if there are at most half as many conditions as numbers.
Along it the squared error plus `2 ∑ d y (1 - y)` is concave, so one of the two ways does not increase it.
-/

open Finset MeasureTheory Module

namespace BlendAudit

variable {G : Type*} [Fintype G] [DecidableEq G]

lemma Nice.sq {f : ℝ → ℝ} (hf : Nice f) : Nice fun t => f t ^ 2 := by simpa only [pow_two] using hf.mul hf

lemma itg_const_mul (c : ℝ) (f : ℝ → ℝ) : itg (fun t => c * f t) = c * itg f := intervalIntegral.integral_const_mul _ _

/-- **A cheap direction.** -/
lemma cheap_direction {R : Type*} [Fintype R] (B : Finset G) (B0 : B.Nonempty) (κ : R → (G → ℝ) →ₗ[ℝ] ℝ) (hR : 2 * Fintype.card R ≤ B.card)
    {c : G → ℝ → ℝ} (nc : ∀ g, Nice (c g)) {d : G → ℝ} (d0 : ∀ g, 0 < d g) (hd : ∀ g, itg (fun t => c g t ^ 2) ≤ d g) :
    ∃ u : G → ℝ, u ≠ 0 ∧ (∀ g ∉ B, u g = 0) ∧ (∀ j, κ j u = 0) ∧ itg (fun t => (∑ g, u g * c g t) ^ 2) ≤ 2 * ∑ g, d g * u g ^ 2 := by
  let E := EuclideanSpace ℝ B
  let ext : E →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun x g => if h : g ∈ B then x ⟨g, h⟩ / √(d g) else 0
      map_add' := fun x y => by
        ext g; by_cases h : g ∈ B
        · simp only [h, dif_pos, Pi.add_apply]; exact add_div _ _ _
        · simp [h]
      map_smul' := fun a x => by
        ext g; by_cases h : g ∈ B
        · simp only [h, dif_pos, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact mul_div_assoc _ _ _
        · simp [h] }
  let V : Submodule ℝ E := LinearMap.ker ((LinearMap.pi κ).comp ext)
  let e := stdOrthonormalBasis ℝ V
  have dimV : B.card ≤ finrank ℝ V + Fintype.card R := by
    have a := LinearMap.finrank_range_add_finrank_ker ((LinearMap.pi κ).comp ext)
    have b : finrank ℝ (LinearMap.range ((LinearMap.pi κ).comp ext)) ≤ Fintype.card R := (Submodule.finrank_le _).trans (by simp)
    have c : finrank ℝ E = B.card := by simp [E]
    rw [c] at a; change _ + finrank ℝ V = _ at a; omega
  have Bpos := B0.card_pos
  have rpos : 0 < finrank ℝ V := by omega
  have sq : ∀ g, √(d g) ≠ 0 := fun g => (Real.sqrt_pos.2 (d0 g)).ne'
  have onB : ∀ (φ : G → ℝ) , (∀ g ∉ B, φ g = 0) → ∑ g, φ g = ∑ g : B, φ g := fun φ h => by
    rw [← sum_subset (subset_univ B) fun g _ hg => h g hg, ← sum_coe_sort]
  have norm : ∀ x : E, ∑ g, d g * ext x g ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, onB _ fun g hg => by simp [ext, hg]]
    refine sum_congr rfl fun g _ => ?_
    simp only [ext, LinearMap.coe_mk, AddHom.coe_mk, g.2, dif_pos, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (d0 _).le]
    have := (d0 g).ne'; field_simp
  let x : ℝ → E := fun t => WithLp.toLp 2 fun g => c g t / √(d g)
  have pair : ∀ (y : E) t, ∑ g, ext y g * c g t = inner ℝ y (x t) := fun y t => by
    rw [onB _ fun g hg => by simp [ext, hg], PiLp.inner_apply]
    refine sum_congr rfl fun g _ => ?_
    simp only [ext, x, LinearMap.coe_mk, AddHom.coe_mk, g.2, dif_pos, RCLike.inner_apply, conj_trivial]; ring
  by_contra hc
  push Not at hc
  have big : ∀ i, 2 < itg fun t => (∑ g, ext (e i : E) g * c g t) ^ 2 := fun i => by
    have n1 : ‖(e i : E)‖ = 1 := e.norm_eq_one i
    have h := hc (ext (e i : E)) (fun h0 => by have := norm (e i : E); rw [h0, n1] at this; simp at this) (fun g hg => by simp [ext, hg])
      (fun j => by have := (e i).2; rw [LinearMap.mem_ker] at this; exact congrFun this j)
    rw [norm, n1] at h; linarith
  have nI : ∀ i, Nice fun t => (∑ g, ext (e i : E) g * c g t) ^ 2 := fun i => (Nice.sum _ fun g _ => (Nice.const _).mul (nc g)).sq
  have low : 2 * (finrank ℝ V : ℝ) < ∑ i, itg fun t => (∑ g, ext (e i : E) g * c g t) ^ 2 := by
    have : Nonempty (Fin (finrank ℝ V)) := ⟨⟨0, rpos⟩⟩
    calc 2 * (finrank ℝ V : ℝ) = ∑ _i : Fin (finrank ℝ V), (2:ℝ) := by simp [mul_comm]
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun i _ => big i
  have on : Orthonormal ℝ fun i => (e i : E) := e.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have up : ∑ i, (itg fun t => (∑ g, ext (e i : E) g * c g t) ^ 2) ≤ B.card := by
    rw [← itg_sum _ fun i _ => nI i]
    have nx : ∀ g : B, Nice fun t => (1 / d g) * c g t ^ 2 := fun g => (Nice.const _).mul (nc g).sq
    calc _ ≤ itg fun t => ∑ g : B, (1 / d g) * c g t ^ 2 := by
          refine itg_mono (Nice.sum _ fun i _ => nI i) (Nice.sum _ fun g _ => nx g) fun t => ?_
          simp only [pair]
          have b := on.sum_inner_products_le (s := univ) (x := x t)
          simp only [Real.norm_eq_abs, sq_abs] at b
          refine b.trans (le_of_eq ?_)
          rw [EuclideanSpace.norm_sq_eq]
          refine sum_congr rfl fun g _ => ?_
          simp only [x, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (d0 _).le]; ring
      _ = ∑ g : B, (1 / d g) * itg fun t => c g t ^ 2 := by
          rw [itg_sum _ fun g _ => nx g]; exact sum_congr rfl fun g _ => itg_const_mul _ _
      _ ≤ ∑ _g : B, (1:ℝ) := sum_le_sum fun g _ => by rw [one_div, inv_mul_le_iff₀ (d0 g), mul_one]; exact hd g
      _ = B.card := by simp
  have : (2 * finrank ℝ V : ℝ) ≥ B.card := by exact_mod_cast (by omega : B.card ≤ 2 * finrank ℝ V)
  linarith

/-- The numbers strictly between 0 and 1. -/
noncomputable def alive (y : G → ℝ) : Finset G := univ.filter fun g => y g ≠ 0 ∧ y g ≠ 1

lemma mem_alive {y : G → ℝ} {g : G} : g ∈ alive y ↔ y g ≠ 0 ∧ y g ≠ 1 := by simp [alive]

/-- **Going down.** At most `M` numbers stay strictly between 0 and 1, and the error plus `2 ∑ d y (1 - y)` does not grow. -/
lemma descent {R : Type*} [Fintype R] (κ : R → (G → ℝ) →ₗ[ℝ] ℝ) {M : ℕ} (hR : 2 * Fintype.card R ≤ M + 1)
    {F c : G → ℝ → ℝ} (nF : ∀ g, Nice (F g)) (nc : ∀ g, Nice (c g)) {m : ℝ → ℝ} (nm : Nice m) {d : G → ℝ} (d0 : ∀ g, 0 < d g) (hd : ∀ g, itg (fun t => c g t ^ 2) ≤ d g)
    {y₀ : G → ℝ} (b₀ : ∀ g, 0 ≤ y₀ g ∧ y₀ g ≤ 1)
    (link : ∀ u : G → ℝ, (∀ g ∉ alive y₀, u g = 0) → (∀ j, κ j u = 0) → ∀ t, ∑ g, u g * F g t = ∑ g, u g * c g t) :
    ∃ y : G → ℝ, (∀ g, 0 ≤ y g ∧ y g ≤ 1) ∧ (∀ g ∉ alive y₀, y g = y₀ g) ∧ (∀ j, κ j y = κ j y₀) ∧ (alive y).card ≤ M ∧
      itg (fun t => (∑ g, y g * F g t - m t) ^ 2) + 2 * ∑ g, d g * (y g * (1 - y g)) ≤ itg (fun t => (∑ g, y₀ g * F g t - m t) ^ 2) + 2 * ∑ g, d g * (y₀ g * (1 - y₀ g)) := by
  suffices H : ∀ n : ℕ, ∀ y : G → ℝ, (alive y).card ≤ n → (∀ g, 0 ≤ y g ∧ y g ≤ 1) → (∀ g ∉ alive y₀, y g = y₀ g) → (∀ j, κ j y = κ j y₀) →
      ∃ z : G → ℝ, (∀ g, 0 ≤ z g ∧ z g ≤ 1) ∧ (∀ g ∉ alive y₀, z g = y₀ g) ∧ (∀ j, κ j z = κ j y₀) ∧ (alive z).card ≤ M ∧
        itg (fun t => (∑ g, z g * F g t - m t) ^ 2) + 2 * ∑ g, d g * (z g * (1 - z g)) ≤ itg (fun t => (∑ g, y g * F g t - m t) ^ 2) + 2 * ∑ g, d g * (y g * (1 - y g)) from
    H _ y₀ le_rfl b₀ (fun _ _ => rfl) fun _ => rfl
  intro n
  induction n with
  | zero => exact fun y hy b o k => ⟨y, b, o, k, by omega, le_rfl⟩
  | succ n ih =>
    intro y hy b o k
    by_cases small : (alive y).card ≤ M
    · exact ⟨y, b, o, k, small, le_rfl⟩
    push Not at small
    have sub : ∀ g ∉ alive y₀, g ∉ alive y := fun g hg h => hg (by rw [mem_alive] at h ⊢; rwa [o g hg] at h)
    obtain ⟨u, u0, uB, uκ, uq⟩ := cheap_direction (alive y) (card_pos.1 (by omega)) κ (by omega) nc d0 hd
    have uF := link u (fun g hg => uB g (sub g hg)) uκ
    let a : ℝ → ℝ := fun t => ∑ g, y g * F g t - m t
    let w : ℝ → ℝ := fun t => ∑ g, u g * c g t
    have na : Nice a := (Nice.sum _ fun g _ => (Nice.const _).mul (nF g)).sub nm
    have nw : Nice w := Nice.sum _ fun g _ => (Nice.const _).mul (nc g)
    let L := 2 * itg (fun t => a t * w t) + 2 * ∑ g, d g * (u g * (1 - 2 * y g))
    let C := itg (fun t => w t ^ 2) - 2 * ∑ g, d g * u g ^ 2
    have C0 : C ≤ 0 := by simp only [C, w]; linarith
    have expand : ∀ τ : ℝ, itg (fun t => (∑ g, (y g + τ * u g) * F g t - m t) ^ 2) + 2 * ∑ g, d g * ((y g + τ * u g) * (1 - (y g + τ * u g))) =
        itg (fun t => a t ^ 2) + 2 * ∑ g, d g * (y g * (1 - y g)) + τ * L + τ ^ 2 * C := fun τ => by
      have e1 : ∀ t, (∑ g, (y g + τ * u g) * F g t - m t) ^ 2 = a t ^ 2 + (2 * τ * (a t * w t) + τ ^ 2 * w t ^ 2) := fun t => by
        have : ∑ g, (y g + τ * u g) * F g t = ∑ g, y g * F g t + τ * w t := by
          simp only [w, ← uF t, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun g _ => by ring
        rw [this]; simp only [a]; ring
      have e2 : ∑ g, d g * ((y g + τ * u g) * (1 - (y g + τ * u g))) = ∑ g, d g * (y g * (1 - y g)) + τ * ∑ g, d g * (u g * (1 - 2 * y g)) - τ ^ 2 * ∑ g, d g * u g ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => by ring
      simp only [e1]
      rw [itg_add na.sq (((Nice.const (2 * τ)).mul (na.mul nw)).add ((Nice.const (τ ^ 2)).mul nw.sq)), itg_add ((Nice.const (2 * τ)).mul (na.mul nw)) ((Nice.const (τ ^ 2)).mul nw.sq),
        itg_const_mul, itg_const_mul, e2]
      simp only [L, C]; ring
    obtain ⟨s, s1, sL⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * L ≤ 0 := by
      rcases le_total L 0 with h | h
      · exact ⟨1, by norm_num, by linarith⟩
      · exact ⟨-1, by norm_num, by linarith⟩
    have s0 : s ≠ 0 := fun h => by simp [h] at s1
    obtain ⟨g₀, hg₀⟩ : ∃ g, u g ≠ 0 := by by_contra h; push Not at h; exact u0 (funext h)
    obtain ⟨τ, τ0, pos, i, i0, i1⟩ := exists_step (ι := G ⊕ G) (Sum.elim y fun g => 1 - y g) (Sum.elim (fun g => s * u g) fun g => -(s * u g))
      (by rintro (g | g); exacts [(b g).1, by simpa using (b g).2])
      (by rintro (g | g) h
          · simp only [Sum.elim_inl] at h ⊢; rw [uB g fun q => (mem_alive.1 q).1 h, mul_zero]
          · simp only [Sum.elim_inr] at h ⊢; rw [uB g fun q => (mem_alive.1 q).2 (by linarith), mul_zero, neg_zero])
      (by rcases lt_or_gt_of_ne (mul_ne_zero s0 hg₀) with h | h
          · exact ⟨.inl g₀, h⟩
          · exact ⟨.inr g₀, by simpa using h⟩)
    let z : G → ℝ := fun g => y g + (τ * s) * u g
    have off : ∀ g ∉ alive y, z g = y g := fun g hg => by simp only [z, uB g hg, mul_zero, add_zero]
    have zb : ∀ g, 0 ≤ z g ∧ z g ≤ 1 := fun g => by
      have p := pos (.inl g); have q := pos (.inr g)
      simp only [Sum.elim_inl, Sum.elim_inr] at p q
      simp only [z]; constructor <;> nlinarith
    have szy : alive z ⊆ alive y := fun g hg => by
      by_contra h; rw [mem_alive, off g h] at hg; exact h (mem_alive.2 hg)
    have lt : (alive z).card < (alive y).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨szy, fun eq => ?_⟩)
      rcases i with g | g
      · simp only [Sum.elim_inl] at i0 i1
        have zg : z g = 0 := by simp only [z]; linarith
        have : g ∉ alive y := by rw [← eq, mem_alive]; exact fun h => h.1 zg
        exact i0 (by rw [← off g this, zg])
      · simp only [Sum.elim_inr] at i0 i1
        have zg : z g = 1 := by simp only [z]; linarith
        have : g ∉ alive y := by rw [← eq, mem_alive]; exact fun h => h.2 zg
        exact i0 (by rw [← off g this, zg]; ring)
    have zk : ∀ j, κ j z = κ j y₀ := fun j => by
      have : z = y + (τ * s) • u := by ext g; simp [z]
      rw [this, map_add, map_smul, uκ j, smul_zero, add_zero, k j]
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := ih z (by omega) zb (fun g hg => (off g (sub g hg)).trans (o g hg)) zk
    refine ⟨v, v1, v2, v3, v4, v5.trans ?_⟩
    have := expand (τ * s)
    simp only [z]; rw [this]
    have q1 : τ * s * L ≤ 0 := by have := mul_nonneg τ0.le (neg_nonneg.2 sL); nlinarith
    have q2 : (τ * s) ^ 2 * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) C0
    simp only [a]; linarith

omit [DecidableEq G] in
/-- Consecutive steps of an increasing row add up to at most its range. -/
lemma steps_le {n : ℕ} (α β : Fin (n + 1) → ℝ) (up : ∀ i, α i ≤ β i) (next : ∀ i j, i < j → β i ≤ α j) : ∑ i, (β i - α i) ≤ β (Fin.last n) - α 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have a := ih (fun i => α i.castSucc) (fun i => β i.castSucc) (fun i => up _) fun i j h => next _ _ (by simpa using h)
    have b := next (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last _)
    simp only [Fin.castSucc_zero] at a; linarith

/-- **Cells of one list.** The weights `h` are cut into `N + 1` equal cells along the list. A row that increases along the list by at most `p` is close to one value per cell. -/
lemma list_cells {n : ℕ} (r : G ≃ Fin n) {h : G → ℝ} (h0 : ∀ g, 0 ≤ h g) (H0 : 0 < ∑ g, h g) (N : ℕ) :
    ∃ (θ : Fin (N + 1) → G → ℝ) (lo hi : Fin (N + 1) → G), (∀ g, h g ≠ 0 → ∑ i, θ i g = 1) ∧
      ∀ (f : G → ℝ) (p : ℝ), (∀ a b, r a ≤ r b → f a ≤ f b) → (∀ a b, f a - f b ≤ p) →
        ∑ g, h g * (f g - ∑ i, θ i g * ((f (lo i) + f (hi i)) / 2)) ^ 2 ≤ (∑ g, h g) * p ^ 2 / (4 * (N + 1)) := by
  set H := ∑ g, h g with hH
  have w : IsBlend fun g => h g / H := ⟨fun g => div_nonneg (h0 g) H0.le, by rw [← sum_div, ← hH, div_self H0.ne']⟩
  obtain ⟨X, X0, X1, Xw, Xo⟩ := exists_cells r w (N + 1)
  have K0 : (0:ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have ne : ∀ i, (univ.filter fun g => X i g ≠ 0).Nonempty := fun i => by
    by_contra h; rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have := X1 i; rw [sum_eq_zero fun g hg => by simpa using h hg] at this; exact zero_ne_one this
  choose lo hlo lomin using fun i => exists_min_image _ (fun g => r g) (ne i)
  choose hi hhi himax using fun i => exists_max_image _ (fun g => r g) (ne i)
  simp only [mem_filter, mem_univ, true_and] at hlo hhi lomin himax
  refine ⟨fun i g => X i g / ((N + 1 : ℕ) * (h g / H)), lo, hi, fun g hg => ?_, fun f p mono osc => ?_⟩
  · rw [← sum_div, Xw, div_self (mul_ne_zero K0.ne' (div_ne_zero hg H0.ne'))]
  set b : Fin (N + 1) → ℝ := fun i => (f (lo i) + f (hi i)) / 2 with hb
  have point : ∀ g, h g * (f g - ∑ i, X i g / ((N + 1 : ℕ) * (h g / H)) * b i) ^ 2 ≤ ∑ i, H / (N + 1 : ℕ) * (X i g * ((f (hi i) - f (lo i)) ^ 2 / 4)) := fun g => by
    by_cases hg : h g = 0
    · rw [hg, zero_mul]; exact sum_nonneg fun i _ => by have := X0 i g; positivity
    have gp : 0 < h g := lt_of_le_of_ne (h0 g) (Ne.symm hg)
    set θ : Fin (N + 1) → ℝ := fun i => X i g / ((N + 1 : ℕ) * (h g / H)) with hθ
    have θ0 : ∀ i, 0 ≤ θ i := fun i => div_nonneg (X0 i g) (by positivity)
    have θ1 : ∑ i, θ i = 1 := by simp only [hθ]; rw [← sum_div, Xw, div_self (by positivity)]
    have e : f g - ∑ i, θ i * b i = ∑ i, θ i * (f g - b i) := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, θ1, one_mul]
    have j : (∑ i, θ i * (f g - b i)) ^ 2 ≤ ∑ i, θ i * (f g - b i) ^ 2 := by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => √(θ i)) fun i => √(θ i) * (f g - b i)
      simp only [← mul_assoc, Real.mul_self_sqrt (θ0 _), Real.sq_sqrt (θ0 _), mul_pow, θ1, one_mul] at cs
      exact cs
    rw [e]
    calc _ ≤ h g * ∑ i, θ i * (f g - b i) ^ 2 := mul_le_mul_of_nonneg_left j gp.le
      _ = ∑ i, H / (N + 1 : ℕ) * (X i g * (f g - b i) ^ 2) := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          simp only [hθ]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hx : X i g = 0
          · simp [hx]
          refine mul_le_mul_of_nonneg_left ?_ (X0 i g)
          have a := mono _ _ (lomin i g hx); have c := mono _ _ (himax i g hx)
          simp only [hb]; nlinarith
  have total : ∑ i, (f (hi i) - f (lo i)) ≤ p :=
    (steps_le (fun i => f (lo i)) (fun i => f (hi i)) (fun i => mono _ _ (lomin i _ (hhi i))) fun i j ij => mono _ _ (Xo i j ij _ _ (hhi i) (hlo j))).trans (osc _ _)
  have d0 : ∀ i, 0 ≤ f (hi i) - f (lo i) := fun i => sub_nonneg.2 (mono _ _ (lomin i _ (hhi i)))
  have sq : ∑ i, (f (hi i) - f (lo i)) ^ 2 ≤ p ^ 2 :=
    (sum_sq_le_sq_sum_of_nonneg fun i _ => d0 i).trans (pow_le_pow_left₀ (sum_nonneg fun i _ => d0 i) total 2)
  calc _ ≤ ∑ g, ∑ i, H / (N + 1 : ℕ) * (X i g * ((f (hi i) - f (lo i)) ^ 2 / 4)) := sum_le_sum fun g _ => point g
    _ = H / (N + 1 : ℕ) * ((∑ i, (f (hi i) - f (lo i)) ^ 2) / 4) := by
        have e : ∀ i, ∑ g, H / (N + 1 : ℕ) * (X i g * ((f (hi i) - f (lo i)) ^ 2 / 4)) = H / (N + 1 : ℕ) * ((f (hi i) - f (lo i)) ^ 2 / 4) := fun i => by
          rw [← mul_sum, ← sum_mul, X1, one_mul]
        rw [sum_comm, sum_congr rfl fun i _ => e i, ← mul_sum, ← sum_div]
    _ ≤ H / (N + 1 : ℕ) * (p ^ 2 / 4) := by gcongr
    _ = _ := by push_cast; field_simp

end BlendAudit
