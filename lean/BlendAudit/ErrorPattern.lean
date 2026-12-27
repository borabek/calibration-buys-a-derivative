import BlendAudit.DimensionError
import BlendAudit.KernelAtoms
import BlendAudit.KernelLattice
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# A pattern of errors

Finitely many points on a line with weights and errors. The errors cancel against every polynomial of low degree, so the pattern does not act on far points, but it does act on itself, at every
small scale and as strongly as the order of the kernel allows. The weights are even plus a small odd part, and the errors are the odd part times the place. The even part does not contribute by symmetry, and the
odd part gives the energy of the kernel.
-/

open Finset
open scoped Real

namespace BlendAudit

variable {d : ℕ}

/-- The signed binomial weights. -/
def binom (N j : ℕ) : ℝ := (-1) ^ (N - j) * N.choose j

lemma diff_binom (f : ℝ → ℝ) (N : ℕ) (y : ℝ) : ((fwdDiff (1:ℝ))^[N] f) y = ∑ j ∈ range (N + 1), binom N j * f (y + j) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ => ?_
  simp only [binom, zsmul_eq_mul, nsmul_eq_mul, mul_one]; push_cast; ring

/-- The weights cancel against polynomials of lower degree. -/
lemma binom_poly {N : ℕ} (Q : Polynomial ℝ) (dQ : Q.natDegree < N) : ∑ j : Fin (N + 1), binom N j * Q.eval ((j : ℕ) : ℝ) = 0 := by
  have z := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt dQ) 0
  rw [diff_binom] at z
  rw [Fin.sum_univ_eq_sum_range fun j => binom N j * Q.eval (j:ℝ)]
  simpa only [zero_add, Pi.zero_apply] using z

/-- A polynomial on a line. -/
lemma line_poly (P : MvPolynomial (Fin d) ℝ) (c e : Fin d → ℝ) : ∃ Q : Polynomial ℝ, Q.natDegree ≤ P.totalDegree ∧ ∀ t : ℝ, Q.eval t = MvPolynomial.eval (c + t • e) P := by
  refine ⟨MvPolynomial.aeval (fun i => Polynomial.C (c i) + Polynomial.C (e i) * Polynomial.X) P, ?_, fun t => ?_⟩
  · have := MvPolynomial.aeval_natDegree_le P le_rfl (fun i => Polynomial.C (c i) + Polynomial.C (e i) * Polynomial.X) (n := 1) fun i => by compute_degree
    simpa only [mul_one] using this
  · rw [← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, MvPolynomial.eval_eq']
    refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_prod, map_pow, Polynomial.coe_evalRingHom, Polynomial.algebraMap_eq, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; exact prod_congr rfl fun i _ => by ring

/-- For odd order the weights are odd. -/
lemma binom_rev {N : ℕ} (hN : Odd N) (j : Fin (N + 1)) : binom N (Fin.rev j) = -binom N j := by
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.1 j.2
  have e : ((Fin.rev j : Fin (N + 1)) : ℕ) = N - j := by rw [Fin.val_rev]; omega
  have s : (-1:ℝ) ^ (N - (N - (j:ℕ))) = -(-1) ^ (N - (j:ℕ)) := by
    rw [Nat.sub_sub_self hj]
    have a : (-1:ℝ) ^ (j:ℕ) * (-1) ^ (N - (j:ℕ)) = -1 := by rw [← pow_add, Nat.add_sub_cancel' hj]; exact hN.neg_one_pow
    have b : (-1:ℝ) ^ (N - (j:ℕ)) * (-1) ^ (N - (j:ℕ)) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1:ℝ) ^ (N - (j:ℕ)) * a - (-1:ℝ) ^ (j:ℕ) * b
  simp only [binom]; rw [e, s, Nat.choose_symm hj]; ring

/-- There is a pattern of errors along the axis `i₀` that cancels against polynomials of degree at most `D` and acts on itself at every small scale, as strongly as the order `a` allows. -/
def Acts (Φ : (Fin d → ℝ) → Fin d → ℝ) (i₀ : Fin d) (a : ℝ) (D : ℕ) : Prop := ∃ (R : Type) (_ : Fintype R) (z : R → Fin d → ℝ) (ρ f : R → ℝ) (κ : ℝ), 0 < κ ∧ (∀ r, 0 < ρ r) ∧ ∑ r, ρ r = 1 ∧
  (∀ r, ‖z r‖ ≤ 1) ∧ (∀ r, |f r| ≤ 1 / 8) ∧ (∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ D → ∀ (c : Fin d → ℝ) (s : ℝ), ∑ r, ρ r * f r * MvPolynomial.eval (c + s • z r) P = 0) ∧
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∑ r, ρ r * f r * ∑ r', Φ (h • (z r - z r')) i₀ * ρ r' ≤ -κ * h ^ a

/-- A pattern does not act on far points. -/
lemma pattern_far {Φ : (Fin d → ℝ) → Fin d → ℝ} {a C : ℝ} {D : ℕ} (C0 : 0 ≤ C) (hΦ : IsField Φ a D C) (i₀ : Fin d) {R : Type} [Fintype R] {z : R → Fin d → ℝ} {ρ f : R → ℝ} (ρ0 : ∀ r, 0 < ρ r) (ρ1 : ∑ r, ρ r = 1)
    (z1 : ∀ r, ‖z r‖ ≤ 1) (f1 : ∀ r, |f r| ≤ 1 / 8) (mom : ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ D → ∀ (c : Fin d → ℝ) (s : ℝ), ∑ r, ρ r * f r * MvPolynomial.eval (c + s • z r) P = 0)
    (X c : Fin d → ℝ) (s : ℝ) (hX : InCube X) (hc : InCube c) (s0 : s ≠ 0) (s1 : |s| ≤ 1) (inc : ∀ r, InCube (c + s • z r)) :
    |∑ r, ρ r * f r * Φ (c + s • z r - X) i₀| ≤ C * |s| ^ a / (1 + ‖X - c‖ / |s|) ^ (2 * d) := by
  have l0 : 0 < |s| := abs_pos.2 s0
  obtain ⟨p, dp, hp⟩ := (hΦ.cells i₀).mono (by omega : 2 * d ≤ 2 * d + 1) le_rfl le_rfl C0 X c |s| hX hc l0 s1
  set E := C * |s| ^ a / (1 + ‖X - c‖ / |s|) ^ (2 * d) with hE
  have E0 : 0 ≤ E := by positivity
  have one : ∀ r, |Φ (X - (c + s • z r)) i₀ - MvPolynomial.eval (c + s • z r) p| ≤ E := fun r => hp _ (inc r) (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right l0.le (z1 r))
  calc _ = |∑ r, ρ r * f r * (Φ (X - (c + s • z r)) i₀ - MvPolynomial.eval (c + s • z r) p)| := by
        simp only [mul_sub, sum_sub_distrib]; rw [mom p dp, sub_zero, ← abs_neg, ← sum_neg_distrib]
        refine congrArg _ (sum_congr rfl fun r _ => ?_)
        rw [← neg_sub X, hΦ.odd, Pi.neg_apply]; ring
    _ ≤ ∑ r, ρ r * E := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => by
        rw [abs_mul, abs_mul, abs_of_pos (ρ0 r), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (ρ0 r).le
        exact (mul_le_mul ((f1 r).trans (by norm_num : (1:ℝ) / 8 ≤ 1)) (one r) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    _ = E := by rw [← sum_mul, ρ1, one_mul]

/-- **A pattern of errors** for every odd field whose kernel has a density of order `σ`. -/
theorem field_acts {σ c₁ c₂ : ℝ} {κ : (Fin d → ℝ) → ℝ} {Φ : (Fin d → ℝ) → Fin d → ℝ} (hd : 1 ≤ d) (hσ : (d:ℝ) / 2 < σ) (c1 : 0 < c₁) (spec : Spectrum σ c₁ c₂ κ) (odd : ∀ z, Φ (-z) = -Φ z)
    (ker : ∀ z, fieldKer Φ z = kern κ z) (i₀ : Fin d) (D : ℕ) : Acts Φ i₀ (2 * σ - d - 1) D := by
  have σ0 : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  set N := 2 * D + 3 with hN
  have oN : Odd N := ⟨D + 1, by omega⟩
  have N0 : (0:ℝ) < N := by rw [hN]; positivity
  let e : Fin d → ℝ := Pi.single i₀ 1
  have ne : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by by_cases h : i = i₀ <;> simp [e, Pi.single_apply, h]
  let R := Fin (N + 1)
  let b : R → ℝ := fun r => binom N r
  let u : R → ℝ := fun r => 2 / N * ((r : ℕ) : ℝ) - 1
  let z : R → Fin d → ℝ := fun r => u r • e
  have b_rev : ∀ r, b (Fin.rev r) = -b r := fun r => binom_rev oN r
  have u_rev : ∀ r, u (Fin.rev r) = -u r := fun r => by
    have hj : (r : ℕ) ≤ N := Nat.lt_succ_iff.1 r.2
    have e : ((Fin.rev r : Fin (N + 1)) : ℕ) = N - r := by rw [Fin.val_rev]; omega
    simp only [u]; rw [e, Nat.cast_sub hj]; field_simp; ring
  have u1 : ∀ r, |u r| ≤ 1 := fun r => by
    have hj : ((r : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 r.2
    have a : 2 / (N:ℝ) * ((r : ℕ) : ℝ) ≤ 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ N0]; linarith
    have a' : 0 ≤ 2 / (N:ℝ) * ((r : ℕ) : ℝ) := by positivity
    simp only [u]; rw [abs_le]; constructor <;> linarith
  have bs : ∑ r, b r = 0 := by simpa using binom_poly (N := N) (1 : Polynomial ℝ) (by simp; omega)
  have sqs : 0 < ∑ r, b r ^ 2 := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨Fin.last N, mem_univ _, ?_⟩
    simp [b, binom]
  set B := 1 + ∑ r, |b r| with hB
  have B0 : 0 < B := by have : 0 ≤ ∑ r, |b r| := sum_nonneg fun _ _ => abs_nonneg _
                        linarith
  have bB : ∀ r, |b r| ≤ B := fun r => by have := single_le_sum (f := fun r => |b r|) (fun _ _ => abs_nonneg _) (mem_univ r); linarith
  let ρ : R → ℝ := fun r => (1 + b r / (2 * B)) / (N + 1)
  have ρ0 : ∀ r, 0 < ρ r := fun r => by
    have a := (abs_le.1 (bB r)).1
    have : -(1 / 2) ≤ b r / (2 * B) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : 0 < 1 + b r / (2 * B) := by linarith
    simp only [ρ]; positivity
  have ρ1 : ∑ r, ρ r = 1 := by
    have : (N:ℝ) + 1 ≠ 0 := by positivity
    simp only [ρ]; rw [← sum_div, sum_add_distrib, ← sum_div, bs, sum_const, card_univ, Fintype.card_fin]; simp [this]
  set Q := ∑ r, |u r * b r / ρ r| with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => abs_nonneg _
  set γ := 1 / (8 * (1 + Q)) with hγ
  have γ0 : 0 < γ := by positivity
  let f : R → ℝ := fun r => γ * (u r * b r / ρ r)
  have rf : ∀ r, ρ r * f r = γ * (u r * b r) := fun r => by simp only [f]; have := (ρ0 r).ne'; field_simp
  set A := c₁ * (1 + π * N / 2) ^ (-(2 * σ)) * (π * N) ^ d * ∑ r, b r ^ 2 with hA
  have A0 : 0 < A := by have := Real.pi_pos; positivity
  refine ⟨R, inferInstance, z, ρ, f, γ * (1 / (2 * B)) / (N + 1) * (A / 2), by positivity, ρ0, ρ1, fun r => ?_, fun r => ?_, fun p dp c s => ?_, fun h h0 h1 => ?_⟩
  · simp only [z]; rw [norm_smul, Real.norm_eq_abs]; exact mul_le_one₀ (u1 r) (norm_nonneg _) ne
  · have : |u r * b r / ρ r| ≤ Q := single_le_sum (f := fun r => |u r * b r / ρ r|) (fun _ _ => abs_nonneg _) (mem_univ r)
    simp only [f]; rw [abs_mul, abs_of_pos γ0]
    calc γ * |u r * b r / ρ r| ≤ γ * (1 + Q) := by gcongr; linarith
      _ = 1 / 8 := by rw [hγ]; field_simp
  · obtain ⟨q, dq, hq⟩ := line_poly p (c - s • e) ((s * (2 / N)) • e)
    have := binom_poly (N := N) ((Polynomial.C (2 / (N:ℝ)) * Polynomial.X - 1) * q) (by
      have a : (Polynomial.C (2 / (N:ℝ)) * Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree
      have := Polynomial.natDegree_mul_le (p := Polynomial.C (2 / (N:ℝ)) * Polynomial.X - 1) (q := q); omega)
    calc _ = γ * ∑ r : R, binom N r * Polynomial.eval ((r : ℕ) : ℝ) ((Polynomial.C (2 / (N:ℝ)) * Polynomial.X - 1) * q) := by
          rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
          have e : c - s • e + ((r : ℕ) : ℝ) • (s * (2 / (N:ℝ))) • e = c + s • z r := by ext i; simp only [z, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [rf, Polynomial.eval_mul, hq, e]; simp only [b, u, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; ring
      _ = 0 := by rw [this, mul_zero]
  · let W : R → R → ℝ := fun r r' => Φ (h • (z r - z r')) i₀
    have W_swap : ∀ r r', W r' r = -W r r' := fun r r' => by simp only [W]; rw [← neg_sub, smul_neg, odd]; rfl
    have W_rev : ∀ r r', W (Fin.rev r) (Fin.rev r') = -W r r' := fun r r' => by
      have a : h • (z (Fin.rev r) - z (Fin.rev r')) = -(h • (z r - z r')) := by simp only [z, u_rev]; module
      simp only [W]; rw [a, odd]; rfl
    have even : ∑ r, ∑ r', u r * b r * W r r' = 0 := by
      have a : ∑ r, ∑ r', u r * b r * W r r' = -∑ r, ∑ r', u r * b r * W r r' := by
        calc _ = ∑ r : R, ∑ r' : R, u (Fin.rev r) * b (Fin.rev r) * W (Fin.rev r) (Fin.rev r') := by
              rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (N + 1)))]
              refine sum_congr rfl fun r _ => ?_
              rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (N + 1)))]; rfl
          _ = _ := by simp only [u_rev, b_rev, W_rev, ← sum_neg_distrib]; exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by ring
      linarith
    have kerW : ∀ r r', (u r - u r') * W r r' = kern κ (h • z r - h • z r') / h := fun r r' => by
      have a : h • (z r - z r') = (h * (u r - u r')) • e := by simp only [z]; module
      have b : fieldKer Φ (h • (z r - z r')) = h * (u r - u r') * W r r' := by
        simp only [fieldKer, W]; nth_rw 1 [a]; rw [smul_dotProduct, single_dotProduct]; simp
      rw [← smul_sub, ← ker, b]; field_simp
    have oddpart : ∑ r, ∑ r', u r * b r * b r' * W r r' = (∑ r, ∑ r', b r * b r' * kern κ (h • z r - h • z r')) / (2 * h) := by
      have a : ∑ r, ∑ r', u r * b r * b r' * W r r' = ∑ r, ∑ r', -(u r' * b r * b r' * W r r') := by
        rw [sum_comm]; exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by rw [W_swap]; ring
      have c : ∑ r, ∑ r', u r * b r * b r' * W r r' + ∑ r, ∑ r', -(u r' * b r * b r' * W r r') = (∑ r, ∑ r', b r * b r' * kern κ (h • z r - h • z r')) / h := by
        simp only [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by have := kerW r r'; rw [mul_div_assoc, ← this]; ring
      rw [← a] at c; rw [← div_div, div_right_comm, ← c]; ring
    have lat := spec.lattice c1 hd σ0 (a := 2 * h / N) (by positivity) (-(h • e)) (fun r : R => Pi.single i₀ ((r : ℕ) : ℤ)) (fun r r' hr => by
        have := congrFun hr i₀; simp at this; exact Fin.ext this) (fun r => h • z r) (fun r => by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [z, e, u]; field_simp; ring
        · simp [z, e, Pi.single_apply, hi]) b bs
    have size : A * h ^ (2 * σ - d) ≤ -∑ r, ∑ r', b r * b r' * kern κ (h • z r - h • z r') := by
      refine le_trans ?_ lat
      have π0 := Real.pi_pos
      have a1 : 1 + π / (2 * h / N) ≤ (1 + π * N / 2) / h := by
        have : 1 ≤ 1 / h := by rw [le_div_iff₀ h0]; linarith
        calc _ ≤ 1 / h + π / (2 * h / N) := by linarith
          _ = _ := by field_simp
      have a2 : ((1 + π * N / 2) / h) ^ (-(2 * σ)) ≤ (1 + π / (2 * h / N)) ^ (-(2 * σ)) := Real.rpow_le_rpow_of_nonpos (by positivity) a1 (by linarith)
      have a3 : ((1 + π * N / 2) / h) ^ (-(2 * σ)) = (1 + π * N / 2) ^ (-(2 * σ)) * h ^ (2 * σ) := by rw [Real.div_rpow (by positivity) h0.le, Real.rpow_neg h0.le]; field_simp
      have a4 : (2 * π / (2 * h / N)) ^ d = (π * N) ^ d * (h ^ d)⁻¹ := by rw [← inv_pow, ← mul_pow]; congr 1; field_simp
      have a5 : h ^ (2 * σ - d) = h ^ (2 * σ) * (h ^ d)⁻¹ := by rw [Real.rpow_sub h0, Real.rpow_natCast, div_eq_mul_inv]
      rw [a3] at a2; rw [a4]
      calc _ = c₁ * ((1 + π * N / 2) ^ (-(2 * σ)) * h ^ (2 * σ)) * ((π * N) ^ d * (h ^ d)⁻¹) * ∑ r, b r ^ 2 := by rw [hA, a5]; ring
        _ ≤ _ := by gcongr
    have tot : ∑ r, ρ r * f r * ∑ r', Φ (h • (z r - z r')) i₀ * ρ r' = γ / (N + 1) * ∑ r, ∑ r', u r * b r * W r r' + γ * (1 / (2 * B)) / (N + 1) * ∑ r, ∑ r', u r * b r * b r' * W r r' := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      rw [rf]; simp only [ρ, W]; ring
    rw [tot, even, oddpart, mul_zero, zero_add]
    have pw : h ^ (2 * σ - d) = h ^ (2 * σ - d - 1) * h := by rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    rw [pw] at size
    have fin : (∑ r, ∑ r', b r * b r' * kern κ (h • z r - h • z r')) / (2 * h) ≤ -(A / 2 * h ^ (2 * σ - d - 1)) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ γ * (1 / (2 * B)) / (N + 1) * -(A / 2 * h ^ (2 * σ - d - 1)) := by gcongr
      _ = _ := by ring

end BlendAudit
