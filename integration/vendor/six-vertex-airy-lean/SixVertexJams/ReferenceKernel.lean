import SixVertexJams.ReferenceTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The elementary reference-kernel recurrence

The nome-zero specialization of (3.3)–(3.5), and the finite residual
identity for the resulting explicit candidate transforms.
-/

open Set
open scoped BigOperators Nat

namespace SixVertexJams.Spectral.Reference

noncomputable section

/-- The function `H` from (3.3) in regimes D and C. -/
def continuousH (P : Parameters) (z : ℂ) : ℂ :=
  Complex.sin ((kappa P : ℂ) * z) / (kappa P : ℂ)

/-- The factor `φ` from (3.3) in regimes D and C. -/
def continuousPhi (P : Parameters) (z : ℂ) : ℂ :=
  continuousH P z / continuousH P ((P.gammaPlus : ℂ) + z)

@[simp] theorem continuousH_zero (P : Parameters) : continuousH P 0 = 0 := by
  simp [continuousH]

@[simp] theorem continuousPhi_zero (P : Parameters) : continuousPhi P 0 = 0 := by
  simp [continuousPhi]

theorem continuousKernel_eq_inv_H (P : Parameters) (z : ℂ) :
    continuousKernel P z = (continuousH P ((P.gammaPlus : ℂ) + z))⁻¹ := by
  simp [continuousKernel, continuousH, inv_div]

theorem two_mul_gamma (P : Parameters) : 2 * gamma P = P.gammaMinus + P.gammaPlus := by
  unfold gamma
  ring

theorem kappa_mul_gamma_sum (P : Parameters) :
    kappa P * (P.gammaMinus + P.gammaPlus) = Real.pi := by
  rw [← two_mul_gamma P, kappa]
  exact div_mul_cancel₀ _ (by linarith [gamma_pos P])

private theorem sin_nonzero_of_realPart (z : ℂ) (hz : z.re ∈ Ioo (0 : ℝ) Real.pi) :
    Complex.sin z ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := Complex.sin_eq_zero_iff.mp h
  simp only [Complex.mul_re, Complex.intCast_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hz
  have hk : 0 < (k : ℝ) := pos_of_mul_pos_left hz.1 Real.pi_pos.le
  have hkInt : (0 : ℤ) < k := by exact_mod_cast hk
  have hk' : 1 ≤ k := by omega
  have hk'' : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  linarith [mul_le_mul_of_nonneg_right hk'' Real.pi_pos.le, hz.2]

theorem continuousH_ne_zero (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) (P.gammaMinus + P.gammaPlus)) : continuousH P z ≠ 0 := by
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (kappa_pos P).ne')
  apply sin_nonzero_of_realPart
  rw [Complex.re_ofReal_mul]
  exact ⟨mul_pos (kappa_pos P) hz.1, (kappa_mul_gamma_sum P) ▸
    mul_lt_mul_of_pos_left hz.2 (kappa_pos P)⟩

theorem continuousH_gammaPlus_add_ne_zero (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    continuousH P ((P.gammaPlus : ℂ) + z) ≠ 0 := by
  apply continuousH_ne_zero
  rw [Complex.add_re, Complex.ofReal_re]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem continuousH_gammaPlus_ne_zero (P : Parameters) :
    continuousH P (P.gammaPlus : ℂ) ≠ 0 := by
  apply continuousH_ne_zero
  rw [Complex.ofReal_re]
  exact ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩

theorem continuousKernel_ne_zero (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    continuousKernel P z ≠ 0 := by
  rw [continuousKernel_eq_inv_H]
  exact inv_ne_zero (continuousH_gammaPlus_add_ne_zero P hz)

theorem continuousKernel_zero_ne_zero (P : Parameters) :
    continuousKernel P 0 ≠ 0 := by
  rw [continuousKernel_eq_inv_H, add_zero]
  exact inv_ne_zero (continuousH_gammaPlus_ne_zero P)

private theorem sin_add_product (a u v : ℂ) :
    Complex.sin (a + u) * Complex.sin (a + v) -
      Complex.sin a * Complex.sin (a + u + v) = Complex.sin u * Complex.sin v := by
  rw [Complex.sin_add (a + u) v, Complex.sin_add a v, Complex.cos_add a u,
    Complex.sin_add a u]
  linear_combination (Complex.sin u * Complex.sin v) * Complex.sin_sq_add_cos_sq a

theorem continuousH_add_product (P : Parameters) (a u v : ℂ) :
    continuousH P (a + u) * continuousH P (a + v) -
      continuousH P a * continuousH P (a + u + v) = continuousH P u * continuousH P v := by
  unfold continuousH
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← sub_div]
  simp only [mul_add]
  exact congrArg (fun a : ℂ => a / ((kappa P : ℂ) * (kappa P : ℂ)))
    (sin_add_product _ _ _)

/-- The continuous recurrence away from the poles, including its
meromorphic continuation beyond the defining strip. -/
theorem continuousKernel_recurrence_of_nonzero (P : Parameters) {u v : ℂ}
    (hU : continuousH P ((P.gammaPlus : ℂ) + u) ≠ 0)
    (hV : continuousH P ((P.gammaPlus : ℂ) + v) ≠ 0)
    (hUV : continuousH P ((P.gammaPlus : ℂ) + (u + v)) ≠ 0) :
    continuousKernel P (u + v) -
      continuousKernel P u * continuousKernel P v / continuousKernel P 0 =
    continuousPhi P u * continuousPhi P v * continuousKernel P (u + v) := by
  have h := continuousH_add_product P (P.gammaPlus : ℂ) u v
  rw [add_assoc] at h
  simp only [continuousKernel_eq_inv_H, continuousPhi, add_zero, div_inv_eq_mul]
  generalize continuousH P ((P.gammaPlus : ℂ) + u) = U at h hU ⊢
  generalize continuousH P ((P.gammaPlus : ℂ) + v) = V at h hV ⊢
  generalize continuousH P ((P.gammaPlus : ℂ) + (u + v)) = W at h hUV ⊢
  field_simp [hU, hV, hUV]
  linear_combination h

/-- Lemma 3.3 in regimes D and C on the defining strip. -/
theorem continuousKernel_recurrence (P : Parameters) {u v : ℂ}
    (hu : u.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (huv : (u + v).re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    continuousKernel P (u + v) -
      continuousKernel P u * continuousKernel P v / continuousKernel P 0 =
    continuousPhi P u * continuousPhi P v * continuousKernel P (u + v) :=
  continuousKernel_recurrence_of_nonzero P (continuousH_gammaPlus_add_ne_zero P hu)
    (continuousH_gammaPlus_add_ne_zero P hv) (continuousH_gammaPlus_add_ne_zero P huv)

/-- The scale appearing in the explicit Laplace transform of the monic
reference polynomial in (3.6). -/
def continuousScale (P : Parameters) (n : ℕ) : ℂ :=
  (n ! : ℂ) / continuousH P (P.gammaPlus : ℂ) ^ n

/-- The explicit candidate for the Laplace transform in (3.6). -/
def continuousLaplace (P : Parameters) (n : ℕ) (z : ℂ) : ℂ :=
  continuousScale P n * continuousPhi P z ^ n * continuousKernel P z

/-- The explicit candidate for the squared norm in (3.6). -/
def continuousNorm (P : Parameters) (n : ℕ) : ℂ :=
  continuousScale P n ^ 2 * continuousKernel P 0

theorem continuousScale_ne_zero (P : Parameters) (n : ℕ) :
    continuousScale P n ≠ 0 :=
  div_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero n))
    (pow_ne_zero n (continuousH_gammaPlus_ne_zero P))

theorem continuousNorm_ne_zero (P : Parameters) (n : ℕ) : continuousNorm P n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (continuousScale_ne_zero P n)) (continuousKernel_zero_ne_zero P)

theorem continuousLaplace_rank_one (P : Parameters) (n : ℕ) (u v : ℂ) :
    continuousLaplace P n u * continuousLaplace P n v / continuousNorm P n =
      (continuousPhi P u * continuousPhi P v) ^ n *
        (continuousKernel P u * continuousKernel P v / continuousKernel P 0) := by
  unfold continuousLaplace continuousNorm
  rw [mul_pow]
  field_simp [continuousScale_ne_zero P n, continuousKernel_zero_ne_zero P]

/-- The meromorphic residual identity (3.7), at arguments away from the poles. -/
theorem continuousKernel_residual_of_nonzero (P : Parameters) (n : ℕ) {u v : ℂ}
    (hu : continuousH P ((P.gammaPlus : ℂ) + u) ≠ 0)
    (hv : continuousH P ((P.gammaPlus : ℂ) + v) ≠ 0)
    (huv : continuousH P ((P.gammaPlus : ℂ) + (u + v)) ≠ 0) :
    continuousKernel P (u + v) -
      ∑ j ∈ Finset.range n, continuousLaplace P j u * continuousLaplace P j v / continuousNorm P j =
      (continuousPhi P u * continuousPhi P v) ^ n * continuousKernel P (u + v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, continuousLaplace_rank_one, ← mul_sub,
      continuousKernel_recurrence_of_nonzero P hu hv huv, pow_succ]
    ring

/-- The residual identity on the defining strip. -/
theorem continuousKernel_residual (P : Parameters) (n : ℕ) {u v : ℂ}
    (hu : u.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (huv : (u + v).re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    continuousKernel P (u + v) -
      ∑ j ∈ Finset.range n, continuousLaplace P j u * continuousLaplace P j v / continuousNorm P j =
      (continuousPhi P u * continuousPhi P v) ^ n * continuousKernel P (u + v) :=
  continuousKernel_residual_of_nonzero P n (continuousH_gammaPlus_add_ne_zero P hu)
    (continuousH_gammaPlus_add_ne_zero P hv) (continuousH_gammaPlus_add_ne_zero P huv)

end

end SixVertexJams.Spectral.Reference
