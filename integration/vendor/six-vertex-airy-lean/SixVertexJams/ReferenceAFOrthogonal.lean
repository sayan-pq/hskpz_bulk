import SixVertexJams.ReferenceKernelSystem
import SixVertexJams.ReferenceThetaAddition

/-!
# Antiferroelectric reference orthogonal polynomials

Proposition 3.4 from the verified antiferroelectric theta transform and
theta addition formula.
-/

open Set Polynomial
open scoped ComplexConjugate Polynomial Nat

namespace SixVertexJams.Spectral.Reference

noncomputable section

private theorem thetaFourProduct_cast_re (P : Parameters) (x : ℝ) :
    ((thetaFourProduct P (x : ℂ)).re : ℂ) = thetaFourProduct P (x : ℂ) := by
  rw [thetaFourProduct_real, Complex.ofReal_re]

/-- The normalized theta denominator is nonzero on the full open vertical
strip, including heights beyond the first theta period. -/
theorem afH_ne_zero_of_re_mem (P : Parameters) {z : ℂ} (hz : z.re ∈ Ioo 0 (2 * gamma P)) :
    afH P z ≠ 0 := by
  let iπ := (Real.pi : ℂ) * Complex.I
  have hPer : Function.Periodic (fun w => afH P w ≠ 0) iπ := by
    intro w
    change (afH P (w + (Real.pi : ℂ) * Complex.I) ≠ 0) = (afH P w ≠ 0)
    rw [afH_ipi, mul_ne_zero_iff, and_iff_right]
    exact div_ne_zero (neg_ne_zero.mpr (thetaPhase_ne_zero _ _))
      (Complex.ofReal_ne_zero.mpr (afNome_pos P).ne')
  let n := Int.floor (z.im / Real.pi)
  let w := z - (n : ℂ) * iπ
  have hLe : (n : ℝ) * Real.pi ≤ z.im :=
    (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
  have hLt : z.im < ((n : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
  have hwRe : w.re = z.re := by simp [w, iπ, Complex.mul_re, Complex.mul_im]
  have hwIm : w.im = z.im - (n : ℝ) * Real.pi := by
    simp [w, iπ, Complex.mul_re, Complex.mul_im]
  have hIm : |w.im| < Real.pi := by
    rw [hwIm, abs_of_nonneg (sub_nonneg.mpr hLe)]
    linarith
  have hRe : w.re ∈ Ioo 0 (2 * gamma P) := hwRe.symm ▸ hz
  have hw : afH P w ≠ 0 := afH_ne_zero_of_sin_ne_zero P hIm (sin_kappa_mul_ne_zero_of_re_mem P hRe)
  exact (hPer.sub_int_mul_eq (x := z) n) ▸ hw

theorem afH_gammaPlus_add_ne_zero (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    afH P ((P.gammaPlus : ℂ) + z) ≠ 0 := by
  apply afH_ne_zero_of_re_mem
  rw [Complex.add_re, Complex.ofReal_re, two_mul_gamma]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem afPhi_hasDerivAt_zero (P : Parameters) :
    HasDerivAt (afPhi P) ((((afH P (P.gammaPlus : ℂ)).re)⁻¹ : ℝ) : ℂ) 0 := by
  have hz : (0 : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨by simpa using neg_neg_of_pos P.gammaPlus_pos, by simpa using P.gammaMinus_pos⟩
  have hA : AnalyticAt ℂ (fun z : ℂ => afH P ((P.gammaPlus : ℂ) + z)) 0 :=
    ((differentiable_afH P).analyticAt _).comp (analyticAt_const.add analyticAt_id)
  have hD := (afH_hasDerivAt_zero P).div hA.differentiableAt.hasDerivAt (afH_gammaPlus_add_ne_zero P hz)
  have hN : afH P (P.gammaPlus : ℂ) ≠ 0 := by simpa only [add_zero] using afH_gammaPlus_add_ne_zero P hz
  simp only [afH_zero, add_zero, one_mul, zero_mul, sub_zero, sq,
    div_mul_cancel_left₀ hN] at hD
  rw [Complex.ofReal_inv, afH_ofReal_re]
  exact hD

theorem analyticAt_afPhi (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℂ (afPhi P) z := by
  unfold afPhi
  exact ((differentiable_afH P).analyticAt z).div
    (((differentiable_afH P).analyticAt _).comp (analyticAt_const.add analyticAt_id))
    (afH_gammaPlus_add_ne_zero P hz)

private theorem thetaFourProduct_at_index_ne_zero (P : Parameters) (n : ℕ) :
    thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ)) ≠ 0 := by
  have hp := (thetaFourProduct_real_pos P ((n : ℝ) * P.gammaPlus)).ne'
  push_cast at hp
  intro h
  exact hp (by rw [h, Complex.zero_re])

theorem analyticAt_afK (P : Parameters) (n : ℕ) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℂ (afK P n) z := by
  unfold afK
  refine (((differentiable_thetaFourProduct P).analyticAt _).comp
    (analyticAt_const.add analyticAt_id)).div
    ((((differentiable_afH P).analyticAt _).comp (analyticAt_const.add analyticAt_id)).mul
      analyticAt_const) ?_
  exact mul_ne_zero (afH_gammaPlus_add_ne_zero P hz) (thetaFourProduct_at_index_ne_zero P n)

theorem afK_re_ofReal (P : Parameters) (n : ℕ) (x : ℝ) :
    (afK P n (x : ℂ)).re =
      (thetaFourProduct P ((((n : ℝ) + 1) * P.gammaPlus + x : ℝ) : ℂ)).re /
        ((afH P ((P.gammaPlus + x : ℝ) : ℂ)).re *
          (thetaFourProduct P (((n : ℝ) * P.gammaPlus : ℝ) : ℂ)).re) := by
  have hA : ((n : ℂ) + 1) * (P.gammaPlus : ℂ) + (x : ℂ) =
      ((((n : ℝ) + 1) * P.gammaPlus + x : ℝ) : ℂ) := by push_cast; rfl
  have hB : (n : ℂ) * (P.gammaPlus : ℂ) = (((n : ℝ) * P.gammaPlus : ℝ) : ℂ) := by push_cast; rfl
  have hC : (P.gammaPlus : ℂ) + (x : ℂ) = ((P.gammaPlus + x : ℝ) : ℂ) := by push_cast; rfl
  rw [afK, hA, hB, hC]
  nth_rw 1 [← thetaFourProduct_cast_re P (((n : ℝ) + 1) * P.gammaPlus + x),
    ← afH_ofReal_re P (P.gammaPlus + x), ← thetaFourProduct_cast_re P ((n : ℝ) * P.gammaPlus)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

theorem afK_cast_re (P : Parameters) (n : ℕ) (x : ℝ) :
    ((afK P n (x : ℂ)).re : ℂ) = afK P n (x : ℂ) := by
  rw [afK_re_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    thetaFourProduct_cast_re, afH_ofReal_re, thetaFourProduct_cast_re]
  unfold afK
  push_cast
  rfl

theorem afK_ofReal_pos (P : Parameters) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-P.gammaPlus) P.gammaMinus) : 0 < (afK P n (x : ℂ)).re := by
  rw [afK_re_ofReal]
  have ht : P.gammaPlus + x ∈ Ioo 0 (2 * gamma P) := by
    rw [two_mul_gamma]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact div_pos (thetaFourProduct_real_pos P _)
    (mul_pos (afH_real_pos P ht) (thetaFourProduct_real_pos P _))

/-- The exact antiferroelectric reference recurrence in Proposition 3.4. -/
def afKernelSystem (P : Parameters) (h : P.regime = .antiferroelectric) : KernelSystem P where
  kernel := afK P
  phi := afPhi P
  phiSlope := ((afH P (P.gammaPlus : ℂ)).re)⁻¹
  phiSlope_pos := inv_pos.mpr (afH_real_pos P
    ⟨P.gammaPlus_pos, by rw [two_mul_gamma]; linarith [P.gammaMinus_pos]⟩)
  phi_zero := by simp [afPhi, afH_zero]
  phi_deriv_zero := afPhi_hasDerivAt_zero P
  phi_analytic := fun {z} hz => analyticAt_afPhi P hz
  kernel_analytic := fun n {z} hz => analyticAt_afK P n hz
  kernel_at_zero_real := fun n => by simpa only [Complex.ofReal_zero] using afK_cast_re P n 0
  kernel_at_zero_pos := fun n => by
    simpa only [Complex.ofReal_zero] using afK_ofReal_pos P n
      (show (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus from
        ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩)
  proper := fun z => afH P ((P.gammaPlus : ℂ) + z) ≠ 0
  strip_proper := fun {z} hz => afH_gammaPlus_add_ne_zero P hz
  recurrence := fun n {u v} hu hv huv => afK_sub_product_eq P n u v hu hv huv
  mgf_eq_kernel := fun {z} hz => complexMGF_referenceMeasure_eq_afK_zero P h hz

/-- The monic reference orthogonal polynomial in regime AF. -/
def afOrthogonalPolynomial (P : Parameters) (h : P.regime = .antiferroelectric) (n : ℕ) : ℝ[X] :=
  (afKernelSystem P h).polynomial n

theorem afOrthogonalPolynomial_natDegree_monic (P : Parameters)
    (h : P.regime = .antiferroelectric) (n : ℕ) :
    (afOrthogonalPolynomial P h n).natDegree = n ∧ (afOrthogonalPolynomial P h n).Monic :=
  (afKernelSystem P h).polynomial_natDegree_monic n

theorem afOrthogonalPolynomial_orthogonal (P : Parameters)
    (h : P.regime = .antiferroelectric) (n : ℕ) (p : ℝ[X]) (hp : p.natDegree < n) :
    (∫ x : ℝ, p.eval x * (afOrthogonalPolynomial P h n).eval x ∂referenceMeasure P) = 0 :=
  (afKernelSystem P h).polynomial_orthogonal n p hp

theorem afKernelSystem_scale (P : Parameters) (h : P.regime = .antiferroelectric) (n : ℕ) :
    (afKernelSystem P h).scale n = (n ! : ℂ) / afH P (P.gammaPlus : ℂ) ^ n := by
  unfold KernelSystem.scale
  simp only [afKernelSystem, Complex.ofReal_inv, afH_ofReal_re, inv_pow, div_eq_mul_inv]

/-- The first formula of (3.6) in regime AF on the full complex strip. -/
theorem polynomialLaplace_afOrthogonalPolynomial (P : Parameters)
    (h : P.regime = .antiferroelectric) (n : ℕ) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    polynomialLaplace P (afOrthogonalPolynomial P h n) z =
      ((n ! : ℂ) / afH P (P.gammaPlus : ℂ) ^ n) * afPhi P z ^ n * afK P n z := by
  rw [afOrthogonalPolynomial, (afKernelSystem P h).polynomialLaplace_eq n hz,
    KernelSystem.laplace, afKernelSystem_scale P h n]
  rfl

/-- The second formula of (3.6) in regime AF. -/
theorem afOrthogonalPolynomial_sqNorm (P : Parameters) (h : P.regime = .antiferroelectric)
    (n : ℕ) :
    ((∫ x : ℝ, (afOrthogonalPolynomial P h n).eval x ^ 2 ∂referenceMeasure P : ℝ) : ℂ) =
      ((n ! : ℂ) / afH P (P.gammaPlus : ℂ) ^ n) ^ 2 * afK P n 0 := by
  rw [afOrthogonalPolynomial, (afKernelSystem P h).polynomial_sqNorm n,
    KernelSystem.norm, afKernelSystem_scale P h n]
  rfl

/-- Equation (3.7) in regime AF, including the continued kernel whenever
the denominator at the sum is nonzero. -/
theorem afOrthogonalPolynomial_residual (P : Parameters) (h : P.regime = .antiferroelectric)
    (n : ℕ) {u v : ℂ}
    (hu : u.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hv : v.re ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (huv : afH P ((P.gammaPlus : ℂ) + (u + v)) ≠ 0) :
    afK P 0 (u + v) -
      ∑ j ∈ Finset.range n,
        polynomialLaplace P (afOrthogonalPolynomial P h j) u *
        polynomialLaplace P (afOrthogonalPolynomial P h j) v /
        ((∫ x : ℝ, (afOrthogonalPolynomial P h j).eval x ^ 2 ∂referenceMeasure P : ℝ) : ℂ) =
      (afPhi P u * afPhi P v) ^ n * afK P n (u + v) :=
  (afKernelSystem P h).polynomial_residual n hu hv huv

end

end SixVertexJams.Spectral.Reference
