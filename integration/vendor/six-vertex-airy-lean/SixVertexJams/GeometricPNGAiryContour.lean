import SixVertexJams.GeometricPNGDoubleContour
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Identification of the limiting double contour with the positive Airy kernel -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def pngAiryFactor (τ x c t : ℝ) : ℂ :=
  let z := pngVerticalCoordinate c t
  Complex.exp (z^3 / 3 - (τ : ℂ)*z^2 - ((x-τ^2 : ℝ) : ℂ)*z)

def pngAiryGauge (τ x : ℝ) : ℝ := Real.exp (τ^3 / 3 - x * τ)

theorem pngAiryFactor_eq (τ x c t : ℝ) :
    pngAiryFactor τ x c t = (pngAiryGauge τ x : ℂ) * Airy.airyVertical x (c-τ) t := by
  unfold pngAiryFactor pngAiryGauge pngVerticalCoordinate Airy.airyVertical Airy.airyEntire
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring

theorem norm_pngAiryFactor (τ x c t : ℝ) :
    ‖pngAiryFactor τ x c t‖ =
      Real.exp (τ^3/3 - x*τ + (c-τ)^3/3 - x*(c-τ) - (c-τ)*t^2) := by
  rw [pngAiryFactor_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, pngAiryGauge,
    abs_of_pos (Real.exp_pos _), Airy.norm_airyVertical, ← Real.exp_add]
  congr 1
  ring

theorem pngAiryFactor_mul_laplace (τ x c t u : ℝ) :
    pngAiryFactor τ x c t * Complex.exp (-(u : ℂ) * pngVerticalCoordinate c t) =
      pngAiryFactor τ (x+u) c t := by
  unfold pngAiryFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integral_pngAiryFactor_eq_real (τ x c : ℝ) (hc : τ < c) :
    (∫ t : ℝ, pngAiryFactor τ x c t) = ((2 * Real.pi * pngAiryGauge τ x * Airy.ai x : ℝ) : ℂ) := by
  let H := pngAiryFactor τ x c
  have hneg (t : ℝ) : H (-t) = conj (H t) := by
    unfold H pngAiryFactor pngVerticalCoordinate
    simp only [← Complex.exp_conj, map_sub, map_div₀, map_pow, map_ofNat, map_mul, map_add,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring_nf
  have he : (∫ t : ℝ, H (-t)) = ∫ t : ℝ, H t := by
    have h := Measure.integral_comp_mul_left H (-1 : ℝ)
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using h
  simp_rw [hneg, integral_conj] at he
  have hi : (∫ t : ℝ, H t).im = 0 := by
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    linarith
  have hr := pngAiry_integral τ x c hc
  change (∫ t : ℝ, H t).re / (2 * Real.pi) = _ at hr
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h := (div_eq_iff (show 2 * Real.pi ≠ 0 by positivity)).mp hr
    unfold pngAiryGauge
    linarith only [h, show Real.exp (τ ^ 3 / 3 - x * τ) * Airy.ai x * (2 * Real.pi) =
      2 * Real.pi * Real.exp (τ ^ 3 / 3 - x * τ) * Airy.ai x by ring]
  · exact hi

/-- The positive part of the extended Airy kernel is the limiting
double contour, with the two separate time/space gauge factors. -/
theorem integral_pngAiry_double (τ σ x y c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hτ : τ < c) (hσ : -σ < d) :
    ((∫ z : ℝ × ℝ, pngAiryFactor τ x c z.1 * pngAiryFactor (-σ) y d z.2 *
      (pngVerticalCoordinate c z.1 + pngVerticalCoordinate d z.2)⁻¹).re /
      (2*Real.pi)^2) =
    pngAiryGauge τ x * pngAiryGauge (-σ) y *
      ∫ u in Ioi (0 : ℝ), Real.exp (u * (σ-τ)) * Airy.ai (x+u) * Airy.ai (y+u) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let V (z : ℝ × ℝ) := pngVerticalCoordinate c z.1 + pngVerticalCoordinate d z.2
  let P (z : ℝ × ℝ) := pngAiryFactor τ x c z.1 * pngAiryFactor (-σ) y d z.2
  let H (z : (ℝ × ℝ) × ℝ) := P z.1 * Complex.exp (-(V z.1) * (z.2 : ℂ))
  have hV (z : ℝ × ℝ) : (V z).re = c+d := pngVerticalCoordinate_add_re c d z.1 z.2
  have hi (z : ℝ × ℝ) :
      (∫ u, Complex.exp (-(V z) * (u : ℂ)) ∂μ) = (V z)⁻¹ := by
    have h : (-(V z)).re < 0 := by rw [Complex.neg_re, hV]; linarith
    simpa only [μ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg,
      one_div] using integral_exp_mul_complex_Ioi h 0
  have hH : Integrable H ((volume : Measure (ℝ × ℝ)).prod μ) := by
    let A (t : ℝ) := Real.exp (τ^3/3 - x*τ + (c-τ)^3/3 - x*(c-τ) - (c-τ)*t^2)
    let B (s : ℝ) := Real.exp ((-σ)^3/3 - y*(-σ) + (d-(-σ))^3/3 - y*(d-(-σ)) - (d-(-σ))*s^2)
    have hA : Integrable A := by
      have hE (t : ℝ) : A t = Real.exp (τ^3/3 - x*τ + (c-τ)^3/3 - x*(c-τ)) *
          Real.exp (-(c-τ)*t^2) := by
        rw [← Real.exp_add]
        unfold A
        congr 1
        ring
      rw [show A = _ from funext hE]
      exact (integrable_exp_neg_mul_sq (sub_pos.mpr hτ)).const_mul _
    have hB : Integrable B := by
      have hE (s : ℝ) : B s = Real.exp ((-σ)^3/3 - y*(-σ) + (d-(-σ))^3/3 - y*(d-(-σ))) *
          Real.exp (-(d-(-σ))*s^2) := by
        rw [← Real.exp_add]
        unfold B
        congr 1
        ring
      rw [show B = _ from funext hE]
      exact (integrable_exp_neg_mul_sq (sub_pos.mpr hσ)).const_mul _
    have hC : Integrable (fun u : ℝ => Real.exp (-(c+d)*u)) μ :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hM : AEStronglyMeasurable H ((volume : Measure (ℝ × ℝ)).prod μ) := by
      apply Continuous.aestronglyMeasurable
      unfold H P V pngAiryFactor pngVerticalCoordinate
      fun_prop
    apply ((hA.mul_prod hB).mul_prod hC).mono' hM
    apply ae_of_all
    intro z
    simp only [H, P, norm_mul, norm_pngAiryFactor, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, hV, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  have hChange :
      (∫ z : ℝ × ℝ, P z * (V z)⁻¹) =
      ∫ u, (∫ z : ℝ × ℝ, H (z,u)) ∂μ := by
    calc
      _ = ∫ z : ℝ × ℝ, ∫ u, H (z,u) ∂μ := by
        congr with z
        change P z * (V z)⁻¹ = ∫ u, P z * Complex.exp (-(V z) * (u : ℂ)) ∂μ
        rw [integral_const_mul, hi]
      _ = ∫ z, H z ∂((volume : Measure (ℝ × ℝ)).prod μ) := (integral_prod _ hH).symm
      _ = _ := integral_prod_symm _ hH
  have hPoint (u : ℝ) : (∫ z : ℝ × ℝ, H (z,u)) =
      (((2 * Real.pi)^2 * (pngAiryGauge τ x * pngAiryGauge (-σ) y *
        (Real.exp (u * (σ-τ)) * Airy.ai (x+u) * Airy.ai (y+u))) : ℝ) : ℂ) := by
    have hx (z : ℝ × ℝ) : H (z,u) = pngAiryFactor τ (x+u) c z.1 * pngAiryFactor (-σ) (y+u) d z.2 := by
      unfold H P V
      rw [show -(pngVerticalCoordinate c z.1 + pngVerticalCoordinate d z.2) * (u : ℂ) =
        -(u : ℂ) * pngVerticalCoordinate c z.1 + -(u : ℂ) * pngVerticalCoordinate d z.2 by ring,
        Complex.exp_add]
      rw [← pngAiryFactor_mul_laplace, ← pngAiryFactor_mul_laplace]
      ring
    simp_rw [hx]
    change (∫ z : ℝ × ℝ, pngAiryFactor τ (x+u) c z.1 * pngAiryFactor (-σ) (y+u) d z.2
      ∂((volume : Measure ℝ).prod volume)) = _
    rw [integral_prod_mul, integral_pngAiryFactor_eq_real _ _ _ hτ,
      integral_pngAiryFactor_eq_real _ _ _ hσ, ← Complex.ofReal_mul]
    congr 1
    unfold pngAiryGauge
    rw [show τ^3/3-(x+u)*τ = (τ^3/3-x*τ) + (-u*τ) by ring,
      show (-σ)^3/3-(y+u)*(-σ) = ((-σ)^3/3-y*(-σ)) + u*σ by ring, Real.exp_add, Real.exp_add,
      show u*(σ-τ) = -u*τ+u*σ by ring, Real.exp_add]
    ring
  change (∫ z : ℝ × ℝ, P z * (V z)⁻¹).re / (2*Real.pi)^2 = _
  rw [hChange]
  simp_rw [hPoint]
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul, integral_const_mul]
  field_simp [Real.pi_ne_zero]
  simp only [μ, mul_comm (σ-τ)]

end

end SixVertexJams.GeometricLPP
