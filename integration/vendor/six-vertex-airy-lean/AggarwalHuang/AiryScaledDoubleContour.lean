import AggarwalHuang.AiryDoubleContour
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Field.Pointwise

/-!
# Scale covariance of the Airy contour formula
-/

namespace AggarwalHuang

open Complex MeasureTheory Set SixVertexJams.Airy
open scoped ComplexConjugate Pointwise

noncomputable section

def dysonCubicPhase (κ u : ℝ) (z : ℂ) : ℂ :=
  (κ:ℂ)*z^3/3-(u:ℂ)*z

theorem exp_dysonCubicPhase_eq_airyEntire {ell : ℝ} (hell : 0 < ell)
    (u : ℝ) (z : ℂ) :
    Complex.exp (dysonCubicPhase (ell^3) u z) = airyEntire (u/ell) ((ell:ℂ)*z) := by
  unfold dysonCubicPhase airyEntire
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hell.ne']

theorem exp_neg_dysonCubicPhase_eq_airyEntire {ell : ℝ} (hell : 0 < ell)
    (u : ℝ) (z : ℂ) :
    Complex.exp (-dysonCubicPhase (ell^3) u (-z)) = airyEntire (u/ell) ((ell:ℂ)*z) := by
  have h : -dysonCubicPhase (ell^3) u (-z) = dysonCubicPhase (ell^3) u z := by
    unfold dysonCubicPhase
    ring
  rw [h,exp_dysonCubicPhase_eq_airyEntire hell]

theorem integral_scaled_dysonCubicRay_eq_airyResolvent {ell : ℝ} (hell : 0 < ell)
    (B W : ℂ) (u : ℝ) :
    (∫ s in Ioi (0:ℝ), B*Complex.exp (-dysonCubicPhase (ell^3) u (-(B*(s:ℂ))))/
        (W+B*(s:ℂ))) =
      airyResolventRay B (u/ell) ((ell:ℂ)*W) := by
  let f (s : ℝ) := B*airyEntire (u/ell) (B*(s:ℂ))/((ell:ℂ)*W+B*(s:ℂ))
  have hF (s : ℝ) : B*Complex.exp (-dysonCubicPhase (ell^3) u (-(B*(s:ℂ))))/
      (W+B*(s:ℂ)) = (ell:ℂ)*f (ell*s) := by
    rw [exp_neg_dysonCubicPhase_eq_airyEntire hell]
    dsimp only [f]
    push_cast
    rw [show (ell:ℂ)*(B*(s:ℂ)) = B*((ell:ℂ)*(s:ℂ)) by ring,
      show (ell:ℂ)*W+B*((ell:ℂ)*(s:ℂ)) = (ell:ℂ)*(W+B*(s:ℂ)) by ring]
    simp only [div_eq_mul_inv,mul_inv]
    calc
      _ = ((ell:ℂ)*(ell:ℂ)⁻¹) *
          (B*airyEntire (u*ell⁻¹) (B*((ell:ℂ)*(s:ℂ)))*(W+B*(s:ℂ))⁻¹) := by
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hell.ne'),one_mul]
      _ = _ := by ring
  simp_rw [hF,integral_const_mul]
  have hScale : (∫ s in Ioi (0:ℝ), f (ell*s)) = ell⁻¹ • ∫ s in Ioi (0:ℝ), f s := by
    rw [show (fun s : ℝ => f (ell*s)) = (fun s : ℝ => f (ell • s)) from rfl,
      Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) f (Ioi (0:ℝ)) hell,
      Module.finrank_self,pow_one,LinearOrderedField.smul_Ioi hell,mul_zero]
  rw [hScale,Complex.real_smul,Complex.ofReal_inv,← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hell.ne'),one_mul]
  rfl

theorem integral_scaled_dysonCubicContour_eq_airyKernel {ell : ℝ} (hell : 0 < ell) (u v : ℝ) :
    let B := airyUpperRaySlope
    let J (D W : ℂ) :=
      ∫ s in Ioi (0:ℝ), D*Complex.exp (-dysonCubicPhase (ell^3) v (-(D*(s:ℂ))))/
        (W+D*(s:ℂ))
    (2*Real.pi:ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹ * (∫ τ : ℝ,
      let W := 1+I*(τ:ℂ)
      Complex.exp (dysonCubicPhase (ell^3) u W)*(J B W-J (conj B) W)) =
      ((ell⁻¹*extendedKernel 0 (u/ell) 0 (v/ell):ℝ):ℂ) := by
  intro B J
  let f (τ : ℝ) := airyVertical (u/ell) ell τ *
    (airyResolventRay B (v/ell) ((ell:ℂ)+(τ:ℂ)*I)-
      airyResolventRay (conj B) (v/ell) ((ell:ℂ)+(τ:ℂ)*I))
  have hPoint (τ : ℝ) : (let W := 1+I*(τ:ℂ)
      Complex.exp (dysonCubicPhase (ell^3) u W)*(J B W-J (conj B) W)) = f (ell*τ) := by
    dsimp only [J,f]
    rw [exp_dysonCubicPhase_eq_airyEntire hell, integral_scaled_dysonCubicRay_eq_airyResolvent hell,
      integral_scaled_dysonCubicRay_eq_airyResolvent hell]
    unfold airyVertical
    rw [show (ell:ℂ)*(1+I*(τ:ℂ)) = (ell:ℂ)+((ell*τ:ℝ):ℂ)*I by push_cast; ring]
  have hIntegral : (∫ τ : ℝ, let W := 1+I*(τ:ℂ)
      Complex.exp (dysonCubicPhase (ell^3) u W)*(J B W-J (conj B) W)) =
      ∫ τ : ℝ, f (ell*τ) := integral_congr_ae (ae_of_all _ hPoint)
  rw [hIntegral]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hell),Complex.real_smul]
  have hF : (∫ τ : ℝ, f τ) =
      (2*Real.pi*I:ℂ)*(2*Real.pi:ℝ)*(extendedKernel 0 (u/ell) 0 (v/ell):ℂ) :=
    integral_vertical_airyResolventRays_eq_kernel hell (u/ell) (v/ell)
  rw [hF]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]

end

end AggarwalHuang
