import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An integrable simple pole at a transverse Gaussian saddle
-/

namespace AggarwalHuang

open Set MeasureTheory Real

noncomputable section

def gaussianRadialSimplePole (a : ℝ) (p : ℝ×ℝ) : ℝ :=
  Real.exp (-a*(p.1^2+p.2^2))/Real.sqrt (p.1^2+p.2^2)

/-- The radial Gaussian makes the transverse simple pole integrable.
The zero value at the origin agrees with Lean's division convention. -/
theorem integral_gaussianRadialSimplePole (a : ℝ) :
    (∫ p : ℝ×ℝ, gaussianRadialSimplePole a p ∂((volume : Measure ℝ).prod volume))=
      Real.pi*Real.sqrt (Real.pi/a) := by
  rw [← Measure.volume_eq_prod]
  rw [← integral_comp_polarCoord_symm]
  have hPolar : (∫ p in polarCoord.target, p.1 • gaussianRadialSimplePole a (polarCoord.symm p)) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, Real.exp (-a*p.1^2)*(1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0<p.1 := hp.1
    have hSq : (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2=p.1^2 := by
      have hTrig := Real.cos_sq_add_sin_sq p.2
      nlinarith only [hTrig]
    simp only [polarCoord_symm_apply,gaussianRadialSimplePole,smul_eq_mul,hSq,
      Real.sqrt_sq_eq_abs,abs_of_pos hr,mul_one]
    exact mul_div_cancel₀ _ hr.ne'
  rw [hPolar,Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r : ℝ => Real.exp (-a*r^2)) (fun _ : ℝ => (1:ℝ)),
    integral_gaussian_Ioi]
  simp only [integral_const,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,
    smul_eq_mul,mul_one]
  rw [Real.volume_real_Ioo_of_le (by linarith only [Real.pi_nonneg])]
  ring

theorem integrable_gaussianRadialSimplePole {a : ℝ} (ha : 0<a) :
    Integrable (gaussianRadialSimplePole a) ((volume : Measure ℝ).prod volume) := by
  have hPos : 0<Real.pi*Real.sqrt (Real.pi/a) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos ha))
  by_contra hNot
  have h := integral_gaussianRadialSimplePole a
  rw [integral_undef hNot] at h
  linarith only [hPos,h]

/-- A complex integrand dominated by a radial Gaussian divided by the
distance to a transverse crossing has an explicit Gaussian-scale bound. -/
theorem norm_integral_le_gaussianRadialSimplePole {a C : ℝ} (ha : 0<a) (hC : 0≤C)
    (f : ℝ×ℝ → ℂ) (hf : AEStronglyMeasurable f ((volume : Measure ℝ).prod volume))
    (hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), ‖f p‖≤C*gaussianRadialSimplePole a p) :
    Integrable f ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ×ℝ, f p ∂((volume : Measure ℝ).prod volume)‖≤C*Real.pi*Real.sqrt (Real.pi/a) := by
  have hI := (integrable_gaussianRadialSimplePole ha).const_mul C
  refine ⟨hI.mono' hf hBound,(norm_integral_le_of_norm_le hI hBound).trans_eq ?_⟩
  rw [integral_const_mul,integral_gaussianRadialSimplePole]
  ring

end
end AggarwalHuang
