import AggarwalHuang.DysonCircularPhaseResidue

/-!
# The logarithmic derivative form of the simple-pole count integrand
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem gaussianInverseHeat_simplePole_eq_phaseDerivative {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0<t) (y : ℝ) (w z : ℂ)
    (hw : ∀ i, w-(x i:ℂ)∈Complex.slitPlane) (hz : ∀ i, z≠(x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (F z)⁻¹*deriv F w/(w-z) =
      ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)*
        Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z) := by
  intro F
  have hWN (i : Fin n) : w≠(x i:ℂ) := sub_ne_zero.mp (Complex.slitPlane_ne_zero (hw i))
  have hFW : F w≠0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t y w hWN
  have hD := deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht y w hw
  change (F w)⁻¹*deriv F w=(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ at hD
  have hDF : deriv F w=F w*((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹) := by
    rw [← hD,← mul_assoc,mul_inv_cancel₀ hFW,one_mul]
  have hExp : Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)=F w*(F z)⁻¹ := by
    rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t y w hWN,exp_finiteDysonPhase_eq x t y z hz]
    unfold F gaussianInverseHeatIntegrand
    rw [div_eq_mul_inv]
    ring
  rw [hDF,hExp]
  ring

end
end AggarwalHuang
