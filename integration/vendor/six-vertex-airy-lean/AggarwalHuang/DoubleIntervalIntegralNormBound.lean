import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A genuinely integrable product kernel controls every finite contour rectangle -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem norm_double_intervalIntegral_le_integral_norm
    {K : ℝ×ℝ → ℂ} (hK : Integrable K (volume.prod volume))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ‖∫ x in a..b,∫ y in c..d,K (x,y)‖ ≤ ∫ p,‖K p‖ ∂volume.prod volume := by
  have hRect : IntegrableOn K (Ioc a b ×ˢ Ioc c d) (volume.prod volume) := hK.integrableOn
  have hProd : Integrable K ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    simpa only [IntegrableOn,Measure.prod_restrict] using hRect
  have hEq : (∫ x in a..b,∫ y in c..d,K (x,y))=
      ∫ p in Ioc a b ×ˢ Ioc c d,K p ∂volume.prod volume := by
    simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
    rw [←integral_prod _ hProd,Measure.prod_restrict]
  rw [hEq]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hK.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))

end
end AggarwalHuang
