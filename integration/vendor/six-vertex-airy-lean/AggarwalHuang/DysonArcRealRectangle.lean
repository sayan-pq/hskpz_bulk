import AggarwalHuang.DysonArcProductIntegrability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real parameter rectangles for native double contour integrals

Product integrability of the actual velocity-weighted kernel permits
Fubini and the real-part map to be applied without any estimate premise.
-/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem DysonContourArc.re_integral_integral_eq_swap
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (δ : DysonContourArc a b) (γ : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hI : Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => δ.velocity p.1*γ.velocity p.2*K (δ.path p.1,γ.path p.2)))
      ((volume : Measure ℝ).prod volume)) :
    (γ.integral (fun z => δ.integral (fun w => K (w,z)))).re =
      ∫ q in a..b,∫ r in c..d,
        (γ.velocity r*δ.velocity q*K (δ.path q,γ.path r)).re := by
  let F (p : ℝ × ℝ) := δ.velocity p.1*γ.velocity p.2*K (δ.path p.1,γ.path p.2)
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hI
  rw [δ.integral_integral_eq_rectangle hab hcd γ K hI]
  change (∫ p : ℝ × ℝ,(((Icc a b) ×ˢ (Icc c d)).indicator F) p ∂_).re = _
  rw [integral_indicator hJ,←Measure.prod_restrict]
  have hRe : (∫ p : ℝ × ℝ,F p ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))).re =
      ∫ p : ℝ × ℝ,(F p).re ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) :=
    (Complex.reCLM.integral_comp_comm hFI).symm
  rw [hRe]
  have hRI : Integrable (fun p : ℝ × ℝ => (F p).re)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := hFI.re
  rw [integral_prod (fun p : ℝ × ℝ => (F p).re) hRI]
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ←integral_Icc_eq_integral_Ioc]
  congr 1
  funext q
  congr 1
  funext r
  congr 1
  dsimp only [F]
  ring

end
end AggarwalHuang
