import AggarwalHuang.DysonArcRealRectangle

/-! # Integrability of the real outer sections used in endpoint closure -/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem DysonContourArc.intervalIntegrable_re_outer_sections
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (δ : DysonContourArc a b) (γ : DysonContourArc c d) (K : ℂ × ℂ → ℂ)
    (hI : Integrable (((Icc a b) ×ˢ (Icc c d)).indicator
      (fun p : ℝ × ℝ => δ.velocity p.1*γ.velocity p.2*K (δ.path p.1,γ.path p.2)))
      ((volume : Measure ℝ).prod volume)) :
    IntervalIntegrable (fun q => ∫ r in c..d,
      (γ.velocity r*δ.velocity q*K (δ.path q,γ.path r)).re) volume a b := by
  let F (p : ℝ × ℝ) := δ.velocity p.1*γ.velocity p.2*K (δ.path p.1,γ.path p.2)
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hI
  have hSections := hFI.re.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top]
  change Integrable (fun q => ∫ r in c..d,
    (γ.velocity r*δ.velocity q*K (δ.path q,γ.path r)).re) (volume.restrict (Icc a b))
  convert hSections using 1
  funext q
  rw [intervalIntegral.integral_of_le hcd,←integral_Icc_eq_integral_Ioc]
  congr 1
  funext r
  dsimp only [F]
  change (γ.velocity r*δ.velocity q*K (δ.path q,γ.path r)).re=
    (δ.velocity q*γ.velocity r*K (δ.path q,γ.path r)).re
  congr 1
  ring

end
end AggarwalHuang
