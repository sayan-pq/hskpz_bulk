import AggarwalHuang.DysonNormalizedResidueKernelArms
import AggarwalHuang.GaussianNativeArcTransfer
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Residue kernels and true native products are independent of exterior line choices -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem dysonNormalizedFullResidueKernel_eq_of_interior_lines {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL dR dL : ℝ) (z w : ℂ)
    (hz : cL < z.re ∧ z.re < cR) (hw : cL < w.re ∧ w.re < cR)
    (hz' : dL < z.re ∧ z.re < dR) (hw' : dL < w.re ∧ w.re < dR) :
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL z w=
      dysonNormalizedFullResidueKernel x GA GB t a b dR dL z w := by
  unfold dysonNormalizedFullResidueKernel verticalGraphCutOffset
  simp only [if_neg hz.2.asymm,if_neg hw.2.asymm,if_neg hz'.2.asymm,if_neg hw'.2.asymm,
    if_pos hz.1,if_pos hw.1,if_pos hz'.1,if_pos hw'.1]

theorem DysonContourArc.integral_integral_congr_of_eq_on_paths
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (F H : ℂ → ℂ → ℂ)
    (hEq : ∀ p ∈ uIcc a b,∀ q ∈ uIcc c d,F (U.path p) (V.path q)=H (U.path p) (V.path q)) :
    U.integral (fun z => V.integral (F z))=U.integral (fun z => V.integral (H z)) := by
  apply intervalIntegral.integral_congr
  intro p hp
  change U.velocity p*(∫ q in c..d,V.velocity q*F (U.path p) (V.path q))=
    U.velocity p*(∫ q in c..d,V.velocity q*H (U.path p) (V.path q))
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  dsimp only
  rw [hEq p hp q hq]

theorem DysonContourArc.product_integrable_congr_of_eq_on_paths
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (F H : ℂ → ℂ → ℂ)
    (hEq : ∀ p ∈ uIcc a b,∀ q ∈ uIcc c d,F (U.path p) (V.path q)=H (U.path p) (V.path q))
    (hI : IntegrableOn (dysonNativeProductKernel U V F) (uIcc a b ×ˢ uIcc c d) (volume.prod volume)) :
    IntegrableOn (dysonNativeProductKernel U V H) (uIcc a b ×ˢ uIcc c d) (volume.prod volume) := by
  apply hI.congr
  filter_upwards [ae_restrict_mem (measurableSet_uIcc.prod measurableSet_uIcc)] with p hp
  unfold dysonNativeProductKernel
  rw [hEq p.1 hp.1 p.2 hp.2]

end
end AggarwalHuang
