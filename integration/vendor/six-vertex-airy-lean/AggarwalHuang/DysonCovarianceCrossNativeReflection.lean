import AggarwalHuang.DysonCovarianceCrossSourceReflection
import AggarwalHuang.DysonArcNegConjugate
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Native cross-kernel reflection with the genuine product Fubini theorem -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem DysonContourArc.negConj_swapped_product_transport {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (hab : a ≤ b) (hcd : c ≤ d)
    (K L : ℂ → ℂ → ℂ)
    (hReflection : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,
      L (-conj (V.path r)) (-conj (U.path q))=conj (K (U.path q) (V.path r)))
    (hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Integrable (dysonNativeProductKernel V.negConj U.negConj L)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) ∧
    V.negConj.integral (fun z => U.negConj.integral (L z))=
      conj (U.integral (fun z => V.integral (K z))) := by
  have hAE : dysonNativeProductKernel V.negConj U.negConj L =ᵐ[
      (volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))]
      (fun p => conj (dysonNativeProductKernel U V K p.swap)) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [dysonNativeProductKernel]
    rw [V.negConj_path,U.negConj_path,V.negConj_velocity,U.negConj_velocity,
      hReflection p.2 ⟨hp.2.1.le,hp.2.2⟩ p.1 ⟨hp.1.1.le,hp.1.2⟩]
    simp only [map_mul]
    dsimp only [Prod.swap]
    ring
  have hNew : Integrable (dysonNativeProductKernel V.negConj U.negConj L)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hI.swap).congr hAE.symm
  refine ⟨hNew,?_⟩
  rw [V.negConj.double_integral_eq_product U.negConj hcd hab L hNew,
    U.double_integral_eq_product V hab hcd K hI]
  calc
    _ = ∫ p,conj (dysonNativeProductKernel U V K p.swap)
        ∂(volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)) := integral_congr_ae hAE
    _ = _ := by rw [integral_conj,integral_prod_swap]

theorem dysonCovarianceGraphResidueCross_native_neg_conj_source {n : ℕ} {l₁ u₁ l₂ u₂ : ℝ}
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR : ℝ)
    (hAU : ∀ q ∈ Icc l₁ u₁,(GA.path (U.path q).im).re ≠ (U.path q).re)
    (hAV : ∀ r ∈ Icc l₂ u₂,(GA.path (V.path r).im).re ≠ (V.path r).re)
    (hRU : ∀ q ∈ Icc l₁ u₁,cR ≠ (U.path q).re)
    (hRV : ∀ r ∈ Icc l₂ u₂,cR ≠ (V.path r).re)
    (hI : Integrable (dysonNativeProductKernel U V
      (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    Integrable (dysonNativeProductKernel V.negConj U.negConj
      (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)))
      ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁))) ∧
    V.negConj.integral (fun z => U.negConj.integral
      (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR) z))=
      conj (U.integral (fun z => V.integral (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z))) := by
  apply U.negConj_swapped_product_transport V hU hV _ _ _ hI
  intro q hq r hr
  exact dysonCovarianceGraphResidueCrossOuterKernel_neg_conj_source x GA GB t a b cR
    (U.path q) (V.path r) (hAU q hq) (hAV r hr) (hRU q hq) (hRV r hr)

end
end AggarwalHuang
