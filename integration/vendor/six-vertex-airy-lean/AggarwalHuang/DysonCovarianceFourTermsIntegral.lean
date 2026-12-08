import AggarwalHuang.DysonCovarianceCrossResidueAlgebra
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Exact finite native assembly of the four covariance terms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem DysonContourArc.double_integral_four_terms_of_eq {l₁ u₁ l₂ u₂ : ℝ}
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂) (F F₁ F₂ F₃ F₄ : ℂ → ℂ → ℂ)
    (hEq : ∀ z w,F z w=F₁ z w+F₂ z w+F₃ z w+F₄ z w)
    (hI₁ : Integrable (dysonNativeProductKernel U V F₁)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hI₂ : Integrable (dysonNativeProductKernel U V F₂)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hI₃ : Integrable (dysonNativeProductKernel U V F₃)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hI₄ : Integrable (dysonNativeProductKernel U V F₄)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) ∧
    U.integral (fun z => V.integral (F z))=
      U.integral (fun z => V.integral (F₁ z))+U.integral (fun z => V.integral (F₂ z))+
        U.integral (fun z => V.integral (F₃ z))+U.integral (fun z => V.integral (F₄ z)) := by
  have hPoint (p : ℝ×ℝ) : dysonNativeProductKernel U V F p=
      dysonNativeProductKernel U V F₁ p+dysonNativeProductKernel U V F₂ p+
        dysonNativeProductKernel U V F₃ p+dysonNativeProductKernel U V F₄ p := by
    dsimp only [dysonNativeProductKernel]
    rw [hEq]
    ring
  have hISum := ((hI₁.add hI₂).add hI₃).add hI₄
  have hFull : Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
    hISum.congr (ae_of_all _ fun p => (hPoint p).symm)
  refine ⟨hFull,?_⟩
  rw [U.double_integral_eq_product V hU hV F hFull,
    U.double_integral_eq_product V hU hV F₁ hI₁,
    U.double_integral_eq_product V hU hV F₂ hI₂,
    U.double_integral_eq_product V hU hV F₃ hI₃,
    U.double_integral_eq_product V hU hV F₄ hI₄]
  calc
    _ = ∫ p,dysonNativeProductKernel U V F₁ p+dysonNativeProductKernel U V F₂ p+
        dysonNativeProductKernel U V F₃ p+dysonNativeProductKernel U V F₄ p
        ∂((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) :=
      integral_congr_ae (ae_of_all _ hPoint)
    _ = _ := by
      have hI₁₂ := hI₁.add hI₂
      have hI₁₂₃ := hI₁₂.add hI₃
      have hAdd₁₂₃₄ := integral_add hI₁₂₃ hI₄
      have hAdd₁₂₃ := integral_add hI₁₂ hI₃
      have hAdd₁₂ := integral_add hI₁ hI₂
      simp only [Pi.add_apply] at hAdd₁₂₃₄ hAdd₁₂₃ hAdd₁₂
      rw [hAdd₁₂₃₄,hAdd₁₂₃,hAdd₁₂]

theorem dysonCovarianceGraphResidueOuterKernel_native_four_terms {n : ℕ}
    {l₁ u₁ l₂ u₂ : ℝ} (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (hGG : Integrable (dysonNativeProductKernel U V (dysonCovarianceGraphGraphOuterKernel x GA GB t a b))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hGR : Integrable (dysonNativeProductKernel U V (dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hRG : Integrable (dysonNativeProductKernel U V (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hRR : Integrable (dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    Integrable (dysonNativeProductKernel U V (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) ∧
    U.integral (fun z => V.integral (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z))=
      U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))+
      U.integral (fun z => V.integral (dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z))+
      U.integral (fun z => V.integral (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z))+
      U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z)) := by
  exact U.double_integral_four_terms_of_eq V hU hV _ _ _ _ _
    (dysonCovarianceGraphResidueOuterKernel_eq_four_terms x GA GB t a b cR cL) hGG hGR hRG hRR

theorem dysonCovarianceGraphResidueOuterKernel_native_two_real_sectors {n : ℕ}
    {l₁ u₁ l₂ u₂ : ℝ} (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (hGG : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceGraphGraphOuterKernel x GA GB t a b))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hGR : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hRG : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))))
    (hRR : ∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    (∀ e : Bool,Integrable (dysonNativeProductKernel U (if e then V.conjugate else V)
      (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    (U.integral (fun z => V.integral (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z)))=
    (U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z)))+
    (U.integral (fun z => V.integral (dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceGraphResidueCrossOuterKernel x GA GB t a b cL z)))+
    (U.integral (fun z => V.integral (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z)))+
    (U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))-
      U.integral (fun z => V.conjugate.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))) := by
  have hAll (e : Bool) := dysonCovarianceGraphResidueOuterKernel_native_four_terms
    U (if e then V.conjugate else V) hU hV x GA GB t a b cR cL (hGG e) (hGR e) (hRG e) (hRR e)
  refine ⟨fun e => (hAll e).1,?_⟩
  have hOrdinary := (hAll false).2
  have hReflected := (hAll true).2
  simp only [Bool.false_eq_true,if_false,if_true] at hOrdinary hReflected
  rw [hOrdinary,hReflected]
  ring

end
end AggarwalHuang
