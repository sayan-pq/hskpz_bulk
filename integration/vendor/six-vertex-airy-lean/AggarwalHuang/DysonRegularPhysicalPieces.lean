import AggarwalHuang.DysonPhysicalCappedPieces

/-! # The reflected physical pieces are genuine global C¹ native paths -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem DysonContourArc.reflected_path_regular {a b : ℝ} (U : DysonContourArc a b)
    (hDiff : Differentiable ℝ U.path) (hDeriv : Continuous (deriv U.path))
    (hVelocity : ∀ r,deriv U.path r=U.velocity r) (e : Bool) :
    let V := if e then U.conjugate else U
    Differentiable ℝ V.path ∧ Continuous (deriv V.path) ∧ ∀ r,deriv V.path r=V.velocity r := by
  cases e
  · exact ⟨hDiff,hDeriv,hVelocity⟩
  · have hConj (r : ℝ) : HasDerivAt (fun q => star (U.path q)) (star (U.velocity r)) r := by
      change HasDerivAt (fun q => conj (U.path q)) (conj (U.velocity r)) r
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hVelocity] using
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDiff r).hasDerivAt
    have hEq : deriv (fun q => star (U.path q))=(fun r => star (deriv U.path r)) := by
      funext r
      exact (hConj r).deriv.trans (congrArg star (hVelocity r).symm)
    refine ⟨fun r => (hConj r).differentiableAt,?_,fun r => (hConj r).deriv⟩
    change Continuous (deriv (fun q => star (U.path q)))
    rw [hEq]
    exact Complex.continuous_conj.comp hDeriv

theorem dysonCappedPhysicalPieces_path_regular (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (l u : ℝ) (zLeft zRight : ℂ) (e : Bool) (i : Fin 3) :
    let P := (dysonCappedPhysicalPieces S hDiff hDeriv l u zLeft zRight i).2.2
    let V := if e then P.conjugate else P
    Differentiable ℝ V.path ∧ Continuous (deriv V.path) ∧ ∀ r,deriv V.path r=V.velocity r := by
  fin_cases i
  · exact ((VerticalGraph.vertical zLeft.re).arc 0 zLeft.im).reflected_path_regular
      (fun r => (hasDerivAt_verticalLinePoint zLeft.re r).differentiableAt)
      (continuous_deriv_verticalLinePoint zLeft.re) (fun r => congrFun (deriv_verticalLinePoint zLeft.re) r) e
  · exact (c1DysonContourArc S hDiff hDeriv l u).reflected_path_regular hDiff hDeriv (fun _ => rfl) e
  · exact ((VerticalGraph.vertical zRight.re).arc zRight.im 0).reflected_path_regular
      (fun r => (hasDerivAt_verticalLinePoint zRight.re r).differentiableAt)
      (continuous_deriv_verticalLinePoint zRight.re) (fun r => congrFun (deriv_verticalLinePoint zRight.re) r) e

theorem DysonContourArc.product_integrable_integral_eq_regular_nine_pieces
    {a c d b A C D B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (P Q : Fin 3 → (Σ l : ℝ,Σ r : ℝ,DysonContourArc l r))
    (hP : ∀ i,Differentiable ℝ (P i).2.2.path ∧ Continuous (deriv (P i).2.2.path) ∧
      ∀ r,deriv (P i).2.2.path r=(P i).2.2.velocity r)
    (hQ : ∀ i,Differentiable ℝ (Q i).2.2.path ∧ Continuous (deriv (Q i).2.2.path) ∧
      ∀ r,deriv (Q i).2.2.path r=(Q i).2.2.velocity r)
    (hs : ∀ i,(P i).1 ≠ (P i).2.1) (ht : ∀ i,(Q i).1 ≠ (Q i).2.1)
    (hU : ∀ i,EqOn (fun q => (P i).2.2.path (affineIntervalParameter (P i).1 (P i).2.1
      (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q)) U.path
      (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
    (hV : ∀ i,EqOn (fun q => (Q i).2.2.path (affineIntervalParameter (Q i).1 (Q i).2.1
      (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q)) V.path
      (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
    (F : ℂ → ℂ → ℂ)
    (hI : ∀ i j,IntegrableOn (dysonNativeProductKernel (P i).2.2 (Q j).2.2 F)
      (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume)) :
    Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      U.integral (fun z => V.integral (F z))=
        ∑ i : Fin 3×Fin 3,(P i.1).2.2.integral (fun z => (Q i.2).2.2.integral (F z)) := by
  have hPIntegral (i : Fin 3) (f : ℂ → ℂ) :
      (c1DysonContourArc (P i).2.2.path (hP i).1 (hP i).2.1 (P i).1 (P i).2.1).integral f=
        (P i).2.2.integral f := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [c1DysonContourArc]
    rw [(hP i).2.2 r]
  have hQIntegral (i : Fin 3) (f : ℂ → ℂ) :
      (c1DysonContourArc (Q i).2.2.path (hQ i).1 (hQ i).2.1 (Q i).1 (Q i).2.1).integral f=
        (Q i).2.2.integral f := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [c1DysonContourArc]
    rw [(hQ i).2.2 r]
  have hPhysical (i j : Fin 3) : IntegrableOn (dysonNativeProductKernel
      (c1DysonContourArc (P i).2.2.path (hP i).1 (hP i).2.1 (P i).1 (P i).2.1)
      (c1DysonContourArc (Q j).2.2.path (hQ j).1 (hQ j).2.1 (Q j).1 (Q j).2.1) F)
      (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume) := by
    have hEq : dysonNativeProductKernel
        (c1DysonContourArc (P i).2.2.path (hP i).1 (hP i).2.1 (P i).1 (P i).2.1)
        (c1DysonContourArc (Q j).2.2.path (hQ j).1 (hQ j).2.1 (Q j).1 (Q j).2.1) F=
        dysonNativeProductKernel (P i).2.2 (Q j).2.2 F := by
      funext r
      dsimp only [dysonNativeProductKernel,c1DysonContourArc]
      rw [(hP i).2.2 r.1,(hQ j).2.2 r.2]
    rw [hEq]
    exact hI i j
  obtain ⟨hTotal,hIntegral⟩ := U.product_integrable_integral_eq_affine_nine_pieces V hac hcd hdb hAC hCD hDB
    (fun i => (P i).2.2.path) (fun i => (Q i).2.2.path) (fun i => (hP i).1) (fun i => (hP i).2.1)
    (fun i => (hQ i).1) (fun i => (hQ i).2.1) (fun i => (P i).1) (fun i => (P i).2.1)
    (fun i => (Q i).1) (fun i => (Q i).2.1) hs ht hU hV F hPhysical
  refine ⟨hTotal,hIntegral.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  simp only [hPIntegral,hQIntegral]

end
end AggarwalHuang
