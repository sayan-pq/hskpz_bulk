import AggarwalHuang.DysonCombinedCrossSourceReflection
import AggarwalHuang.DysonFarLeftCapNativeIntegral

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem dysonConjugateIf_neg_conj (e : Bool) (z : ℂ) :
    dysonConjugateIf e (-conj z)= -conj (dysonConjugateIf e z) := by
  cases e <;> simp [dysonConjugateIf]

theorem norm_dysonCombinedCapKernel_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL U : ℝ)
    (S : ℝ → ℂ) (hD : Differentiable ℝ S) (e f first : Bool) (y r : ℝ)
    (hAC : (GA.path (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).im).re ≠ (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).re)
    (hAZ : (GA.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re)
    (hBC : (GB.path (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).im).re ≠ (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).re)
    (hBZ : (GB.path (dysonConjugateIf f (S r)).im).re ≠ (dysonConjugateIf f (S r)).re)
    (hRC : cR ≠ U) (hRZ : cR ≠ (S r).re) (hLC : cL ≠ U) (hLZ : cL ≠ (S r).re) :
    let Sm := fun q => -conj (S (-q))
    ‖(if first then (dysonCombinedSecondVerticalCapKernel (n:=n)) else (dysonCombinedFirstVerticalCapKernel (n:=n)))
      (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cL) (-cR) (-U) Sm e f (y,-r)‖=
    ‖(if first then (dysonCombinedFirstVerticalCapKernel (n:=n)) else (dysonCombinedSecondVerticalCapKernel (n:=n)))
      x GA GB t a b cR cL U S e f (y,r)‖ := by
  intro Sm
  have hCap : dysonConjugateIf e (((-U:ℝ):ℂ)+(y:ℂ)*I)= -conj (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)) := by
    rw [←dysonConjugateIf_neg_conj]
    congr 1
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  have hZ : dysonConjugateIf f (Sm (-r))= -conj (dysonConjugateIf f (S r)) := by
    simp only [Sm,neg_neg,dysonConjugateIf_neg_conj]
  have hDC : deriv Sm (-r)=conj (deriv S r) := by
    simpa only [Sm,neg_neg] using negConj_radial_deriv S hD (-r)
  have hCR : (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)).re=U := by cases e <;> simp [dysonConjugateIf]
  have hZR : (dysonConjugateIf f (S r)).re=(S r).re := by cases f <;> simp [dysonConjugateIf]
  have hK₁ := dysonCovarianceCombinedCrossOuterKernel_neg_conj_source x GA GB t a b cR cL
    (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)) (dysonConjugateIf f (S r)) hAC hAZ hBC hBZ
    (by simpa only [hCR] using hRC) (by simpa only [hZR] using hRZ)
    (by simpa only [hCR] using hLC) (by simpa only [hZR] using hLZ)
  have hK₂ := dysonCovarianceCombinedCrossOuterKernel_neg_conj_source x GA GB t a b cR cL
    (dysonConjugateIf f (S r)) (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)) hAZ hAC hBZ hBC
    (by simpa only [hZR] using hRZ) (by simpa only [hCR] using hRC)
    (by simpa only [hZR] using hLZ) (by simpa only [hCR] using hLC)
  cases first
  · simp only [Bool.false_eq_true,if_false,dysonCombinedFirstVerticalCapKernel,
      dysonCombinedSecondVerticalCapKernel,hCap,hZ,hDC,hK₂,norm_mul,norm_dysonConjugateIf,Complex.norm_conj]
  · simp only [if_true,dysonCombinedFirstVerticalCapKernel,
      dysonCombinedSecondVerticalCapKernel,hCap,hZ,hDC,hK₁,norm_mul,norm_dysonConjugateIf,Complex.norm_conj]

end
end AggarwalHuang
