import AggarwalHuang.DysonRightBranchEndpointIncrement
import AggarwalHuang.DysonReflectedDividedDifferenceChain
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Exact divided differences under upper source reflection, including the diagonal -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def dysonNegConjugateFunction (H : ℂ → ℂ) (z : ℂ) : ℂ := -conj (H (-conj z))

theorem dysonNegConjugateFunction_neg_conj (H : ℂ → ℂ) (z : ℂ) :
    dysonNegConjugateFunction H (-conj z)= -conj (H z) := by
  simp only [dysonNegConjugateFunction,map_neg,Complex.conj_conj,neg_neg]

theorem dysonNegConjugateFunction_involution (H : ℂ → ℂ) :
    dysonNegConjugateFunction (dysonNegConjugateFunction H)=H := by
  funext z
  simp only [dysonNegConjugateFunction,map_neg,Complex.conj_conj,neg_neg]

theorem hasDerivAt_dysonNegConjugateFunction {H : ℂ → ℂ} {z h : ℂ}
    (hH : HasDerivAt H h z) :
    HasDerivAt (dysonNegConjugateFunction H) (conj h) (-conj z) := by
  have hC := hH.conj_conj
  have hAt : HasDerivAt (conj ∘ H ∘ conj) (conj h) (-(-conj z)) := by
    simpa only [neg_neg] using hC
  have hComp := (hAt.comp (-conj z) ((hasDerivAt_id (-conj z)).neg)).neg
  unfold dysonNegConjugateFunction
  simpa only [Function.comp_def,Pi.neg_def,id_eq,map_neg,mul_neg,mul_one,neg_neg] using hComp

theorem deriv_dysonNegConjugateFunction (H : ℂ → ℂ) (z : ℂ) :
    deriv (dysonNegConjugateFunction H) (-conj z)=conj (deriv H z) := by
  by_cases hH : DifferentiableAt ℂ H z
  · exact (hasDerivAt_dysonNegConjugateFunction hH.hasDerivAt).deriv
  · have hNo : ¬DifferentiableAt ℂ (dysonNegConjugateFunction H) (-conj z) := by
      intro h
      have hBack := (hasDerivAt_dysonNegConjugateFunction h.hasDerivAt).differentiableAt
      apply hH
      simpa only [dysonNegConjugateFunction_involution,map_neg,Complex.conj_conj,neg_neg] using hBack
    rw [deriv_zero_of_not_differentiableAt hNo,deriv_zero_of_not_differentiableAt hH,map_zero]

theorem dslope_dysonNegConjugateFunction (H : ℂ → ℂ) (z w : ℂ) :
    dslope (dysonNegConjugateFunction H) (-conj z) (-conj w)=conj (dslope H z w) := by
  by_cases he : z=w
  · subst w
    rw [dslope_same,dslope_same,deriv_dysonNegConjugateFunction]
  · have hNe : -conj w ≠ -conj z := by
      intro h
      apply he
      have h' := congrArg (fun q : ℂ => -conj q) h
      simpa only [map_neg,Complex.conj_conj,neg_neg] using h'.symm
    rw [dslope_of_ne _ hNe,dslope_of_ne _ (Ne.symm he),slope_def_field,slope_def_field,
      dysonNegConjugateFunction_neg_conj,dysonNegConjugateFunction_neg_conj]
    simp only [map_div₀,map_sub]
    rw [show -conj w-(-conj z)= -(conj w-conj z) by ring,
      show -conj (H w)-(-conj (H z))= -(conj (H w)-conj (H z)) by ring,neg_div_neg_eq]

private theorem dyson_intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    (∫ q in a..b,conj (f q))=conj (∫ q in a..b,f q) := by
  simp only [intervalIntegral,integral_conj,map_sub]

theorem nativeDividedDifferencePair_negConj {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) :
    nativeDividedDifferencePair U.negConj V.negConj (dysonNegConjugateFunction H)=
      conj (nativeDividedDifferencePair U V H) := by
  have hInner (v : ℂ) : U.negConj.integral (fun u => dslope (dysonNegConjugateFunction H) u (-conj v))=
      -conj (U.integral (fun u => dslope H u v)) := by
    change (∫ q in a..b,-conj (U.velocity q)*dslope (dysonNegConjugateFunction H) (-conj (U.path q)) (-conj v))=
      -conj (∫ q in a..b,U.velocity q*dslope H (U.path q) v)
    rw [←dyson_intervalIntegral_conj,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    rw [dslope_dysonNegConjugateFunction]
    simp only [map_mul]
    ring
  change (∫ r in c..d,-conj (V.velocity r)*U.negConj.integral
    (fun u => dslope (dysonNegConjugateFunction H) u (-conj (V.path r))))=_
  simp only [hInner]
  change (∫ r in c..d,-conj (V.velocity r)*(-conj (U.integral (fun u => dslope H u (V.path r)))))=
    conj (∫ r in c..d,V.velocity r*U.integral (fun u => dslope H u (V.path r)))
  rw [←dyson_intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  simp only [map_mul]
  ring

theorem nativeReflectedDividedDifferencePair_negConj {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) :
    nativeReflectedDividedDifferencePair U.negConj V.negConj (dysonNegConjugateFunction H)=
      conj (nativeReflectedDividedDifferencePair U V H) := by
  have h00 := nativeDividedDifferencePair_negConj U V H
  have h01 := nativeDividedDifferencePair_negConj U V.conjugate H
  have h10 := nativeDividedDifferencePair_negConj U.conjugate V H
  have h11 := nativeDividedDifferencePair_negConj U.conjugate V.conjugate H
  unfold nativeReflectedDividedDifferencePair
  simp only [map_add,map_sub]
  simp only [nativeDividedDifferencePair,DysonContourArc.integral,DysonContourArc.negConj,
    DysonContourArc.conjugate,map_neg,Complex.conj_conj] at h00 h01 h10 h11 ⊢
  linear_combination h00-h01-h10+h11

end
end AggarwalHuang
