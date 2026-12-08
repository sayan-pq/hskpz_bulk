import AggarwalHuang.DysonMorseActualCountCore
import AggarwalHuang.DysonMorseQuantitativeCore
import AggarwalHuang.DysonContourSubarcs

/-!
# Local count bounds for native globally patched contours

The estimates depend on the actual path on the core intervals, so they apply
to restrictions of larger native patched contours, independently of the
chosen endpoint velocity representatives.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem DysonContourArc.nested_integral_eq_of_paths {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (δ δ' : DysonContourArc a b) (γ γ' : DysonContourArc c d)
    (hδ : EqOn δ'.path δ.path (Icc a b)) (hγ : EqOn γ'.path γ.path (Icc c d))
    (f : ℂ → ℂ → ℂ) :
    γ'.integral (fun z => δ'.integral (fun w => f w z))=
      γ.integral (fun z => δ.integral (fun w => f w z)) := by
  rw [γ.integral_eq_of_path_eqOn hcd γ' hγ]
  congr 1
  funext z
  exact δ.integral_eq_of_path_eqOn hab δ' hδ (fun w => f w z)

theorem norm_dysonMorse_actual_halfPhase_core_count_integrals_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im=
      Real.pi*((k:ℝ)+1/2))
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (δ : DysonContourArc (v-v/16000) (v+v/16000))
    (γ : DysonContourArc (dysonGraphEdge t x u v-Real.sqrt t/(128000*(m+1:ℝ)))
      (dysonGraphEdge t x u v+Real.sqrt t/(128000*(m+1:ℝ))))
    (hδPath : EqOn δ.path (fun q => dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
      (stieltjesSpectralPoint u q)) (Icc (v-v/16000) (v+v/16000)))
    (hγPath : EqOn γ.path (fun r => dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
      (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) r))
      (Icc (dysonGraphEdge t x u v-Real.sqrt t/(128000*(m+1:ℝ)))
        (dysonGraphEdge t x u v+Real.sqrt t/(128000*(m+1:ℝ))))) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ‖γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi ∧
      ‖γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi := by
  intro F
  let E := dysonGraphEdge t x u v
  let D := Real.sqrt t/(128000*(m+1:ℝ))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hV : v-v/16000 ≤ v+v/16000 := by linarith only [hv]
  have hA : E-D ≤ E+D := by linarith only [hD]
  let ρ := dysonMorseVerticalCoreParameter x t u v c
  let ρ' := dysonMorseVerticalCoreParameterDeriv x t u v c
  let σ := dysonMorseBoundaryCoreParameter x ht u v c
  let σ' := dysonMorseBoundaryCoreParameterDeriv x ht u v c
  obtain ⟨hρ,hρ',hDρ,hMapρ,-,hρPath,-⟩ :=
    dysonMorse_vertical_core_parameter_properties x ht hv hMass G hG hSrc hTarget c hc hcRe
  obtain ⟨hσ,hσ',hDσ,hMapσ,hMonoσ,hσPath,-⟩ :=
    dysonMorse_boundary_core_parameter_properties x ht hv hMass G hG hSrc hTarget c hc hcRe hAsc
      (dysonMorse_boundary_halfPhase_core_interval x ht hv hMass k hPhase)
  let δ₀ := dysonMorseParametrizedRayArc x ht hv hMass G hG hSrc hTarget b hb hV ρ ρ' hρ hρ' hDρ hMapρ
  let γ₀ := dysonMorseParametrizedRayArc x ht hv hMass G hG hSrc hTarget c hc hA σ σ' hσ hσ' hDσ hMapσ
  have hEqδ : EqOn δ.path δ₀.path (Icc (v-v/16000) (v+v/16000)) := by
    intro q hq
    rw [hδPath hq]
    dsimp only
    rw [hρPath q hq]
    change G.symm ((ρ q:ℂ)*(I*c))=G.symm ((ρ q:ℂ)*b)
    rw [hOrth]
  have hEqγ : EqOn γ.path γ₀.path (Icc (E-D) (E+D)) := by
    intro r hr
    rw [hγPath hr]
    dsimp only
    rw [hσPath r hr]
    rfl
  have hEqConj : EqOn γ.conjugate.path γ₀.conjugate.path (Icc (E-D) (E+D)) :=
    fun r hr => congrArg conj (hEqγ hr)
  have hBounds := norm_dysonMorseParametrizedRayArc_count_integrals_le x ht hv hMass G hG hSrc hTarget
    b c hb hc hOrth hDes hAsc hV hA ρ ρ' σ σ' hρ hρ' hDρ hMapρ hσ hσ' hDσ hMapσ hMonoσ.injOn
  constructor
  · rw [DysonContourArc.nested_integral_eq_of_paths hV hA δ₀ δ γ₀ γ hEqδ hEqγ]
    exact hBounds.1
  · rw [DysonContourArc.nested_integral_eq_of_paths hV hA δ₀ δ γ₀.conjugate γ.conjugate hEqδ hEqConj]
    exact hBounds.2

end
end AggarwalHuang
