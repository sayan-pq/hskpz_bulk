import AggarwalHuang.DysonMorseParametrizedArcs
import AggarwalHuang.DysonMorseBoundaryCoreParameter
import AggarwalHuang.DysonMorseVerticalCoreParameter
import AggarwalHuang.DysonSteepDirectionComponents

/-!
# Constructed local count cores for the actual arbitrary-source contours

The original vertical contour and the actual characteristic boundary are
patched, with all real changes of parameter constructed and checked. Both
upper and conjugate-lower local native count integrals have universal bounds.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem exists_dysonMorse_actual_count_core {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) :
    let E := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ∃ (G : OpenPartialHomeomorph ℂ ℂ) (b c : ℂ) (a₁ a₂ : ℝ)
      (δ : DysonContourArc (v-v/16000) (v+v/16000)) (γ : DysonContourArc a₁ a₂),
      (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v ∧
      G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) ∧
      Metric.closedBall 0 (v/1600) ⊆ G.target ∧ G ((u:ℂ)+(v:ℂ)*I)=0 ∧
      ‖b‖=1 ∧ ‖c‖=1 ∧ b=I*c ∧ (1/2:ℝ) ≤ c.re ∧
      dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ) ∧
      dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ) ∧
      a₁ < E ∧ E < a₂ ∧
      EqOn δ.path (fun q => dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
        (stieltjesSpectralPoint u q)) (Icc (v-v/16000) (v+v/16000)) ∧
      EqOn γ.path (fun r => dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
        (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
          (mul_pos ht (criticalCount_pos m)) r)) (Icc a₁ a₂) ∧
      ‖γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi ∧
      ‖γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi := by
  intro E F
  obtain ⟨G,hG,hSrc,hTarget,-,hZero⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,hc,hDes,hAsc,hOrth,-,hcRe⟩ :=
    exists_unit_positive_steep_directions (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  obtain ⟨a₁,a₂,ha₁,ha₂,hCore⟩ := exists_dysonMorse_boundary_core_interval x ht hv hMass
  have ha : a₁ ≤ a₂ := ha₁.le.trans ha₂.le
  have hV : v-v/16000 ≤ v+v/16000 := by linarith only [hv]
  let ρ := dysonMorseVerticalCoreParameter x t u v c
  let ρ' := dysonMorseVerticalCoreParameterDeriv x t u v c
  let σ := dysonMorseBoundaryCoreParameter x ht u v c
  let σ' := dysonMorseBoundaryCoreParameterDeriv x ht u v c
  obtain ⟨hρ,hρ',hDρ,hMapρ,-,hρPath,-⟩ :=
    dysonMorse_vertical_core_parameter_properties x ht hv hMass G hG hSrc hTarget c hc hcRe
  obtain ⟨hσ,hσ',hDσ,hMapσ,hMonoσ,hσPath,-⟩ :=
    dysonMorse_boundary_core_parameter_properties x ht hv hMass G hG hSrc hTarget c hc hcRe hAsc hCore
  let δ := dysonMorseParametrizedRayArc x ht hv hMass G hG hSrc hTarget b hb hV ρ ρ' hρ hρ' hDρ hMapρ
  let γ := dysonMorseParametrizedRayArc x ht hv hMass G hG hSrc hTarget c hc ha σ σ' hσ hσ' hDσ hMapσ
  have hBounds := norm_dysonMorseParametrizedRayArc_count_integrals_le x ht hv hMass G hG hSrc hTarget
    b c hb hc hOrth hDes hAsc hV ha ρ ρ' σ σ' hρ hρ' hDρ hMapρ hσ hσ' hDσ hMapσ hMonoσ.injOn
  refine ⟨G,b,c,a₁,a₂,δ,γ,hG,hSrc,hTarget,hZero,hb,hc,hOrth,hcRe,hDes,hAsc,ha₁,ha₂,?_,?_,hBounds.1,hBounds.2⟩
  · intro q hq
    change G.symm ((ρ q:ℂ)*b)=_
    rw [hOrth]
    exact (hρPath q hq).symm
  · intro r hr
    change G.symm ((σ r:ℂ)*c)=_
    exact (hσPath r hr).symm

end
end AggarwalHuang
