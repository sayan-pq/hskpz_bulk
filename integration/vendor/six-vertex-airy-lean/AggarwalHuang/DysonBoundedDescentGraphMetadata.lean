import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonNegConjugatePhaseCurve
import AggarwalHuang.VerticalGraphNegConjugate

/-! # The bounded phase-graph fields needed by actual cap limits, including source reflection -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

structure DysonBoundedDescentGraphMetadata {m : ℕ} (x : Fin (m+1) → ℝ) (t u v : ℝ) where
  graph : VerticalGraph
  realBound : ℝ
  velocityBound : ℝ
  bounded_re : ∀ y,|(graph.path y).re| ≤ realBound
  velocity_measurable : AEStronglyMeasurable graph.velocity volume
  velocity_bound : ∀ y,‖graph.velocity y‖ ≤ velocityBound
  reflection : ∀ y,graph.path (-y)=conj (graph.path y)
  phase : ∀ y,0 < y →
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (graph.path y)).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (graph.path y)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re

def DysonDescentGraphPhaseData.capMetadata {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) : DysonBoundedDescentGraphMetadata x t u v where
  graph := D.graph
  realBound := D.realBound
  velocityBound := D.velocityBound
  bounded_re := D.bounded_re
  velocity_measurable := D.velocity_measurable
  velocity_bound := D.velocity_bound
  reflection := D.reflection
  phase := D.phase

def DysonBoundedDescentGraphMetadata.negConj {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    (D : DysonBoundedDescentGraphMetadata x t u v) (hv : 0 < v) :
    DysonBoundedDescentGraphMetadata (fun i => -x i) t (-u) v where
  graph := D.graph.negConj
  realBound := D.realBound
  velocityBound := D.velocityBound
  bounded_re := D.graph.negConj_real_bound D.bounded_re
  velocity_measurable := D.graph.negConj_velocity_aestronglyMeasurable D.velocity_measurable
  velocity_bound := D.graph.negConj_velocity_bound D.velocity_bound
  reflection := fun y => by
    simp only [VerticalGraph.negConj_path,D.reflection,map_neg,Complex.conj_conj]
  phase := fun y hy => by
    have hs : 0 < (stieltjesSpectralPoint u v).im := by simpa only [stieltjesSpectralPoint_im] using hv
    have hw : 0 < (D.graph.path y).im := by simpa only [D.graph.im_path] using hy
    have h := finiteDysonPhase_neg_conj_source_difference x t (dysonGraphEdge t x u v) hw hs
    have hPoint : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
      simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring
    rw [←dysonGraphEdge_neg_source,←hPoint] at h
    have hIm := congrArg Complex.im h
    have hRe := congrArg Complex.re h
    simp only [Complex.sub_im,Complex.conj_im,Complex.sub_re,Complex.conj_re] at hIm hRe
    simp only [VerticalGraph.negConj_path]
    change _ = _ at hIm
    have hPhase := D.phase y hy
    exact ⟨by linarith only [hIm,hPhase.1],by linarith only [hRe,hPhase.2]⟩

end
end AggarwalHuang
