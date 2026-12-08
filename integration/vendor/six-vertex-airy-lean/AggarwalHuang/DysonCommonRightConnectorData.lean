import AggarwalHuang.DysonDescentGraphSourceReflection
import AggarwalHuang.DysonRightReflectedBranchCorrection
import AggarwalHuang.DysonResidueRadialCutoff

/-! # A reflected native connector retaining its proved local left-chart certificate -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

structure DysonCommonRightConnectorData {m : ℕ} (x : Fin (m+1) → ℝ) (t u₁ v₁ u₂ v₂ P : ℝ)
    (GA GB : VerticalGraph) (S₁ S₂ : ℝ → ℂ) where
  direction : ℂ
  mirror : DysonContourArc 0 1
  unit : ‖direction‖=1
  direction_re : (1/2:ℝ) ≤ direction.re
  hessian : dysonSaddleHessian (fun i => -x i) (-u₁) v₁*direction^2=
    (‖dysonSaddleHessian (fun i => -x i) (-u₁) v₁‖:ℂ)
  start : mirror.path 0= -conj (S₁ (dysonResidueRadialCutoff x u₁ v₁ P))
  finish : mirror.path 1= -conj (S₂ (dysonResidueRadialCutoff x u₂ v₂ P))
  tube : ∀ q ∈ Icc (0:ℝ) 1,
    mirror.path q ∈ Metric.ball (stieltjesSpectralPoint (-u₁) v₁) (v₁/400) ∧
    0 < (mirror.path q).im ∧
    (mirror.path q).re < (GA.negConj.path (mirror.path q).im).re ∧
    (mirror.path q).re < (GB.negConj.path (mirror.path q).im).re ∧
    (dysonSaddleMorseCoordinate (fun i => -x i) t (-u₁) v₁ (mirror.path q)/direction).re ≤
      -(dysonResidueRadialCutoff x u₁ v₁ P)/8 ∧
    ‖dysonSaddleMorseCoordinate (fun i => -x i) t (-u₁) v₁ (mirror.path q)‖ ≤
      2*dysonResidueRadialCutoff x u₁ v₁ P ∧
    ‖mirror.velocity q‖ ≤ 8*dysonResidueRadialCutoff x u₁ v₁ P ∧
    ‖mirror.path q-stieltjesSpectralPoint (-u₁) v₁‖ ≤ 4*dysonResidueRadialCutoff x u₁ v₁ P
  length : (∫ q in (0:ℝ)..1,‖mirror.velocity q‖) ≤ 8*dysonResidueRadialCutoff x u₁ v₁ P
  phase_avoid : ∀ q ∈ Ioo (0:ℝ) 1,
    (finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u₁) v₁) (fun i => -x i) (mirror.path q)).im ≠
      (finiteDysonPhase t (dysonGraphEdge t (fun i => -x i) (-u₁) v₁) (fun i => -x i)
        (stieltjesSpectralPoint (-u₁) v₁)).im

namespace DysonCommonRightConnectorData
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ P : ℝ}
  {GA GB : VerticalGraph} {S₁ S₂ : ℝ → ℂ}

def arc (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂) : DysonContourArc 0 1 := D.mirror.negConj

@[simp] theorem arc_path (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂) (q : ℝ) :
    D.arc.path q= -conj (D.mirror.path q) := rfl

@[simp] theorem arc_velocity (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂) (q : ℝ) :
    D.arc.velocity q= -conj (D.mirror.velocity q) := rfl

theorem arc_start (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂) :
    D.arc.path 0=S₁ (dysonResidueRadialCutoff x u₁ v₁ P) := by
  simp only [arc_path,D.start,map_neg,Complex.conj_conj,neg_neg]

theorem arc_finish (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂) :
    D.arc.path 1=S₂ (dysonResidueRadialCutoff x u₂ v₂ P) := by
  simp only [arc_path,D.finish,map_neg,Complex.conj_conj,neg_neg]

theorem arc_geometry (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    D.arc.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
    0 < (D.arc.path q).im ∧ (GA.path (D.arc.path q).im).re < (D.arc.path q).re ∧
    (GB.path (D.arc.path q).im).re < (D.arc.path q).re ∧
    ‖D.arc.velocity q‖ ≤ 8*dysonResidueRadialCutoff x u₁ v₁ P ∧
    ‖D.arc.path q-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*dysonResidueRadialCutoff x u₁ v₁ P := by
  have h := D.tube q hq
  have hPoint : stieltjesSpectralPoint (-u₁) v₁= -conj (stieltjesSpectralPoint u₁ v₁) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hNorm : ‖D.arc.path q-stieltjesSpectralPoint u₁ v₁‖=
      ‖D.mirror.path q-stieltjesSpectralPoint (-u₁) v₁‖ := by
    rw [←Complex.norm_conj (D.arc.path q-stieltjesSpectralPoint u₁ v₁)]
    simp only [arc_path,map_sub,map_neg,Complex.conj_conj,hPoint]
    rw [show -D.mirror.path q-conj (stieltjesSpectralPoint u₁ v₁)=
      -(D.mirror.path q- -conj (stieltjesSpectralPoint u₁ v₁)) by ring,norm_neg]
  have hBall : D.arc.path q ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
    rw [Metric.mem_ball,dist_eq_norm,hNorm]
    simpa only [dist_eq_norm] using Metric.mem_ball.mp h.1
  refine ⟨hBall,?_,?_,?_,?_,?_⟩
  · simpa only [arc_path,Complex.neg_im,Complex.conj_im,neg_neg] using h.2.1
  · have hh := h.2.2.1
    simp only [VerticalGraph.negConj_path,Complex.neg_re,Complex.conj_re] at hh
    simpa only [arc_path,Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re] using
      (show (GA.path (D.mirror.path q).im).re < -(D.mirror.path q).re by linarith only [hh])
  · have hh := h.2.2.2.1
    simp only [VerticalGraph.negConj_path,Complex.neg_re,Complex.conj_re] at hh
    simpa only [arc_path,Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re] using
      (show (GB.path (D.mirror.path q).im).re < -(D.mirror.path q).re by linarith only [hh])
  · simpa only [arc_velocity,norm_neg,Complex.norm_conj] using h.2.2.2.2.2.2.1
  · exact hNorm.trans_le h.2.2.2.2.2.2.2

theorem arc_length (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂) :
    (∫ q in (0:ℝ)..1,‖D.arc.velocity q‖) ≤ 8*dysonResidueRadialCutoff x u₁ v₁ P := by
  simpa only [arc_velocity,norm_neg,Complex.norm_conj] using D.length

theorem arc_phase_avoid (D : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P GA GB S₁ S₂)
    (hv₁ : 0 < v₁) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
    (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (D.arc.path q)).im ≠
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im := by
  have hU := (D.arc_geometry q ⟨hq.1.le,hq.2.le⟩).2.1
  have hs : 0 < (stieltjesSpectralPoint u₁ v₁).im := by simpa only [stieltjesSpectralPoint_im] using hv₁
  have hDiff := finiteDysonPhase_neg_conj_source_difference x t (dysonGraphEdge t x u₁ v₁) hU hs
  have hPoint : stieltjesSpectralPoint (-u₁) v₁= -conj (stieltjesSpectralPoint u₁ v₁) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [←dysonGraphEdge_neg_source,←hPoint,arc_path] at hDiff
  simp only [map_neg,Complex.conj_conj,neg_neg] at hDiff
  have hi := congrArg Complex.im hDiff
  simp only [Complex.sub_im,Complex.conj_im] at hi
  intro hEq
  rw [arc_path] at hEq
  exact D.phase_avoid q hq (by linarith only [hi,hEq])

end DysonCommonRightConnectorData
end
end AggarwalHuang
