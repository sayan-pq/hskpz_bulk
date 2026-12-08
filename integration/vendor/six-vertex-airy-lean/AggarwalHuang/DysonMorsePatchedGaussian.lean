import AggarwalHuang.DysonGlobalMorseHomotopy
import AggarwalHuang.DysonBoundaryObservationGaussian

/-!
# Gaussian phase domination throughout the actual contour homotopy

The local modifications improve the descent and ascent real phases. Thus the
source-independent observation Gaussian survives at every pair of homotopy
times. This is a pointwise phase bound, without a velocity-integral claim.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem norm_exp_finiteDysonPhase_morsePatched_sub_le_gaussian
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {α β : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (y : ℝ) :
    let E := dysonGraphEdge t x u v
    let D := dysonGlobalMorseHomotopy x t u v G c quadraticDescentCompression α
    let A := dysonGlobalMorseHomotopy x t u v G c quadraticAscentCompression β
    let Z := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (y:ℂ)
    ‖Complex.exp (finiteDysonPhase t E x (D (stieltjesSpectralPoint u q))-
      finiteDysonPhase t E x (A Z))‖ ≤
      Real.exp (-(v^2*dysonHeightMassSq x u v/64)*(q-v)^2-(y-E)^2/(4*t)) := by
  intro E D A Z
  have hDes := (dysonGlobalMorseHomotopy_descent_properties x ht hv hMass G hG hSrc hTarget
    c hc hAsc hα).2.1 (stieltjesSpectralPoint u q)
  have hAscent := (dysonGlobalMorseHomotopy_ascent_properties x ht hv hMass G hG hSrc hTarget
    c hc hAsc hβ).2.1 Z
  calc
    _ ≤ ‖Complex.exp (finiteDysonPhase t E x (stieltjesSpectralPoint u q)-finiteDysonPhase t E x Z)‖ := by
      rw [Complex.norm_exp,Complex.norm_exp,Complex.sub_re,Complex.sub_re]
      apply Real.exp_le_exp.mpr
      linarith only [hDes,hAscent]
    _ ≤ _ := norm_exp_finiteDysonPhase_boundaryObservation_sub_le_gaussian x ht hv hMass hq y

end
end AggarwalHuang
