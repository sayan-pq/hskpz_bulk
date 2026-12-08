import AggarwalHuang.DysonGeneralCountMean
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The proved general mean estimate on a common phase band -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open SixVertexJams.Dyson
noncomputable section

theorem abs_deformedDysonCountMean_phaseBand_le_commonCap {m : ℕ}
    {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v) (x : strictChamber (m+1))
    (hMass : dysonHeightMass x.val u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x.val u v) x.val (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P) :
    |deformedDysonCountMean t x.val (dysonGraphEdge t x.val u v)-((k:ℝ)+1/2)| ≤
      24*(Real.log 768+6*Real.log (5*P))+314 := by
  let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x.val) (mul_pos ht (criticalCount_pos m))
  let E := dysonGraphEdge t x.val u v
  let B := criticalCount m*ν.real (Ioi E)
  have hMean := abs_deformedDysonCountMean_error_le_commonCap ht x hA hX hP hN hT hInvT hAP E
  change |deformedDysonCountMean t x.val E-B| ≤ _ at hMean
  have hPhase := im_finiteDysonPhase_at_saddle_eq_freeConvolution_tail x.val ht hv hX hMass
  dsimp only at hPhase
  rw [mul_assoc] at hPhase
  change (finiteDysonPhase t E x.val (stieltjesSpectralPoint u v)).im=Real.pi*B at hPhase
  rw [hPhase] at hBand
  rw [show Real.pi*B-Real.pi*((k:ℝ)+1/2)=Real.pi*(B-((k:ℝ)+1/2)) by ring,
    abs_mul,abs_of_pos Real.pi_pos] at hBand
  have hGap : |B-((k:ℝ)+1/2)| ≤ 1 := by
    nlinarith only [hBand,Real.pi_gt_three,abs_nonneg (B-((k:ℝ)+1/2))]
  have hTri := abs_sub_le (deformedDysonCountMean t x.val E) B ((k:ℝ)+1/2)
  change |deformedDysonCountMean t x.val E-((k:ℝ)+1/2)| ≤ _
  linarith only [hTri,hMean,hGap]

theorem abs_deformedDysonCountMean_samePhaseBand_difference_le_commonCap {m : ℕ}
    {t u₁ v₁ u₂ v₂ A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (x : strictChamber (m+1))
    (hMass₁ : dysonHeightMass x.val u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x.val u₂ v₂=t⁻¹) (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x.val u₁ v₁) x.val (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x.val u₂ v₂) x.val (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P) :
    |deformedDysonCountMean t x.val (dysonGraphEdge t x.val u₁ v₁)-
      deformedDysonCountMean t x.val (dysonGraphEdge t x.val u₂ v₂)| ≤
      2*(24*(Real.log 768+6*Real.log (5*P))+314) := by
  have h₁ := abs_deformedDysonCountMean_phaseBand_le_commonCap ht hv₁ x hMass₁ k hBand₁ hA hX hP hN hT hInvT hAP
  have h₂ := abs_deformedDysonCountMean_phaseBand_le_commonCap ht hv₂ x hMass₂ k hBand₂ hA hX hP hN hT hInvT hAP
  have hTri := abs_sub_le (deformedDysonCountMean t x.val (dysonGraphEdge t x.val u₁ v₁))
    ((k:ℝ)+1/2) (deformedDysonCountMean t x.val (dysonGraphEdge t x.val u₂ v₂))
  rw [abs_sub_comm ((k:ℝ)+1/2)] at hTri
  linarith only [hTri,h₁,h₂]

end
end AggarwalHuang
