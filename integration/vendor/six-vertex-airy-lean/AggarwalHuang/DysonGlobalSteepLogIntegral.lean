import AggarwalHuang.DysonGlobalSteepLogKernel
import AggarwalHuang.ExponentialQuadrantMajorant

/-!
# The full weighted logarithmic integrals on actual global steep branches
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_global_steep_pair_log_integrals_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) :
    let s := stieltjesSpectralPoint u v
    let μ := positiveExponentialMeasure.prod positiveExponentialMeasure
    let K (p : ℝ × ℝ) := Real.exp (-p.1-p.2)*
      |Real.log ‖positiveCurveExtension W s p.1-positiveCurveExtension Z s p.2‖|
    let Kcross (p : ℝ × ℝ) := Real.exp (-p.1-p.2)*
      |Real.log ‖positiveCurveExtension W s p.1-star (positiveCurveExtension Z s p.2)‖|
    Integrable K μ ∧ (∫ p, K p ∂μ) ≤ Real.log 768+6*Real.log P+16 ∧
      Integrable Kcross μ ∧ (∫ p, Kcross p ∂μ) ≤ Real.log 768+6*Real.log P+10 := by
  intro s μ K Kcross
  let M := Real.log 768+6*Real.log P
  have hM : 0 ≤ M := by
    have hConstant := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have hLogP := Real.log_nonneg hP
    dsimp only [M]
    linarith only [hConstant,hLogP]
  have hBounds := dyson_global_steep_pair_log_bounds_of_commonCap x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint
  let L (p : ℝ × ℝ) :=
    |Real.log ‖positiveCurveExtension W s p.1-positiveCurveExtension Z s p.2‖|
  let Lcross (p : ℝ × ℝ) :=
    |Real.log ‖positiveCurveExtension W s p.1-star (positiveCurveExtension Z s p.2)‖|
  have hContinuous : ContinuousOn L ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :=
    continuousOn_steep_pair_log_norm x W Z s
      (finiteDysonPhase t (dysonGraphEdge t x u v) x s) hWPhase hZPhase
  have hContinuousCross : ContinuousOn Lcross ((Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :=
    continuousOn_steep_cross_log_norm W Z s hWUpper hZUpper
  have hBound (p : ℝ × ℝ) (hp : p ∈ (Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :
      L p ≤ M+5*(p.1+p.2)+|Real.log (p.1+p.2)| := by
    dsimp only [L,M]
    rw [positiveCurveExtension_of_pos W s hp.1,positiveCurveExtension_of_pos Z s hp.2]
    exact (hBounds ⟨p.1,hp.1⟩ ⟨p.2,hp.2⟩).1
  have hBoundCross (p : ℝ × ℝ) (hp : p ∈ (Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)) :
      Lcross p ≤ M+5*(p.1+p.2) := by
    dsimp only [Lcross,M]
    rw [positiveCurveExtension_of_pos W s hp.1,positiveCurveExtension_of_pos Z s hp.2]
    exact (hBounds ⟨p.1,hp.1⟩ ⟨p.2,hp.2⟩).2
  have hSame := exponentialQuadrant_integrable_integral_le_of_log_majorant hM
    (by norm_num : (0:ℝ)≤5) hContinuous (fun _ _ => abs_nonneg _) hBound
  have hCrossInt := integrable_exponentialQuadrant_of_affine_majorant hM
    (by norm_num : (0:ℝ)≤5) hContinuousCross (fun _ _ => abs_nonneg _) hBoundCross
  have hCrossBound := integral_exponentialQuadrant_le_of_affine_majorant hM
    (by norm_num : (0:ℝ)≤5) hContinuousCross (fun _ _ => abs_nonneg _) hBoundCross
  exact ⟨hSame.1,by linarith only [hSame.2],hCrossInt,by linarith only [hCrossBound]⟩

end

end AggarwalHuang
