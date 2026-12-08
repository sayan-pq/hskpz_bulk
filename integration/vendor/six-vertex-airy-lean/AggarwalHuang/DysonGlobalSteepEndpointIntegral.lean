import AggarwalHuang.DysonGlobalSteepEndpointLog
import AggarwalHuang.ExponentialLineMajorant

/-!
# Integrable saddle-endpoint terms in the count-contour formula
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_global_steep_endpoint_log_integrals_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) :
    let s := stieltjesSpectralPoint u v
    let K (q : ℝ) := Real.exp (-q)*|Real.log ‖positiveCurveExtension W s q-s‖|
    let Kcross (q : ℝ) := Real.exp (-q)*|Real.log ‖positiveCurveExtension W s q-star s‖|
    Integrable K positiveExponentialMeasure ∧
      (∫ q,K q ∂positiveExponentialMeasure) ≤ Real.log 768+6*Real.log P+10 ∧
      Integrable Kcross positiveExponentialMeasure ∧
      (∫ q,Kcross q ∂positiveExponentialMeasure) ≤ Real.log 768+6*Real.log P+5 := by
  intro s K Kcross
  let M := Real.log 768+6*Real.log P
  have hM : 0 ≤ M := by
    have hConstant := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have hLogP := Real.log_nonneg hP
    dsimp only [M]
    linarith only [hConstant,hLogP]
  have hBounds := dyson_global_steep_endpoint_log_bounds x ht hv hMass k hHalf hA hX hP hN hT hInvT
    hAP hE W hWUpper hWPhase hWEndpoint
  let L (q : ℝ) := |Real.log ‖positiveCurveExtension W s q-s‖|
  let Lcross (q : ℝ) := |Real.log ‖positiveCurveExtension W s q-star s‖|
  have hContinuous : ContinuousOn L (Ioi 0) := continuousOn_steep_endpoint_log_norm x W s hWPhase
  have hContinuousCross : ContinuousOn Lcross (Ioi 0) :=
    continuousOn_steep_cross_endpoint_log_norm W s hWUpper (by simpa only [s,stieltjesSpectralPoint_im] using hv)
  have hBound (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : L q ≤ M+5*q+|Real.log q| := by
    dsimp only [L,M]
    rw [positiveCurveExtension_of_pos W s hq]
    exact (hBounds ⟨q,hq⟩).1
  have hBoundCross (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : Lcross q ≤ M+5*q := by
    dsimp only [Lcross,M]
    rw [positiveCurveExtension_of_pos W s hq]
    exact (hBounds ⟨q,hq⟩).2
  have hSameInt := integrable_exponentialLine_of_log_majorant hM (by norm_num : (0:ℝ)≤5)
    hContinuous (fun _ _ => abs_nonneg _) hBound
  have hSameBound := integral_exponentialLine_le_of_log_majorant hM (by norm_num : (0:ℝ)≤5)
    hContinuous (fun _ _ => abs_nonneg _) hBound
  have hCrossInt := integrable_exponentialLine_of_affine_majorant hM (by norm_num : (0:ℝ)≤5)
    hContinuousCross (fun _ _ => abs_nonneg _) hBoundCross
  have hCrossBound := integral_exponentialLine_le_of_affine_majorant hM (by norm_num : (0:ℝ)≤5)
    hContinuousCross (fun _ _ => abs_nonneg _) hBoundCross
  exact ⟨hSameInt,by linarith only [hSameBound],hCrossInt,by linarith only [hCrossBound]⟩

end

end AggarwalHuang
