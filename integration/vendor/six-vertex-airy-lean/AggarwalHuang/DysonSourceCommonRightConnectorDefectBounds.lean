import AggarwalHuang.DysonSourceCommonRightCountDifferenceConnector
import AggarwalHuang.DysonCommonRightConnectorDefectBounds

/-! # Actual neighboring sources construct one right connector with all weighted color bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem exists_dyson_source_common_right_connector_with_weighted_defect_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hOwnCut₁ : ∀ r,(D₁.graph.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(D₂.graph.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    {Q : ℝ} (hQ : 256*(P^2)⁻¹ ≤ Q)
    (hRight : ∀ q ∈ Icc (P^2)⁻¹ Q,
      (D₁.graph.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re <
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re) :
    let U := dysonGlobalAscentArc x ht hv₁ hMass₁ W hUpper hPhase
      (show 0 < (P^2)⁻¹ from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
      (show (P^2)⁻¹ ≤ Q from (show (P^2)⁻¹ ≤ 256*(P^2)⁻¹ from by
        have hε : 0 ≤ (P^2)⁻¹ := inv_nonneg.mpr (sq_nonneg P)
        linarith only [hε]).trans hQ)
    let H₁ := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) D₁.graph
    let H₂ := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) D₂.graph
    let K₁ := fun z => H₁ z*nativeRightReflectedSimplePoleLogDefect U z
    let K₂ := fun z => H₂ z*nativeRightReflectedSimplePoleLogDefect U z
    let Kdiff := fun z => (H₂ z-H₁ z)*nativeRightReflectedSimplePoleLogDefect U z
    ∃ C : DysonCommonRightConnectorData x t u₁ v₁ u₂ v₂ P D₁.graph D₂.graph S₁ S₂,
    (IntervalIntegrable (fun q => C.arc.velocity q*(H₂ (C.arc.path q)-H₁ (C.arc.path q))) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*(H₂ (C.arc.path q)-H₁ (C.arc.path q))‖) ≤ 16000000*(P^6)⁻¹*Real.log P ∧
      ‖C.arc.integral (fun z => H₂ z-H₁ z)‖ ≤ 16000000*(P^6)⁻¹*Real.log P) ∧
    (IntervalIntegrable (fun q => C.arc.velocity q*K₁ (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*K₁ (C.arc.path q)‖) ≤ 86016 ∧
      ‖C.arc.integral K₁‖ ≤ 86016) ∧
    (IntervalIntegrable (fun q => C.arc.velocity q*K₂ (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*K₂ (C.arc.path q)‖) ≤ 86017 ∧
      ‖C.arc.integral K₂‖ ≤ 86017) ∧
    (IntervalIntegrable (fun q => C.arc.velocity q*Kdiff (C.arc.path q)) volume 0 1 ∧
      (∫ q in (0:ℝ)..1,‖C.arc.velocity q*Kdiff (C.arc.path q)‖) ≤ 1 ∧
      ‖C.arc.integral Kdiff‖ ≤ 1) := by
  intro U H₁ H₂ K₁ K₂ Kdiff
  obtain ⟨C,hI,hB,hNorm⟩ := exists_dyson_source_common_right_connector_with_count_difference_bound x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hCenters
    D₁ D₂ S₁ S₂ hS₁ hS₂ hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwnCut₁ hOwnCut₂
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    simpa only [abs_sub_comm] using hShift
  have hWeighted := DysonCommonRightConnectorData.defect_integrable_bounds x ht hv₁ hv₂ hMass₁ hMass₂ k₁ hBand₁
    hP hN hT hInv hA hAP hX ha hShift' D₁ D₂ C W hUpper hPhase hQ hRight
  exact ⟨C,⟨hI,hB,hNorm⟩,hWeighted.1,hWeighted.2.1,hWeighted.2.2.1.1,
    hWeighted.2.2.1.2.1.trans hWeighted.2.2.2,hWeighted.2.2.1.2.2.trans hWeighted.2.2.2⟩

end
end AggarwalHuang
