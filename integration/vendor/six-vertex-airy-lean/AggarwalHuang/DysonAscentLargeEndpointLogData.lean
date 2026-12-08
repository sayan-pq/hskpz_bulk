import AggarwalHuang.DysonAscentLargeEndpointLogGeometry
import AggarwalHuang.ReflectedEndpointComplexLogBound

/-! # Source-constructed logarithmic data for arbitrary ascent endpoint phases -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

structure DysonAscentLargeEndpointLogData (P q₀ : ℝ) (Z : C(Ioi (0:ℝ),ℂ)) (z₀ : ℂ) where
  phaseOffset : ℝ
  lower : q₀/2 ≤ phaseOffset
  upper : phaseOffset ≤ 2*q₀
  positive : 0 < phaseOffset
  bound : ∀ r : Ioi (0:ℝ),r.val ≠ phaseOffset → ∀ f j : Bool,
    ‖Complex.log (dysonConjugateIf f (Z r)-dysonConjugateIf j z₀)‖ ≤
      2*(dysonNearFarLogConstant P+100*q₀+11*r.val+|Real.log (|r.val-phaseOffset|)|)

noncomputable def dyson_ascent_large_endpoint_log_data_of_source {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q₀ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hq₀ : 1 ≤ q₀) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q₀:ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (hVU : ∀ q,0 < (Z q).im)
    (hVP : ∀ q,finiteDysonPhase t b x (Z q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
 : DysonAscentLargeEndpointLogData P q₀ Z z₀ := by
  let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
  obtain ⟨hc,hLogs⟩ := dyson_ascent_large_neighbor_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hq₀ hz₀ hZ₀ Z hVU hVP
  have hC : 11 ≤ dysonNearFarLogConstant P+100*q₀ := by
    have h := (dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])).1
    linarith only [h,hq₀]
  refine { phaseOffset := c
           lower := hc.1
           upper := hc.2.1
           positive := hc.2.2
           bound := ?_ }
  intro r hOff f j
  exact norm_complex_log_signed_sub_le_shifted_majorant hC r.prop.le (hLogs r hOff).1 (hLogs r hOff).2 f j

end
end AggarwalHuang
