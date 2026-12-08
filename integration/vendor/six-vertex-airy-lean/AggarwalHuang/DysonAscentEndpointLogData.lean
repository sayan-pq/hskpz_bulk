import AggarwalHuang.DysonAscentEndpointLogGeometry
import AggarwalHuang.ReflectedEndpointComplexLogBound

/-! # Actual source endpoint logarithms in a reusable phase-offset record -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

structure DysonAscentEndpointLogData (P : ℝ) (Z : C(Ioi (0:ℝ),ℂ)) (z₀ : ℂ) where
  phaseOffset : ℝ
  lower : (P^2)⁻¹/2 ≤ phaseOffset
  upper : phaseOffset ≤ 2*(P^2)⁻¹
  positive : 0 < phaseOffset
  le_one : phaseOffset ≤ 1
  bound : ∀ r : Ioi (0:ℝ),r.val ≠ phaseOffset → ∀ f j : Bool,
    ‖Complex.log (dysonConjugateIf f (Z r)-dysonConjugateIf j z₀)‖ ≤
      2*(dysonNearFarLogConstant P+11*r.val+|Real.log (|r.val-phaseOffset|)|)

noncomputable def dyson_ascent_endpoint_log_data_of_source {m : ℕ}
    (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (hVU : ∀ q,0 < (Z q).im)
    (hVP : ∀ q,finiteDysonPhase t b x (Z q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hVE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) : DysonAscentEndpointLogData P Z z₀ := by
  let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
  obtain ⟨hc,hLogs⟩ := dyson_ascent_neighbor_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hz₀ hZ₀ Z hVU hVP hVE
  have hC : 11 ≤ dysonNearFarLogConstant P :=
    (dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])).1
  refine { phaseOffset := c
           lower := hc.1
           upper := hc.2.1
           positive := hc.2.2.1
           le_one := hc.2.2.2
           bound := ?_ }
  intro r hOff f j
  exact norm_complex_log_signed_sub_le_shifted_majorant hC r.prop.le (hLogs r hOff).1 (hLogs r hOff).2 f j

end
end AggarwalHuang
