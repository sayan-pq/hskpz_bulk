import AggarwalHuang.DysonLargeEndpointLogFamily

/-! # Moving-endpoint logarithm families constructed from the actual two-source data -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_source_large_endpoint_log_family {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P ε : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hε : 0 < ε)
    (Z V : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im) (hVU : ∀ r,0 < (V r).im)
    (hZP : ∀ q,finiteDysonPhase t a x (Z q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hVP : ∀ r,finiteDysonPhase t b x (V r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (s : ℂ) :
    ∃ c : Ioi (0:ℝ) → ℝ,
      (∀ᶠ q in atTop,q.val/2 ≤ c q ∧ c q ≤ 2*q.val) ∧
      ∀ f : Bool,∀ᶠ q in atTop,∀ᵐ r ∂volume.restrict (Ioi ε),
        ‖Complex.log (dysonConjugateIf f (positiveCurveExtension V s r)-Z q)‖+
          ‖Complex.log (dysonConjugateIf f (positiveCurveExtension V s r)-conj (Z q))‖ ≤
            4*(dysonNearFarLogConstant P+100*q.val+11*r+|Real.log (|r-c q|)|) := by
  apply dyson_large_endpoint_log_family_majorant P ε hε V Z s
  intro q hq
  exact dyson_ascent_large_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hq (hZU q) (hZP q) V hVU hVP

end
end AggarwalHuang
