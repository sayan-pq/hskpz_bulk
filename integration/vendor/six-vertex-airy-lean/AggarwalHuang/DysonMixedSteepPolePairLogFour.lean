import AggarwalHuang.DysonMixedSteepPolePairProvedGeometry
import AggarwalHuang.DysonPolePairLogarithmicBudget

/-!
# The actual mixed pole-pair bound on the logarithmic scale
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_mixed_steep_pole_pair_cutoff_integral_le_log_four {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let K := dysonMixedSteepPolePairKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤
        10000000000*(Real.log P)^4 := by
  intro K μ
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ)≤2).trans hP
  obtain ⟨hInt,hBound⟩ := dyson_mixed_steep_pole_pair_cutoff_integral_le_commonCap x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP1 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper
    hWPhase hZPhase hWEndpoint hZEndpoint
  exact ⟨hInt,hBound.trans (dyson_mixed_pole_pair_logarithmic_budget hP)⟩

end
end AggarwalHuang
