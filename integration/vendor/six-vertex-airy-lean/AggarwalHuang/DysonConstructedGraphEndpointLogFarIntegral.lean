import AggarwalHuang.DysonGraphEndpointLogFarIntegral
import AggarwalHuang.DysonBandDescentGraphPhaseData

/-! # Constructed descent graphs have a genuine endpoint-log far-phase budget -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_descentGraphPhaseData_endpointLog_far_integrable_of_source_data {m : ℕ}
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

    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ r,0 < (Z r).im)
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (z₀ : ℂ) (D : DysonAscentEndpointLogData P Z z₀) :
    ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ → ∀ f j : Bool,
      IntegrableOn (dysonGraphEndpointLogPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E Ga.graph Z
        (stieltjesSpectralPoint u₂ v₂) z₀ f j) (Ioi ((P^2)⁻¹)) volume ∧
      (∫ r in Ioi ((P^2)⁻¹),‖dysonGraphEndpointLogPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E Ga.graph Z
        (stieltjesSpectralPoint u₂ v₂) z₀ f j r‖) ≤ (12*10^29:ℝ)*(Real.log P)^5 := by
  have hReal (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Ga.graph.path y)).re ≤
        (dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (Ga.phase y hy).2
  have hImag (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Ga.graph.path y)).im=
        (dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (Ga.phase y hy).1
  exact dyson_graph_endpointLog_far_phase_integrable_of_source_data x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga.high Ga.low Ga.high_upper Ga.high_phase
    Ga.high_endpoint Ga.high_height Ga.low_upper Ga.low_phase Ga.low_endpoint Ga.low_mass Ga.low_height
    Ga.graph Ga.bounded_re Ga.velocity_measurable Ga.velocity_bound Ga.reflection Ga.velocity_reflection
    hReal hImag Z hZU hZP hZE z₀ D Ga.high_path Ga.low_path

theorem exists_dyson_descentGraph_endpointLog_far_integrable_of_source_data {m : ℕ}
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
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ r,0 < (Z r).im)
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (z₀ : ℂ) (D : DysonAscentEndpointLogData P Z z₀) :
    ∃ Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁,∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ → ∀ f j : Bool,
      IntegrableOn (dysonGraphEndpointLogPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E Ga.graph Z
        (stieltjesSpectralPoint u₂ v₂) z₀ f j) (Ioi ((P^2)⁻¹)) volume ∧
      (∫ r in Ioi ((P^2)⁻¹),‖dysonGraphEndpointLogPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E Ga.graph Z
        (stieltjesSpectralPoint u₂ v₂) z₀ f j r‖) ≤ (12*10^29:ℝ)*(Real.log P)^5 := by
  obtain ⟨Ga⟩ := nonempty_dysonDescentGraphPhaseData_of_band x ht hv₁ hMass₁ k₁
    (hBand₁.trans_lt (by norm_num : (1/4:ℝ) < 1/2))
  exact ⟨Ga,dyson_descentGraphPhaseData_endpointLog_far_integrable_of_source_data x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga Z hZU hZP hZE z₀ D⟩

end
end AggarwalHuang
