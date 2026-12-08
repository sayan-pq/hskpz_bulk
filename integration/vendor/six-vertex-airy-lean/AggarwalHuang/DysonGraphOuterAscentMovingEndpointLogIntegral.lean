import AggarwalHuang.DysonConstructedGraphCountFarPoint
import AggarwalHuang.DysonConstructedGraphCountFarIntegral
import AggarwalHuang.DysonSourceMovingEndpointLogIntegral
import AggarwalHuang.DysonBandDescentGraphPhaseData

/-! # Constructed descent graphs have a genuine endpoint-log far-phase budget -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

theorem dyson_descentGraph_outer_ascent_moving_endpoint_log_integral_tendsto_zero {m : ℕ}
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
    (Z V : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im) (hVU : ∀ r,0 < (V r).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hVP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (V r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hVE : Tendsto V (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) :
    ∀ f : Bool,
    let H := dysonGraphCountPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E Ga.graph V
      (stieltjesSpectralPoint u₂ v₂) f
    let W := fun r => dysonConjugateIf f (positiveCurveExtension V (stieltjesSpectralPoint u₂ v₂) r)
    (∀ᶠ q in atTop,IntegrableOn
      (fun r => H r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))) (Ioi ((P^2)⁻¹)) volume) ∧
    Tendsto (fun q => ∫ r in Ioi ((P^2)⁻¹),
      ‖H r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ r in Ioi ((P^2)⁻¹),
      H r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))) atTop (𝓝 0) := by
  let H (f : Bool) := dysonGraphCountPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E Ga.graph V
    (stieltjesSpectralPoint u₂ v₂) f
  let M := (4*10^16:ℝ)*(Real.log P)^3
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-1)])
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (by norm_num) (pow_nonneg (Real.log_nonneg (by linarith only [hP])) 3)
  have hHM (f : Bool) : AEStronglyMeasurable (H f) (volume.restrict (Ioi ((P^2)⁻¹))) :=
    (dyson_descentGraphPhaseData_count_far_integrable_of_source x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga V hVU hVP hVE E hE f).1.aestronglyMeasurable
  have hHPoint (f : Bool) : ∀ᵐ r ∂volume.restrict (Ioi ((P^2)⁻¹)),
      ‖H f r‖ ≤ M*halfExponentialQuarticPoleWeight r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact dyson_descentGraphPhaseData_count_far_norm_le_of_source x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga V hVU hVP hVE r hr E hE f
  have hSelfShift : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  exact dyson_source_moving_endpoint_log_integral_tendsto_zero_of_bound x ht hv₂ hv₂ hMass₂ hMass₂ rfl rfl
    k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hSelfShift hε hε1 Z V hZU hVU hZP hVP
    (stieltjesSpectralPoint u₂ v₂) H M hM hHM hHPoint

end
end AggarwalHuang
