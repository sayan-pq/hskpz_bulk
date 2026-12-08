import AggarwalHuang.DysonMovingEndpointLogIntegral
import AggarwalHuang.DysonSourceLargeEndpointLogFamily

/-! # Source-constructed moving endpoint limits from a Gaussian point bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_source_moving_endpoint_log_integral_tendsto_zero_of_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b A P ε : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Z V : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im) (hVU : ∀ r,0 < (V r).im)
    (hZP : ∀ q,finiteDysonPhase t a x (Z q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hVP : ∀ r,finiteDysonPhase t b x (V r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (s : ℂ) (H : Bool → ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hHM : ∀ f,AEStronglyMeasurable (H f) (volume.restrict (Ioi ε)))
    (hHPoint : ∀ f,∀ᵐ r ∂volume.restrict (Ioi ε),‖H f r‖ ≤ M*halfExponentialQuarticPoleWeight r) :
    ∀ f : Bool,
    let W := fun r => dysonConjugateIf f (positiveCurveExtension V s r)
    (∀ᶠ q in atTop,IntegrableOn
      (fun r => H f r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))) (Ioi ε) volume) ∧
    Tendsto (fun q => ∫ r in Ioi ε,
      ‖H f r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ r in Ioi ε,
      H f r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))) atTop (𝓝 0) := by
  obtain ⟨c,hOffset,hLog⟩ := dyson_source_large_endpoint_log_family x ht hv₁ hv₂ hMass₁ hMass₂
    hGraph₁ hGraph₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hε Z V hZU hVU hZP hVP s
  let B := dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b)
  have hCritical := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂
  have hVB (r : Ioi (0:ℝ)) : ‖V r‖ ≤ B+r.val := by
    have hPhase : finiteDysonPhase t b x (V r)=dysonCriticalPhase x ht b+(r.val:ℂ) := by
      rw [hCritical]
      exact hVP r
    exact norm_steep_point_le_source_radius (σ:=1) x ht hA hX r.property.le (by norm_num)
      (by simpa only [one_mul] using hPhase)
  obtain ⟨hgI,_⟩ := halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1
  intro f W
  have hHI : IntegrableOn (H f) (Ioi ε) volume :=
    (hgI.const_mul M).mono' (hHM f) (hHPoint f)
  have hWM : Measurable W := (continuous_dysonConjugateIf f).measurable.comp
    (measurable_positiveComplexCurveExtension V s)
  have hWB : ∀ᵐ r ∂volume.restrict (Ioi ε),‖W r‖ ≤ B+r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hε.trans hr
    dsimp only [W]
    rw [norm_dysonConjugateIf,positiveCurveExtension_of_pos V s hr0]
    exact hVB ⟨r,hr0⟩
  have hWNonreal : ∀ᵐ r ∂volume.restrict (Ioi ε),(W r).im ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hε.trans hr
    have hPos := hVU ⟨r,hr0⟩
    dsimp only [W]
    rw [positiveCurveExtension_of_pos V s hr0]
    cases f
    · exact ne_of_gt hPos
    · change (conj (V ⟨r,hr0⟩)).im ≠ 0
      simpa only [Complex.conj_im,neg_ne_zero] using ne_of_gt hPos
  have hC₀ : 0 ≤ dysonNearFarLogConstant P :=
    (by norm_num : (0:ℝ) ≤ 11).trans
      (dysonNearFarLogConstant_bounds (by linarith only [hP] : 2 ≤ P)).1
  exact dyson_moving_endpoint_log_integral_tendsto_zero x ht a A hX
    (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) Z hZU hZP ε hε (H f) W hHI hWM B hWB hWNonreal
    (dysonNearFarLogConstant P) M hC₀ hM (hHPoint f) c hOffset (hLog f)

end
end AggarwalHuang
