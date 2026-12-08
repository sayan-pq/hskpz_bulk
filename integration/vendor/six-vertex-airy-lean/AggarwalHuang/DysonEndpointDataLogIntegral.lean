import AggarwalHuang.DysonMovingEndpointLogIntegral
import AggarwalHuang.DysonLargeEndpointLogFamily

/-! # Full moving-endpoint limits using verified endpoint data -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_endpoint_data_log_integral_tendsto_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (P ε : ℝ) (hP : 2 ≤ P) (hε : 0 < ε)
    (H : ℝ → ℂ) (hH : IntegrableOn H (Ioi ε) volume)
    (M : ℝ) (hM : 0 ≤ M)
    (hHPoint : ∀ᵐ r ∂volume.restrict (Ioi ε),‖H r‖ ≤ M*halfExponentialQuarticPoleWeight r)
    (V : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (hVU : ∀ r,0 < (V r).im)
    (B : ℝ) (hVB : ∀ r : Ioi (0:ℝ),ε < r.val → ‖V r‖ ≤ B+r.val)
    (D : ∀ q : Ioi (0:ℝ),1 ≤ q.val → DysonAscentLargeEndpointLogData P q.val V (Z q))
    (f : Bool) :
    let W := fun r => dysonConjugateIf f (positiveCurveExtension V s r)
    (∀ᶠ q in atTop,IntegrableOn
      (fun r => H r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))) (Ioi ε) volume) ∧
    Tendsto (fun q => ∫ r in Ioi ε,
      ‖H r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ r in Ioi ε,
      H r*(Complex.log (W r-Z q)-Complex.log (W r-conj (Z q)))) atTop (𝓝 0) := by
  intro W
  obtain ⟨c,hOffset,hLog⟩ := dyson_large_endpoint_log_family_majorant P ε hε V Z s D
  have hWM : Measurable W := (continuous_dysonConjugateIf f).measurable.comp
    (measurable_positiveComplexCurveExtension V s)
  have hWB : ∀ᵐ r ∂volume.restrict (Ioi ε),‖W r‖ ≤ B+r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hε.trans hr
    dsimp only [W]
    rw [norm_dysonConjugateIf,positiveCurveExtension_of_pos V s hr0]
    exact hVB ⟨r,hr0⟩ hr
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
    (by norm_num : (0:ℝ) ≤ 11).trans (dysonNearFarLogConstant_bounds hP).1
  exact dyson_moving_endpoint_log_integral_tendsto_zero x ht E A hSource offset Z hUpper hPhase
    ε hε H W hH hWM B hWB hWNonreal (dysonNearFarLogConstant P) M hC₀ hM hHPoint c hOffset (hLog f)

end
end AggarwalHuang
