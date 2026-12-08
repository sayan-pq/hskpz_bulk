import AggarwalHuang.DysonGraphProductVerticalCapMeasurable

/-! # Actual graph-product caps vanish after integration over a compact outer family -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 1000000 in
theorem tendsto_integrated_dysonGraphProduct_first_vertical_cap_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ R K : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (hK : 0 ≤ K) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset+(q.val:ℂ)) (e : Bool)
    (μ : Measure ℝ) [SFinite μ] (T V : ℝ → ℂ) (hTMeas : Measurable T) (hV : Integrable V μ)
    (hTBound : ∀ᵐ r ∂μ,‖T r‖ ≤ R)
    (hInv : ∀ᵐ r ∂μ,‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (T r))⁻¹‖ ≤ K)
    (hOff₁ : ∀ᵐ r ∂μ,(G₁.path (T r).im).re ≠ (T r).re)
    (hOff₂ : ∀ᵐ r ∂μ,(G₂.path (T r).im).re ≠ (T r).re) :
    Tendsto (fun q => ∫ r,V r*
      (let γ := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
       (if e then γ.conjugate else γ).integral (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ (T r))) ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := exists_dysonGraphProduct_first_cap_compact_height_bound x ht a b A hSource
    G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂ hK offset Z hUpper hPhase e
  let F := fun (q : Ioi (0:ℝ)) r => V r*
    (let γ := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
     (if e then γ.conjugate else γ).integral (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ (T r)))
  have hMeas (q : Ioi (0:ℝ)) : AEStronglyMeasurable (F q) μ := by
    have hCap := measurable_dysonGraphProduct_first_vertical_cap x t a b (Z q).re
      (hUpper q).le G₁ G₂ e
    exact hV.aestronglyMeasurable.mul (hCap.comp hTMeas).aestronglyMeasurable
  have hBoundIntegral : ∀ᶠ q in atTop,
      ‖∫ r,F q r ∂μ‖ ≤ C*(Z q).im*(∫ r,‖V r‖ ∂μ) := by
    filter_upwards [hBound] with q hq
    have hDom : ∀ᵐ r ∂μ,‖F q r‖ ≤ (C*(Z q).im)*‖V r‖ := by
      filter_upwards [hTBound,hInv,hOff₁,hOff₂] with r hR hI h₁ h₂
      have hCap := hq (T r) hR hI h₁ h₂
      have h := mul_le_mul_of_nonneg_left hCap (norm_nonneg (V r))
      simpa only [F,norm_mul,mul_comm ‖V r‖] using h
    have hMajorant : Integrable (fun r => (C*(Z q).im)*‖V r‖) μ := hV.norm.const_mul _
    have hI : Integrable (F q) μ := hMajorant.mono' (hMeas q) hDom
    have h := (norm_integral_le_integral_norm (f := F q)).trans
      (integral_mono_ae hI.norm hMajorant hDom)
    simpa only [integral_const_mul] using h
  have hHeight := tendsto_shifted_dyson_ascent_height_zero x ht b offset Z hUpper hPhase
  have hLimit : Tendsto (fun q => C*(Z q).im*(∫ r,‖V r‖ ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hHeight.const_mul C).mul_const (∫ r,‖V r‖ ∂μ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBoundIntegral hLimit

end
end AggarwalHuang
