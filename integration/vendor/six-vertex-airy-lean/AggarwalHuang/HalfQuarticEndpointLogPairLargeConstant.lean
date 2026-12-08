import AggarwalHuang.HalfQuarticEndpointLogPairMajorant

/-! # Endpoint-log pair bounds at the full source logarithmic constant -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem halfQuartic_endpointLog_pair_integrable_integral_norm_le_large_constant {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A) (F : ℝ×ℝ → ℂ) :
    let ε := (P^2)⁻¹/10000
    let T := Ioi ε ×ˢ Ioi ε
    AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) →
    (∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C+11*p.2+|Real.log (|p.2-c|)|)) →
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 100000000000000000*A*(Real.log P)^3 := by
  intro ε T hF hBound
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hEnlarged : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖F p‖ ≤ (10*A)*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
        (C/10+11*p.2+|Real.log (|p.2-c|)|) := by
    filter_upwards [hBound,ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp hDomain
    have hq : 0 ≤ p.1 := (hε.trans hDomain.1).le
    have hr : 0 ≤ p.2 := (hε.trans hDomain.2).le
    have hgq := halfExponentialQuarticPoleWeight_nonneg hq
    have hgr := halfExponentialQuarticPoleWeight_nonneg hr
    have hScalar : C+11*p.2+|Real.log (|p.2-c|)| ≤ 10*(C/10+11*p.2+|Real.log (|p.2-c|)|) := by
      linarith only [hr,abs_nonneg (Real.log (|p.2-c|))]
    have h := mul_le_mul_of_nonneg_left hScalar (mul_nonneg (mul_nonneg hA hgq) hgr)
    exact hp.trans (h.trans_eq (by ring))
  obtain ⟨hI,hB⟩ := halfQuartic_endpointLog_pair_integrable_integral_norm_le hP hcLower hcUpper hcOne
    (by linarith only [hC] : C/10 ≤ 1000*Real.log P) (by positivity : 0 ≤ 10*A) F hF hEnlarged
  exact ⟨hI,hB.trans_eq (by ring)⟩

theorem halfQuartic_endpointLog_pair_integrable_integral_norm_le_large_constant_of_pointwise {P c C A : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1)
    (hC : C ≤ 10000*Real.log P) (hA : 0 ≤ A) (F : ℝ×ℝ → ℂ) :
    let ε := (P^2)⁻¹/10000
    let T := Ioi ε ×ˢ Ioi ε
    AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict T) →
    (∀ p ∈ T,‖F p‖ ≤ A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*
      (C+11*p.2+|Real.log (|p.2-c|)|)) →
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 100000000000000000*A*(Real.log P)^3 := by
  intro ε T hF hBound
  exact halfQuartic_endpointLog_pair_integrable_integral_norm_le_large_constant hP hcLower hcUpper hcOne hC hA F hF
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono hBound)

end
end AggarwalHuang
