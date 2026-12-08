import AggarwalHuang.DysonSourceSingleCutCoreIntegral
import AggarwalHuang.DysonResidueSingleJumpPointwise
import AggarwalHuang.DysonResidueSingleJumpMeasurability
import AggarwalHuang.DysonSmallPhaseRadialVelocity
import AggarwalHuang.SetIntegralSupportTransfer

/-! # The first ordinary single-jump residue core has a true source-only integral bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_radial_phase_le_of_mem_cutoff {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ)
    (u : ℝ) {v P r : ℝ} (hv : 0 < v) (hP : 0 < P)
    (hr : r ∈ Icc (-dysonResidueRadialCutoff x u v P) (dysonResidueRadialCutoff x u v P)) :
    ‖dysonSaddleHessian x u v‖*r^2/2 ≤ (P^2)⁻¹ := by
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP
  have hSq : r^2 ≤ (dysonResidueRadialCutoff x u v P)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hR.le).mpr (abs_le.mpr hr)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _))
    (by norm_num)).trans_eq hScale

theorem dyson_residue_singleJumpA_core_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (GA GB : VerticalGraph)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let T := Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      dysonNormalizedResidueSingleJumpA x GA GB t (dysonGraphEdge t x u₂ v₂)
        (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)
    IntegrableOn K T ((volume : Measure ℝ).prod volume) ∧
      (∫ r in T,‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 23040000*(P^2)⁻¹ := by
  intro r₁ r₂ T K
  let U := singleCutRadialCoreRegion GB S₁ S₂ r₁ r₂
  let A := 576*‖dysonSaddleHessian x u₂ v₂‖*r₂
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hU : MeasurableSet U := measurableSet_singleCutRadialCoreRegion GB S₁ S₂
    hDiff₁.continuous.measurable hDiff₂.continuous.measurable r₁ r₂
  have hTMeas : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hSub : U ⊆ T := fun p hp => hp.1
  have hZPair : Measurable (fun r : ℝ × ℝ => (S₁ r.1,S₂ r.2)) :=
    (hDiff₁.continuous.measurable.comp measurable_fst).prodMk
      (hDiff₂.continuous.measurable.comp measurable_snd)
  have hBase : Measurable (fun z : ℂ × ℂ => dysonNormalizedResidueSingleJumpA x GA GB t
      (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) z.1 z.2) :=
    measurable_dysonNormalizedResidueSingleJumpA x GA GB t _ _
  have hRaw : Measurable (fun r : ℝ × ℝ => dysonNormalizedResidueSingleJumpA x GA GB t
      (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) (S₁ r.1) (S₂ r.2)) := by
    change Measurable ((fun z : ℂ × ℂ => dysonNormalizedResidueSingleJumpA x GA GB t
      (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) z.1 z.2) ∘
        (fun r : ℝ × ℝ => (S₁ r.1,S₂ r.2)))
    exact hBase.comp hZPair
  have hK : Measurable K := ((hDeriv₁.measurable.comp measurable_fst).mul
    (hDeriv₂.measurable.comp measurable_snd)).mul hRaw
  have hCore₁ (r : ℝ × ℝ) (hr : r ∈ U) :=
    dyson_radial_phase_le_of_mem_cutoff x u₁ hv₁ hP0 (hSub hr).1
  have hCore₂ (r : ℝ × ℝ) (hr : r ∈ U) :=
    dyson_radial_phase_le_of_mem_cutoff x u₂ hv₂ hP0 (hSub hr).2
  have hDom (r : ℝ × ℝ) (hr : r ∈ U) : ‖K r‖ ≤ A/‖S₁ r.1-S₂ r.2‖ := by
    have hV₁ := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hDiff₁ hDeriv₁ hUpper₁ hPhase₁ (hCore₁ r hr)
    have hV₂ := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₂ hMass₂ k₂ hBand₂ hP
      S₂ hDiff₂ hDeriv₂ hUpper₂ hPhase₂ (hCore₂ r hr)
    exact (dyson_residue_singleJump_core_pointwise_bounds x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv ha hb hShift hCenters (by positivity) (hCore₁ r hr)
      (by positivity) (hCore₂ r hr) (hUpper₁ r.1) (hUpper₂ r.2) (hPhase₁ r.1) (hPhase₂ r.2)
      hV₁ hV₂ GA GB).1
  obtain ⟨hI,hBound⟩ := dyson_source_single_cut_core_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters GB hGB S₁ S₂ hDiff₂.continuous
    hUpper₁ hUpper₂ hPhase₁ hPhase₂ (by dsimp only [A];positivity) hU
    (fun p hp => abs_le.mpr (hSub hp).1) hCore₁ hCore₂
    (fun p hp => (verticalGraphCutValue_sub_ne_zero_iff GB (S₁ p.1) (S₂ p.2)).mp hp.2) hK hDom
  have hZero (p : ℝ × ℝ) (hp : p ∈ T) (hpU : p ∉ U) : K p=0 := by
    have hAgree : ((GB.path (S₁ p.1).im).re < (S₁ p.1).re)=
        ((GB.path (S₂ p.2).im).re < (S₂ p.2).re) := by
      by_contra h
      exact hpU ⟨hp,(verticalGraphCutValue_sub_ne_zero_iff GB _ _).mpr h⟩
    dsimp only [K]
    rw [dysonNormalizedResidueSingleJumpA_eq_zero_of_cut_agreement x GA GB t _ _ _ _ hAgree,mul_zero]
  obtain ⟨hIT,hEq⟩ := integrableOn_and_integral_norm_eq_of_zero_off_subset
    ((volume : Measure ℝ).prod volume) hU hTMeas hSub K hI hZero
  refine ⟨hIT,hEq.trans_le (hBound.trans_eq ?_)⟩
  change 20000*A*r₂=23040000*(P^2)⁻¹
  dsimp only [A]
  calc
    _ = 23040000*(‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2) := by ring
    _ = _ := by rw [hScale₂]

end
end AggarwalHuang
