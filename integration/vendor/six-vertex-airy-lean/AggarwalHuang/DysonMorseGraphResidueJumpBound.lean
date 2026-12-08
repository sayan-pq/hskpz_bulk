import AggarwalHuang.DysonMorseGraphResidueJumpIntegral
import AggarwalHuang.DysonWindowGraphResidueAnalyticCore
import AggarwalHuang.ContinuousCurveThreePoleBoxIntegral

/-! # The genuine reflected graph–residue jump core has a logarithmic bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem norm_pos_and_inverse_le_planar_coefficient {z : ℂ} {a b k : ℝ}
    (hk : 0 < k) (ha : a ≠ 0) (hBound : Real.sqrt (a^2+b^2) ≤ k*‖z‖) :
    0 < ‖z‖ ∧ ‖z‖⁻¹ ≤ k*verticalPoleSlice a b := by
  have hS : 0 < Real.sqrt (a^2+b^2) := Real.sqrt_pos.mpr (by positivity)
  have hZ : 0 < ‖z‖ := by nlinarith only [hS,hBound,hk]
  refine ⟨hZ,?_⟩
  unfold verticalPoleSlice
  have h : (1:ℝ)/‖z‖ ≤ k/Real.sqrt (a^2+b^2) :=
    (div_le_div_iff₀ hZ hS).mpr (by simpa only [one_mul] using hBound)
  simpa only [one_div,div_eq_mul_inv,one_mul] using h

theorem dysonMorse_signed_graph_residue_jump_integrable_integral_norm_le_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P)
    (hShift : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|=(10000*P^10)⁻¹)
    (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re) (eW f₁ f₂ : Bool) :
    let K := dysonMorseSignedGraphResidueJumpKernel x GB t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) F.leftChart F.rightChart F.leftDirection F.rightDirection eW f₁ f₂
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*F.radius)) (10*F.radius))
    Integrable K (μ.prod (μ.prod μ)) ∧
      (∫ p,‖K p‖ ∂μ.prod (μ.prod μ)) ≤ 300000000000*Real.log P := by
  intro K μ
  let ρ := 10*F.radius
  let J := Icc (-ρ) ρ
  let B := threeCoordinatePoleBox ρ
  let W := dysonMorseRay F.rightChart F.rightDirection
  let Z₁ := dysonMorseRay F.leftChart (I*F.leftDirection)
  let Z₂ := dysonMorseRay F.rightChart (I*F.rightDirection)
  let δ := |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|/14
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hρ : 0 < ρ := mul_pos (by norm_num) F.radius_pos
  have hdU : ‖F.leftDirection‖ ≤ (8/7:ℝ) := by rw [F.left_unit];norm_num
  have hIdU : ‖I*F.leftDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*F.rightDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using F.right_norm
  have hW : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source F.right_target
    F.right_norm F.local_right id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₁ : ContinuousOn Z₁ J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ F.leftChart F.left_map F.left_source F.left_target
    hIdU F.local_left id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₂ : ContinuousOn Z₂ J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source F.right_target
    hIeU F.local_right id continuous_id (fun _ hp => abs_le.mpr hp)
  obtain ⟨α,β,γ,hGeom⟩ := exists_dysonMorse_graph_residue_jump_pole_geometry x ht hv₁ hv₂ hMass₁ hMass₂
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.left_target F.right_target
    F.left_unit F.directions_near F.right_norm hρ F.local_left F.local_right F.centers
    F.coefficient_pos.le F.left_hessian F.right_hessian GB hGraph
  have hμ : μ.prod (μ.prod μ)=threeCoordinatePoleVolume.restrict B := by
    dsimp only [μ,B,threeCoordinatePoleBox,threeCoordinatePoleVolume,ρ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
  obtain ⟨hBudget₁,hBudget₂⟩ := dysonLocalFarMorseFrame_analytic_phase_budgets x hP F
  obtain ⟨hKM,hDomPoint⟩ := dysonMorse_graph_residue_jump_measurable_and_point_bound x ht hv₁ hv₂ hMass₁ hMass₂
    F.leftChart F.rightChart F.left_map F.right_map F.left_source F.right_source F.left_target F.right_target
    hdU F.right_norm hρ F.local_left F.local_right F.centers GB hBudget₁ hBudget₂ eW f₁ f₂
  change AEStronglyMeasurable K (μ.prod (μ.prod μ)) at hKM
  rw [hμ] at hKM
  have hδ : 0 < δ := by dsimp only [δ];rw [hShift];positivity
  have hLower : (140000*P^10)⁻¹ ≤ δ := by
    dsimp only [δ]
    rw [hShift]
    exact le_of_eq (by field_simp;ring)
  have hObs := abs_boundaryObservation_sub_le_two_re_subordination_sub
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁)
  rw [stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁] at hObs
  have hRe := Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)
  simp only [Complex.sub_re] at hRe
  have hδR : δ ≤ 6*ρ := by
    have hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ := F.centers
    dsimp only [δ]
    linarith only [hObs,hRe,hCenters,hρ]
  have hV := dysonSaddle_height_le_commonCap x ht hv₁ hMass₁ hP0.le hN hT
  have hUpper : 6*ρ ≤ 4*P := by linarith only [F.local_left,hV,hP0]
  have hAE : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict B,p ∈ B :=
    ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have hNeReal (a : ℝ) : ∀ᵐ q : ℝ ∂μ,q ≠ a := ae_restrict_of_ae (by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton a).ae_notMem (volume : Measure ℝ))
  have hNe₁ (a : ℝ) : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂threeCoordinatePoleVolume.restrict B,p.1 ≠ a := by
    rw [←hμ]
    exact Measure.quasiMeasurePreserving_fst.ae (hNeReal a)
  have hNe₂ : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂threeCoordinatePoleVolume.restrict B,p.2.1 ≠ 0 := by
    rw [←hμ]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hNeReal 0))
  have hPairData : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict B,
      verticalGraphCutValue GB (Z₁ p.2.1)-verticalGraphCutValue GB (Z₂ p.2.2) ≠ 0 →
      (0 < ‖W p.1-Z₁ p.2.1‖ ∧ ‖W p.1-Z₁ p.2.1‖⁻¹ ≤ 15*simplePoleBoxKernel α β (p.1,p.2.1)) ∧
      (0 < ‖W p.1-Z₂ p.2.2‖ ∧ ‖W p.1-Z₂ p.2.2‖⁻¹ ≤ 15*simplePoleBoxKernel 0 0 (p.1,p.2.2)) ∧
      (0 < ‖Z₁ p.2.1-Z₂ p.2.2‖ ∧ ‖Z₁ p.2.1-Z₂ p.2.2‖⁻¹ ≤ 25*simplePoleBoxKernel 0 γ (p.2.1,p.2.2)) := by
    filter_upwards [hAE,hNe₁ α,hNe₁ 0,hNe₂] with p hp hN₁ hN₂ hN₃
    intro hJump
    have h := hGeom p hp hJump
    refine ⟨?_,?_,?_⟩
    · exact norm_pos_and_inverse_le_planar_coefficient (by norm_num : (0:ℝ) < 15) (sub_ne_zero.mpr hN₁) h.1
    · simpa only [simplePoleBoxKernel,sub_zero] using
        norm_pos_and_inverse_le_planar_coefficient (by norm_num : (0:ℝ) < 15) hN₂ h.2.1
    · simpa only [simplePoleBoxKernel,sub_zero] using
        norm_pos_and_inverse_le_planar_coefficient (by norm_num : (0:ℝ) < 25) hN₃ h.2.2.1
  have hDom : ∀ᵐ p ∂threeCoordinatePoleVolume.restrict B,
      verticalGraphCutValue GB (Z₁ p.2.1)-verticalGraphCutValue GB (Z₂ p.2.2) ≠ 0 →
      ‖K p‖ ≤ 243/(curveTripleDistance12 W Z₁ p*curveTripleDistance13 W Z₂ p*curveTripleDistance23 Z₁ Z₂ p) := by
    filter_upwards [hAE,hPairData] with p hp hPairs
    intro hJump
    have h := hPairs hJump
    exact hDomPoint p hp
      (sub_ne_zero.mp (norm_pos_iff.mp h.1.1))
      (sub_ne_zero.mp (norm_pos_iff.mp h.2.1.1))
      (sub_ne_zero.mp (norm_pos_iff.mp h.2.2.1))
  obtain ⟨hI,hBound⟩ := continuousCurve_threePole_full_box_integrable_integral_norm_le_source_log_of_box_ae
    W Z₁ Z₂ hW hZ₁ hZ₂ (verticalGraphCutValue GB) (measurable_verticalGraphCutValue GB)
    (by norm_num : (0:ℝ) ≤ 243) (by norm_num : (0:ℝ) < 25) hδ hδR hP2
    (by norm_num : (0:ℝ) ≤ 15) (by norm_num : (0:ℝ) ≤ 15) (by norm_num : (0:ℝ) ≤ 25) hLower hUpper K hKM
    (fun p hp => ⟨(hGeom p hp.1 hp.2).2.2.2.1,(hGeom p hp.1 hp.2).2.2.2.2.1⟩)
    (fun p hp => (hGeom p hp.1 hp.2).2.2.2.2.2)
    (hPairData.mono fun p h hJump => ⟨(h hJump).1.2,(h hJump).2.1.2,(h hJump).2.2.2⟩)
    hDom (by
      intro p hp hNot
      have hCut : verticalGraphCutValue GB (Z₁ p.2.1)=verticalGraphCutValue GB (Z₂ p.2.2) := by
        by_contra h
        exact hNot ⟨hp,sub_ne_zero.mpr h⟩
      change _*dysonSignedGraphResidueJumpPointKernel x GB t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁)
        (W p.1) (Z₁ p.2.1) (Z₂ p.2.2) eW f₁ f₂=0
      rw [dysonSignedGraphResidueJumpPointKernel_eq_zero_of_cut_eq x GB hEven _ _ _ _ _ _ _ _ _ hCut,mul_zero])
  change Integrable K (threeCoordinatePoleVolume.restrict B) at hI
  change (∫ p,‖K p‖ ∂threeCoordinatePoleVolume.restrict B) ≤ _ at hBound
  rw [←hμ] at hI hBound
  refine ⟨hI,hBound.trans ?_⟩
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  norm_num at hBound ⊢
  nlinarith only [hLog]

end
end AggarwalHuang
