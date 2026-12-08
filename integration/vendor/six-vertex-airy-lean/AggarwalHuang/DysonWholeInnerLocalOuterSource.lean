import AggarwalHuang.DysonFarInnerLocalOuterPhaseIntegral
import AggarwalHuang.DysonOriginalGraphResidueSourceCore
import AggarwalHuang.FourPhaseCellAggregation

/-! # The whole original descent phase with both outer ascents in the local core -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

theorem dyson_halfPhase_window_original_graph_residue_whole_inner_local_outer_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cL : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU : ∀ q,0 < (W q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hWP : ∀ q,finiteDysonPhase t a x (W q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hLine : cL < -(3*P))
    (eW f₁ f₂ : Bool) :
    let K := dysonSignedOriginalGraphResiduePhaseKernel x GB t a b cL W Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioi 0 ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioi 0 ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤
        10000000000000000000000*(Real.log P)^3 := by
  intro K Q
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  obtain ⟨hLocalI,hLocalB⟩ := dyson_halfPhase_window_original_graph_residue_phase_core_integrable_commonCap_bound
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv ha hb hShift GB
    hGraph hEven W Z₁ Z₂ hWU hZ₁U hZ₂U hWP hZ₁P hZ₂P haCap hbCap hLine eW f₁ f₂
  obtain ⟨F,hBandB,hBandA⟩ : ∃ F : DysonLocalFarMorseFrame x t u₂ v₂ u₁ v₁ P,
      |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
    rcases le_total a b with hab|hba
    · obtain ⟨_,R,hBa,hBb⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
        hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
      exact ⟨R,hBb,hBa⟩
    · have hShift' : |a-b|=(10000*P^10)⁻¹ := by rwa [abs_sub_comm]
      obtain ⟨R,_,hBb,hBa⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
        hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁ hP hN hT hInv hba hb ha hShift'
      exact ⟨R,hBb,hBa⟩
  have hFar := dyson_far_inner_local_outer_phase_integrable_integral_le_log_three x
    (ht:=ht) (hv₁:=hv₂) (hv₂:=hv₁) (hMass₁:=hMass₂) (hMass₂:=hMass₁) (k₁:=k) (k₂:=k)
    (hBand₁:=by simpa only [hGraph₂] using hBandB) (hBand₂:=by simpa only [hGraph₁] using hBandA)
    (hP:=hP) (hN:=hN) (hT:=hT) (hInv:=hInv) (hA:=hA) (hAP:=hAP) (hX:=hX)
    (ha:=by simpa only [hGraph₁] using haCap) (hb:=by simpa only [hGraph₂] using hbCap)
    (hShift:=by simpa only [hGraph₁,hGraph₂] using hShift.le) (F:=F) (G:=GB)
    (hEven:=hEven) (hLine:=hLine) (hGraph:=by simpa only [hGraph₂] using hGraph)
    (W:=W) (Z₁:=Z₁) (Z₂:=Z₂) (hWU:=hWU) (hZ₁U:=hZ₁U) (hZ₂U:=hZ₂U)
    (hWP:=by simpa only [hGraph₁] using hWP) (hZ₁P:=by simpa only [hGraph₂] using hZ₁P)
    (hZ₂P:=by simpa only [hGraph₁] using hZ₂P) (eW:=eW) (f₁:=f₁) (f₂:=f₂)
  have hFarI : IntegrableOn K (Ioi Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume := by
    simpa only [K,Q,hGraph₁,hGraph₂] using hFar.1
  have hFarB : (∫ p in Ioi Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤
      1000000000000000000000*(Real.log P)^3 := by
    simpa only [K,Q,hGraph₁,hGraph₂] using hFar.2
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let μL := (volume : Measure ℝ).restrict (Ioo 0 Q)
  let μF := (volume : Measure ℝ).restrict (Ioi Q)
  let μO := μL.prod μL
  have hLI : Integrable K (μL.prod μO) := by
    simpa only [K,Q,threeParameterVolume,μL,μO,Measure.prod_restrict,IntegrableOn] using hLocalI
  have hFI : Integrable K (μF.prod μO) := by
    simpa only [threeParameterVolume,μF,μO,μL,Measure.prod_restrict,IntegrableOn] using hFarI
  have hMeasure : μ.prod μO=μL.prod μO+μF.prod μO := by
    dsimp only [μ]
    rw [positivePhaseMeasure_eq_local_add_far hQ.le,Measure.add_prod]
  have hI : Integrable K (μ.prod μO) := by
    rw [hMeasure]
    exact integrable_add_measure.mpr ⟨hLI,hFI⟩
  have hLB : (∫ p,‖K p‖ ∂μL.prod μO) ≤ 10000000000000*Real.log P := by
    simpa only [K,Q,threeParameterVolume,μL,μO,Measure.prod_restrict] using hLocalB
  have hFB : (∫ p,‖K p‖ ∂μF.prod μO) ≤ 1000000000000000000000*(Real.log P)^3 := by
    simpa only [threeParameterVolume,μF,μO,μL,Measure.prod_restrict] using hFarB
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith only [hP]))
  have hLift : Real.log P ≤ (Real.log P)^3 := by
    have hL2 : 1 ≤ (Real.log P)^2 := one_le_pow₀ hLog
    nlinarith only [mul_le_mul_of_nonneg_left hL2 (by linarith only [hLog] : 0 ≤ Real.log P)]
  have hB : (∫ p,‖K p‖ ∂μ.prod μO) ≤ 10000000000000000000000*(Real.log P)^3 := by
    rw [hMeasure,integral_add_measure hLI.norm hFI.norm]
    have h := add_le_add hLB hFB
    nlinarith only [h,hLift,pow_nonneg (by linarith only [hLog] : 0 ≤ Real.log P) 3]
  constructor
  · simpa only [IntegrableOn,threeParameterVolume,μ,μO,μL,Measure.prod_restrict] using hI
  · simpa only [threeParameterVolume,μ,μO,μL,Measure.prod_restrict] using hB

end
end AggarwalHuang
