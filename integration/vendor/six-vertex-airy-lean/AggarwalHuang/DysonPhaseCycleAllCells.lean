import AggarwalHuang.DysonPhaseCycleAscendingCells
import AggarwalHuang.DysonPhaseCycleCellTransfer
import AggarwalHuang.DysonPhaseCycleTwoAdjacentLocal
import AggarwalHuang.DysonPhaseCycleSameObservationAdjacent
import AggarwalHuang.DysonPhaseCycleThreeLocal
import AggarwalHuang.DysonPhaseCycleOppositeThreeLocal
import AggarwalHuang.DysonSignedPhaseCycleCore
import AggarwalHuang.DysonSteepPhaseCycleLogEight
import AggarwalHuang.DysonHeightGraphVelocity
import AggarwalHuang.DysonPhaseCycleConjugationTransfer

/-! # All sixteen actual local and far phase cells -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology
noncomputable section

section
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
  (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
  (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
  (k₁ k₂ : ℕ)
  (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
    Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
  (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
    Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
  (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
  (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
  (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
  (hShiftEq : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| = (10000*P^10)⁻¹)
  (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
  (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
  (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
  (hW₁ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W₁ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
  (hW₂ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₂ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
  (hZ₁ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
  (hZ₂ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
  (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
  (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
  (hWE₁ : Tendsto W₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
  (hWE₂ : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))

variable
  (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
  (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
  (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
  (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
  (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
  (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
  (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
  (d e : ℂ) (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
  {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
  (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
  (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
  (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
  (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r)
  (GR₁ GR₂ : OpenPartialHomeomorph ℂ ℂ)
  (hGR₁ : (GR₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
  (hGR₂ : (GR₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
  (hSrcR₁ : GR₁.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
  (hSrcR₂ : GR₂.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
  (hTargetR₁ : Metric.closedBall 0 (v₂/1600) ⊆ GR₁.target)
  (hTargetR₂ : Metric.closedBall 0 (v₁/1600) ⊆ GR₂.target)
  (dR eR : ℂ) (hdR : ‖dR‖=1) (hNearR : ‖eR-dR‖ ≤ (1/7:ℝ)) (heR : ‖eR‖ ≤ (8/7:ℝ))
  {rR κR : ℝ} (hrR : 0 < rR) (hκR : 0 < κR)
  (hDR : dysonSaddleHessian x u₂ v₂*dR^2= -(κR:ℂ))
  (hER : dysonSaddleHessian x u₁ v₁*eR^2= -(κR:ℂ))
  (hScaleR : κR*rR^2/2=(P^2)⁻¹) (hSmallR₁ : 10*rR ≤ v₂/6400) (hSmallR₂ : 10*rR ≤ v₁/6400)
  (hCentersR : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 10*rR)

include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShiftEq
 hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hWE₁ hWE₂ hZE₁ hZE₂
 hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hκ hD hE hScale hSmall₁ hSmall₂ hCenters
 hGR₁ hGR₂ hSrcR₁ hSrcR₂ hTargetR₁ hTargetR₂ hdR hNearR heR hrR hκR hDR hER hScaleR hSmallR₁ hSmallR₂ hCentersR

set_option maxHeartbeats 2400000 in
theorem dyson_phase_cycle_all_local_far_cells_integrable_integral_le_log_eight :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    ∀ mask : FourPhaseMask, Integrable F (fourPhaseCellMeasure μ ν mask) ∧
      (∫ p,‖F p‖ ∂fourPhaseCellMeasure μ ν mask) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hShift := hShiftEq.le
  have hShiftR : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    simpa only [abs_sub_comm] using hShift
  have hdL : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have heL : (6/7:ℝ) ≤ ‖e‖ := norm_direction_lower_of_near_unit hd hNear
  have hIdL : (6/7:ℝ) ≤ ‖I*d‖ := by simpa only [norm_mul,norm_I,one_mul] using hdL
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeL : (6/7:ℝ) ≤ ‖I*e‖ := by simpa only [norm_mul,norm_I,one_mul] using heL
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hDPos : dysonSaddleHessian x u₁ v₁*(I*d)^2=(κ:ℂ) := by
    rw [mul_pow,I_sq]
    linear_combination -hD
  have hEPos : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by
    rw [mul_pow,I_sq]
    linear_combination -hE
  have hdRL : (6/7:ℝ) ≤ ‖dR‖ := by rw [hdR];norm_num
  have hdRU : ‖dR‖ ≤ (8/7:ℝ) := by rw [hdR];norm_num
  have hIdRL : (6/7:ℝ) ≤ ‖I*dR‖ := by simpa only [norm_mul,norm_I,one_mul] using hdRL
  have hIdRU : ‖I*dR‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdRU
  have hDRPos : dysonSaddleHessian x u₂ v₂*(I*dR)^2=(κR:ℂ) := by
    rw [mul_pow,I_sq]
    linear_combination -hDR
  have hDCast : dysonSaddleHessian x u₁ v₁*d^2=((-κ:ℝ):ℂ) := by simpa only [Complex.ofReal_neg] using hD
  have hECast : dysonSaddleHessian x u₂ v₂*e^2=((-κ:ℝ):ℂ) := by simpa only [Complex.ofReal_neg] using hE
  have hDRCast : dysonSaddleHessian x u₂ v₂*dR^2=((-κR:ℝ):ℂ) := by simpa only [Complex.ofReal_neg] using hDR
  have hERCast : dysonSaddleHessian x u₁ v₁*eR^2=((-κR:ℝ):ℂ) := by simpa only [Complex.ofReal_neg] using hER
  let B := (1000000000000000000000000000000000000:ℝ)*(Real.log P)^8
  let Good := fun (K : FourPoleBoxPoint → ℂ) (mask : FourPhaseMask) => Integrable K (fourPhaseCellMeasure μ ν mask) ∧
    (∫ p,‖K p‖ ∂fourPhaseCellMeasure μ ν mask) ≤ B
  let FR := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁)
    W₂ W₁ Z₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
  have hW1Raw := dyson_phase_cycle_one_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hWU₁ := hWU₁)    (hWU₂ := hWU₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)
    (hW₁ := hW₁)    (hW₂ := hW₂)    (hZ₁ := hZ₁)    (hZ₂ := hZ₂)
    (G₁ := G₁)    (hG₁ := hG₁)    (hSrc₁ := hSrc₁)    (hTarget₁ := hTarget₁)
    (d₁ := d)    (hdL₁ := hdL)    (hdU₁ := hdU)    (hr₁ := hr)
    (hκ₁ := hκ)    (hD₁ := hDCast)    (hScale₁ := hScale)    (hSmall₁ := hSmall₁)
    (hZE₁ := hZE₁)    (hZE₂ := hZE₂)    (hWE₂ := hWE₂)
  have hW1 : Good F ((true,false),(false,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hW1Raw
    refine ⟨hW1Raw.1, hW1Raw.2.trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hW2ReverseRaw := dyson_phase_cycle_one_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₂)    (hv₂ := hv₁)
    (hMass₁ := hMass₂)    (hMass₂ := hMass₁)    (k₁ := k₂)    (k₂ := k₁)
    (hBand₁ := hBand₂)    (hBand₂ := hBand₁)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := hb)    (hb := ha)    (hShift := hShiftR)
    (W₁ := W₂)    (W₂ := W₁)    (Z₁ := Z₂)    (Z₂ := Z₁)
    (hWU₁ := hWU₂)    (hWU₂ := hWU₁)    (hZU₁ := hZU₂)    (hZU₂ := hZU₁)
    (hW₁ := hW₂)    (hW₂ := hW₁)    (hZ₁ := hZ₂)    (hZ₂ := hZ₁)
    (G₁ := GR₁)    (hG₁ := hGR₁)    (hSrc₁ := hSrcR₁)    (hTarget₁ := hTargetR₁)
    (d₁ := dR)    (hdL₁ := hdRL)    (hdU₁ := hdRU)    (hr₁ := hrR)
    (hκ₁ := hκR)    (hD₁ := hDRCast)    (hScale₁ := hScaleR)    (hSmall₁ := hSmallR₁)
    (hZE₁ := hZE₂)    (hZE₂ := hZE₁)    (hWE₂ := hWE₁)
  have hW2Reverse : Good FR ((true,false),(false,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hW2ReverseRaw
    refine ⟨hW2ReverseRaw.1, hW2ReverseRaw.2.trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hZ2Raw := dyson_phase_cycle_one_ascending_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hWU₁ := hWU₁)    (hWU₂ := hWU₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)
    (hW₁ := hW₁)    (hW₂ := hW₂)    (hZ₁ := hZ₁)    (hZ₂ := hZ₂)
    (G₁ := G₁)    (hG₁ := hG₁)    (hSrc₁ := hSrc₁)    (hTarget₁ := hTarget₁)
    (d₁ := I*d)    (hdL₁ := hIdL)    (hdU₁ := hIdU)    (hr₁ := hr)
    (hκ₁ := hκ)    (hD₁ := hDPos)    (hScale₁ := hScale)    (hSmall₁ := hSmall₁)
    (hWE₁ := hWE₁)    (hWE₂ := hWE₂)    (hZE₁ := hZE₁)
  have hZ2 : Good F ((false,false),(false,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hZ2Raw
    refine ⟨hZ2Raw.1, hZ2Raw.2.trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hZ1ReverseRaw := dyson_phase_cycle_one_ascending_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₂)    (hv₂ := hv₁)
    (hMass₁ := hMass₂)    (hMass₂ := hMass₁)    (k₁ := k₂)    (k₂ := k₁)
    (hBand₁ := hBand₂)    (hBand₂ := hBand₁)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := hb)    (hb := ha)    (hShift := hShiftR)
    (W₁ := W₂)    (W₂ := W₁)    (Z₁ := Z₂)    (Z₂ := Z₁)
    (hWU₁ := hWU₂)    (hWU₂ := hWU₁)    (hZU₁ := hZU₂)    (hZU₂ := hZU₁)
    (hW₁ := hW₂)    (hW₂ := hW₁)    (hZ₁ := hZ₂)    (hZ₂ := hZ₁)
    (G₁ := GR₁)    (hG₁ := hGR₁)    (hSrc₁ := hSrcR₁)    (hTarget₁ := hTargetR₁)
    (d₁ := I*dR)    (hdL₁ := hIdRL)    (hdU₁ := hIdRU)    (hr₁ := hrR)
    (hκ₁ := hκR)    (hD₁ := hDRPos)    (hScale₁ := hScaleR)    (hSmall₁ := hSmallR₁)
    (hWE₁ := hWE₂)    (hWE₂ := hWE₁)    (hZE₁ := hZE₂)
  have hZ1Reverse : Good FR ((false,false),(false,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hZ1ReverseRaw
    refine ⟨hZ1ReverseRaw.1, hZ1ReverseRaw.2.trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hDDRaw := dyson_phase_cycle_two_descending_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hWU₁ := hWU₁)    (hWU₂ := hWU₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)
    (hW₁ := hW₁)    (hW₂ := hW₂)    (hZ₁ := hZ₁)    (hZ₂ := hZ₂)
    (G₁ := G₁)    (hG₁ := hG₁)    (hSrc₁ := hSrc₁)    (hTarget₁ := hTarget₁)
    (d₁ := d)    (hdL₁ := hdL)    (hdU₁ := hdU)    (hr₁ := hr)
    (hκ₁ := hκ)    (hD₁ := hDCast)    (hScale₁ := hScale)    (hSmall₁ := hSmall₁)
    (hZE₁ := hZE₁)    (hZE₂ := hZE₂)    (G₂ := G₂)    (hG₂ := hG₂)
    (hSrc₂ := hSrc₂)    (hTarget₂ := hTarget₂)    (d₂ := e)    (hdL₂ := heL)
    (hdU₂ := he)    (hr₂ := hr)    (hκ₂ := hκ)    (hD₂ := hECast)
    (hScale₂ := hScale)    (hSmall₂ := hSmall₂)
  have hDD : Good F ((true,false),(true,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hDDRaw
    refine ⟨hDDRaw.1, hDDRaw.2.trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hAARaw := dyson_phase_cycle_two_ascending_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hWU₁ := hWU₁)    (hWU₂ := hWU₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)
    (hW₁ := hW₁)    (hW₂ := hW₂)    (hZ₁ := hZ₁)    (hZ₂ := hZ₂)
    (G₁ := G₁)    (hG₁ := hG₁)    (hSrc₁ := hSrc₁)    (hTarget₁ := hTarget₁)
    (d₁ := I*d)    (hdL₁ := hIdL)    (hdU₁ := hIdU)    (hr₁ := hr)
    (hκ₁ := hκ)    (hD₁ := hDPos)    (hScale₁ := hScale)    (hSmall₁ := hSmall₁)
    (hWE₁ := hWE₁)    (hWE₂ := hWE₂)    (G₂ := G₂)    (hG₂ := hG₂)
    (hSrc₂ := hSrc₂)    (hTarget₂ := hTarget₂)    (d₂ := I*e)    (hdL₂ := hIeL)
    (hdU₂ := hIeU)    (hr₂ := hr)    (hκ₂ := hκ)    (hD₂ := hEPos)
    (hScale₂ := hScale)    (hSmall₂ := hSmall₂)
  have hAA : Good F ((false,true),(false,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hAARaw
    refine ⟨hAARaw.1, hAARaw.2.trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hCrossRaw := dyson_phase_cycle_two_adjacent_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (G₁ := G₁)    (G₂ := G₂)    (hG₁ := hG₁)    (hG₂ := hG₂)
    (hSrc₁ := hSrc₁)    (hSrc₂ := hSrc₂)    (hTarget₁ := hTarget₁)    (hTarget₂ := hTarget₂)
    (d := d)    (e := e)    (hd := hd)    (hNear := hNear)
    (he := he)    (hr := hr)    (hκ := hκ)    (hD₁ := hDCast)
    (hD₂ := hECast)    (hScale := hScale)    (hSmall₁ := hSmall₁)    (hSmall₂ := hSmall₂)
    (W := W₂)    (Z := Z₂)    (hWU := hWU₂)    (hZU := hZU₂)
    (hWP := hW₂)    (hZP := hZ₂)    (hWE := hWE₂)    (hZE := hZE₂)
    (hCenters := hCenters)    (W₁ := W₁)    (Z₁ := Z₁)    (hW₁U := hWU₁)
    (hZ₁U := hZU₁)    (hW₁P := hW₁)    (hZ₁P := hZ₁)
  have hCross : Good F ((true,true),(false,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hCrossRaw
    exact hCrossRaw
  have hCrossReverseRaw := dyson_phase_cycle_two_adjacent_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₂)    (hv₂ := hv₁)
    (hMass₁ := hMass₂)    (hMass₂ := hMass₁)    (k₁ := k₂)    (k₂ := k₁)
    (hBand₁ := hBand₂)    (hBand₂ := hBand₁)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := hb)    (hb := ha)    (hShift := hShiftR)
    (G₁ := GR₁)    (G₂ := GR₂)    (hG₁ := hGR₁)    (hG₂ := hGR₂)
    (hSrc₁ := hSrcR₁)    (hSrc₂ := hSrcR₂)    (hTarget₁ := hTargetR₁)    (hTarget₂ := hTargetR₂)
    (d := dR)    (e := eR)    (hd := hdR)    (hNear := hNearR)
    (he := heR)    (hr := hrR)    (hκ := hκR)    (hD₁ := hDRCast)
    (hD₂ := hERCast)    (hScale := hScaleR)    (hSmall₁ := hSmallR₁)    (hSmall₂ := hSmallR₂)
    (W := W₁)    (Z := Z₁)    (hWU := hWU₁)    (hZU := hZU₁)
    (hWP := hW₁)    (hZP := hZ₁)    (hWE := hWE₁)    (hZE := hZE₁)
    (hCenters := hCentersR)    (W₁ := W₂)    (Z₁ := Z₂)    (hW₁U := hWU₂)
    (hZ₁U := hZU₂)    (hW₁P := hW₂)    (hZ₁P := hZ₂)
  have hCrossReverse : Good FR ((true,true),(false,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hCrossReverseRaw
    exact hCrossReverseRaw
  have hSameRaw := dyson_phase_cycle_same_observation_adjacent_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (G := G₁)    (hG := hG₁)    (hSrc := hSrc₁)    (hTarget := hTarget₁)
    (d := d)    (hd := hd)    (hr := hr)    (hκ := hκ)
    (hD := hDCast)    (hScale := hScale)    (hSmall := hSmall₁)    (W := W₂)
    (Z := Z₁)    (hWU := hWU₂)    (hZU := hZU₁)    (hWP := hW₂)
    (hZP := hZ₁)    (hWE := hWE₂)    (hZE := hZE₁)    (W₁ := W₁)
    (Z₂ := Z₂)    (hW₁U := hWU₁)    (hZ₂U := hZU₂)    (hW₁P := hW₁)
    (hZ₂P := hZ₂)
  have hSame : Good F ((true,false),(false,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hSameRaw
    exact hSameRaw
  have hSameReverseRaw := dyson_phase_cycle_same_observation_adjacent_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₂)    (hv₂ := hv₁)
    (hMass₁ := hMass₂)    (hMass₂ := hMass₁)    (k₁ := k₂)    (k₂ := k₁)
    (hBand₁ := hBand₂)    (hBand₂ := hBand₁)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := hb)    (hb := ha)    (hShift := hShiftR)
    (G := GR₁)    (hG := hGR₁)    (hSrc := hSrcR₁)    (hTarget := hTargetR₁)
    (d := dR)    (hd := hdR)    (hr := hrR)    (hκ := hκR)
    (hD := hDRCast)    (hScale := hScaleR)    (hSmall := hSmallR₁)    (W := W₁)
    (Z := Z₂)    (hWU := hWU₁)    (hZU := hZU₂)    (hWP := hW₁)
    (hZP := hZ₂)    (hWE := hWE₁)    (hZE := hZE₂)    (W₁ := W₂)
    (Z₂ := Z₁)    (hW₁U := hWU₂)    (hZ₂U := hZU₁)    (hW₁P := hW₂)
    (hZ₂P := hZ₁)
  have hSameReverse : Good FR ((true,false),(false,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hSameReverseRaw
    exact hSameReverseRaw
  have hThreeRaw := dyson_phase_cycle_three_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (G₁ := G₁)    (G₂ := G₂)    (hG₁ := hG₁)    (hG₂ := hG₂)
    (hSrc₁ := hSrc₁)    (hSrc₂ := hSrc₂)    (hTarget₁ := hTarget₁)    (hTarget₂ := hTarget₂)
    (d := d)    (e := e)    (hd := hd)    (hNear := hNear)
    (he := he)    (hr := hr)    (hκ := hκ)    (hScale := hScale)
    (hSmall₁ := hSmall₁)    (hSmall₂ := hSmall₂)    (hD := hD)    (hE := hE)
    (hCenters := hCenters)    (Z := Z₂)    (hZUpper := hZU₂)    (hZPhase := hZ₂)
    (hZEndpoint := hZE₂)    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)
    (hW₁U := hWU₁)    (hW₂U := hWU₂)    (hZ₁U := hZU₁)    (hW₁P := hW₁)
    (hW₂P := hW₂)    (hZ₁P := hZ₁)
  have hThree : Good F ((true,true),(true,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hThreeRaw
    exact hThreeRaw
  have hThreeReverseRaw := dyson_phase_cycle_three_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₂)    (hv₂ := hv₁)
    (hMass₁ := hMass₂)    (hMass₂ := hMass₁)    (k₁ := k₂)    (k₂ := k₁)
    (hBand₁ := hBand₂)    (hBand₂ := hBand₁)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := hb)    (hb := ha)    (hShift := hShiftR)
    (G₁ := GR₁)    (G₂ := GR₂)    (hG₁ := hGR₁)    (hG₂ := hGR₂)
    (hSrc₁ := hSrcR₁)    (hSrc₂ := hSrcR₂)    (hTarget₁ := hTargetR₁)    (hTarget₂ := hTargetR₂)
    (d := dR)    (e := eR)    (hd := hdR)    (hNear := hNearR)
    (he := heR)    (hr := hrR)    (hκ := hκR)    (hScale := hScaleR)
    (hSmall₁ := hSmallR₁)    (hSmall₂ := hSmallR₂)    (hD := hDR)    (hE := hER)
    (hCenters := hCentersR)    (Z := Z₁)    (hZUpper := hZU₁)    (hZPhase := hZ₁)
    (hZEndpoint := hZE₁)    (W₁ := W₂)    (W₂ := W₁)    (Z₁ := Z₂)
    (hW₁U := hWU₂)    (hW₂U := hWU₁)    (hZ₁U := hZU₂)    (hW₁P := hW₂)
    (hW₂P := hW₁)    (hZ₁P := hZ₂)
  have hThreeReverse : Good FR ((true,true),(true,false)) := by
    change Integrable _ _ ∧ _ ≤ _ at hThreeReverseRaw
    exact hThreeReverseRaw
  have hOppositeThreeRaw := dyson_phase_cycle_opposite_three_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShift := hShift)
    (G₁ := G₁)    (G₂ := G₂)    (hG₁ := hG₁)    (hG₂ := hG₂)
    (hSrc₁ := hSrc₁)    (hSrc₂ := hSrc₂)    (hTarget₁ := hTarget₁)    (hTarget₂ := hTarget₂)
    (d := d)    (e := e)    (hd := hd)    (hNear := hNear)
    (he := he)    (hr := hr)    (hκ := hκ)    (hScale := hScale)
    (hSmall₁ := hSmall₁)    (hSmall₂ := hSmall₂)    (hD := hD)    (hE := hE)
    (hCenters := hCenters)    (W := W₁)    (hWUpper := hWU₁)    (hWPhase := hW₁)
    (hWEndpoint := hWE₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hW₂U := hWU₂)    (hZ₁U := hZU₁)    (hZ₂U := hZU₂)    (hW₂P := hW₂)
    (hZ₁P := hZ₁)    (hZ₂P := hZ₂)
  have hOppositeThree : Good F ((false,true),(true,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hOppositeThreeRaw
    exact hOppositeThreeRaw
  have hOppositeThreeReverseRaw := dyson_phase_cycle_opposite_three_local_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₂)    (hv₂ := hv₁)
    (hMass₁ := hMass₂)    (hMass₂ := hMass₁)    (k₁ := k₂)    (k₂ := k₁)
    (hBand₁ := hBand₂)    (hBand₂ := hBand₁)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := hb)    (hb := ha)    (hShift := hShiftR)
    (G₁ := GR₁)    (G₂ := GR₂)    (hG₁ := hGR₁)    (hG₂ := hGR₂)
    (hSrc₁ := hSrcR₁)    (hSrc₂ := hSrcR₂)    (hTarget₁ := hTargetR₁)    (hTarget₂ := hTargetR₂)
    (d := dR)    (e := eR)    (hd := hdR)    (hNear := hNearR)
    (he := heR)    (hr := hrR)    (hκ := hκR)    (hScale := hScaleR)
    (hSmall₁ := hSmallR₁)    (hSmall₂ := hSmallR₂)    (hD := hDR)    (hE := hER)
    (hCenters := hCentersR)    (W := W₂)    (hWUpper := hWU₂)    (hWPhase := hW₂)
    (hWEndpoint := hWE₂)    (W₂ := W₁)    (Z₁ := Z₂)    (Z₂ := Z₁)
    (hW₂U := hWU₁)    (hZ₁U := hZU₂)    (hZ₂U := hZU₁)    (hW₂P := hW₁)
    (hZ₁P := hZ₂)    (hZ₂P := hZ₁)
  have hOppositeThreeReverse : Good FR ((false,true),(true,true)) := by
    change Integrable _ _ ∧ _ ≤ _ at hOppositeThreeReverseRaw
    exact hOppositeThreeReverseRaw
  have hFarRaw := dyson_steep_phase_cycle_cutoff_integral_le_log_eight x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W₁ W₂ Z₁ Z₂
    hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hWE₁ hWE₂ hZE₁ hZE₂
  have hFarCut := fourPhase_larger_cutoff_integrable_integral_norm_le
    (show (P^2)⁻¹ ≤ 100*(P^2)⁻¹ by
      have hNonneg : 0 ≤ (P^2)⁻¹ := by positivity
      linarith only [hNonneg]) hFarRaw.1
  have hFar : Good F ((false,false),(false,false)) := by
    refine ⟨hFarCut.1,(hFarCut.2.trans hFarRaw.2.1).trans ?_⟩
    dsimp only [B]
    gcongr
    norm_num
  have hHeightSq : v₁^2 ≤ P^2 := by
    have h := dysonHeightMass_height_sq_le ht hv₁ hMass₁
    have hMassBound : v₁^2 ≤ criticalCount m*t := by
      simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using h
    have hProduct := mul_le_mul hN hT ht.le hP0.le
    exact hMassBound.trans (by nlinarith only [hProduct])
  have hHeight : v₁ ≤ P := (sq_le_sq₀ hv₁.le hP0.le).mp hHeightSq
  have hOuter : 6*(10*r) ≤ 4*P := by linarith only [hSmall₁,hHeight,hP0]
  have hQ : 0 < 100*(P^2)⁻¹ := by positivity
  have hBudget : 100*(P^2)⁻¹ ≤ κ*(10*r)^2/2 := by nlinarith only [hScale]
  have hCoreRaw := dyson_signed_phase_cycle_core_integrable_integral_le_log x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he (by positivity : 0 < 10*r)
    hSmall₁ hSmall₂ hCenters hκ hDCast hECast hP2 rfl rfl hShiftEq.ge hOuter
    k₁ k₂ (hBand₁.trans_lt (by norm_num)) (hBand₂.trans_lt (by norm_num)) hQ hBudget
    W₁ W₂ Z₁ Z₂ hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ false false false false
  have hFalse : dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) false false false false=F := by
    funext p
    dsimp only [F,dysonSignedSteepPhaseCycle,dysonSignedSteepPhaseCycleGradientFactor,
      dysonSteepPhaseCycle,dysonSteepPhaseCycleGradientFactor]
    simp only [dysonConjugateIf,Bool.false_eq_true,↓reduceIte]
    congr 2
    congr 1
    ring
  rw [hFalse] at hCoreRaw
  have hCoreInt : Integrable F ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,‖F p‖ ∂(μ.prod μ).prod (μ.prod μ)) ≤ 288684000000*Real.log P := by
    simpa only [dysonPhaseCoreBox,IntegrableOn,fourPoleRealVolume,Measure.prod_restrict,
      μ,dysonLocalPhaseMeasure] using hCoreRaw
  have hCore : Good F ((true,true),(true,true)) := by
    refine ⟨hCoreInt.1,hCoreInt.2.trans ?_⟩
    let L := Real.log P
    have hL : (1/2:ℝ) ≤ L := dyson_log_two_le_log_count hP2
    have hL0 : 0 ≤ L := by linarith only [hL]
    have hPow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hL 7
    norm_num at hPow
    have hLift := mul_le_mul_of_nonneg_right hPow hL0
    change 288684000000*L ≤ 1000000000000000000000000000000000000*L^8
    nlinarith only [hLift,pow_nonneg hL0 8]
  have hW2 : Good F ((false,false),(true,false)) :=
    dysonSteepPhaseCycle_observation_cell_bound x t _ _ W₁ W₂ Z₁ Z₂ _ _ μ ν ((false,false),(true,false)) hW2Reverse
  have hZ1 : Good F ((false,true),(false,false)) :=
    dysonSteepPhaseCycle_observation_cell_bound x t _ _ W₁ W₂ Z₁ Z₂ _ _ μ ν ((false,true),(false,false)) hZ1Reverse
  have hCross2 : Good F ((false,false),(true,true)) :=
    dysonSteepPhaseCycle_observation_cell_bound x t _ _ W₁ W₂ Z₁ Z₂ _ _ μ ν ((false,false),(true,true)) hCrossReverse
  have hSame2 : Good F ((false,true),(true,false)) :=
    dysonSteepPhaseCycle_observation_cell_bound x t _ _ W₁ W₂ Z₁ Z₂ _ _ μ ν ((false,true),(true,false)) hSameReverse
  have hThree2 : Good F ((true,false),(true,true)) :=
    dysonSteepPhaseCycle_observation_cell_bound x t _ _ W₁ W₂ Z₁ Z₂ _ _ μ ν ((true,false),(true,true)) hThreeReverse
  have hOppositeThree2 : Good F ((true,true),(false,true)) :=
    dysonSteepPhaseCycle_observation_cell_bound x t _ _ W₁ W₂ Z₁ Z₂ _ _ μ ν ((true,true),(false,true)) hOppositeThreeReverse
  intro ⟨⟨l₁,l₂⟩,⟨l₃,l₄⟩⟩
  cases l₁ <;> cases l₂ <;> cases l₃ <;> cases l₄
  · exact hFar
  · exact hZ2
  · exact hW2
  · exact hCross2
  · exact hZ1
  · exact hAA
  · exact hSame2
  · exact hOppositeThree
  · exact hW1
  · exact hSame
  · exact hDD
  · exact hThree2
  · exact hCross
  · exact hOppositeThree2
  · exact hThree
  · exact hCore

set_option maxHeartbeats 1200000 in
theorem dyson_phase_cycle_full_integrable_integral_le_log_eight :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    IntegrableOn F ((Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) fourPoleRealVolume ∧
      (∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0),‖F p‖ ∂fourPoleRealVolume) ≤
        16000000000000000000000000000000000000*(Real.log P)^8 := by
  intro F
  have hCells := dyson_phase_cycle_all_local_far_cells_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShiftEq := hShiftEq)
    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hWU₁ := hWU₁)    (hWU₂ := hWU₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)
    (hW₁ := hW₁)    (hW₂ := hW₂)    (hZ₁ := hZ₁)    (hZ₂ := hZ₂)
    (hZE₁ := hZE₁)    (hZE₂ := hZE₂)    (hWE₁ := hWE₁)    (hWE₂ := hWE₂)
    (G₁ := G₁)    (G₂ := G₂)    (hG₁ := hG₁)    (hG₂ := hG₂)
    (hSrc₁ := hSrc₁)    (hSrc₂ := hSrc₂)    (hTarget₁ := hTarget₁)    (hTarget₂ := hTarget₂)
    (d := d)    (e := e)    (hd := hd)    (hNear := hNear)
    (he := he)    (hr := hr)    (hκ := hκ)    (hD := hD)
    (hE := hE)    (hScale := hScale)    (hSmall₁ := hSmall₁)    (hSmall₂ := hSmall₂)
    (hCenters := hCenters)    (GR₁ := GR₁)    (GR₂ := GR₂)    (hGR₁ := hGR₁)
    (hGR₂ := hGR₂)    (hSrcR₁ := hSrcR₁)    (hSrcR₂ := hSrcR₂)    (hTargetR₁ := hTargetR₁)
    (hTargetR₂ := hTargetR₂)    (dR := dR)    (eR := eR)    (hdR := hdR)
    (hNearR := hNearR)    (heR := heR)    (hrR := hrR)    (hκR := hκR)
    (hDR := hDR)    (hER := hER)    (hScaleR := hScaleR)    (hSmallR₁ := hSmallR₁)
    (hSmallR₂ := hSmallR₂)    (hCentersR := hCentersR)
  have hQ : 0 ≤ 100*(P^2)⁻¹ := by positivity
  obtain ⟨hI,hB⟩ := fourPositivePhase_integrable_integral_norm_le_sixteen hQ F
    (fun mask => (hCells mask).1) (fun mask => (hCells mask).2)
  exact ⟨hI,hB.trans_eq (by ring)⟩

set_option maxHeartbeats 1200000 in
theorem dyson_signed_phase_cycle_full_integrable_integral_le_log_eight (e₁ e₂ f₁ f₂ : Bool) :
    let F := dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂
    IntegrableOn F ((Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) fourPoleRealVolume ∧
      (∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0),‖F p‖ ∂fourPoleRealVolume) ≤
        16000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0),F p ∂fourPoleRealVolume‖ ≤
        16000000000000000000000000000000000000*(Real.log P)^8 := by
  intro F
  have hOrdinary := dyson_phase_cycle_full_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (k₁ := k₁)    (k₂ := k₂)
    (hBand₁ := hBand₁)    (hBand₂ := hBand₂)    (hP := hP)    (hN := hN)
    (hT := hT)    (hInv := hInv)    (hA := hA)    (hAP := hAP)
    (hX := hX)    (ha := ha)    (hb := hb)    (hShiftEq := hShiftEq)
    (W₁ := W₁)    (W₂ := W₂)    (Z₁ := Z₁)    (Z₂ := Z₂)
    (hWU₁ := hWU₁)    (hWU₂ := hWU₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)
    (hW₁ := hW₁)    (hW₂ := hW₂)    (hZ₁ := hZ₁)    (hZ₂ := hZ₂)
    (hZE₁ := hZE₁)    (hZE₂ := hZE₂)    (hWE₁ := hWE₁)    (hWE₂ := hWE₂)
    (G₁ := G₁)    (G₂ := G₂)    (hG₁ := hG₁)    (hG₂ := hG₂)
    (hSrc₁ := hSrc₁)    (hSrc₂ := hSrc₂)    (hTarget₁ := hTarget₁)    (hTarget₂ := hTarget₂)
    (d := d)    (e := e)    (hd := hd)    (hNear := hNear)
    (he := he)    (hr := hr)    (hκ := hκ)    (hD := hD)
    (hE := hE)    (hScale := hScale)    (hSmall₁ := hSmall₁)    (hSmall₂ := hSmall₂)
    (hCenters := hCenters)    (GR₁ := GR₁)    (GR₂ := GR₂)    (hGR₁ := hGR₁)
    (hGR₂ := hGR₂)    (hSrcR₁ := hSrcR₁)    (hSrcR₂ := hSrcR₂)    (hTargetR₁ := hTargetR₁)
    (hTargetR₂ := hTargetR₂)    (dR := dR)    (eR := eR)    (hdR := hdR)
    (hNearR := hNearR)    (heR := heR)    (hrR := hrR)    (hκR := hκR)
    (hDR := hDR)    (hER := hER)    (hScaleR := hScaleR)    (hSmallR₁ := hSmallR₁)
    (hSmallR₂ := hSmallR₂)    (hCentersR := hCentersR)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hPos : ∀ᵐ q ∂μ,0 < q := ae_restrict_mem measurableSet_Ioi
  have hI : Integrable (dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂))
      ((μ.prod μ).prod (μ.prod μ)) := by
    simpa only [IntegrableOn,fourPoleRealVolume,Measure.prod_restrict,μ] using hOrdinary.1
  have hConjugate := dysonPhaseCycle_signed_integrable_integral_le_upper_on_product x t _ _
    W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) hZ₁ hZ₂
    hWU₁ hWU₂ hZU₁ hZU₂ μ μ μ μ hPos hPos hPos hPos e₁ e₂ f₁ f₂ hI
  have hBound : (∫ p,‖dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p‖
      ∂(μ.prod μ).prod (μ.prod μ)) ≤ 16000000000000000000000000000000000000*(Real.log P)^8 := by
    simpa only [fourPoleRealVolume,Measure.prod_restrict,μ] using hOrdinary.2
  have hResult : Integrable F ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,‖F p‖ ∂(μ.prod μ).prod (μ.prod μ)) ≤
        16000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p,F p ∂(μ.prod μ).prod (μ.prod μ)‖ ≤
        16000000000000000000000000000000000000*(Real.log P)^8 :=
    ⟨hConjugate.1,(hConjugate.2.1.trans hBound),hConjugate.2.2.trans hBound⟩
  simpa only [IntegrableOn,fourPoleRealVolume,Measure.prod_restrict,μ] using hResult

end
end
end AggarwalHuang
