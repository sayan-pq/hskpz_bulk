import AggarwalHuang.ClosingNativeFourRegionCover
import AggarwalHuang.DysonCloseSecondCapNativeRegion
import AggarwalHuang.DysonSourceCapCompactCoreNativeLimit
import AggarwalHuang.DysonActualFarRightSecondCapNativeLimit

/-! # The actual whole-window second-cap source limit -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_source_second_cap_full_window_native_mass_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |dysonGraphEdge t x ub vb-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x ua va-dysonGraphEdge t x ub vb|=(10000*P^10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hSource : ∀ i,|x i| ≤ A)
    (hObsA : |dysonGraphEdge t x ua va| ≤ P) (hObsB : |dysonGraphEdge t x ub vb| ≤ P)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hSeLeft : Tendsto (fun r => (Se r).re) atBot atBot)
    (hSeRight : Tendsto (fun r => (Se r).re) atTop atTop)
    (S : ℝ → ℂ) (hSD : Differentiable ℝ S) (hSDC : Continuous (deriv S))
    (hS0 : S 0=stieltjesSpectralPoint ub vb) (hSU : ∀ r,0 < (S r).im)
    (hSP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hSLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (hSRight : Tendsto (fun r => (S r).re) atTop atTop)
    (cR cL : ℝ → ℝ) (capLeft e f : Bool)
    (hLines : ∀ᶠ T in atTop,
      cL T < (Se (if capLeft then -T else T)).re ∧ (Se (if capLeft then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T,
        cL T < (S r).re ∧ (S r).re < cR T) :
    let Z := fun T => Se (if capLeft then -T else T)
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (Icc (-T) T))
    let F := fun T => dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) (Z T).re S e f
    (∀ᶠ T in atTop,Integrable (F T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,F T p ∂μ T) atTop (𝓝 0) := by
  intro Z μ F
  let R := dysonResidueRadialCutoff x ub vb P
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hShiftLe := hShift.le
  obtain ⟨hBandb,_,_⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  have hSide : ∀ᶠ T in atTop,if capLeft then (Z T).re ≤ 0 else 0 ≤ (Z T).re := by
    cases capLeft
    · exact hSeRight.eventually_ge_atTop 0
    · exact (hSeLeft.comp tendsto_neg_atTop_atBot).eventually_le_atBot 0
  have hCuts : ∀ᶠ T in atTop,
      cL T < (Z T).re ∧ (Z T).re ≤ cR T ∧
      ∀ r : ℝ,|r| ≤ T → cL T < (S r).re ∧ (S r).re ≤ cR T := by
    filter_upwards [hLines] with T hT
    exact ⟨hT.1,hT.2.1.le,fun r hr => ⟨(hT.2.2 r (abs_le.mp hr)).1,(hT.2.2 r (abs_le.mp hr)).2.le⟩⟩
  have hNear := dyson_actual_close_second_cap_native_region_tendsto_zero x ht hab hva hvb hMassb hA hSource
    DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound Se hSe hSeU hSeP
    S hSD hSDC hS0 hSU hSP cR cL capLeft e f capLeft hCuts hSide
  have hCoreLines : ∀ᶠ T in atTop,
      cL T < (Z T).re ∧ (Z T).re < cR T ∧
      ∀ r ∈ Icc (-R) R,cL T < (S r).re ∧ (S r).re < cR T := by
    filter_upwards [hLines,eventually_ge_atTop R] with T hT hTR
    refine ⟨hT.1,hT.2.1,?_⟩
    intro r hr
    exact hT.2.2 r ⟨by linarith only [hTR,hr.1],by linarith only [hTR,hr.2]⟩
  have hCore := dyson_source_second_cap_compact_core_native_mass_tendsto_zero x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hSource DA DB
    Se hSe hSeU hSeP hSeLeft hSeRight S hSD hSDC hS0 hSU hSP cR cL capLeft e f hCoreLines
  have hFar : ∀ outerLeft : Bool,
      (∀ᶠ T in atTop,Integrable (F T) ((volume.restrict (Icc 0 (Z T).im)).prod
        (volume.restrict (closingNativeFarRegion S T capLeft (Z T).re R outerLeft)))) ∧
      Tendsto (fun T => ∫ p,‖F T p‖ ∂(volume.restrict (Icc 0 (Z T).im)).prod
        (volume.restrict (closingNativeFarRegion S T capLeft (Z T).re R outerLeft))) atTop (𝓝 0) := by
    intro outerLeft
    cases capLeft
    · have h := dyson_actual_far_right_second_cap_native_mass_tendsto_zero_of_metadata x ht hva hvb hMassa hMassb
        k hBandb hP2 hN hTime hInv hA hAP hSource hObsA hObsB hab hShiftLe DA.capMetadata DB.capMetadata
        Se hSe hSeU hSeP hSeRight S hSD hSDC hS0 hSU hSP hSLeft hSRight cR cL hLines outerLeft e f
      exact ⟨h.1,h.2.1⟩
    · have h := dyson_actual_far_left_second_cap_native_mass_tendsto_zero_of_metadata x ht hva hvb hMassa hMassb
        k hBandb hP2 hN hTime hInv hA hAP hSource hObsA hObsB hab hShiftLe DA.capMetadata DB.capMetadata
        Se hSe hSeU hSeP hSeLeft S hSD hSDC hS0 hSU hSP hSLeft hSRight cR cL hLines outerLeft e f
      exact ⟨h.1,h.2.1⟩
  exact closing_native_full_window_limit_of_four_regions S id (fun T => (Z T).re) (fun T => (Z T).im)
    R capLeft F hSide ⟨hNear.1,hNear.2.1⟩ ⟨hCore.1,hCore.2.1⟩ hFar

end
end AggarwalHuang
