import AggarwalHuang.DysonGeneralCountMeanHalfPhase
import AggarwalHuang.DysonCountMeanHalfGrid
import AggarwalHuang.DysonSaddleObservationBound
import AggarwalHuang.DysonHalfPhaseMorseScale

/-!
# The actual general-source count mean at every real threshold

The finite source, positive time and a common cap are the only inputs.
All actual half-quantile saddles, observation caps and contour estimates
are constructed or proved internally.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open SixVertexJams.Dyson
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000

theorem abs_deformedDysonCountMean_error_le_commonCap {m : ℕ}
    {t A P : ℝ} (ht : 0 < t) (x : strictChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    ∀ s : ℝ,|deformedDysonCountMean t x.val s-criticalCount m*ν.real (Ioi s)| ≤
      24*(Real.log 768+6*Real.log (5*P))+313 := by
  intro μ hμ hτ ν
  let E := 24*(Real.log 768+6*Real.log (5*P))+312
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hP5 : 1 ≤ 5*P := by linarith only [hP]
  have hP5' : P ≤ 5*P := by linarith only [hP₀]
  have hE : 0 ≤ E := by
    have hLogP := Real.log_nonneg hP5
    have hLog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
    dsimp only [E]
    linarith only [hLogP,hLog]
  have hGrid : ∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
      |deformedDysonCountMean t x.val q-((i.val:ℝ)+1/2)| ≤ E := by
    intro i q
    let w := stieltjesSubordination μ hμ hτ (q:ℂ)
    obtain ⟨hw,hMass,hEdge,hHalf⟩ := dyson_midquantile_saddle_data x.val ht i
    change 0 < w.im at hw
    change dysonHeightMass x.val w.re w.im=t⁻¹ at hMass
    change dysonGraphEdge t x.val w.re w.im=q at hEdge
    have hHalf' : (finiteDysonPhase t (dysonGraphEdge t x.val w.re w.im) x.val
        (stieltjesSpectralPoint w.re w.im)).im=Real.pi*((i.val:ℝ)+1/2) := hHalf
    have hObservation := abs_dysonGraphEdge_le_five_commonCap x.val ht hw hMass hA hX
      hP₀ hN hT hAP
    have hBound := abs_dysonCountMean_halfPhase_error_le_commonCap x.val x.property ht hw hMass i.val
      hHalf' hA hX hP5 (hN.trans hP5') (hT.trans hP5') (hInvT.trans hP5')
      (hAP.trans hP5') hObservation
    rw [hEdge] at hBound
    exact hBound
  have h := deformedDysonCountMean_error_le_of_midquantile_control ht x hE hGrid
  intro s
  exact (h s).trans_eq (by dsimp only [E];ring)


theorem dyson_countMean_commonCap_prefactor_le_log_count {N P D : ℝ}
    (hN : 2 ≤ N) (hP : 0 < P) (hD : 1 ≤ D) (hScale : P ≤ N^D) :
    24*(Real.log 768+6*Real.log (10*P))+313 ≤ 4096*D*Real.log N := by
  have hCore := dyson_radial_count_prefactor_le_count hN hP hD hScale
  have hLogN := dyson_log_two_le_log_count hN
  have hDLog := mul_le_mul_of_nonneg_right hD (show 0 ≤ Real.log N by linarith only [hLogN])
  have hTen : Real.log 10 ≤ 10 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
    linarith only [h]
  rw [Real.log_mul (by norm_num : (10:ℝ) ≠ 0) hP.ne']
  nlinarith only [hCore,hLogN,hDLog,hTen]


end
end AggarwalHuang
