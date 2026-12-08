import AggarwalHuang.DysonExteriorCountClosedDifference
import AggarwalHuang.DysonPhaseBandCountMean

/-! # A source logarithmic bound for the raw closed observation-difference self-pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open SixVertexJams.Dyson
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dyson_exterior_count_samePhaseBand_closed_difference_le_log
    {m : ℕ} {t u₁ v₁ u₂ v₂ A P r c lo hi : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (x : strictChamber (m+1))
    (hMass₁ : dysonHeightMass x.val u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x.val u₂ v₂=t⁻¹) (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x.val u₁ v₁) x.val (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x.val u₂ v₂) x.val (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P)
    (hr : 0 < r) (hrc : r < c) (hRadius : ∀ i,|x.val i| < r)
    (hab : lo ≤ hi) (Γ : DysonEnclosingContour lo hi) (hbc : hi < c)
    (hInside : ∀ i,x.val i ∈ Ioo lo hi) :
    ‖nativeEnclosingDividedDifferenceSelfPair Γ (fun z =>
      I*dysonVerticalCountKernel x.val t (dysonGraphEdge t x.val u₁ v₁) c z-
        I*dysonVerticalCountKernel x.val t (dysonGraphEdge t x.val u₂ v₂) c z)‖ ≤
      1048576*Real.log P := by
  let E := 24*(Real.log 768+6*Real.log (5*P))+314
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hMean := abs_deformedDysonCountMean_samePhaseBand_difference_le_commonCap ht hv₁ hv₂ x
    hMass₁ hMass₂ k hBand₁ hBand₂ hA hX hP1 hN hT hInvT hAP
  change |deformedDysonCountMean t x.val (dysonGraphEdge t x.val u₁ v₁)-
    deformedDysonCountMean t x.val (dysonGraphEdge t x.val u₂ v₂)| ≤ 2*E at hMean
  have hLogLow : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count (by linarith only [hP])
  have h768 : Real.log (768:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have h5 : Real.log (5:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have hE : E ≤ 1024*Real.log P := by
    dsimp only [E]
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) hP0.ne']
    linarith only [hLogLow,h768,h5]
  have hCoeff : ‖(8*Real.pi^3*I:ℂ)‖ ≤ 512 := by
    simp only [norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,norm_I,mul_one]
    have hCube := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 3
    norm_num at hCube
    linarith only [hCube]
  rw [dyson_exterior_count_closed_difference_eq_countMean_difference x.val x.property ht hr hrc hRadius
    _ _ hab Γ hbc hInside,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hMul := mul_le_mul hCoeff hMean (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 512)
  have hE' := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 1024)
  nlinarith only [hMul,hE']

end
end AggarwalHuang
