import AggarwalHuang.DysonMorseSmallAscentFarPair
import AggarwalHuang.DysonSameAscentHalfHeightGeometry
import AggarwalHuang.DysonMorseNearFarLogBound

/-! # A logarithmic same-ascent local--far pole-pair envelope -/
namespace AggarwalHuang
open Complex Set Metric
open scoped ComplexConjugate
noncomputable section

theorem dysonMorse_small_ascent_far_scaled_pair_uniform_log_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r q₁ q₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {p d z : ℂ} (hr : 0 < r) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hp : ‖p‖ ≤ r/30) (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hq₁ : 0 ≤ q₁) (hCore : q₁ ≤ (P^2)⁻¹/1000) (hFar : (P^2)⁻¹ ≤ q₂)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q₁) ≤ (G.symm (p*d)).im)
    (hzHeight : Real.sqrt t/8*Real.exp (-4*q₂) ≤ z.im) :
    r*dysonBandPhaseInverseRadius q₂*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-z‖^2 ≤
      (32*dysonNearFarLogConstant P*(1+q₂))^2 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hq₂ : 0 < q₂ := hε.1.trans_le hFar
  have hz : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q₂)).trans_le hzHeight
  have hPair := dysonMorse_small_ascent_far_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget hr hdLower hdUpper hp hScale hq₁ hCore hFar hz hW hZ
  let L := Real.log (‖G.symm (p*d)-star z‖/‖G.symm (p*d)-z‖)
  let K := r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖G.symm (p*d)-z‖^2
  have hPair' : K ≤ 1024*(1+q₂⁻¹)*(1+L^2) := hPair
  have hS : 0 ≤ dysonBandPhaseInverseRadius q₂ := (dysonBandPhaseInverseRadius_pos hq₂).le
  have hMul := mul_le_mul_of_nonneg_left hPair' hS
  have hWeight := mul_le_mul_of_nonneg_right
    (dysonBandPhaseInverseRadius_mul_weight_le_one hq₂) (by positivity : 0 ≤ 1024*(1+L^2))
  have hScaled : dysonBandPhaseInverseRadius q₂*K ≤ 1024*(1+L^2) := by
    nlinarith only [hMul,hWeight]
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(q₁:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)+(q₂:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  have hLog := (dyson_same_ascent_small_core_far_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP hN hT hInv hA hAP hX ha hb hShift hq₁ hCore hFar hW' hZ' hwHeight hzHeight).2.2
  have hCore100 : q₁ ≤ 100*(P^2)⁻¹ := by linarith only [hCore,hq₁]
  have hSquare := nearFar_log_square_le_factorized hP2 hq₂.le hCore100 hLog
  have hFinal := hScaled.trans (mul_le_mul_of_nonneg_left hSquare (by norm_num : (0:ℝ) ≤ 1024))
  dsimp only [K] at hFinal
  convert hFinal using 1 <;> ring

end
end AggarwalHuang
