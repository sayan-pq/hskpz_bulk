import AggarwalHuang.DysonMorseNearFarPair
import AggarwalHuang.DysonMorsePhasePairScale
import AggarwalHuang.DysonMixedSteepHalfHeightGeometry
import AggarwalHuang.DysonNearFarLogarithmicBudget

/-!
# A source-controlled scaled local--far pair bound

The remaining far phase is the only variable in the polynomial
logarithmic envelope. The local radius and the true far inverse-phase
radius appear explicitly on the left.
-/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

theorem nearFar_log_square_le_factorized {P β q L : ℝ}
    (hP : 2 ≤ P) (hq : 0 ≤ q) (hβ : β ≤ 100*(P^2)⁻¹)
    (hLog : |L| ≤ 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(β+q)) :
    1+L^2 ≤ (dysonNearFarLogConstant P*(1+q))^2 := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hεOne : (P^2)⁻¹ ≤ 1 := (inv_le_one₀ (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP])
  have hβ100 : β ≤ 100 := hβ.trans (by linarith only [hεOne])
  have hC := (dysonNearFarLogConstant_bounds hP).1
  have hLinear : 1+|L| ≤ dysonNearFarLogConstant P+11*q := by
    unfold dysonNearFarLogConstant
    linarith only [hLog,hβ100]
  have hFactor : 1+|L| ≤ dysonNearFarLogConstant P*(1+q) := by
    have h := mul_le_mul_of_nonneg_right hC hq
    nlinarith only [hLinear,h]
  have hSq := (sq_le_sq₀ (by positivity : 0 ≤ 1+|L|)
    (mul_nonneg (by linarith only [hC]) (by linarith only [hq]))).mpr hFactor
  have hAbs := sq_abs L
  nlinarith only [hSq,hAbs,abs_nonneg L]

theorem dysonMorse_near_far_scaled_pair_uniform_log_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r q₁ q₂ σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {p d z : ℂ} (hr : 0 < r) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hp : ‖p‖ ≤ 10*r) (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hq₁ : 0 ≤ q₁) (hq₁Upper : q₁ ≤ 100*(P^2)⁻¹) (hFar : 100*(P^2)⁻¹ ≤ q₂)
    (hσ : |σ|=1)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((σ*q₁:ℝ):ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-((σ*q₂:ℝ):ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q₁) ≤ (G.symm (p*d)).im)
    (hzHeight : Real.sqrt t/8*Real.exp (-4*q₂) ≤ z.im) :
    r*dysonBandPhaseInverseRadius q₂*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-z‖^2 ≤
      (4*dysonNearFarLogConstant P*(1+q₂))^2 := by
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ)≤100000).trans hP
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ)≤100000).trans hP
  have hε : 0 < (P^2)⁻¹ := by have hP0 : 0 < P := zero_lt_one.trans_le hP1;positivity
  have hq₂ : 0 < q₂ := lt_of_lt_of_le (by positivity : 0 < 100*(P^2)⁻¹) hFar
  have hz : 0 < z.im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*q₂)).trans_le hzHeight
  have hPair := dysonMorse_near_far_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget hr hdLower hdUpper hp hScale hq₁ hFar hσ hz hW hZ
  let L := Real.log (‖G.symm (p*d)-star z‖/‖G.symm (p*d)-z‖)
  let K := r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖G.symm (p*d)-z‖^2
  have hPair' : K ≤ 16*(1+q₂⁻¹)*(1+L^2) := hPair
  have hScaled := local_far_pair_scaled_bound_of_weighted_bound hq₂ (by positivity : 0 ≤ 1+L^2) hPair'
  have hCut : (P^2)⁻¹ ≤ q₁+q₂ := by linarith only [hε,hFar,hq₁]
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+((σ*q₁:ℝ):ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-((σ*q₂:ℝ):ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  have hLog := (dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hq₁ hq₂.le hCut hσ hW' hZ' hwHeight hzHeight).2.2
  have hSquare := nearFar_log_square_le_factorized hP2 hq₂.le hq₁Upper hLog
  have hMultiply := mul_le_mul_of_nonneg_left hSquare (by norm_num : (0:ℝ)≤16)
  have hFinal := hScaled.trans hMultiply
  dsimp only [K] at hFinal
  convert hFinal using 1 <;> ring

end
end AggarwalHuang
