import AggarwalHuang.DysonMorseDiskPoleOmission
import AggarwalHuang.DysonInversePhaseCrossPair
import AggarwalHuang.DysonMixedSteepPolePair

/-!
# A local Morse disk paired with a genuine inverse-phase disk

The first velocity uses the local radial parameter. Its disk radius
stays fixed throughout the small local interval. The second velocity
uses the actual phase parameter on the other steep contour.
-/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

theorem dysonMorse_inverse_phase_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r ε S : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {p d z : ℂ} (hr : 0 < r) (hd : d ≠ 0) (hz : 0 < z.im)
    (hSmall : (‖p‖+r)*‖d‖ ≤ v₁/1600) (hP : ‖p‖ ≤ 10*r)
    (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=ε)
    (hLocalGap : 50*ε ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))‖)
    (k₂ : ℕ) (hS : 0 < S)
    (hMargin₂ : S+|(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2)
    (hCritical₂ : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖)
    (hOpposite₂ : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G.symm (p*d))‖) :
    r*S*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-z‖^2 ≤
      4*(1+(Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖))^2) := by
  obtain ⟨_,hUpper,_⟩ := dysonMorse_inverse_disk_data x ht hv₁ hMass₁ hG hSrc hTarget hSmall
  have hw : 0 < (G.symm (p*d)).im := hUpper p (mem_ball_self hr)
  have hA := dysonMorse_inverse_disk_puncturedUpperHalfPlane_derivative_bound_of_scale
    x ht hv₁ hMass₁ hG hSrc hTarget hr hd hz hSmall hP hScale hLocalGap
  have hB := dyson_inverse_phase_derivative_punctured_bound_of_band_margin
    x ht hv₂ hMass₂ k₂ hz hw hS hMargin₂ hCritical₂ hOpposite₂
  rw [norm_sub_rev z (G.symm (p*d)),norm_sub_conj_comm (G.symm (p*d)) z] at hB
  have hNe : G.symm (p*d) ≠ z := by
    intro he
    have h := hOpposite₂
    rw [he,sub_self,norm_zero] at h
    exact (not_le_of_gt hS) h
  exact puncturedUpperHalfPlane_pair_bound hw hz hNe hr hS hA hB

theorem dysonMorse_inverse_phase_cross_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r S : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {p d z : ℂ} (hr : 0 < r) (hz : 0 < z.im)
    (hSmall : (‖p‖+r)*‖d‖ ≤ v₁/1600)
    (k₂ : ℕ) (hS : 0 < S)
    (hMargin₂ : S+|(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2)
    (hCritical₂ : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖) :
    r*S*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-conj z‖^2 ≤ 1 := by
  obtain ⟨hDiff,hUpper,_⟩ := dysonMorse_inverse_disk_data x ht hv₁ hMass₁ hG hSrc hTarget hSmall
  have hw : 0 < (G.symm (p*d)).im := hUpper p (mem_ball_self hr)
  have hA := upperHalfPlane_derivative_bound_on_ball hr hDiff hUpper
  have hB := dyson_inverse_phase_gradient_height_bound x ht hv₂ hMass₂ k₂ hz hS hMargin₂ hCritical₂
  have hProd := mul_le_mul hA hB (mul_nonneg hS.le (norm_nonneg _))
    (mul_nonneg (by norm_num) hw.le)
  have hSq := upperHalfPlane_norm_square_gap (G.symm (p*d)) z
  have hDen : 0 < ‖G.symm (p*d)-conj z‖^2 := by
    nlinarith only [hSq,sq_nonneg ‖G.symm (p*d)-z‖,mul_pos hw hz]
  apply (div_le_one hDen).mpr
  nlinarith only [hProd,hSq,sq_nonneg ‖G.symm (p*d)-z‖]

theorem dysonMorse_far_phase_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r ε q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {p d z : ℂ} (hr : 0 < r) (hd : d ≠ 0) (hz : 0 < z.im)
    (hSmall : (‖p‖+r)*‖d‖ ≤ v₁/1600) (hP : ‖p‖ ≤ 10*r)
    (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=ε)
    (hLocalGap : 50*ε ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))‖)
    (k₂ : ℕ) (hq : 0 < q)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hCritical₂ : ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖=q)
    (hOpposite₂ : q/2 ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G.symm (p*d))‖) :
    r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-z‖^2 ≤
      16*(1+q⁻¹)*(1+(Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖))^2) := by
  let S := dysonBandPhaseInverseRadius q
  have hS : 0 < S := dysonBandPhaseInverseRadius_pos hq
  have hSQuarter : S ≤ 1/4 := min_le_right _ _
  have hSHalf : S ≤ q/2 := min_le_left _ _
  have hMargin : S+|(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2 := by linarith only [hSQuarter,hBand₂]
  have hCritical : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖ := by
    rw [hCritical₂]
    linarith only [hSHalf,hq]
  have hPair := dysonMorse_inverse_phase_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ hG hSrc hTarget
    hr hd hz hSmall hP hScale hLocalGap k₂ hS hMargin hCritical (hSHalf.trans hOpposite₂)
  let K := ‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖G.symm (p*d)-z‖^2
  let B := 1+(Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖))^2
  have hScaled : r*S*K ≤ 4*B := by convert hPair using 1;ring
  have hEq : r*K=(r*S*K)*S⁻¹ := by field_simp [hS.ne']
  have hInv : S⁻¹ ≤ 4*(1+q⁻¹) := inv_dysonBandPhaseInverseRadius_le hq
  have hBound : r*K ≤ 16*(1+q⁻¹)*B := by
    calc
      _ = (r*S*K)*S⁻¹ := hEq
      _ ≤ (4*B)*S⁻¹ := mul_le_mul_of_nonneg_right hScaled (inv_nonneg.mpr hS.le)
      _ ≤ (4*B)*(4*(1+q⁻¹)) := mul_le_mul_of_nonneg_left hInv (by dsimp only [B];positivity)
      _ = _ := by ring
  convert hBound using 1
  dsimp only [K,B]
  ring

theorem dysonMorse_far_phase_cross_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹)
    (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    {p d z : ℂ} (hr : 0 < r) (hz : 0 < z.im)
    (hSmall : (‖p‖+r)*‖d‖ ≤ v₁/1600)
    (k₂ : ℕ) (hq : 0 < q)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hCritical₂ : ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖=q) :
    r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-conj z‖^2 ≤ 4*(1+q⁻¹) := by
  let S := dysonBandPhaseInverseRadius q
  have hS : 0 < S := dysonBandPhaseInverseRadius_pos hq
  have hSQuarter : S ≤ 1/4 := min_le_right _ _
  have hSHalf : S ≤ q/2 := min_le_left _ _
  have hMargin : S+|(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2 := by linarith only [hSQuarter,hBand₂]
  have hCritical : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖ := by
    rw [hCritical₂]
    linarith only [hSHalf,hq]
  have hPair := dysonMorse_inverse_phase_cross_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ hG hSrc hTarget
    hr hz hSmall k₂ hS hMargin hCritical
  let K := ‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖G.symm (p*d)-conj z‖^2
  have hScaled : r*S*K ≤ 1 := by convert hPair using 1;ring
  have hBound : r*K ≤ 4*(1+q⁻¹) := by
    calc
      _ = (r*S*K)*S⁻¹ := by field_simp [hS.ne']
      _ ≤ 1*S⁻¹ := mul_le_mul_of_nonneg_right hScaled (inv_nonneg.mpr hS.le)
      _ ≤ 4*(1+q⁻¹) := by simpa only [one_mul] using inv_dysonBandPhaseInverseRadius_le hq
  convert hBound using 1
  dsimp only [K]
  ring

end
end AggarwalHuang
