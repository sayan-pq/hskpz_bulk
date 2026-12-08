import AggarwalHuang.DysonMorseInversePhasePair
import AggarwalHuang.DysonMorseSmallPhaseScale
import AggarwalHuang.DysonSeparatedAscentPhaseGap

/-! # A smaller Morse disk bounds a same-ascent core--tail pole pair -/
namespace AggarwalHuang
open Complex Set Metric
open scoped ComplexConjugate
noncomputable section

theorem dysonMorse_small_ascent_far_pair_bound {m : ℕ}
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
    (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ)) :
    r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-z‖^2 ≤
      1024*(1+q₂⁻¹)*(1+(Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖))^2) := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hq₂ : 0 < q₂ := hε.1.trans_le hFar
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(q₁:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)+(q₂:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  obtain ⟨hGap₁,hGap₂⟩ := dyson_mixed_ascent_phase_gap_of_small_core_and_tail x ht hv₁ hv₂ hMass₁ hMass₂
    rfl rfl hP hN hT hInv hA hAP hX ha hb hShift hq₁ hCore hFar hW' hZ'
  have hFullSmall := dysonMorse_small_phase_disk_containment x ht hv₁ k₁
    (by linarith only [hP] : 100000 ≤ P) hr.le hdLower hdUpper
    (by linarith only [hp,hr] : ‖p‖ ≤ 10*r) hBand₁ hScale
  have hSmall : (‖p‖+r/64)*‖d‖ ≤ v₁/1600 := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hr] : ‖p‖+r/64 ≤ ‖p‖+r) (norm_nonneg d)
    exact h.trans hFullSmall
  have hd : d ≠ 0 := by
    intro he
    rw [he,norm_zero] at hdLower
    norm_num at hdLower
  have hScale' : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*(r/64)^2=(P^2)⁻¹/4096 := by
    nlinarith only [hScale]
  have hLocal : 50*((P^2)⁻¹/4096) ≤
      ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z-
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))‖ := by
    linarith only [hGap₁,hFar,hε.1]
  have hBandZ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4 := by
    rw [hZ]
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hBand₂
  have hCritical : ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖=q₂ := by
    rw [hZ,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq₂]
  have hPair := dysonMorse_far_phase_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ hG hSrc hTarget
    (by positivity : 0 < r/64) hd hz hSmall (by linarith only [hp,hr] : ‖p‖ ≤ 10*(r/64))
    hScale' hLocal k₂ hq₂ hBandZ hCritical hGap₂
  have hMul := mul_le_mul_of_nonneg_left hPair (by norm_num : (0:ℝ) ≤ 64)
  convert hMul using 1 <;> ring

end
end AggarwalHuang
