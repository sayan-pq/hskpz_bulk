import AggarwalHuang.DysonMorseInversePhasePair
import AggarwalHuang.DysonMorseSmallPhaseScale
import AggarwalHuang.DysonMixedSteepPhaseGapStrong

/-!
# Source-controlled local Morse and exterior phase pairs

The fixed local disk is omitted by every opposite steep point beyond
one hundred phase cutoffs. Both phase separations and chart containment
are derived from the actual source and saddle data.
-/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

theorem dysonMorse_near_far_pair_bound {m : ℕ}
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
    (hq₁ : 0 ≤ q₁) (hFar : 100*(P^2)⁻¹ ≤ q₂) (hσ : |σ|=1) (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((σ*q₁:ℝ):ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-((σ*q₂:ℝ):ℂ)) :
    r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
          ‖G.symm (p*d)-z‖^2 ≤
      16*(1+q₂⁻¹)*(1+(Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖))^2) := by
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ)≤100000).trans hP
  have hε : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (zero_lt_one.trans_le hP1))
  have hq₂ : 0 < q₂ := lt_of_lt_of_le (by positivity : 0 < 100*(P^2)⁻¹) hFar
  have hCut : (P^2)⁻¹ ≤ q₁+q₂ := by linarith only [hq₁,hFar,hε]
  have hC₁ := dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl
  have hC₂ := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl
  have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+((σ*q₁:ℝ):ℂ) := by
    rwa [hC₁]
  have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-((σ*q₂:ℝ):ℂ) := by
    rwa [hC₂]
  obtain ⟨hGap₁,hGap₂⟩ := dyson_mixed_steep_commonCap_sum_phase_gap x ht hv₁ hv₂ hMass₁ hMass₂
    rfl rfl hP1 hN hT hInv hA hAP hX ha hb hShift hq₁ hq₂.le hCut hσ hW' hZ'
  have hSmall : (‖p‖+r)*‖d‖ ≤ v₁/1600 :=
    dysonMorse_small_phase_disk_containment x ht hv₁ k₁ hP hr.le hdLower hdUpper hp hBand₁ hScale
  have hd : d ≠ 0 := by
    intro he
    rw [he,norm_zero] at hdLower
    norm_num at hdLower
  have hLocalGap : 50*(P^2)⁻¹ ≤
      ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z-
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm (p*d))‖ := by
    rw [norm_sub_rev]
    linarith only [hGap₁,hFar,hq₁]
  have hZBand : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4 := by
    rw [hZ]
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hBand₂
  have hZCritical : ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖=q₂ := by
    rw [hZ,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσ,
      abs_of_pos hq₂,one_mul]
  have hOpposite : q₂/2 ≤
      ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G.symm (p*d))‖ := by
    rw [norm_sub_rev]
    linarith only [hGap₂,hq₁]
  exact dysonMorse_far_phase_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ hG hSrc hTarget
    hr hd hz hSmall hp hScale hLocalGap k₂ hq₂ hZBand hZCritical hOpposite

end
end AggarwalHuang
