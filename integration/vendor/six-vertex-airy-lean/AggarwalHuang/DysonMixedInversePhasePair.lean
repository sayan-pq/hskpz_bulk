import AggarwalHuang.DysonBandInversePhaseDerivative
import AggarwalHuang.DysonSteepInversePhasePair

/-!
# Genuine inverse-gradient pole pairs for two different observations

Each factor uses the phase of its own actual saddle. The explicit band
margins and phase separations suffice to construct both inverse disks.
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem dyson_mixed_inverse_phase_gradient_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ R S : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hR : 0 < R) (hS : 0 < S)
    (hMargin₁ : R+|(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hMargin₂ : S+|(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2)
    (hCritical₁ : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)‖)
    (hCritical₂ : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖)
    (hOpposite₁ : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z‖)
    (hOpposite₂ : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w‖) :
    R*S*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) w)⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-z‖^2 ≤
        4*(1+(Real.log (‖w-conj z‖/‖w-z‖))^2) := by
  have hA := dyson_inverse_phase_derivative_punctured_bound_of_band_margin x ht hv₁ hMass₁ k₁
    hw hz hR hMargin₁ hCritical₁ hOpposite₁
  have hB := dyson_inverse_phase_derivative_punctured_bound_of_band_margin x ht hv₂ hMass₂ k₂
    hz hw hS hMargin₂ hCritical₂ hOpposite₂
  rw [norm_sub_rev z w,norm_sub_conj_comm w z] at hB
  have hNe : w ≠ z := by
    intro he
    have hGap := hOpposite₁
    rw [he,sub_self,norm_zero] at hGap
    exact (not_le_of_gt hR) hGap
  exact puncturedUpperHalfPlane_pair_bound hw hz hNe hR hS hA hB

end
end AggarwalHuang
