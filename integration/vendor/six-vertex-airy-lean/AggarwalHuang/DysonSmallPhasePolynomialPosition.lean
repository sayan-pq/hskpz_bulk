import AggarwalHuang.DysonBandSmallPhaseMorseFiber
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds

/-! # Genuine small signed phase points have uniform source-controlled positions -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_band_small_phase_point_commonCap_bounds {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v E P σ q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hGraph : dysonGraphEdge t x u v=E)
    (k : ℕ) (hBand : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hE : |E| ≤ P) (hσ : σ=1 ∨ σ= -1) (hq : 0 ≤ q) (hSmall : q ≤ 100*(P^2)⁻¹)
    {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t E x w=finiteDysonPhase t E x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) :
    ‖w‖ ≤ 3*P ∧ (8*P)⁻¹ ≤ w.im := by
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by rw [hGraph];exact hBand.le
  have hBudget := morse_core_phase_budget hP
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand')
  have hNorm : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCore : 0 < ‖dysonSaddleHessian x u v‖*(v/12800)^2/2 := by positivity
  have hScale : ‖dysonSaddleHessian x u v‖*(v/1600)^2/2=
      64*(‖dysonSaddleHessian x u v‖*(v/12800)^2/2) := by ring
  have hSmall' : q < ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 := by
    rw [hScale]
    linarith only [hSmall,hBudget,hCore]
  have hAt := dyson_band_small_phase_point_mem_morse_source x ht hv hMass k
    (by rw [hGraph];exact hBand) hσ hG hSrc hTarget hq hSmall' hw
    (by simpa only [hGraph] using hPhase)
  rw [hSrc] at hAt
  exact dyson_band_morse_source_point_commonCap_bounds x ht hv hMass hGraph k hBand.le
    (by linarith only [hP]) hN hT hInv hE hAt

end
end AggarwalHuang
