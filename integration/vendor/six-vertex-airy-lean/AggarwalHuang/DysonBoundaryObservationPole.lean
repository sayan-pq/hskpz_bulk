import AggarwalHuang.DysonBoundaryObservationGaussian
import AggarwalHuang.StieltjesBoundaryLipschitz

/-!
# Pole separation in the actual observation coordinate

The boundary characteristic is two-Lipschitz.  Its inverse therefore
separates the real parts of the ascent contour by half the observation
distance, giving a direct pole estimate against every vertical point.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem abs_boundaryObservation_sub_le_two_re_subordination_sub
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (r s : ℝ) :
    |r-s| ≤ 2*|(stieltjesSubordination μ hμ hτ (r:ℂ)).re-
      (stieltjesSubordination μ hμ hτ (s:ℂ)).re| := by
  let E (y : ℝ) := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
  have hY (y : ℝ) : stieltjesBoundaryCoordinate μ τ (E y)=y := by
    dsimp only [E]
    rw [stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).apply_symm_apply y
  have hRe (y : ℝ) : (stieltjesSubordination μ hμ hτ (y:ℂ)).re=E y := by
    simp only [stieltjesSubordination,Complex.ofReal_im,lt_self_iff_false,if_false,
      stieltjesBoundaryPoint,stieltjesSpectralPoint_re,E]
  have h := (lipschitz_stieltjesBoundaryCoordinate μ hμ hτ).dist_le_mul (E r) (E s)
  rw [hY r,hY s,Real.dist_eq,Real.dist_eq] at h
  simpa only [hRe,NNReal.coe_ofNat] using h

theorem norm_boundaryObservation_pole_inv_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (q y : ℝ) (hy : y ≠ dysonGraphEdge t x u v) :
    let E := dysonGraphEdge t x u v
    let Z := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (y:ℂ)
    ‖(stieltjesSpectralPoint u q-Z)⁻¹‖ ≤ 2/|y-E| := by
  intro E Z
  have hHalf := abs_boundaryObservation_sub_le_two_re_subordination_sub
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) y E
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass,stieltjesSpectralPoint_re] at hHalf
  have hReal : |Z.re-u| ≤ ‖stieltjesSpectralPoint u q-Z‖ := by
    have h := Complex.abs_re_le_norm (stieltjesSpectralPoint u q-Z)
    rw [Complex.sub_re,stieltjesSpectralPoint_re,abs_sub_comm] at h
    exact h
  have hLower : |y-E|/2 ≤ ‖stieltjesSpectralPoint u q-Z‖ := by linarith only [hHalf,hReal]
  have hDistance : 0 < |y-E|/2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) (by norm_num)
  rw [norm_inv]
  have hInv := inv_anti₀ hDistance hLower
  simpa only [inv_div,inv_inv] using hInv

end
end AggarwalHuang
