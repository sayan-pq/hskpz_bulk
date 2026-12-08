import AggarwalHuang.DysonTinyPhaseLeftEndpointGap
import AggarwalHuang.DysonSteepDirectionComponents

/-! # Source data determine the real direction of every small radial ascent point -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem dyson_radial_core_real_displacement {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (γ : VerticalGraph) (hγSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) :
    ∀ r : ℝ,‖dysonSaddleHessian x u v‖*r^2/2 ≤ (P^2)⁻¹ →
      (0 ≤ r → u+r/4 ≤ (S r).re) ∧ (r ≤ 0 → (S r).re ≤ u+r/4) := by
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨_,c,-,hc,-,hAsc,-,-,hcRe⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ) := by
    simpa only [one_mul] using hAsc
  let ρ := dysonResidueRadialCutoff x u v P
  obtain ⟨hρ,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  have hH : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hBand' := hBand.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hCondition := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le
  have hSmall := (phase_radius_budget_of_conditioning hP hH hv hρ.le hScale hCondition).1
  have hρMax : ρ ≤ v/6400 := by dsimp only [ρ];linarith only [hSmall,hv]
  exact dyson_band_radial_real_displacement_on_core x ht hv hMass k hBand' hG hSrc hTarget hc hcRe
    hDirection hρ.le hρMax (by positivity : 0 < (P^2)⁻¹) hScale.symm.le
    γ hγSaddle hγPhase S hS hZero hUpper hPhase hOwnCut

end
end AggarwalHuang
