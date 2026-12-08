import AggarwalHuang.DysonMorseLeftTubeConnector
import AggarwalHuang.DysonResidueCutoffBudgets
import AggarwalHuang.DysonAscentGraphCrossingSign

/-! # The negative intrinsic residue endpoint in its oriented Morse chart -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_intrinsic_left_radial_endpoint_morse_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {c : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (γ : VerticalGraph) (hSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraph : ∀ y,0 < y →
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
    let r := dysonResidueRadialCutoff x u v P
    0 < r ∧ 2*r ≤ v/1600 ∧ S (-r)=G.symm ((-r:ℝ)*c) ∧
      (S (-r)).re < (γ.path (S (-r)).im).re ∧
      ‖(-r:ℂ)*c‖ ≤ 2*r ∧ (((-r:ℂ)*c)/c).re ≤ -r/8 := by
  intro r
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmall := (phase_radius_budget_of_conditioning hP hH hv hr.le hScale hCond).1
  have hArg : S (-r)=G.symm ((-r:ℝ)*c) := by
    have h := dyson_band_radial_morse_coordinate_oriented x ht hv hMass k
      (hBand.trans_lt (by norm_num)) hG hSrc hTarget hc hcRe hDirection hr.le
      (by linarith only [hSmall,hv] : r ≤ v/6400) (by positivity : 0 < (P^2)⁻¹)
      hScale.ge γ hSaddle hGraph S hS hZero hUpper hPhase hOwnCut (-r)
      (by simpa only [neg_sq] using hScale.le)
    exact h
  have hNo : (γ.path (S (-r)).im).re ≠ (S (-r)).re := by
    rw [ne_eq,dyson_radial_ascent_graph_re_collision_iff_zero x hv γ hSaddle
      (fun y hy => (hGraph y hy).2) S hZero hUpper hPhase (-r)]
    exact neg_ne_zero.mpr hr.ne'
  have hNotRight : ¬(γ.path (S (-r)).im).re < (S (-r)).re := by
    rw [hOwnCut]
    linarith only [hr]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  refine ⟨hr,by linarith only [hSmall,hv],hArg,lt_of_le_of_ne (le_of_not_gt hNotRight) hNo.symm,?_,?_⟩
  · rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hc,mul_one]
    linarith only [hr]
  · rw [mul_div_cancel_right₀ _ hc0,Complex.neg_re,Complex.ofReal_re]
    linarith only [hr]

end
end AggarwalHuang
