import AggarwalHuang.DysonRadialCoreEndpointDistance

/-! # Actual real projection growth along the source-oriented small radial core -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonDescentGraphPhaseData.radial_core_real_growth
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    ∀ p ∈ Icc (-r) r,∀ q ∈ Icc (-r) r,p ≤ q →
      (q-p)/4 ≤ (S q).re-(S p).re := by
  intro r
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hBand' := hBand.trans_lt (by norm_num : (1/4:ℝ)<1/2)
  have hSmall := phase_radius_budget_of_conditioning hP hκ hv hr.le hScale
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le)
  have hPhaseSmall (p : ℝ) (hp : p ∈ Icc (-r) r) :
      ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    have hSq := pow_le_pow_left₀ (abs_nonneg p) (abs_le.mpr hp) 2
    rw [sq_abs] at hSq
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ.le) (by norm_num)
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  change G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400) at hSrc
  obtain ⟨_,d,-,hd,-,hAsc,-,-,hdRe⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have hNear := dyson_band_radial_morse_coordinate_oriented x ht hv hMass k hBand' hG hSrc hTarget
    hd hdRe hAsc hr.le (by linarith only [hSmall.1,hv]) (by positivity : 0 < (P^2)⁻¹)
    hScale.ge D.graph D.at_saddle D.phase S hS hZero hUpper hPhase hOwnCut
  have hGrowth (p q : ℝ) (hp : p ∈ Icc (-r) r) (hq : q ∈ Icc (-r) r) (hpq : p ≤ q) :
      (q-p)/4 ≤ (S q).re-(S p).re := by
    have h := dysonMorse_inverse_ray_projected_growth x ht hv hMass hG hSrc hTarget d hd
      Complex.reCLM Complex.abs_re_le_norm hdRe
      (show |p| ≤ v/1600 from (abs_le.mpr hp).trans (by linarith only [hSmall.1,hv]))
      (show |q| ≤ v/1600 from (abs_le.mpr hq).trans (by linarith only [hSmall.1,hv])) hpq
    rw [hNear p (hPhaseSmall p hp),hNear q (hPhaseSmall q hq)]
    exact h
  intro p hp q hq hpq
  exact hGrowth p q hp hq hpq

theorem DysonDescentGraphPhaseData.radial_core_strictMono_real
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    StrictMonoOn (fun p => (S p).re) (Icc (-r) r) := by
  intro r p hp q hq hpq
  have h := D.radial_core_real_growth k hBand hP S hS hZero hUpper hPhase hOwnCut p hp q hq hpq.le
  linarith only [h,hpq]

end
end AggarwalHuang
