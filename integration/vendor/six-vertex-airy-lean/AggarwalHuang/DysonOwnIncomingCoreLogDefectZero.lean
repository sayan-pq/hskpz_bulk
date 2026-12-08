import AggarwalHuang.DysonMorseIncomingCoreLogDefectZero
import AggarwalHuang.DysonMorseOwnLeftEndpoint
import AggarwalHuang.DysonSteepDirectionComponents

/-! # Actual source data make the own-core left defect exactly zero

The chart, direction, conditioning and oriented core formula are constructed
from the true saddle.  Only genuine finite-arm geometry and the real-phase
cutoff inequality remain as contour metadata.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_own_incoming_core_left_far_reflected_log_defect_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (γ : VerticalGraph) (hSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(γ.path (S p).im).re < (S p).re ↔ 0 < p)
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (γ.path (U.path q).im).re)
    (hUUpper : ∀ q ∈ Icc a b,0 ≤ (U.path q).im)
    (hStart : U.path b=S (-dysonResidueRadialCutoff x u v P))
    (hRemote : (U.path a).re < u-4*dysonResidueRadialCutoff x u v P)
    (hRealPhase : ∀ q ∈ Icc a b,
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+(P^2)⁻¹ ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)).re) :
    ∀ p ∈ Ioo (-dysonResidueRadialCutoff x u v P) (dysonResidueRadialCutoff x u v P),
      nativeReflectedSimplePoleLogDefect U (S p)=0 ∧
      nativeReflectedSimplePoleLogDefect U (conj (S p))=0 := by
  let r := dysonResidueRadialCutoff x u v P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))
  have hSmall := (phase_radius_budget_of_conditioning hP hκ hv hr.le hScale hCond).1
  have hrSmall : r ≤ v/6400 := by linarith only [hSmall,hv]
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  change G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400) at hSrc
  obtain ⟨_,c,-,hc,-,hDirection,-,-,hcRe⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have hNear := dyson_band_radial_morse_coordinate_oriented x ht hv hMass k
    (hBand.trans_lt (by norm_num)) hG hSrc hTarget hc hcRe hDirection hr.le hrSmall
    (by positivity : 0 < (P^2)⁻¹) hScale.ge γ hSaddle hGraph S hS hZero hUpper hPhase hOwnCut
  have hStart' : U.path b=dysonMorseRay G c (-r) := by
    rw [hStart]
    exact hNear (-r) (by simpa only [neg_sq] using hScale.le)
  have hD := dysonMorse_remote_start_left_arc_reflected_defect_zero_on_both_cores x ht hv hMass hr hrSmall
    G hG hSrc hTarget c hc hcRe hDirection γ hSaddle hab U hUUpper hLeft hStart' hRemote
    (by intro q hq;rw [hScale];exact hRealPhase q hq)
  intro p hp
  have hSq : p^2 ≤ r^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) hr.le).mpr (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)
  have hPhaseSmall : ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ.le) (by norm_num)
  rw [hNear p hPhaseSmall]
  exact hD p hp

end
end AggarwalHuang
