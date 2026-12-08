import AggarwalHuang.DysonSourceLocalVerticalCountContinuousBound
import AggarwalHuang.DysonSmallPhaseRadialVelocity
import AggarwalHuang.DysonSteepDirectionComponents
import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.DysonArcPoleDefectMeasurable
import AggarwalHuang.DysonGlobalRadialAscent

/-! # The genuine radial core has a uniformly bounded count-transform mass -/

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem measurable_dysonVerticalCountKernel {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) :
    Measurable (dysonVerticalCountKernel x t E c) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let K : ℂ × ℝ → ℂ := fun p => F (verticalLinePoint c p.2)/(verticalLinePoint c p.2-p.1)^2
  have hLine : Measurable (fun p : ℂ × ℝ => verticalLinePoint c p.2) := by
    have hC : Continuous (verticalLinePoint c) := by unfold verticalLinePoint;fun_prop
    exact hC.measurable.comp measurable_snd
  have hK : Measurable K := ((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable.comp hLine).div
    ((hLine.sub measurable_fst).pow_const 2)
  have hI : Measurable (fun z : ℂ => ∫ y,K (z,y)) := hK.stronglyMeasurable.integral_prod_right'.measurable
  exact (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable.inv.mul hI

theorem DysonDescentGraphPhaseData.radial_core_vertical_count_point_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    {p : ℝ} (hp : |p| ≤ dysonResidueRadialCutoff x u v P) (hc : (S p).re < c) :
    let r := dysonResidueRadialCutoff x u v P
    ‖S p-stieltjesSpectralPoint u v‖ ≤ 2*r ∧
      r*‖dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c (S p)‖ ≤ 40000 := by
  intro r
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hSq : p^2 ≤ r^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg p) hp 2
    simpa only [sq_abs] using h
  have hR : ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _)) (by norm_num)
  obtain ⟨hCoord,hSmall⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv hMass k hBand
    hP S hUpper hPhase hR
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  have hSrc' : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400) := hSrc
  have hs : stieltjesSpectralPoint u v ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
    Metric.mem_ball_self (by positivity)
  have hzBall : S p ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hSmall,hv]
  have hZero : dysonSaddleMorseCoordinate x t u v (stieltjesSpectralPoint u v)=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hzBall).2
  rw [hZero,sub_zero,hCoord] at hInv
  refine ⟨hInv.trans (by linarith only [hp]),?_⟩
  obtain ⟨d,_,hd,_,hDes,_,_,_,_⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  exact D.radius_mul_norm_vertical_count_le k (hBand.trans_lt (by norm_num)) hG hSrc' hTarget
    ((dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)) hDes hd hr hP hScale
    (hSrc'.symm ▸ hzBall) (by rw [hCoord];linarith only [hp,hr]) hc

theorem DysonDescentGraphPhaseData.radial_core_vertical_count_native_mass_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hc : ∀ p ∈ Icc (-(dysonResidueRadialCutoff x u v P)) (dysonResidueRadialCutoff x u v P),(S p).re<c) :
    let r := dysonResidueRadialCutoff x u v P
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    let J := fun e : Bool => fun p : ℝ =>
      if e then conj (deriv S p)*Q (conj (S p)) else deriv S p*Q (S p)
    ∀ e : Bool, IntervalIntegrable (J e) volume (-r) r ∧
      (∫ p in (-r)..r,‖J e p‖) ≤ 160000 ∧ ‖∫ p in (-r)..r,J e p‖ ≤ 160000 := by
  intro r Q J
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hOrder : -r ≤ r := by linarith only [hr]
  have hPhaseSmall (p : ℝ) (hp : p ∈ Icc (-r) r) :
      ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    have hAbs := abs_le.mpr hp
    have hSq := pow_le_pow_left₀ (abs_nonneg p) hAbs 2
    rw [sq_abs] at hSq
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _)) (by norm_num)
  have hVel (p : ℝ) (hp : p ∈ Icc (-r) r) : ‖deriv S p‖ ≤ 2 :=
    norm_deriv_dyson_small_radial_ascent_le_two x ht hv hMass k hBand hP S hDiff hDeriv hUpper hPhase (hPhaseSmall p hp)
  have hLength : (∫ p in (-r)..r,‖deriv S p‖) ≤ 4*r := by
    calc
      _ ≤ ∫ p in (-r)..r,(2:ℝ) := intervalIntegral.integral_mono_on hOrder
        (hDeriv.norm.intervalIntegrable _ _) intervalIntegrable_const hVel
      _ = 4*r := by rw [intervalIntegral.integral_const];simp only [smul_eq_mul];ring
  have hQ : Measurable Q := measurable_const.mul (measurable_dysonVerticalCountKernel x t _ c)
  have hBound (p : ℝ) (hp : p ∈ Ioo (-r) r) : ‖Q (S p)‖ ≤ 40000/r := by
    have h := (D.radial_core_vertical_count_point_bound k hBand hP S hUpper hPhase
      (abs_le.mpr ⟨hp.1.le,hp.2.le⟩) (hc p ⟨hp.1.le,hp.2.le⟩)).2
    change r*‖dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c (S p)‖ ≤ 40000 at h
    dsimp only [Q]
    rw [norm_mul,norm_I,one_mul]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h)
  let C := c1DysonContourArc S hDiff hDeriv (-r) r
  obtain ⟨hI,hMassBound⟩ := C.measurable_kernel_interior_bound_integrable_norm_le hOrder Q hQ hBound
  change IntervalIntegrable (fun p => deriv S p*Q (S p)) volume (-r) r at hI
  change (∫ p in (-r)..r,‖deriv S p*Q (S p)‖) ≤ (40000/r)*(∫ p in (-r)..r,‖deriv S p‖) at hMassBound
  have hMass : (∫ p in (-r)..r,‖J false p‖) ≤ 160000 := by
    calc
      _ ≤ (40000/r)*(4*r) := hMassBound.trans (mul_le_mul_of_nonneg_left hLength (by positivity))
      _ = 160000 := by field_simp [hr.ne'];norm_num
  have hReflect (p : ℝ) : J true p= -conj (J false p) := by
    dsimp only [J,Q]
    rw [dysonVerticalCountKernel_conj]
    simp only [Bool.false_eq_true,if_false,if_true,map_mul,Complex.conj_I]
    ring
  intro e
  cases e
  · exact ⟨hI,hMass,(intervalIntegral.norm_integral_le_integral_norm hOrder).trans hMass⟩
  · have hIT : IntervalIntegrable (J true) volume (-r) r := by
      have hIC : IntervalIntegrable (fun p => -conj (deriv S p*Q (S p))) volume (-r) r :=
        ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp hI.1).neg,
          (Complex.conjCLE.toContinuousLinearMap.integrable_comp hI.2).neg⟩
      apply hIC.congr
      intro p _
      exact (hReflect p).symm
    have hMassT : (∫ p in (-r)..r,‖J true p‖) ≤ 160000 := by
      simpa only [hReflect,norm_neg,Complex.norm_conj] using hMass
    exact ⟨hIT,hMassT,(intervalIntegral.norm_integral_le_integral_norm hOrder).trans hMassT⟩

end
end AggarwalHuang
