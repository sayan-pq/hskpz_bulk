import AggarwalHuang.DysonRadialCoreEndpointLogBound

/-! # Actual count-weighted core endpoint logarithms are integrable in every reflection -/
namespace AggarwalHuang
open Complex Set MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonDescentGraphPhaseData.radial_core_count_endpoint_log_mass_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hc : u+4*dysonResidueRadialCutoff x u v P<c) :
    let r := dysonResidueRadialCutoff x u v P
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    let B := 160000*(|Real.log (2*r)|+1+Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3+Real.pi)
    ∀ left e f : Bool,
      let p₀ := if left then -r else r
      let J := fun p => dysonConjugateIf e (deriv S p)*Q (dysonConjugateIf e (S p))*
        Complex.log (dysonConjugateIf e (S p)-dysonConjugateIf f (S p₀))
      IntervalIntegrable J volume (-r) r ∧ (∫ p in (-r)..r,‖J p‖) ≤ B ∧
        ‖∫ p in (-r)..r,J p‖ ≤ B := by
  intro r Q B left e f p₀ J
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hOrder : -r ≤ r := by linarith only [hr]
  let L := fun p : ℝ => |Real.log (|p-p₀|)|
  let K := Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3+Real.pi
  let M := 80000/r
  have hLI : IntervalIntegrable L volume (-r) r := intervalIntegrable_abs_log_core_endpoint left
  have hLBound : (∫ p in (-r)..r,L p) ≤ 2*r*(|Real.log (2*r)|+1) := integral_abs_log_core_endpoint_le hr left
  have hQM : Measurable Q := measurable_const.mul (measurable_dysonVerticalCountKernel x t _ c)
  have hPathM : Measurable (fun p => dysonConjugateIf e (S p)) :=
    (continuous_dysonConjugateIf e).measurable.comp hDiff.continuous.measurable
  have hVelM : Measurable (fun p => dysonConjugateIf e (deriv S p)) :=
    (continuous_dysonConjugateIf e).measurable.comp hDeriv.measurable
  have hJM : Measurable J := (hVelM.mul (hQM.comp hPathM)).mul
    (Complex.measurable_log.comp (hPathM.sub measurable_const))
  have hQConj (z : ℂ) : ‖Q (conj z)‖=‖Q z‖ := by
    dsimp only [Q]
    rw [dysonVerticalCountKernel_conj]
    simp only [norm_mul,norm_I,one_mul,Complex.norm_conj]
  have hPoint (p : ℝ) (hp : p ∈ Ioo (-r) r) : ‖J p‖ ≤ M*(L p+K) := by
    have hpC : p ∈ Icc (-r) r := ⟨hp.1.le,hp.2.le⟩
    have hDist := (D.radial_core_vertical_count_point_bound (c := (S p).re+1) k hBand hP S hUpper hPhase
      (abs_le.mpr hpC) (lt_add_one _)).1
    have hRe := Complex.re_le_norm (S p-stieltjesSpectralPoint u v)
    simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    have hcp : (S p).re<c := by linarith only [hRe,hDist,hc,hr]
    have hCount := (D.radial_core_vertical_count_point_bound k hBand hP S hUpper hPhase (abs_le.mpr hpC) hcp).2
    have hQ : ‖Q (dysonConjugateIf e (S p))‖ ≤ 40000/r := by
      have hBase : ‖Q (S p)‖ ≤ 40000/r := by
        dsimp only [Q]
        rw [norm_mul,norm_I,one_mul]
        exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hCount)
      cases e
      · exact hBase
      · change ‖Q (conj (S p))‖ ≤ 40000/r
        rw [hQConj]
        exact hBase
    have hSq := pow_le_pow_left₀ (abs_nonneg p) (abs_le.mpr hpC) 2
    rw [sq_abs] at hSq
    have hSmall : ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
      rw [←hScale]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _)) (by norm_num)
    have hVel := norm_deriv_dyson_small_radial_ascent_le_two x ht hv hMass k hBand hP S hDiff hDeriv hUpper hPhase hSmall
    have hVel' : ‖dysonConjugateIf e (deriv S p)‖ ≤ 2 := by cases e <;> simpa [dysonConjugateIf] using hVel
    have hLog := D.radial_core_endpoint_complex_log_bound k hBand hP S hDiff.continuous hZero hUpper hPhase hOwnCut p hp left e f
    change ‖Complex.log (dysonConjugateIf e (S p)-dysonConjugateIf f (S p₀))‖ ≤
      L p+Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3+Real.pi at hLog
    have hLog' : ‖Complex.log (dysonConjugateIf e (S p)-dysonConjugateIf f (S p₀))‖ ≤ L p+K := by
      convert hLog using 1
      dsimp only [K]
      ring
    dsimp only [J]
    rw [norm_mul,norm_mul]
    have hMul := mul_le_mul (mul_le_mul hVel' hQ (norm_nonneg _) (by norm_num : (0:ℝ)≤2)) hLog'
      (norm_nonneg _) (by positivity : 0 ≤ 2*(40000/r))
    convert hMul using 1
    dsimp only [M]
    ring
  have hDom : IntervalIntegrable (fun p => M*(L p+K)) volume (-r) r :=
    (hLI.add intervalIntegrable_const).const_mul M
  have hJI : IntervalIntegrable J volume (-r) r := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hOrder enorm_ne_top).mpr
    have hDI := (intervalIntegrable_iff_integrableOn_Icc_of_le hOrder enorm_ne_top).mp hDom
    apply hDI.mono' hJM.aestronglyMeasurable.restrict
    have hInside : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc (-r) r),p ∈ Ioo (-r) r := by
      rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hInside] with p hp
    exact hPoint p hp
  have hMass : (∫ p in (-r)..r,‖J p‖) ≤ B := by
    calc
      _ ≤ ∫ p in (-r)..r,M*(L p+K) := intervalIntegral.integral_mono_on_of_le_Ioo hOrder hJI.norm hDom hPoint
      _ = M*((∫ p in (-r)..r,L p)+2*r*K) := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hLI intervalIntegrable_const,
          intervalIntegral.integral_const,smul_eq_mul]
        ring
      _ ≤ M*(2*r*(|Real.log (2*r)|+1)+2*r*K) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hLBound _) (by dsimp only [M];positivity)
      _ = B := by dsimp only [M,K,B];field_simp [hr.ne'];ring
  exact ⟨hJI,hMass,(intervalIntegral.norm_integral_le_integral_norm hOrder).trans hMass⟩

end
end AggarwalHuang
