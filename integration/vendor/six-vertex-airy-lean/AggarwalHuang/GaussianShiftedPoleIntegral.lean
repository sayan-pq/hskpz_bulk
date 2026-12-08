import AggarwalHuang.GaussianTransversePoleIntegral

/-!
# Uniform Gaussian integrability of a translated complex simple pole
-/

namespace AggarwalHuang

open Set Complex MeasureTheory Real

noncomputable section

def truncatedComplexPole (R : ℝ) (c z : ℂ) : ℝ :=
  if ‖z-c‖<R then ‖z-c‖⁻¹ else 0

theorem integral_truncatedComplexPole_zero {R : ℝ} (hR : 0<R) :
    (∫ z : ℂ, truncatedComplexPole R 0 z)=2*Real.pi*R := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have hPolar : (∫ p in polarCoord.target, p.1 • truncatedComplexPole R 0 (Complex.polarCoord.symm p)) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ((Iio R).indicator (fun _ : ℝ => (1:ℝ)) p.1)*(1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0<p.1 := hp.1
    simp only [truncatedComplexPole,sub_zero,Complex.norm_polarCoord_symm,abs_of_pos hr,smul_eq_mul,mul_one]
    by_cases hpr : p.1<R
    · rw [if_pos hpr,indicator_of_mem (show p.1∈Iio R from hpr),mul_inv_cancel₀ hr.ne']
    · rw [if_neg hpr,indicator_of_notMem (show p.1∉Iio R from hpr),mul_zero]
  rw [hPolar,Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul ((Iio R).indicator (fun _ : ℝ => (1:ℝ))) (fun _ : ℝ => (1:ℝ))]
  have hRInt : (∫ r in Ioi (0:ℝ), (Iio R).indicator (fun _ : ℝ => (1:ℝ)) r)=R := by
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    have hInter : Iio R∩Ioi (0:ℝ)=Ioo 0 R := by ext r; simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_Ioo,and_comm]
    rw [hInter]
    simp only [integral_const,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
    rw [Real.volume_real_Ioo_of_le hR.le,sub_zero]
  rw [hRInt]
  simp only [integral_const,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
  rw [Real.volume_real_Ioo_of_le (by linarith only [Real.pi_nonneg])]
  ring

theorem integral_truncatedComplexPole {R : ℝ} (hR : 0<R) (c : ℂ) :
    (∫ z : ℂ, truncatedComplexPole R c z)=2*Real.pi*R := by
  have hEq (z : ℂ) : truncatedComplexPole R c z=truncatedComplexPole R 0 (z-c) := by
    simp only [truncatedComplexPole,sub_zero]
  simp_rw [hEq]
  rw [integral_sub_right_eq_self,integral_truncatedComplexPole_zero hR]

theorem integrable_truncatedComplexPole {R : ℝ} (hR : 0<R) (c : ℂ) :
    Integrable (truncatedComplexPole R c) volume := by
  by_contra hNot
  have h := integral_truncatedComplexPole hR c
  rw [integral_undef hNot] at h
  have hPos : 0<2*Real.pi*R := by positivity
  linarith only [h,hPos]

theorem integral_complex_gaussian_sq {a : ℝ} (ha : 0<a) :
    (∫ z : ℂ, Real.exp (-a*‖z‖^2))=Real.pi/a := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.measurableEquivRealProd_symm_apply]
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hExp (p : ℝ×ℝ) : Real.exp (-a*(p.1*p.1+p.2*p.2))=
      Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hExp]
  rw [integral_prod_mul (fun r : ℝ => Real.exp (-a*r^2)) (fun q : ℝ => Real.exp (-a*q^2)),
    integral_gaussian,← pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]

theorem integrable_complex_gaussian_sq {a : ℝ} (ha : 0<a) :
    Integrable (fun z : ℂ => Real.exp (-a*‖z‖^2)) volume := by
  by_contra hNot
  have h := integral_complex_gaussian_sq ha
  rw [integral_undef hNot] at h
  exact (div_pos Real.pi_pos ha).ne h

def gaussianShiftedComplexPole (a : ℝ) (c z : ℂ) : ℝ :=
  Real.exp (-a*‖z‖^2)/‖z-c‖

/-- The absolute Gaussian simple-pole integral is uniformly bounded in
the pole location at the inverse-square-root Gaussian scale. -/
theorem integrable_gaussianShiftedComplexPole_and_integral_le {a : ℝ}
    (ha : 0<a) (c : ℂ) :
    Integrable (gaussianShiftedComplexPole a c) volume ∧
      (∫ z : ℂ, gaussianShiftedComplexPole a c z)≤3*Real.pi/Real.sqrt a := by
  let R := (Real.sqrt a)⁻¹
  have hS : 0<Real.sqrt a := Real.sqrt_pos.mpr ha
  have hR : 0<R := inv_pos.mpr hS
  let G (z : ℂ) := Real.exp (-a*‖z‖^2)
  let B (z : ℂ) := truncatedComplexPole R c z+R⁻¹*G z
  have hGI : Integrable G volume := integrable_complex_gaussian_sq ha
  have hBI : Integrable B volume := (integrable_truncatedComplexPole hR c).add (hGI.const_mul R⁻¹)
  have hPoint (z : ℂ) : ‖gaussianShiftedComplexPole a c z‖≤B z := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold gaussianShiftedComplexPole; positivity)]
    have hGP : 0≤G z := Real.exp_nonneg _
    have hG1 : G z≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
    by_cases hz : ‖z-c‖<R
    · rw [show B z=‖z-c‖⁻¹+R⁻¹*G z from by simp only [B,truncatedComplexPole,if_pos hz]]
      exact (div_le_div_of_nonneg_right hG1 (norm_nonneg _)).trans
        (by rw [one_div]; exact le_add_of_nonneg_right (by positivity))
    · rw [show B z=R⁻¹*G z from by simp only [B,truncatedComplexPole,if_neg hz,zero_add]]
      have hDist : R≤‖z-c‖ := le_of_not_gt hz
      exact (div_le_div_of_nonneg_left hGP hR hDist).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hFI : Integrable (gaussianShiftedComplexPole a c) volume :=
    hBI.mono' (by apply Measurable.aestronglyMeasurable; unfold gaussianShiftedComplexPole; fun_prop)
      (ae_of_all _ hPoint)
  refine ⟨hFI,(integral_mono_ae hFI hBI (ae_of_all _ fun z => (le_abs_self _).trans (hPoint z))).trans_eq ?_⟩
  unfold B
  rw [integral_add (integrable_truncatedComplexPole hR c) (hGI.const_mul R⁻¹),
    integral_const_mul,integral_truncatedComplexPole hR c,integral_complex_gaussian_sq ha]
  dsimp only [R]
  rw [inv_inv]
  have hSq : (Real.sqrt a)^2=a := Real.sq_sqrt ha.le
  field_simp [ha.ne',hS.ne']
  nlinarith only [hSq]

end
end AggarwalHuang
