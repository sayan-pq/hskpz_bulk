import AggarwalHuang.ExtendedHermiteKernel
import SixVertexJams.HeatConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Mehler semigroup and its Hermite eigenfunctions

Relative to the standard Gaussian, the scalar transition has the
symmetric Mehler density. Its convolution follows from scalar heat
convolution with the appropriate variance and Jacobian.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory SixVertexJams.Dyson
open scoped ENNReal NNReal

noncomputable section

private theorem heatDensity_one_pos (x : ℝ) : 0 < heatDensity 1 x := by
  unfold heatDensity
  positivity

private theorem mehler_cancel_ref (ρ x y : ℝ) :
    heatDensity 1 y * mehlerKernel ρ x y = heatDensity (1-ρ^2) (y-ρ*x) := by
  rw [mehlerKernel,mul_comm,div_mul_cancel₀ _ (heatDensity_one_pos y).ne']

theorem mehlerKernel_symmetric {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    mehlerKernel ρ x y = mehlerKernel ρ y x := by
  rw [mehlerKernel_explicit hρ,mehlerKernel_explicit hρ]
  congr 2
  ring

private theorem integrable_mul_gaussian_to_volume {v : ℝ≥0} (hv : v ≠ 0)
    (m : ℝ) (f : ℝ → ℝ) :
    Integrable f (gaussianReal m v) ↔
      Integrable (fun z => gaussianPDFReal m v z * f z) volume := by
  rw [gaussianReal_of_var_ne_zero _ hv,integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [gaussianPDF_def,ENNReal.toReal_ofReal,gaussianPDFReal_nonneg,smul_eq_mul]

private theorem gaussAffine_eq {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    (gaussianReal 0 1).map (fun z => ρ*x + Real.sqrt (1-ρ^2)*z) =
      gaussianReal (ρ*x) (1-ρ^2).toNNReal := by
  have hV : 0 ≤ 1-ρ^2 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)).le
  change (gaussianReal 0 1).map
    ((fun z => ρ*x+z) ∘ (fun z => Real.sqrt (1-ρ^2)*z)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero,mul_one,zero_add]
  congr 1
  apply NNReal.eq
  exact (Real.sq_sqrt hV).trans (Real.coe_toNNReal _ hV).symm

private theorem mehlerKernel_mul_density (ρ x : ℝ) (f : ℝ → ℝ) :
    (fun z => gaussianPDFReal 0 1 z * (mehlerKernel ρ x z * f z)) =
      fun z => heatDensity (1-ρ^2) (z-ρ*x) * f z := by
  funext z
  have hPDF : heatDensity 1 z = gaussianPDFReal 0 1 z := by
    simpa only [Real.toNNReal_one] using heatDensity_eq_gaussianPDFReal (by norm_num : 0 ≤ (1:ℝ)) z
  rw [← mul_assoc,← hPDF,mehler_cancel_ref]

theorem integrable_mehlerKernel_mul_hermite {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) (n : ℕ) :
    Integrable (fun z => mehlerKernel ρ x z * gaussianHermite n z) (gaussianReal 0 1) := by
  let v := 1-ρ^2
  have hv : 0 < v := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  have hI : Integrable (gaussianHermite n) (gaussianReal (ρ*x) v.toNNReal) := by
    rw [← gaussAffine_eq hρ x]
    apply (integrable_map_measure (by
      unfold gaussianHermite
      fun_prop : AEStronglyMeasurable (gaussianHermite n) _) (by fun_prop : AEMeasurable _ _)).mpr
    simp only [Function.comp_def,gaussianHermite]
    exact (integrable_eval_affine_gaussian _ _ _).div_const _
  rw [integrable_mul_gaussian_to_volume one_ne_zero,mehlerKernel_mul_density]
  rw [integrable_mul_gaussian_to_volume (Real.toNNReal_pos.mpr hv).ne'] at hI
  simp_rw [← shiftedHeatDensity_eq_pdf hv.le] at hI
  exact hI

theorem integral_mehlerKernel_mul_hermite {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) (n : ℕ) :
    (∫ z, mehlerKernel ρ x z * gaussianHermite n z ∂gaussianReal 0 1) =
      ρ^n * gaussianHermite n x := by
  let v := 1-ρ^2
  have hv : 0 < v := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [mehlerKernel_mul_density]
  change (∫ z, heatDensity v (z-ρ*x)*gaussianHermite n z) = _
  simp_rw [shiftedHeatDensity_eq_pdf hv.le]
  have hPDF := integral_gaussianReal_eq_integral_smul (μ := ρ*x) (f := gaussianHermite n)
    (Real.toNNReal_pos.mpr hv).ne'
  simp only [smul_eq_mul] at hPDF
  rw [← hPDF,← gaussAffine_eq hρ x]
  rw [integral_map (by fun_prop : AEMeasurable _ _) (by unfold gaussianHermite; fun_prop)]
  exact integral_gaussianHermite_ou n x ρ _ (Real.sq_sqrt hv.le)

private theorem heatDensity_scale_positive {a v : ℝ} (ha : 0 < a) (z : ℝ) :
    heatDensity (a^2*v) (a*z) = a⁻¹*heatDensity v z := by
  unfold heatDensity
  rw [show 2*Real.pi*(a^2*v) = a^2*(2*Real.pi*v) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,mul_inv,mul_assoc,mul_pow]
  congr 2
  field_simp [ha.ne']

private theorem scalar_mehler_convolution (r q x y : ℝ) (hr : |r| < 1) (hq : |q| < 1)
    (hq0 : 0 < q) :
    let F := fun z => heatDensity (1-r^2) (z-r*x) * heatDensity (1-q^2) (y-q*z)
    Integrable F volume ∧ (∫ z, F z) = heatDensity (1-(r*q)^2) (y-(r*q)*x) := by
  dsimp only
  let R := q^2*(1-r^2)
  let Q := 1-q^2
  have hR : 0 < R := mul_pos (sq_pos_of_pos hq0) (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hr))
  have hQ : 0 < Q := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hq)
  let g := fun z => heatDensity R (z-(r*q)*x) * heatDensity Q (y-z)
  have hg : Integrable g volume := integrable_heatDensity_mul _ _ _ _ hR hQ
  have he (z : ℝ) : heatDensity (1-r^2) (z-r*x) * heatDensity (1-q^2) (y-q*z) =
      q*g (q*z) := by
    dsimp only [g,R,Q]
    rw [show q*z-(r*q)*x = q*(z-r*x) by ring,
      heatDensity_scale_positive hq0]
    field_simp [hq0.ne']
  simp_rw [he]
  refine ⟨((integrable_comp_mul_left_iff g hq0.ne').mpr hg).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left g q,abs_inv,abs_of_pos hq0,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hq0.ne',one_mul]
  change (∫ z, heatDensity R (z-(r*q)*x)*heatDensity Q (y-z)) = _
  rw [integral_heatDensity_mul _ _ _ _ hR hQ,show R+Q = 1-(r*q)^2 by dsimp [R,Q]; ring]

theorem integrable_mehlerKernel_mul_mehlerKernel {r q : ℝ} (hr : |r| < 1) (hq : |q| < 1)
    (hq0 : 0 < q) (x y : ℝ) :
    Integrable (fun z => mehlerKernel r x z * mehlerKernel q z y) (gaussianReal 0 1) := by
  rw [integrable_mul_gaussian_to_volume one_ne_zero,mehlerKernel_mul_density]
  simp only [mehlerKernel,← mul_div_assoc]
  exact (scalar_mehler_convolution r q x y hr hq hq0).1.div_const _

theorem integral_mehlerKernel_mul_mehlerKernel {r q : ℝ} (hr : |r| < 1) (hq : |q| < 1)
    (hq0 : 0 < q) (x y : ℝ) :
    (∫ z, mehlerKernel r x z * mehlerKernel q z y ∂gaussianReal 0 1) =
      mehlerKernel (r*q) x y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [mehlerKernel_mul_density]
  simp only [mehlerKernel,← mul_div_assoc,integral_div,
    (scalar_mehler_convolution r q x y hr hq hq0).2]

end

end AggarwalHuang
