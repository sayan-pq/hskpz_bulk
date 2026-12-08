import AggarwalHuang.SmallSupportDysonBulkCountIntegral
import AggarwalHuang.PositiveSaddleCircle
import AggarwalHuang.DysonCircularCountIdentity

/-!
# The actual bulk count mean differs from the free-convolution tail by a constant
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem dysonCircular_countRemainder_eq_product_of_integrable {n : ℕ}
    (x : Fin n → ℝ) (t u y : ℝ) {r : ℝ} (hr : 0<r)
    (hFI : Integrable (dysonCircleVerticalCountIntegrand t u r y x)
      (((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (dysonCircularEnclosingContour hr).integral (fun z =>
      (F z)⁻¹*∫ a : ℝ,I*(deriv F (verticalLinePoint u a)/(verticalLinePoint u a-z)))=
      ∫ p : ℝ×ℝ,dysonCircleVerticalCountIntegrand t u r y x p
        ∂((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume := by
  intro F
  let H (z : ℂ) := (F z)⁻¹*∫ a : ℝ,I*(deriv F (verticalLinePoint u a)/(verticalLinePoint u a-z))
  have hSlice (θ : ℝ) : (∫ a : ℝ,dysonCircleVerticalCountIntegrand t u r y x (θ,a))=
      (circleMap 0 r θ*I)*H (circleMap 0 r θ) := by
    have hEq (a : ℝ) : dysonCircleVerticalCountIntegrand t u r y x (θ,a)=
        ((circleMap 0 r θ*I)*(F (circleMap 0 r θ))⁻¹)*
          (I*(deriv F (verticalLinePoint u a)/(verticalLinePoint u a-circleMap 0 r θ))) := by
      unfold dysonCircleVerticalCountIntegrand
      dsimp only
      ring
    rw [integral_congr_ae (ae_of_all _ hEq),integral_const_mul]
    unfold H
    ring
  have hI : IntegrableOn (fun θ : ℝ => (circleMap 0 r θ*I)*H (circleMap 0 r θ))
      (Ioc (-Real.pi) Real.pi) := hFI.integral_prod_left.congr (ae_of_all _ hSlice)
  have hInterval := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)).2 hI
  change (dysonCircularEnclosingContour hr).integral H=_
  rw [dysonCircularEnclosingContour_integral_eq hr H hInterval,
    intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi),integral_prod _ hFI]
  exact integral_congr_ae (ae_of_all _ fun θ => (hSlice θ).symm)

theorem bulkDysonCountConstant_pos {h : ℝ} (hh : 0<h) : 0<bulkDysonCountConstant h := by
  unfold bulkDysonCountConstant bulkCountDerivativeConstant
  positivity

theorem abs_smallSupport_dysonCountMean_sub_freeMass_bulk_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i|≤(1/100:ℝ))
    {u v h : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv : h≤v)
    (hMass : dysonHeightMass x u v=criticalCount m) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m))
    |deformedDysonCountMean t x y-N*ν.real (Ioi y)|≤bulkDysonCountConstant h := by
  intro N t y ν
  have hNP : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hNP
  have hvP : 0<v := hh.trans_le hv
  obtain ⟨r,α,hrEq,hα,huEq,hvEq⟩ := exists_positiveSaddle_circle_coordinates u v hvP
  subst r
  let r := ‖(u:ℂ)+(v:ℂ)*I‖
  have hRad := smallSupport_dysonSaddle_norm_bounds hx hvP hMass
  have hr : (1/2:ℝ)≤r := by linarith only [hRad.1]
  have hrHi : r≤(3/2:ℝ) := by linarith only [hRad.2]
  obtain ⟨hFI,hFB⟩ := integrable_smallSupport_bulkCount_and_norm_integral_le hx hN hh hv hMass hr hrHi hα huEq hvEq
  have hM : dysonHeightMass x u v=t⁻¹ := by simpa only [t,inv_inv] using hMass
  have hInside (i : Fin (m+1)) : |x i|<r := (hx i).trans_lt (by linarith only [hr])
  obtain ⟨hrP,hEq⟩ := deformedDysonCountMean_eq_circular_freeMass_contour hxStrict ht hvP hM hx hInside
  have hProduct := dysonCircular_countRemainder_eq_product_of_integrable x t u y hrP hFI
  change ((deformedDysonCountMean t x y-N*ν.real (Ioi y):ℝ):ℂ)=
    -((4*Real.pi^2:ℝ):ℂ)⁻¹*(dysonCircularEnclosingContour hrP).integral (fun z =>
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y z)⁻¹*
        ∫ a : ℝ,I*(deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y)
          (verticalLinePoint u a)/(verticalLinePoint u a-z))) at hEq
  have hCoeff : ‖((4*Real.pi^2:ℝ):ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<4*Real.pi^2)]
    apply inv_le_one_of_one_le₀
    nlinarith only [Real.pi_gt_three]
  rw [←Real.norm_eq_abs,←Complex.norm_real,hEq,norm_mul,norm_neg,hProduct]
  exact (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)).trans (by simpa only [one_mul] using hFB)

end
end AggarwalHuang
