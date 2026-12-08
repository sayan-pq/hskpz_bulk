import AggarwalHuang.SmallSupportDysonCentralGaussian
import AggarwalHuang.SmallSupportDysonVerticalCirclePhase
import AggarwalHuang.CircleVerticalPoleIntegral

/-!
# The central part of the actual bulk count remainder
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def dysonCircleVerticalCountIntegrand {n : ℕ} (t u r y : ℝ) (x : Fin n → ℝ) (p : ℝ×ℝ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
  let Z := circleMap 0 r p.1
  let W := verticalLinePoint u p.2
  (Z*I)*(F Z)⁻¹*I*(deriv F W/(W-Z))

theorem norm_smallSupport_circleGaussian_inverse_le_one {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v r : ℝ} (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hCenter : u^2+v^2=r^2)
    (z : ℂ) (hz : ‖z‖=r) :
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    ‖Complex.exp (finiteDysonPhase t y x (verticalLinePoint u v))*(F z)⁻¹‖≤1 := by
  intro t y F
  have hrPos : 0<r := by linarith only [hr]
  have hZ (i : Fin (m+1)) : z≠(x i:ℂ) := by
    intro h
    have hNorm : |x i|=r := by simpa only [h,Complex.norm_real,Real.norm_eq_abs] using hz
    exact ((hx i).trans_lt (by linarith only [hr] : (1/100:ℝ)<r)).ne hNorm
  have hPhase := norm_exp_smallSupport_vertical_circle_twoSaddles_le hx hv hv hMass hMass
    hrPos.le (by linarith only [hrHi]) hCenter hv.ne' z hz
  dsimp only at hPhase
  simp only [sub_self,zero_sub,abs_of_pos hv,sub_self,pow_two,mul_zero,zero_sub] at hPhase
  have hEq : Complex.exp (finiteDysonPhase t y x (verticalLinePoint u v))*(F z)⁻¹=
      Complex.exp (-(finiteDysonPhase t y x z-finiteDysonPhase t y x (verticalLinePoint u v))) := by
    rw [neg_sub,Complex.exp_sub,exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y z hZ]
    rfl
  rw [hEq]
  apply hPhase.trans
  apply Real.exp_le_one_iff.mpr
  have hN : 0<criticalCount m := criticalCount_pos m
  have h := mul_nonneg (show 0≤criticalCount m/2 by positivity) (sq_nonneg (z.re-u))
  nlinarith only [h]

theorem norm_smallSupport_centralCountIntegrand_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v r : ℝ} (hu : |u|≤(1/20:ℝ)) (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hCenter : u^2+v^2=r^2)
    (p : ℝ×ℝ) (hp : |p.2|≤v/2) :
    ‖dysonCircleVerticalCountIntegrand (criticalCount m)⁻¹ u r
      (dysonGraphEdge (criticalCount m)⁻¹ x u v) x p‖≤
        (200*Real.exp (-criticalCount m/20))*‖(verticalLinePoint u p.2-circleMap 0 r p.1)⁻¹‖ := by
  let t := (criticalCount m)⁻¹
  let y := dysonGraphEdge t x u v
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
  let S := finiteDysonPhase t y x (verticalLinePoint u v)
  let Z := circleMap (0:ℂ) r p.1
  let W := verticalLinePoint u p.2
  have hz : ‖Z‖=r := by rw [norm_circleMap_zero,abs_of_nonneg (by linarith only [hr] : 0≤r)]
  have hInv := norm_smallSupport_circleGaussian_inverse_le_one hx hv hMass hr hrHi hCenter Z hz
  have hD := norm_smallSupport_centralGaussian_deriv_le hx hu hv hMass hp
  have hCancel : Complex.exp S*Complex.exp (-S)=1 := by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have hPairEq : (F Z)⁻¹*deriv F W=
      (Complex.exp S*(F Z)⁻¹)*(Complex.exp (-S)*deriv F W) := by
    calc
      _ = (Complex.exp S*Complex.exp (-S))*((F Z)⁻¹*deriv F W) := by rw [hCancel,one_mul]
      _ = _ := by ring
  have hPair : ‖(F Z)⁻¹*deriv F W‖≤100*Real.exp (-criticalCount m/20) := by
    rw [hPairEq,norm_mul]
    exact (mul_le_mul hInv hD (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
  have hRaw : dysonCircleVerticalCountIntegrand t u r y x p=
      (Z*I)*I*((F Z)⁻¹*deriv F W)*(W-Z)⁻¹ := by
    unfold dysonCircleVerticalCountIntegrand
    dsimp only
    change (Z*I)*(F Z)⁻¹*I*(deriv F W/(W-Z))=_
    ring
  rw [hRaw,norm_mul,norm_mul,norm_mul,norm_mul,hz,Complex.norm_I,mul_one,mul_one]
  calc
    _ ≤ 2*(100*Real.exp (-criticalCount m/20))*‖(W-Z)⁻¹‖ := by gcongr; linarith only [hrHi]
    _ = _ := by ring

theorem integrable_smallSupport_centralCount_and_norm_integral_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v r : ℝ} (hu : |u|≤(1/20:ℝ)) (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hCenter : u^2+v^2=r^2) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let ν := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let A : Set (ℝ×ℝ) := {p | |p.2|≤v/2}
    let H := A.indicator (dysonCircleVerticalCountIntegrand t u r y x)
    Integrable H (μ.prod ν) ∧ ‖∫ p : ℝ×ℝ,H p ∂μ.prod ν‖≤43200*Real.exp (-criticalCount m/20) := by
  intro μ ν t y A H
  let P (p : ℝ×ℝ) := ‖(verticalLinePoint u p.2-circleMap 0 r p.1)⁻¹‖
  let C := 200*Real.exp (-criticalCount m/20)
  have hC : 0≤C := by unfold C; positivity
  obtain ⟨hPI,hPB⟩ := integrable_circle_vertical_compact_pole_and_integral_le hr
    (by linarith only [hrHi] : r≤2) (hu.trans (by norm_num : (1/20:ℝ)≤2))
  have hA : MeasurableSet A := by apply measurableSet_le; fun_prop; exact measurable_const
  have hFM : Measurable (dysonCircleVerticalCountIntegrand t u r y x) := by
    have hDC := continuous_gaussianInverseHeatIntegrand_deriv (dysonStartingPolynomial x) t y
    have hFC := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y).continuous
    unfold dysonCircleVerticalCountIntegrand verticalLinePoint
    dsimp only
    fun_prop
  have hDom : ∀ p : ℝ×ℝ,‖H p‖≤C*P p := by
    intro p
    by_cases hp : p∈A
    · rw [show H p=dysonCircleVerticalCountIntegrand t u r y x p from indicator_of_mem hp _]
      exact norm_smallSupport_centralCountIntegrand_le hx hu hv hMass hr hrHi hCenter p hp
    · rw [show H p=0 from indicator_of_notMem hp _,norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
  have hHI : Integrable H (μ.prod ν) := (hPI.const_mul C).mono' (hFM.indicator hA).aestronglyMeasurable (ae_of_all _ hDom)
  refine ⟨hHI,(norm_integral_le_of_norm_le (hPI.const_mul C) (ae_of_all _ hDom)).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hPB hC).trans_eq (by unfold C; ring)


theorem integrable_smallSupport_centralCount_full_and_norm_integral_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v r : ℝ} (hu : |u|≤(1/20:ℝ)) (hv : 0<v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hCenter : u^2+v^2=r^2) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let A : Set (ℝ×ℝ) := {p | |p.2|≤v/2}
    let H := A.indicator (dysonCircleVerticalCountIntegrand t u r y x)
    Integrable H (μ.prod volume) ∧ ‖∫ p : ℝ×ℝ,H p ∂μ.prod volume‖≤43200*Real.exp (-criticalCount m/20) := by
  intro μ t y A H
  let ν := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)
  let νc := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)ᶜ
  obtain ⟨hHI,hHB⟩ := integrable_smallSupport_centralCount_and_norm_integral_le hx hu hv hMass hr hrHi hCenter
  have hV : v≤2 := by
    have hRad := (smallSupport_dysonSaddle_norm_bounds hx hv hMass).2
    have hIm := Complex.abs_im_le_norm ((u:ℂ)+(v:ℂ)*I)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,abs_of_pos hv] at hIm
    linarith only [hIm,hRad]
  have hTail : ∀ᵐ p : ℝ×ℝ ∂μ.prod νc,p.2∉Ioc (-2:ℝ) 2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.compl.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc.compl)
  have hZero : ∀ᵐ p : ℝ×ℝ ∂μ.prod νc,H p=0 := hTail.mono fun p hp => by
    apply indicator_of_notMem
    intro hpa
    have ha : |p.2|≤v/2 := hpa
    exact hp ⟨by linarith only [(abs_le.mp ha).1,hV],by linarith only [(abs_le.mp ha).2,hV]⟩
  have hZI : Integrable H (μ.prod νc) := (integrable_zero _ _ _).congr (hZero.mono fun _ hp => hp.symm)
  have hMeasure : μ.prod volume=μ.prod ν+μ.prod νc := by
    dsimp only [ν,νc]
    rw [←Measure.prod_add,Measure.restrict_add_restrict_compl measurableSet_Ioc]
  refine ⟨?_,?_⟩
  · rw [hMeasure]
    exact hHI.add_measure hZI
  · rw [hMeasure,integral_add_measure hHI hZI,integral_congr_ae hZero,integral_zero,add_zero]
    exact hHB

end
end AggarwalHuang
