import AggarwalHuang.CircleVerticalGaussianIntegrals
import AggarwalHuang.GaussianShiftedPoleIntegral

/-!
# The nonsingular Gaussian mass and a truncated-pole majorant
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

def circleVerticalGaussianMass (N v r α : ℝ) (p : ℝ×ℝ) : ℝ :=
  N*r*Real.exp (-(N*v^2/64)*(|p.2|-v)^2)*
    Real.exp (-(N/2)*(r*Real.cos p.1-r*Real.cos α)^2)

theorem integrable_circleVerticalGaussianMass_and_integral_le {N v r α : ℝ}
    (hN : 0<N) (hv : 0<v) (hr : 0<r) (hrHi : r≤2) (hα : α∈Ioo 0 Real.pi) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    Integrable (circleVerticalGaussianMass N v r α) (μ.prod volume) ∧
      (∫ p : ℝ×ℝ, circleVerticalGaussianMass N v r α p ∂μ.prod volume)≤
        2048/(v*(r*Real.sin α)) := by
  intro μ
  let fw (a : ℝ) := Real.exp (-(N*v^2/64)*(|a|-v)^2)
  let fc (θ : ℝ) := Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)
  obtain ⟨hwI,hwB⟩ := critical_vertical_gaussian_mass_le hN hv
  have hcI : Integrable fc μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)).mp
      ((by unfold fc; fun_prop : Continuous fc).intervalIntegrable _ _)
  have hcB : (∫ θ : ℝ, fc θ ∂μ)≤32/(Real.sqrt N*(r*Real.sin α)) := by
    rw [show (∫ θ : ℝ, fc θ ∂μ)=∫ θ in (-Real.pi)..Real.pi, fc θ from
      (intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)).symm]
    exact critical_circle_gaussian_mass_le hN hr hα
  have hEq : circleVerticalGaussianMass N v r α=fun p : ℝ×ℝ => (N*r)*(fc p.1*fw p.2) := by
    funext p
    unfold circleVerticalGaussianMass fc fw
    ring
  rw [hEq]
  have hI := (hcI.mul_prod hwI).const_mul (N*r)
  refine ⟨hI,?_⟩
  rw [integral_const_mul,integral_prod_mul]
  have hcNonneg : 0≤∫ θ : ℝ, fc θ ∂μ := integral_nonneg fun _ => Real.exp_nonneg _
  have hwNonneg : 0≤∫ a : ℝ, fw a := integral_nonneg fun _ => Real.exp_nonneg _
  have hSinPos : 0<Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hMass : (N*r)*((∫ θ : ℝ, fc θ ∂μ)*(∫ a : ℝ, fw a))≤
      (N*2)*((32/(Real.sqrt N*(r*Real.sin α)))*(32/(Real.sqrt N*v))) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hrHi hN.le
    · exact mul_le_mul hcB hwB hwNonneg (by positivity)
    · exact mul_nonneg hcNonneg hwNonneg
    · positivity
  refine hMass.trans_eq ?_
  have hs : Real.sqrt N≠0 := (Real.sqrt_pos.mpr hN).ne'
  have hSin : Real.sin α≠0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  field_simp [hv.ne',hr.ne',hSin,hs]
  nlinarith only [Real.sq_sqrt hN.le]

theorem circleVerticalGaussianPole_le_truncated_majorant {N v c r α R : ℝ}
    (hN : 0≤N) (hr : 0≤r) (hR : 0<R) (p : ℝ×ℝ) :
    circleVerticalGaussianPole N v c r α p≤
      (N*r)*truncatedComplexPole R 0 (verticalLinePoint c p.2-circleMap 0 r p.1)+
        R⁻¹*circleVerticalGaussianMass N v r α p := by
  let w := verticalLinePoint c p.2-circleMap 0 r p.1
  have hw : Real.exp (-(N*v^2/64)*(|p.2|-v)^2)≤1 := Real.exp_le_one_iff.mpr (by
    have h := mul_nonneg (show 0≤N*v^2/64 by positivity) (sq_nonneg (|p.2|-v))
    nlinarith only [h])
  have hz : Real.exp (-(N/2)*(r*Real.cos p.1-r*Real.cos α)^2)≤1 := Real.exp_le_one_iff.mpr (by
    have h := mul_nonneg (show 0≤N/2 by positivity) (sq_nonneg (r*Real.cos p.1-r*Real.cos α))
    nlinarith only [h])
  have hMassNonneg : 0≤circleVerticalGaussianMass N v r α p := by
    unfold circleVerticalGaussianMass
    positivity
  by_cases hNear : ‖w‖<R
  · have hT : truncatedComplexPole R 0 w=‖w‖⁻¹ := by simp only [truncatedComplexPole,sub_zero,if_pos hNear]
    rw [hT]
    apply le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.mpr hR.le) hMassNonneg)
    unfold circleVerticalGaussianPole
    rw [norm_inv]
    calc
      _ ≤ N*r*1*1*‖w‖⁻¹ := by gcongr
      _ = _ := by ring
  · have hT : truncatedComplexPole R 0 w=0 := by simp only [truncatedComplexPole,sub_zero,if_neg hNear]
    rw [hT,mul_zero,zero_add]
    have hInv : ‖w‖⁻¹≤R⁻¹ := inv_anti₀ hR (le_of_not_gt hNear)
    unfold circleVerticalGaussianPole
    rw [norm_inv]
    exact (mul_le_mul_of_nonneg_left hInv hMassNonneg).trans_eq (by
      unfold circleVerticalGaussianMass
      ring)

end
end AggarwalHuang
