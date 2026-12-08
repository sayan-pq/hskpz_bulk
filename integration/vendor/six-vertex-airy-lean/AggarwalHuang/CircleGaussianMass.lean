import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian mass on a circle near a positive-height crossing
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem abs_sin_ge_two_div_pi {x : ℝ} (hx : |x|≤Real.pi/2) :
    (2/Real.pi)*|x|≤|Real.sin x| := by
  have h := Real.mul_le_sin (abs_nonneg x) hx
  have hEq : Real.sin |x|=|Real.sin x| := by
    by_cases hx₀ : 0≤x
    · rw [abs_of_nonneg hx₀,abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith only [hx,le_abs_self x,Real.pi_pos])
    · have hx₀' : x<0 := lt_of_not_ge hx₀
      rw [abs_of_neg hx₀',Real.sin_neg,abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hx₀'.le
        (by linarith only [(abs_le.mp hx).1,Real.pi_pos])
  rwa [hEq] at h

theorem sin_mul_abs_sub_le_pi_cos_sub {α θ : ℝ}
    (hα : α∈Icc 0 Real.pi) (hθ : θ∈Icc 0 Real.pi) :
    (Real.sin α/Real.pi)*|θ-α|≤|Real.cos θ-Real.cos α| := by
  have hSinα : 0≤Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
  have hSinθ : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hMid : Real.sin α≤2*Real.sin ((θ+α)/2) := by
    have h := strictConcaveOn_sin_Icc.concaveOn.2 hθ hα
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at h
    rw [show (1/2:ℝ)*θ+1/2*α=(θ+α)/2 by ring] at h
    linarith only [h,hSinθ]
  have hSinMid : 0≤Real.sin ((θ+α)/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith only [hα.1,hθ.1]) (by linarith only [hα.2,hθ.2])
  have hJ := abs_sin_ge_two_div_pi (x:=(θ-α)/2)
    (by rw [abs_le]; constructor <;> linarith only [hα.1,hα.2,hθ.1,hθ.2])
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hJ
  have hJ' : |θ-α|/Real.pi≤|Real.sin ((θ-α)/2)| := by convert hJ using 1 <;> ring
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0),
    abs_of_nonneg hSinMid]
  have h := mul_le_mul hMid hJ' (div_nonneg (abs_nonneg _) Real.pi_pos.le)
    (by positivity : 0≤2*Real.sin ((θ+α)/2))
  convert h using 1 <;> ring

theorem integral_circle_gaussian_le {a r α : ℝ} (ha : 0<a) (hr : 0<r)
    (hα : α∈Ioo 0 Real.pi) :
    (∫ θ in (0:ℝ)..Real.pi, Real.exp (-a*(r*Real.cos θ-r*Real.cos α)^2))≤
      Real.sqrt (Real.pi/(a*(r*Real.sin α/Real.pi)^2)) := by
  let β := a*(r*Real.sin α/Real.pi)^2
  have hv : 0<r*Real.sin α/Real.pi := div_pos
    (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)) Real.pi_pos
  have hβ : 0<β := mul_pos ha (sq_pos_of_pos hv)
  have hI : IntervalIntegrable (fun θ : ℝ => Real.exp (-β*(θ-α)^2)) volume 0 Real.pi := by
    exact (by fun_prop : Continuous (fun θ : ℝ => Real.exp (-β*(θ-α)^2))).intervalIntegrable _ _
  have hPoint (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) :
      Real.exp (-a*(r*Real.cos θ-r*Real.cos α)^2)≤Real.exp (-β*(θ-α)^2) := by
    have h := mul_le_mul_of_nonneg_left
      (sin_mul_abs_sub_le_pi_cos_sub ⟨hα.1.le,hα.2.le⟩ hθ) hr.le
    have hAbs : (r*Real.sin α/Real.pi)*|θ-α|≤|r*Real.cos θ-r*Real.cos α| := by
      rw [show r*Real.cos θ-r*Real.cos α=r*(Real.cos θ-Real.cos α) by ring,abs_mul,abs_of_pos hr]
      convert h using 1 <;> ring
    have hSq := pow_le_pow_left₀ (mul_nonneg hv.le (abs_nonneg _)) hAbs 2
    rw [mul_pow,sq_abs, sq_abs] at hSq
    apply Real.exp_le_exp.mpr
    dsimp only [β]
    nlinarith only [mul_le_mul_of_nonneg_left hSq ha.le]
  have hBound := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    ((by fun_prop : Continuous (fun θ : ℝ => Real.exp (-a*(r*Real.cos θ-r*Real.cos α)^2))).intervalIntegrable _ _)
    hI hPoint
  have hShift := intervalIntegral.integral_comp_sub_right
    (fun q : ℝ => Real.exp (-β*q^2)) α (a:=(0:ℝ)) (b:=Real.pi)
  simp only [zero_sub] at hShift
  rw [hShift,intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -α≤Real.pi-α)] at hBound
  have hFull := setIntegral_le_integral (integrable_exp_neg_mul_sq hβ)
    (ae_of_all _ fun q => Real.exp_nonneg (-β*q^2)) (s:=Ioc (-α) (Real.pi-α))
  rw [integral_gaussian] at hFull
  exact hBound.trans hFull

end
end AggarwalHuang
