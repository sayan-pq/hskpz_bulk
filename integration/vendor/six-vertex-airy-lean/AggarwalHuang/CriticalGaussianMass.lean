import AggarwalHuang.CircleGaussianMass
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalized Gaussian masses for the vertical and circular saddle contours
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem integrable_exp_neg_mul_abs_sub_sq_and_integral_le {A : ℝ} (hA : 0<A) (v : ℝ) :
    Integrable (fun q : ℝ => Real.exp (-A*(|q|-v)^2)) volume ∧
      (∫ q : ℝ, Real.exp (-A*(|q|-v)^2))≤2*Real.sqrt (Real.pi/A) := by
  have hMinus : Integrable (fun q : ℝ => Real.exp (-A*(q-v)^2)) volume := by
    simpa only [sub_eq_add_neg] using (integrable_exp_neg_mul_sq hA).comp_add_right (-v)
  have hPlus : Integrable (fun q : ℝ => Real.exp (-A*(q+v)^2)) volume :=
    (integrable_exp_neg_mul_sq hA).comp_add_right v
  have hPoint (q : ℝ) : Real.exp (-A*(|q|-v)^2)≤
      Real.exp (-A*(q-v)^2)+Real.exp (-A*(q+v)^2) := by
    by_cases hq : 0≤q
    · rw [abs_of_nonneg hq]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hq),show (-q-v)^2=(q+v)^2 by ring]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hI : Integrable (fun q : ℝ => Real.exp (-A*(|q|-v)^2)) volume := by
    apply (hMinus.add hPlus).mono' (by fun_prop)
    exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact hPoint q
  refine ⟨hI,?_⟩
  have h := integral_mono_ae hI (hMinus.add hPlus) (ae_of_all _ hPoint)
  simp only [Pi.add_apply] at h
  rw [integral_add hMinus hPlus,integral_sub_right_eq_self (fun q : ℝ => Real.exp (-A*q^2)) v,
    integral_add_right_eq_self (fun q : ℝ => Real.exp (-A*q^2)) v,integral_gaussian] at h
  exact h.trans_eq (by ring)

theorem critical_vertical_gaussian_mass_le {N v : ℝ} (hN : 0<N) (hv : 0<v) :
    Integrable (fun q : ℝ => Real.exp (-(N*v^2/64)*(|q|-v)^2)) volume ∧
      (∫ q : ℝ, Real.exp (-(N*v^2/64)*(|q|-v)^2))≤32/(Real.sqrt N*v) := by
  obtain ⟨hI,hB⟩ := integrable_exp_neg_mul_abs_sub_sq_and_integral_le (by positivity : 0<N*v^2/64) v
  refine ⟨hI,hB.trans ?_⟩
  rw [show Real.pi/(N*v^2/64)=(64*Real.pi)/(N*v^2) by field_simp]
  rw [Real.sqrt_div (by positivity : 0≤64*Real.pi),Real.sqrt_mul (by norm_num : (0:ℝ)≤64),
    Real.sqrt_mul hN.le,Real.sqrt_sq hv.le]
  rw [show Real.sqrt (64:ℝ)=8 by
    rw [show (64:ℝ)=(8:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤8)] ]
  have hRoot : Real.sqrt Real.pi≤2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith only [Real.pi_lt_four]⟩
  have h := div_le_div_of_nonneg_right (show 16*Real.sqrt Real.pi≤32 by linarith only [hRoot])
    (mul_nonneg (Real.sqrt_nonneg N) hv.le)
  convert h using 1 <;> ring

theorem critical_circle_gaussian_mass_le {N r α : ℝ} (hN : 0<N) (hr : 0<r)
    (hα : α∈Ioo 0 Real.pi) :
    (∫ θ in (-Real.pi)..Real.pi, Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2))≤
      32/(Real.sqrt N*(r*Real.sin α)) := by
  let f (θ : ℝ) := Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hEven (θ : ℝ) : f (-θ)=f θ := by simp only [f,Real.cos_neg]
  have hNeg : (∫ θ in (-Real.pi)..0, f θ)=∫ θ in (0:ℝ)..Real.pi, f θ := by
    have h := intervalIntegral.integral_comp_neg f (a:=(0:ℝ)) (b:=Real.pi)
    simp only [hEven,neg_zero] at h
    exact h.symm
  have hHalf := integral_circle_gaussian_le (by positivity : 0<N/2) hr hα
  have hBound : (∫ θ in (-Real.pi)..Real.pi, f θ)≤
      2*Real.sqrt (Real.pi/((N/2)*(r*Real.sin α/Real.pi)^2)) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-Real.pi) 0)
      (hf.intervalIntegrable (0:ℝ) Real.pi),hNeg]
    nlinarith only [hHalf]
  apply hBound.trans
  have hv : 0<r*Real.sin α := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
  rw [show Real.pi/((N/2)*(r*Real.sin α/Real.pi)^2)=
      (2*Real.pi^3)/(N*(r*Real.sin α)^2) by field_simp]
  rw [Real.sqrt_div (by positivity : 0≤2*Real.pi^3),Real.sqrt_mul hN.le,Real.sqrt_sq hv.le]
  have hPi : Real.pi^3≤4^3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 3
  have hRoot : Real.sqrt (2*Real.pi^3)≤16 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith only [hPi]⟩
  have h := div_le_div_of_nonneg_right (show 2*Real.sqrt (2*Real.pi^3)≤32 by linarith only [hRoot])
    (mul_nonneg (Real.sqrt_nonneg N) hv.le)
  convert h using 1 <;> ring

end
end AggarwalHuang
