import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import AggarwalHuang.VerticalGraphEntire

/-!
# A logarithmic bound for a compact vertical simple-pole slice
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

def verticalPoleSlice (h a : ℝ) : ℝ := (Real.sqrt (h^2+a^2))⁻¹

theorem continuous_verticalPoleSlice {h : ℝ} (hh : h≠0) : Continuous (verticalPoleSlice h) := by
  unfold verticalPoleSlice
  apply Continuous.inv₀
  · fun_prop
  · intro a
    exact (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (sq_nonneg a))).ne'

theorem integral_verticalPoleSlice_le {h B : ℝ} (hh : 0<h) (hB : h≤B) :
    (∫ a in (-B)..B, verticalPoleSlice h a)≤2+2*Real.log (B/h) := by
  let f := verticalPoleSlice h
  have hf : Continuous f := continuous_verticalPoleSlice hh.ne'
  have hNear : (∫ a in (0:ℝ)..h, f a)≤1 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) hh.le (hf.intervalIntegrable _ _) intervalIntegrable_const
      (fun a _ => show f a≤h⁻¹ from by
        apply inv_anti₀ hh
        apply Real.le_sqrt_of_sq_le
        nlinarith only [sq_nonneg a])
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_inv_cancel₀ hh.ne'] using h
  have hInvI : IntervalIntegrable (fun a : ℝ => a⁻¹) volume h B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hB]
    exact continuousOn_id.inv₀ fun a ha => (hh.trans_le ha.1).ne'
  have hFar : (∫ a in h..B, f a)≤Real.log (B/h) := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) hB (hf.intervalIntegrable _ _) hInvI
      (fun a ha => show f a≤a⁻¹ from by
        apply inv_anti₀ (hh.trans_le ha.1)
        apply Real.le_sqrt_of_sq_le
        nlinarith only [sq_nonneg h])
    rwa [integral_inv_of_pos hh (hh.trans_le hB)] at h
  have hHalf : (∫ a in (0:ℝ)..B, f a)≤1+Real.log (B/h) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) h)
      (hf.intervalIntegrable h B)]
    exact add_le_add hNear hFar
  have hEven (a : ℝ) : f (-a)=f a := by simp only [f,verticalPoleSlice,neg_sq]
  have hNeg : (∫ a in (-B)..0, f a)=∫ a in (0:ℝ)..B, f a := by
    have h := intervalIntegral.integral_comp_neg f (a:=(0:ℝ)) (b:=B)
    simp only [hEven,neg_zero] at h
    exact h.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-B) 0)
    (hf.intervalIntegrable (0:ℝ) B),hNeg]
  linarith only [hHalf]

theorem integrable_verticalPoleSlice_and_integral_le {h B : ℝ} (hh : 0<h) (hB : h≤B) :
    IntegrableOn (verticalPoleSlice h) (Ioc (-B) B) volume ∧
      (∫ a in Ioc (-B) B, verticalPoleSlice h a)≤2+2*Real.log (B/h) := by
  have hBB : -B≤B := by linarith only [hh,hB]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hBB).mp
    ((continuous_verticalPoleSlice hh.ne').intervalIntegrable _ _),by
    rw [←intervalIntegral.integral_of_le hBB]
    exact integral_verticalPoleSlice_le hh hB⟩

theorem integrable_shifted_verticalPoleSlice_and_integral_le {c : ℝ} {z : ℂ}
    (hGap : c≠z.re) (hIm : |z.im|≤2) (hReal : |c-z.re|≤4) :
    IntegrableOn (fun a : ℝ => ‖(verticalLinePoint c a-z)⁻¹‖) (Ioc (-2:ℝ) 2) volume ∧
      (∫ a in Ioc (-2:ℝ) 2, ‖(verticalLinePoint c a-z)⁻¹‖)≤
        2+2*Real.log (4/|c-z.re|) := by
  let h := |c-z.re|
  have hh : 0<h := abs_pos.mpr (sub_ne_zero.mpr hGap)
  have hPoint (a : ℝ) : ‖(verticalLinePoint c a-z)⁻¹‖=verticalPoleSlice h (a-z.im) := by
    rw [norm_inv,Complex.norm_def,Complex.normSq_apply]
    simp only [verticalLinePoint,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_self,verticalPoleSlice,h,sq_abs]
    simp only [pow_two]
  have hC : Continuous (fun a : ℝ => ‖(verticalLinePoint c a-z)⁻¹‖) := by
    simp_rw [hPoint]
    exact (continuous_verticalPoleSlice hh.ne').comp (continuous_id.sub continuous_const)
  have hInt : (∫ a in (-2:ℝ)..2, ‖(verticalLinePoint c a-z)⁻¹‖)=
      ∫ a in (-2-z.im)..(2-z.im), verticalPoleSlice h a := by
    simp_rw [hPoint]
    exact intervalIntegral.integral_comp_sub_right _ z.im
  have hMono : (∫ a in (-2-z.im)..(2-z.im), verticalPoleSlice h a)≤
      ∫ a in (-4:ℝ)..4, verticalPoleSlice h a := by
    apply intervalIntegral.integral_mono_interval
      (by linarith only [(abs_le.mp hIm).2]) (by linarith)
      (by linarith only [(abs_le.mp hIm).1])
      (ae_of_all _ fun a => by unfold verticalPoleSlice; positivity)
      ((continuous_verticalPoleSlice hh.ne').intervalIntegrable _ _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-2:ℝ)≤2)).mp
    (hC.intervalIntegrable _ _),?_⟩
  rw [←intervalIntegral.integral_of_le (by norm_num : (-2:ℝ)≤2),hInt]
  exact hMono.trans (integral_verticalPoleSlice_le hh hReal)

end
end AggarwalHuang
