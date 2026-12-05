module

public import HalfSpaceKPZ.Polymer.AiryExtendedHeatKernel

/-! # Decoupling of the extended Airy kernel at large time separation -/

public section

open Filter Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem extendedAiryKernel_add_times (s x t y a : ℝ) :
    extendedAiryKernel (s+a) x (t+a) y = extendedAiryKernel s x t y := by
  unfold extendedAiryKernel
  simp only [add_le_add_iff_right,show (t+a)-(s+a)=t-s by ring]

/-- The off-diagonal kernel tends to zero as the second time moves far
to the right of the first. -/
theorem tendsto_extendedAiryKernel_of_timeDifference_atTop {ι : Type*} {l : Filter ι}
    {s t : ι → ℝ} (h : Tendsto (fun i ↦ t i-s i) l atTop) (x y : ℝ) :
    Tendsto (fun i ↦ extendedAiryKernel (s i) x (t i) y) l (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := exists_abs_extendedAiryKernel_le_exp (show (0:ℝ)<1 from zero_lt_one)
  have h_d : Tendsto (fun i ↦ t i-s i-2) l atTop :=
    tendsto_atTop_add_const_right _ _ h
  have hv := (tendsto_inv_atTop_zero.comp h_d).const_mul (C*exp (-(x+y)))
  rw [mul_zero] at hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hv
  filter_upwards [h.eventually_gt_atTop 2] with i hi
  rw [Real.norm_eq_abs]
  have hK := hC (s i) (t i) (fun _ ↦ by linarith) x y
  simpa only [mul_one,neg_mul,one_mul,abs_of_pos (sub_pos.mpr hi),div_eq_mul_inv,Function.comp_apply] using hK

/-- The off-diagonal kernel tends to zero as the second time moves far
to the left of the first. -/
theorem tendsto_extendedAiryKernel_of_timeDifference_atBot {ι : Type*} {l : Filter ι}
    {s t : ι → ℝ} (h : Tendsto (fun i ↦ t i-s i) l atBot) (x y : ℝ) :
    Tendsto (fun i ↦ extendedAiryKernel (s i) x (t i) y) l (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := exists_abs_extendedAiryKernel_le_exp (show (0:ℝ)<1 from zero_lt_one)
  have h_d : Tendsto (fun i ↦ -(t i-s i-2)) l atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ _ h)
  have hv := (tendsto_inv_atTop_zero.comp h_d).const_mul (C*exp (-(x+y)))
  rw [mul_zero] at hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hv
  filter_upwards [h.eventually_le_atBot 0] with i hi
  rw [Real.norm_eq_abs]
  have ht : t i ≤ s i := sub_nonpos.mp hi
  have hK := hC (s i) (t i) (fun hh ↦ (not_lt_of_ge ht hh).elim) x y
  simpa only [mul_one,neg_mul,one_mul,abs_of_neg (show t i-s i-2 < 0 by linarith),div_eq_mul_inv,
    Function.comp_apply] using hK

end HalfSpaceKPZ.Polymer
