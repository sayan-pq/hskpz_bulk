import AggarwalHuang.StieltjesLogAsymptotic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Boundary limits of the imaginary logarithmic potential
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem tendsto_integral_arg_of_upperApproach
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℂ) {w : ℂ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 w)) (hPos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ (f η).im)
    (hAvoid : ∀ᵐ x : ℝ ∂μ, w-(x:ℂ) ≠ 0) :
    Tendsto (fun η : ℝ => ∫ x : ℝ, Complex.arg (f η-(x:ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, Complex.arg (w-(x:ℂ)) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
    (Eventually.of_forall fun η => (Complex.measurable_arg.comp
      (measurable_const.sub Complex.measurable_ofReal)).aestronglyMeasurable)
    (Eventually.of_forall fun η => ae_of_all _ fun x => Complex.abs_arg_le_pi _)
    (integrable_const _) ?_
  filter_upwards [hAvoid] with x hx
  have hT := h.sub_const (x:ℂ)
  by_cases hSlit : w-(x:ℂ) ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hSlit).tendsto.comp hT
  · have hData : (w-(x:ℂ)).re < 0 ∧ (w-(x:ℂ)).im = 0 := by
      rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_ne_iff] at hSlit
      refine ⟨lt_of_le_of_ne hSlit.1 ?_,hSlit.2⟩
      intro hR
      exact hx (Complex.ext hR hSlit.2)
    apply (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hData.1 hData.2).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hT,?_⟩
    filter_upwards [hPos] with η hη
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hη

theorem tendsto_stieltjesLogPotential_im_to_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {R : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (y : ℝ) :
    Tendsto (fun η : ℝ => (stieltjesLogPotential μ (stieltjesSpectralPoint y η)).im) (𝓝[>] 0)
      (𝓝 (Real.pi*μ.real (Ioi y))) := by
  let F (η : ℝ) := stieltjesSpectralPoint y η
  have hT : Tendsto F (𝓝[>] 0) (𝓝 (y:ℂ)) := by
    have hC : Continuous F := by unfold F stieltjesSpectralPoint; fun_prop
    rw [← show F 0 = (y:ℂ) by simp [F,stieltjesSpectralPoint]]
    exact (hC.continuousAt (x := 0)).continuousWithinAt
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ (F η).im := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa only [F,stieltjesSpectralPoint_im] using (show 0 < η from hη).le
  have hAvoid : ∀ᵐ x : ℝ ∂μ, (y:ℂ)-(x:ℂ) ≠ 0 := by
    have hNo : ∀ᵐ x : ℝ ∂μ, x ≠ y := ae_iff.mpr (by simp)
    filter_upwards [hNo] with x hx
    exact sub_ne_zero.mpr (fun he => hx (Complex.ofReal_injective he.symm))
  have hArg := tendsto_integral_arg_of_upperApproach μ F hT hPos hAvoid
  have hLimit : (∫ x : ℝ, Complex.arg ((y:ℂ)-(x:ℂ)) ∂μ) = Real.pi*μ.real (Ioi y) := by
    have he (x : ℝ) : Complex.arg ((y:ℂ)-(x:ℂ)) = (Ioi y).indicator (fun _ => Real.pi) x := by
      rw [← Complex.ofReal_sub]
      by_cases hx : y < x
      · rw [Complex.arg_ofReal_of_neg (sub_neg.mpr hx),indicator_of_mem (show x ∈ Ioi y from hx)]
      · rw [Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx)),
          indicator_of_notMem (show x ∉ Ioi y from hx)]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioi,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_comm]
  rw [hLimit] at hArg
  apply hArg.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hi : 0 < (F η).im := by simpa only [F,stieltjesSpectralPoint_im] using (show 0 < η from hη)
  have hI := integral_im (integrable_stieltjesLogKernel μ hR hi)
  change (∫ x : ℝ, (Complex.log (F η-(x:ℂ))).im ∂μ) =
    (stieltjesLogPotential μ (F η)).im at hI
  simpa only [Complex.log_im] using hI

end
end AggarwalHuang
