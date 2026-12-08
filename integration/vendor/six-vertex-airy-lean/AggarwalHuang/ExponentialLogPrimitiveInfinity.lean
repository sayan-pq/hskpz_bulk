import AggarwalHuang.ExponentialDoublePolePrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The actual exponential logarithmic primitive has a finite limit on the positive real axis -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem hasDerivAt_exponentialLogPrimitive_real {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => exponentialLogPrimitive (y:ℂ)) (Complex.exp (-(x:ℂ))/(x:ℂ)) x := by
  have h := (hasDerivAt_exponentialLogPrimitive (Complex.ofReal_mem_slitPlane.mpr hx)).scomp x
    (hasDerivAt_id x).ofReal_comp
  simpa only [Complex.ofReal_one,smul_eq_mul,one_mul] using h

theorem integrableOn_exponentialLogPrimitive_real_derivative :
    IntegrableOn (fun x : ℝ => Complex.exp (-(x:ℂ))/(x:ℂ)) (Ioi 1) := by
  have hM : AEStronglyMeasurable (fun x : ℝ => Complex.exp (-(x:ℂ))/(x:ℂ))
      (volume.restrict (Ioi 1)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply (integrableOn_exp_neg_Ioi 1).mono' hM
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans (by norm_num) hx
  rw [norm_div,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,Complex.norm_real,
    Real.norm_of_nonneg hx0.le]
  apply (div_le_iff₀ hx0).mpr
  have h := mul_le_mul_of_nonneg_left hx.le (Real.exp_nonneg (-x))
  linarith only [h]

theorem exists_exponentialLogPrimitive_real_limit :
    ∃ L : ℂ,Tendsto (fun x : ℝ => exponentialLogPrimitive (x:ℂ)) atTop (𝓝 L) := by
  exact ⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := (1:ℝ)) (fun x hx => hasDerivAt_exponentialLogPrimitive_real (lt_trans (by norm_num : (0:ℝ) < 1) hx))
    integrableOn_exponentialLogPrimitive_real_derivative⟩

theorem exists_exponentialLogPrimitive_real_tail_bound :
    ∃ R M : ℝ,1 ≤ R ∧ 0 ≤ M ∧ ∀ x : ℝ,R ≤ x → ‖exponentialLogPrimitive (x:ℂ)‖ ≤ M := by
  obtain ⟨L,hL⟩ := exists_exponentialLogPrimitive_real_limit
  have hNear : ∀ᶠ x : ℝ in atTop,‖exponentialLogPrimitive (x:ℂ)-L‖ < 1 := by
    have h := hL.eventually (Metric.ball_mem_nhds L (by norm_num : (0:ℝ) < 1))
    simpa only [Metric.mem_ball,dist_eq_norm] using h
  obtain ⟨R,hR⟩ := eventually_atTop.mp hNear
  refine ⟨max 1 R,‖L‖+1,le_max_left _ _,by positivity,?_⟩
  intro x hx
  have h := hR x ((le_max_right _ _).trans hx)
  have hTri := norm_add_le (exponentialLogPrimitive (x:ℂ)-L) L
  rw [sub_add_cancel] at hTri
  linarith only [h,hTri]

end
end AggarwalHuang
