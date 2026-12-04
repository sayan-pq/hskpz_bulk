module

public import HalfSpaceKPZ.Probability.GaussianRotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Dimension-independent Gaussian exponential bounds -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Convolution Topology NNReal

namespace HalfSpaceKPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_gaussianPairRotate_fst (x : E × E) (t : ℝ) :
    HasDerivAt (fun s ↦ (gaussianPairRotate s x).1) (gaussianPairRotate t x).2 t :=
  ((Real.hasDerivAt_cos t).smul_const x.1).add ((Real.hasDerivAt_sin t).smul_const x.2)

private theorem integral_rotation_derivative {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E × E) :
    (∫ t in 0..(Real.pi/2),
      fderiv ℝ f (gaussianPairRotate t x).1 (gaussianPairRotate t x).2) = f x.2 - f x.1 := by
  let F (t : ℝ) := f (gaussianPairRotate t x).1
  let G (t : ℝ) := fderiv ℝ f (gaussianPairRotate t x).1 (gaussianPairRotate t x).2
  have hD (t : ℝ) : HasDerivAt F (G t) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_gaussianPairRotate_fst x t)
  have hR := continuous_gaussianPairRotate.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hG : Continuous G := ((hf.continuous_fderiv (by norm_num)).comp hR.fst).clm_apply hR.snd
  rw [show (fun t ↦ fderiv ℝ f (gaussianPairRotate t x).1 (gaussianPairRotate t x).2) = G from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t) (hG.intervalIntegrable _ _)]
  simp [F, gaussianPairRotate]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Pisier's Gaussian rotation bound, in exponential form for the
difference of two independent samples. The constant is dimension-free. -/
theorem lintegral_exp_sub_le_stdGaussian_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {L : ℝ} (hBound : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (l : ℝ) :
    (∫⁻ x : E × E, ENNReal.ofReal (Real.exp (l*(f x.2-f x.1)))
      ∂(stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2*L^2/2)) := by
  let θ := Real.pi/2
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let V : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 θ)
  have hV : V univ = ENNReal.ofReal θ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  let ν := (V univ)⁻¹ • V
  let _ : IsProbabilityMeasure ν := ⟨by
    change (V univ)⁻¹ * V univ = 1
    rw [hV, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]⟩
  let μ := (stdGaussian E).prod (stdGaussian E)
  let J (x : E × E) := fderiv ℝ f x.1 x.2
  have hJ : Continuous J := ((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd
  let G (t : ℝ) (x : E × E) := (l*θ) * J (gaussianPairRotate t x)
  let Φ (t : ℝ) (x : E × E) := ENNReal.ofReal (Real.exp (G t x))
  have hG : Continuous (Function.uncurry G) := continuous_const.mul (hJ.comp continuous_gaussianPairRotate)
  have hΦ : Measurable (Function.uncurry Φ) := hG.measurable.exp.ennreal_ofReal
  have hJensen (x : E × E) : ENNReal.ofReal (Real.exp (l*(f x.2-f x.1))) ≤
      ∫⁻ t, Φ t x ∂ν := by
    have hc : Continuous (fun t ↦ G t x) := hG.comp (continuous_id.prodMk continuous_const)
    have hi : Integrable (fun t ↦ G t x) V :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.le).mp (hc.intervalIntegrable _ _)
    have hie : Integrable (fun t ↦ Real.exp (G t x)) V :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.le).mp ((Real.continuous_exp.comp hc).intervalIntegrable _ _)
    have hiν : Integrable (fun t ↦ G t x) ν := hi.smul_measure (by rw [hV]; exact ENNReal.inv_ne_top.mpr (by positivity))
    have hieν : Integrable (fun t ↦ Real.exp (G t x)) ν :=
      hie.smul_measure (by rw [hV]; exact ENNReal.inv_ne_top.mpr (by positivity))
    have hEq : (∫ t, G t x ∂ν) = l*(f x.2-f x.1) := by
      change (∫ t, G t x ∂(V univ)⁻¹ • V) = _
      rw [integral_smul_measure, hV, ENNReal.toReal_inv, ENNReal.toReal_ofReal hθ.le, smul_eq_mul]
      change θ⁻¹ * (∫ t, (l*θ) * J (gaussianPairRotate t x) ∂V) = _
      rw [integral_const_mul]
      have hFTC : (∫ t, J (gaussianPairRotate t x) ∂V) = f x.2 - f x.1 := by
        rw [← intervalIntegral.integral_of_le hθ.le]
        exact integral_rotation_derivative hf x
      rw [hFTC]
      field_simp
    rw [← hEq, ← ofReal_integral_eq_lintegral_ofReal hieν (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hiν hieν)
  let Ψ (x : E × E) := ENNReal.ofReal (Real.exp ((l*θ)*J x))
  have hΨ : Measurable Ψ := (continuous_const.mul hJ).measurable.exp.ennreal_ofReal
  have hRotate (t : ℝ) : (∫⁻ x, Φ t x ∂μ) = ∫⁻ x, Ψ x ∂μ :=
    (measurePreserving_gaussianPairRotate t).lintegral_comp hΨ
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, Φ t x ∂ν ∂μ := lintegral_mono hJensen
    _ = ∫⁻ t, ∫⁻ x, Φ t x ∂μ ∂ν :=
      lintegral_lintegral_swap (hΦ.comp measurable_swap).aemeasurable
    _ = ∫⁻ x, Ψ x ∂μ := by simp only [hRotate, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ y, Ψ (x,y) ∂stdGaussian E ∂stdGaussian E := lintegral_prod _ hΨ.aemeasurable
    _ ≤ ∫⁻ _ : E, ENNReal.ofReal (Real.exp ((l*θ)^2*L^2/2)) ∂stdGaussian E := lintegral_mono fun x ↦ by
      let w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
      have hw : ‖w‖ ≤ L := ((InnerProductSpace.toDual ℝ E).symm.norm_map _).le.trans (hBound x)
      have hF := integrable_and_integral_exp_stdGaussian_inner w (l*θ)
      have hE (y : E) : Ψ (x,y) = ENNReal.ofReal (Real.exp ((l*θ) * ⟪w,y⟫_ℝ)) := by
        unfold Ψ J
        rw [InnerProductSpace.toDual_symm_apply]
      simp_rw [hE]
      rw [← ofReal_integral_eq_lintegral_ofReal hF.1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hF.2]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)) (by norm_num)))
    _ = _ := by simp only [lintegral_const,measure_univ,mul_one, θ]

private theorem lipschitzWith_normedBump_convolution {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (φ : ContDiffBump (0 : E)) :
    LipschitzWith L (φ.normed (Measure.addHaar : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] f) := by
  let μ : Measure E := Measure.addHaar
  let b := φ.normed μ
  let Lmap : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hκ := φ.hasCompactSupport_normed (μ := μ)
  have hBc : Continuous b := φ.continuous_normed
  have hI (x : E) : Integrable (fun t ↦ b t * f (x-t)) μ :=
    hκ.convolutionExists_left_of_continuous_right Lmap hBc.locallyIntegrable hf.continuous x
  have hB := φ.integrable_normed (μ := μ)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, dist_eq_norm]
  change ‖(∫ t, b t * f (x-t) ∂μ) - (∫ t, b t * f (y-t) ∂μ)‖ ≤ (L:ℝ)*‖x-y‖
  rw [← integral_sub (hI x) (hI y)]
  refine (norm_integral_le_of_norm_le (hB.mul_const ((L:ℝ)*‖x-y‖))
    (ae_of_all _ fun t ↦ ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
    have h := hf.dist_le_mul (x-t) (y-t)
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using h
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The Gaussian rotation bound applies to every Lipschitz function.
The smoothing preserves the Lipschitz constant before taking the limit. -/
theorem lintegral_exp_sub_le_stdGaussian {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (l : ℝ) :
    (∫⁻ x : E × E, ENNReal.ofReal (Real.exp (l*(f x.2-f x.1)))
      ∂(stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2*(L:ℝ)^2/2)) := by
  let μ : Measure E := Measure.addHaar
  let r (n : ℕ) : ℝ := (1/2)^n
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  let φ (n : ℕ) : ContDiffBump (0 : E) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let g (n : ℕ) := (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hgc (n : ℕ) : ContDiff ℝ 1 (g n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hf.continuous.locallyIntegrable
  have hgf (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ)
      (φ := φ) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hf.continuous x
  let F (n : ℕ) (x : E × E) := ENNReal.ofReal (Real.exp (l*(g n x.2-g n x.1)))
  have hFm (n : ℕ) : Measurable (F n) :=
    ((measurable_const.mul (((hgc n).continuous.measurable.comp measurable_snd).sub
      ((hgc n).continuous.measurable.comp measurable_fst))).exp).ennreal_ofReal
  have hlim (x : E × E) : liminf (fun n ↦ F n x) atTop =
      ENNReal.ofReal (Real.exp (l*(f x.2-f x.1))) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (((hgf x.2).sub (hgf x.1)).const_mul l))
    exact ht.liminf_eq
  simp_rw [← hlim]
  refine (lintegral_liminf_le hFm).trans ?_
  apply liminf_le_of_frequently_le'
  exact (Eventually.of_forall fun n ↦ lintegral_exp_sub_le_stdGaussian_of_contDiff (hgc n)
    (fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_normedBump_convolution hf (φ n))) l).frequently

/-- A Gaussian set with positive probability bounds the tails of the
distance to that set, with constants independent of dimension. -/
theorem measure_mul_measure_le_gaussian_infDist (A : Set E) (hA : MeasurableSet A)
    (r : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    stdGaussian E A * stdGaussian E {x | r ≤ Metric.infDist x A} ≤
      ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2/2-l*r)) := by
  let μ := stdGaussian E
  let B : Set E := {x | r ≤ Metric.infDist x A}
  let F (x : E × E) := ENNReal.ofReal (Real.exp (l * (Metric.infDist x.2 A-Metric.infDist x.1 A)))
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (Metric.lipschitz_infDist_pt A).continuous.measurable
  have hExp : ENNReal.ofReal (Real.exp (l*r)) ≠ 0 := by positivity
  have hInt : (∫⁻ x, F x ∂μ.prod μ) ≤ ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2/2)) := by
    simpa only [F, NNReal.coe_one, one_pow, mul_one] using
      lintegral_exp_sub_le_stdGaussian (Metric.lipschitz_infDist_pt A) l
  have hLow : ENNReal.ofReal (Real.exp (l*r)) * (μ.prod μ) (A ×ˢ B) ≤
      ∫⁻ x, F x ∂μ.prod μ := by
    rw [← lintegral_indicator_const (hA.prod hB)]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ A ×ˢ B
    · rw [indicator_of_mem hx]
      obtain ⟨hx,hy⟩ := hx
      change r ≤ Metric.infDist x.2 A at hy
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        rw [Metric.infDist_zero_of_mem hx, sub_zero]
        exact mul_le_mul_of_nonneg_left hy hl))
    · rw [indicator_of_notMem hx]
      exact bot_le
  rw [Measure.prod_prod] at hLow
  have h : μ A * μ B ≤ ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2/2)) /
      ENNReal.ofReal (Real.exp (l*r)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hExp) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rw [mul_comm]; exact hLow.trans hInt)
  rwa [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub] at h

end HalfSpaceKPZ
