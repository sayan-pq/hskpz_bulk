import AggarwalHuang.StieltjesConvolutionTransform

/-!
# The continuous density of semicircle convolution
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- The density prescribed by the real-axis trace of the subordinated Stieltjes transform. -/
def semicircleConvolutionDensity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : ℝ :=
  (semicircleSubordinationTransform μ hμ hτ (x:ℂ)).im / Real.pi

theorem continuous_semicircleConvolutionDensity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (semicircleConvolutionDensity μ hμ hτ) :=
  (Complex.continuous_im.comp ((continuous_semicircleSubordinationTransform μ hμ hτ).comp
    Complex.continuous_ofReal)).div_const _

theorem semicircleConvolutionDensity_eq_verticalRoot
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    semicircleConvolutionDensity μ hμ hτ x =
      stieltjesVerticalRoot μ τ⁻¹ (stieltjesSubordinationReal μ hμ hτ (x:ℂ))/(τ*Real.pi) := by
  rw [semicircleConvolutionDensity,im_semicircleSubordinationTransform_ofReal,stieltjesSubordination]
  simp only [Complex.ofReal_im,lt_self_iff_false,if_false,stieltjesBoundaryPoint,stieltjesSpectralPoint_im,div_div]

theorem semicircleConvolutionDensity_nonneg
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    0 ≤ semicircleConvolutionDensity μ hμ hτ x := by
  rw [semicircleConvolutionDensity_eq_verticalRoot]
  exact div_nonneg (stieltjesVerticalRoot_nonneg μ _ _) (mul_nonneg hτ.le Real.pi_pos.le)

theorem norm_semicircleConvolutionDensity_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ‖semicircleConvolutionDensity μ hμ hτ x‖ ≤ ((τ⁻¹+μ.real univ)/2)/Real.pi := by
  rw [semicircleConvolutionDensity,norm_div,Real.norm_of_nonneg Real.pi_pos.le]
  exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans
    (norm_semicircleSubordinationTransform_le μ hμ hτ _)) Real.pi_pos.le

private theorem stieltjesVerticalRoot_zero_of_support_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ R L E : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (hL : 0 < L) (hm : τ*μ.real univ < L^2)
    (hE : R+L ≤ |E|) : stieltjesVerticalRoot μ τ⁻¹ E = 0 := by
  by_contra hn
  let v := stieltjesVerticalRoot μ τ⁻¹ E
  have hv : 0 < v := lt_of_le_of_ne (stieltjesVerticalRoot_nonneg μ _ _) (Ne.symm hn)
  have hEq := stieltjesHeightIntegral_verticalRoot_eq hv
  have hJ : stieltjesHeightIntegral μ E v ≤ μ.real univ*(L^2)⁻¹ := by
    calc
      _ ≤ ∫ _ : ℝ, (L^2)⁻¹ ∂μ := by
        apply integral_mono_ae (integrable_stieltjesHeightKernel μ E hv) (integrable_const _)
        filter_upwards [hR] with x hx
        have hDist : L ≤ |x-E| := by
          have h := abs_sub_abs_le_abs_sub E x
          rw [abs_sub_comm E x] at h
          linarith only [h,hE,hx]
        have hSquare : L^2 ≤ (x-E)^2 := by
          rw [← sq_abs (x-E)]
          exact pow_le_pow_left₀ hL.le hDist 2
        unfold stieltjesQuadraticDenominator
        rw [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hSquare,sq_nonneg v])
      _ = _ := by rw [integral_const,smul_eq_mul]
  rw [hEq] at hJ
  have hC : μ.real univ*(L^2)⁻¹ < τ⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_lt_div_iff₀ (by positivity) hτ,one_mul,mul_comm]
    exact hm
  exact (not_lt_of_ge hJ) hC

theorem exists_semicircleConvolutionDensity_vanishes
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) :
    ∃ S : ℝ, ∀ x : ℝ, S ≤ |x| → semicircleConvolutionDensity μ hμ hτ x = 0 := by
  let C := τ*((τ⁻¹+μ.real univ)/2)
  let L := 1+τ*μ.real univ
  have hL : 0 < L := by dsimp [L]; positivity
  have hm : τ*μ.real univ < L^2 := by
    dsimp [L]
    nlinarith only [sq_nonneg (τ*μ.real univ),mul_nonneg hτ.le (measureReal_nonneg (μ := μ) (s := univ))]
  refine ⟨R+L+C,fun x hx => ?_⟩
  let w := stieltjesSubordination μ hμ hτ (x:ℂ)
  let E := stieltjesSubordinationReal μ hμ hτ (x:ℂ)
  have hW : w.re = E := by
    dsimp only [w]
    rw [stieltjesSubordination_eq_closedPoint]
    simp [stieltjesClosedPoint,E]
  have hD : |x-E| ≤ C := by
    rw [abs_sub_comm,← hW]
    exact (by simpa only [Complex.sub_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm (w-(x:ℂ)) : |w.re-x| ≤ ‖w-(x:ℂ)‖).trans
      (norm_stieltjesSubordination_sub_le μ hμ hτ (by simp : 0 ≤ (x:ℂ).im))
  have hE : R+L ≤ |E| := by linarith only [hx,hD,abs_sub_abs_le_abs_sub x E]
  rw [semicircleConvolutionDensity_eq_verticalRoot,stieltjesVerticalRoot_zero_of_support_bound μ hτ hR hL hm hE,zero_div]

theorem hasCompactSupport_semicircleConvolutionDensity
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) : HasCompactSupport (semicircleConvolutionDensity μ hμ hτ) := by
  obtain ⟨S,hS⟩ := exists_semicircleConvolutionDensity_vanishes μ hμ hτ hR
  refine (isCompact_Icc (a := -S) (b := S)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  intro x hx
  have h : |x| < S := lt_of_not_ge fun h => hx (hS x h)
  exact abs_le.mp h.le

/-- The measure with the continuous density prescribed by semicircle subordination. -/
def semicircleFreeConvolutionMeasure
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (semicircleConvolutionDensity μ hμ hτ x))

theorem isFiniteMeasure_semicircleFreeConvolutionMeasure
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) : IsFiniteMeasure (semicircleFreeConvolutionMeasure μ hμ hτ) :=
  isFiniteMeasure_withDensity_ofReal ((continuous_semicircleConvolutionDensity μ hμ hτ).integrable_of_hasCompactSupport
    (hasCompactSupport_semicircleConvolutionDensity μ hμ hτ hR)).hasFiniteIntegral

theorem ae_supportBound_semicircleFreeConvolutionMeasure
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) :
    ∃ S : ℝ, ∀ᵐ x : ℝ ∂(semicircleFreeConvolutionMeasure μ hμ hτ), |x| ≤ S := by
  obtain ⟨S,hS⟩ := exists_semicircleConvolutionDensity_vanishes μ hμ hτ hR
  refine ⟨S,ae_iff.mpr ?_⟩
  simp only [not_le,semicircleFreeConvolutionMeasure]
  have hM : MeasurableSet {x : ℝ | S < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [withDensity_apply _ hM]
  exact (setLIntegral_eq_zero_iff hM
    (continuous_semicircleConvolutionDensity μ hμ hτ).measurable.ennreal_ofReal).mpr
    (ae_of_all _ fun x hx => by rw [hS x hx.le,ENNReal.ofReal_zero])

end

end AggarwalHuang
