import AggarwalHuang.StieltjesZeroHeight
import AggarwalHuang.StieltjesCharacteristicOrder

/-!
# The Stieltjes transform on the closed characteristic boundary
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

theorem norm_stieltjes_resolvent_sq (w : ℂ) (x : ℝ) :
    ‖((x:ℂ)-w)⁻¹‖^2 = (stieltjesQuadraticDenominator w x)⁻¹ := by
  rw [norm_inv,inv_pow,Complex.sq_norm,normSq_sub_real_eq_stieltjesQuadraticDenominator]

theorem norm_stieltjesTransform_sub_le_of_square_bounds
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w₁ w₂ : ℂ} {C : ℝ}
    (h₁ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₁ ≠ 0) (h₂ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₂ ≠ 0)
    (hI₁ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₁)⁻¹‖^2) μ)
    (hI₂ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₂)⁻¹‖^2) μ)
    (hJ₁ : (∫ x, ‖((x:ℂ)-w₁)⁻¹‖^2 ∂μ) ≤ C)
    (hJ₂ : (∫ x, ‖((x:ℂ)-w₂)⁻¹‖^2 ∂μ) ≤ C) :
    ‖stieltjesTransform μ w₂-stieltjesTransform μ w₁‖ ≤ C*‖w₂-w₁‖ := by
  let a (x : ℝ) : ℂ := ((x:ℂ)-w₁)⁻¹
  let b (x : ℝ) : ℂ := ((x:ℂ)-w₂)⁻¹
  have ha : MemLp a 2 μ := (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable).mpr hI₁
  have hb : MemLp b 2 μ := (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable).mpr hI₂
  have hA := ha.integrable one_le_two
  have hB := hb.integrable one_le_two
  have hP : Integrable (fun x => a x*b x) μ := ha.integrable_mul hb
  have hP' : Integrable (fun x => (‖a x‖^2+‖b x‖^2)/2) μ :=
    ((show Integrable (fun x => ‖a x‖^2) μ from hI₁).add
      (show Integrable (fun x => ‖b x‖^2) μ from hI₂)).div_const _
  have hL : ‖∫ x, a x*b x ∂μ‖ ≤ C := by
    refine ((norm_integral_le_integral_norm _).trans (integral_mono hP.norm hP' ?_)).trans ?_
    · intro x
      change ‖a x*b x‖ ≤ (‖a x‖^2+‖b x‖^2)/2
      rw [norm_mul]
      nlinarith only [sq_nonneg (‖a x‖-‖b x‖)]
    · rw [integral_div,integral_add hI₁ hI₂]
      linarith only [hJ₁,hJ₂]
  rw [stieltjesTransform_sub_eq_resolvent_product μ h₁ h₂ hA hB,norm_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)

theorem norm_stieltjesTransform_le_of_square_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} {C : ℝ}
    (hI : Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ)
    (hJ : (∫ x, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ) ≤ C) :
    ‖stieltjesTransform μ w‖ ≤ (C+μ.real univ)/2 := by
  let a (x : ℝ) : ℂ := ((x:ℂ)-w)⁻¹
  have ha : MemLp a 2 μ := (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable).mpr hI
  have hA := ha.integrable one_le_two
  have hF : Integrable (fun x => (‖a x‖^2+1)/2) μ :=
    ((show Integrable (fun x => ‖a x‖^2) μ from hI).add (integrable_const 1)).div_const _
  change ‖∫ x, stieltjesPowerIntegrand 1 w x ∂μ‖ ≤ _
  simp only [stieltjesPowerIntegrand,pow_one]
  change ‖∫ x, a x ∂μ‖ ≤ _
  refine ((norm_integral_le_integral_norm _).trans (integral_mono hA.norm hF ?_)).trans ?_
  · intro x
    nlinarith only [sq_nonneg (‖a x‖-1)]
  · rw [integral_div,integral_add hI (integrable_const 1),integral_const,smul_eq_mul,mul_one]
    linarith only [hJ]

def stieltjesBoundaryPoint (μ : Measure ℝ) (τ E : ℝ) : ℂ :=
  stieltjesSpectralPoint E (stieltjesVerticalRoot μ τ⁻¹ E)

theorem continuous_stieltjesBoundaryPoint (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) : Continuous (stieltjesBoundaryPoint μ τ) := by
  have hC := continuous_stieltjesVerticalRoot μ hμ (inv_pos.mpr hτ)
  have hR : Continuous (fun y : ℝ => (y:ℂ)) := Complex.continuous_ofReal
  exact hR.add ((hR.comp hC).mul continuous_const)

theorem admissible_stieltjesBoundaryPoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E : ℝ) :
    let w := stieltjesBoundaryPoint μ τ E
    (∀ᵐ x : ℝ ∂μ, (x:ℂ)-w ≠ 0) ∧
    Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ ∧
    (∫ x, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ) ≤ τ⁻¹ := by
  intro w
  let v := stieltjesVerticalRoot μ τ⁻¹ E
  have hv := stieltjesVerticalRoot_nonneg μ τ⁻¹ E
  have hc : 0 < τ⁻¹ := inv_pos.mpr hτ
  rcases hv.eq_or_lt with h₀ | hp
  · have he : v = 0 := h₀.symm
    have hw : w = (E:ℂ) := by unfold w stieltjesBoundaryPoint; rw [show stieltjesVerticalRoot μ τ⁻¹ E = 0 from he]; simp [stieltjesSpectralPoint]
    have hNull := measure_singleton_eq_zero_of_verticalRoot_zero hμ hc he
    have hAvoid : ∀ᵐ x : ℝ ∂μ, x ≠ E := by
      exact ae_iff.mpr (by simpa using hNull)
    have hs := integrable_stieltjesHeightKernel_zero_of_verticalRoot_zero hμ hc he
    have hI : (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) = (fun x => ((x-E)^2)⁻¹) := by
      funext x
      rw [norm_stieltjes_resolvent_sq,hw]
      simp only [stieltjesQuadraticDenominator,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    refine ⟨?_,?_,?_⟩
    · rw [hw]
      filter_upwards [hAvoid] with x hx
      exact sub_ne_zero.mpr (fun he => hx (Complex.ofReal_injective he))
    · rw [hI]
      exact hs.1
    · rw [hI]
      simpa only [stieltjesHeightIntegral,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,
        stieltjesSpectralPoint_im,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using hs.2
  · have hp' : 0 < w.im := by simpa only [w,stieltjesBoundaryPoint,stieltjesSpectralPoint_im] using hp
    refine ⟨ae_of_all _ (fun x => ?_),?_,?_⟩
    · intro he
      have h := congrArg Complex.im he
      simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] at h
      exact hp'.ne' h
    · simp_rw [norm_stieltjes_resolvent_sq]
      exact integrable_stieltjesHeightKernel μ E hp
    · simp_rw [norm_stieltjes_resolvent_sq]
      exact (stieltjesHeightIntegral_verticalRoot_eq hp).le

theorem stieltjesCharacteristic_boundaryPoint_im
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E : ℝ) :
    (stieltjesCharacteristic μ τ (stieltjesBoundaryPoint μ τ E)).im = 0 := by
  let w := stieltjesBoundaryPoint μ τ E
  have hv := stieltjesVerticalRoot_nonneg μ τ⁻¹ E
  have hV : (stieltjesBoundaryPoint μ τ E).im = stieltjesVerticalRoot μ τ⁻¹ E :=
    stieltjesSpectralPoint_im _ _
  change (stieltjesCharacteristic μ τ w).im = 0
  rcases hv.eq_or_lt with h₀ | hp
  · have hw : w.im = 0 := hV.trans h₀.symm
    have hA := (admissible_stieltjesBoundaryPoint μ hμ hτ E).2.1
    let f (x : ℝ) : ℂ := ((x:ℂ)-w)⁻¹
    have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable).mpr hA
    have hI := integral_im (hf.integrable one_le_two)
    have hAbs (x : ℝ) : (f x).im = 0 := by simp [f,Complex.inv_im,hw,Complex.sub_im]
    change (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im at hI
    have hT : (∫ x, f x ∂μ) = stieltjesTransform μ w := by
      simp only [f,stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one]
    rw [hT] at hI
    simp_rw [hAbs,integral_zero] at hI
    simp [stieltjesCharacteristic,Complex.mul_im,hw,← hI]
  · have hp' : 0 < w.im := by rw [hV]; exact hp
    have hJ : (∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) = τ⁻¹ :=
      stieltjesHeightIntegral_verticalRoot_eq hp
    rw [stieltjesCharacteristic,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,stieltjesTransform_im μ hp',hJ]
    rw [mul_left_comm,mul_inv_cancel₀ hτ.ne',mul_one,sub_self]

end

end AggarwalHuang
