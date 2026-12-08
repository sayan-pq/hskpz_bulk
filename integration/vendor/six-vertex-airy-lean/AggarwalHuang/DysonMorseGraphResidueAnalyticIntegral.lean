import AggarwalHuang.DysonGraphResidueAnalyticPointKernel
import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.DysonLocalGaussianDividedDifference
import AggarwalHuang.DysonResidueCoreDividedDifference
import AggarwalHuang.DysonMorseCoreScaleRange

/-! # Genuine local triple integration of the analytic graph–residue term -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

def dysonMorseGraphResidueAnalyticKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  deriv (dysonMorseRay G₁ d) p.1*deriv (dysonMorseRay G₂ (I*e)) p.2.1*
    deriv (dysonMorseRay G₁ (I*d)) p.2.2*
      dysonGraphResidueAnalyticPointKernel x GB t a b
        (dysonMorseRay G₁ d p.1) (dysonMorseRay G₂ (I*e) p.2.1) (dysonMorseRay G₁ (I*d) p.2.2)

section
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)

include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters

theorem dysonMorse_shared_descent_poles_integrable_integral_le :
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    let U := curvedSharedPoleBoxKernel (dysonMorseRay G₁ d)
      (dysonMorseRay G₂ (I*e)) (dysonMorseRay G₁ (I*d))
    Integrable U (μ.prod (μ.prod μ)) ∧ (∫ p,U p ∂μ.prod (μ.prod μ)) ≤ 135000*ρ := by
  intro μ U
  obtain ⟨a,b,-,-,h11,h12,-,-⟩ := exists_dysonMorse_fourPole_planar_majorants x ht hv₁ hv₂
    hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁
    (S := Icc (-ρ) ρ) id continuous_id (fun _ hp => abs_le.mpr (mem_Icc.mp hp))
  have hZ₁ := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hρ₂
    (S := Icc (-ρ) ρ) id continuous_id (fun _ hp => abs_le.mpr (mem_Icc.mp hp))
  have hZ₂ := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hρ₁
    (S := Icc (-ρ) ρ) id continuous_id (fun _ hp => abs_le.mpr (mem_Icc.mp hp))
  exact integrable_curvedSharedPoleBoxKernel_and_integral_le hρ _ _ _ hW hZ₁ hZ₂ a b 0 0 h11
    (by intro p hp q hq;simpa only [sub_zero] using h12 p hp q hq)

theorem dysonMorse_graph_residue_analytic_integrable_integral_norm_le
    (GB : VerticalGraph)
    (hBudget₁ : ‖dysonSaddleHessian x u₁ v₁‖*(4*ρ)^2 ≤ 1/10)
    (hBudget₂ : ‖dysonSaddleHessian x u₂ v₂‖*(4*ρ)^2 ≤ 1/10) :
    let F := dysonMorseGraphResidueAnalyticKernel x GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) G₁ G₂ d e
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    Integrable F (μ.prod (μ.prod μ)) ∧ (∫ p,‖F p‖ ∂μ.prod (μ.prod μ)) ≤ 2000000 := by
  intro F μ
  let J := Icc (-ρ) ρ
  let S := J ×ˢ (J ×ˢ J)
  let W := dysonMorseRay G₁ d
  let Z₁ := dysonMorseRay G₂ (I*e)
  let Z₂ := dysonMorseRay G₁ (I*d)
  let U := curvedSharedPoleBoxKernel W Z₁ Z₂
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁
    (S := Icc (-ρ) ρ) id continuous_id (fun _ hp => abs_le.mpr (mem_Icc.mp hp))
  have hZ₁ : ContinuousOn Z₁ J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hρ₂
    (S := Icc (-ρ) ρ) id continuous_id (fun _ hp => abs_le.mpr (mem_Icc.mp hp))
  have hZ₂ : ContinuousOn Z₂ J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hρ₁
    (S := Icc (-ρ) ρ) id continuous_id (fun _ hp => abs_le.mpr (mem_Icc.mp hp))
  have hMapW : MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) S J := fun _ hp => hp.1
  have hMapZ₁ : MapsTo (fun p : ℝ × (ℝ × ℝ) => p.2.1) S J := fun _ hp => hp.2.1
  have hMapZ₂ : MapsTo (fun p : ℝ × (ℝ × ℝ) => p.2.2) S J := fun _ hp => hp.2.2
  have hMapC : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (W p.1,(Z₁ p.2.1,Z₂ p.2.2))) S :=
    (hW.comp continuous_fst.continuousOn hMapW).prodMk
      ((hZ₁.comp continuous_snd.fst.continuousOn hMapZ₁).prodMk
        (hZ₂.comp continuous_snd.snd.continuousOn hMapZ₂))
  have hMapM : AEMeasurable (fun p : ℝ × (ℝ × ℝ) => (W p.1,(Z₁ p.2.1,Z₂ p.2.2)))
      (μ.prod (μ.prod μ)) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (hMapC.aestronglyMeasurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).aemeasurable
  have hKMeas := (measurable_dysonGraphResidueAnalyticPointKernel x GB t
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)).comp_aemeasurable hMapM
  have hDW : Measurable (deriv W) := measurable_deriv W
  have hDZ₁ : Measurable (deriv Z₁) := measurable_deriv Z₁
  have hDZ₂ : Measurable (deriv Z₂) := measurable_deriv Z₂
  have hVMeas : Measurable (fun p : ℝ × (ℝ × ℝ) => deriv W p.1*deriv Z₁ p.2.1*deriv Z₂ p.2.2) := by fun_prop
  have hFMeas : AEStronglyMeasurable F (μ.prod (μ.prod μ)) :=
    (hVMeas.aemeasurable.mul hKMeas).aestronglyMeasurable
  have hAE : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p ∈ S := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have hDom (p : ℝ × (ℝ × ℝ)) (hp : p ∈ S) :
      ‖F p‖ ≤ (1944*‖dysonSaddleHessian x u₂ v₂‖*ρ)*U p := by
    have hWPoint := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp.1)
    have hZ₁Point := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hρ₂ (abs_le.mpr hp.2.1)
    have hZ₂Point := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hρ₁ (abs_le.mpr hp.2.2)
    change ‖W p.1-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hWPoint
    change ‖Z₁ p.2.1-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hZ₁Point
    change ‖Z₂ p.2.2-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hZ₂Point
    have hCross := norm_sub_le_norm_sub_add_norm_sub (Z₂ p.2.2) (stieltjesSpectralPoint u₁ v₁)
      (stieltjesSpectralPoint u₂ v₂)
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)] at hCross
    have hBig₁ : 4*ρ ≤ v₁/400 := by linarith only [hρ₁,hv₁]
    have hBig₂ : 4*ρ ≤ v₂/400 := by linarith only [hρ₂,hv₂]
    have hGauge := dyson_local_gaussian_ratio_norm_le_three x ht hv₁ hMass₁ hBig₁ hBudget₁
      (by change ‖W p.1-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*ρ;linarith only [hWPoint,hρ])
      (by change ‖Z₂ p.2.2-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*ρ;linarith only [hZ₂Point,hρ])
    have hDD := norm_dslope_gaussianInverseHeat_div_le_local_linear x ht hv₂ hMass₂
      (by positivity : 0 ≤ 4*ρ) hBig₂ hBudget₂
      (show ‖Z₂ p.2.2-stieltjesSpectralPoint u₂ v₂‖ ≤ 4*ρ by linarith only [hCross,hZ₂Point,hCenters,hρ])
      (show ‖Z₁ p.2.1-stieltjesSpectralPoint u₂ v₂‖ ≤ 4*ρ by linarith only [hZ₁Point,hρ])
    change ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
      (Z₂ p.2.2) (Z₁ p.2.1)/gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
        (dysonGraphEdge t x u₂ v₂) (Z₁ p.2.1)‖ ≤ _ at hDD
    rw [gaussianAnalyticDividedDifference_symm] at hDD
    have hPoint := norm_dysonGraphResidueAnalyticPointKernel_le x GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) (W p.1) (Z₁ p.2.1) (Z₂ p.2.2) hGauge hDD
    obtain ⟨D₁,hD₁,hD₁B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp.1)
    obtain ⟨D₂,hD₂,hD₂B⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hρ₂ (abs_le.mpr hp.2.1)
    obtain ⟨D₃,hD₃,hD₃B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hρ₁ (abs_le.mpr hp.2.2)
    have hV : ‖deriv W p.1*deriv Z₁ p.2.1*deriv Z₂ p.2.2‖ ≤ 27 := by
      rw [hD₁.deriv,hD₂.deriv,hD₃.deriv,norm_mul,norm_mul]
      nlinarith only [mul_le_mul hD₁B hD₂B (norm_nonneg D₂) (by norm_num : (0:ℝ) ≤ 3),hD₃B,
        mul_le_mul (mul_le_mul hD₁B hD₂B (norm_nonneg D₂) (by norm_num : (0:ℝ) ≤ 3)) hD₃B
          (norm_nonneg D₃) (by norm_num : (0:ℝ) ≤ 3*3)]
    have hNorm : ‖F p‖=‖deriv W p.1*deriv Z₁ p.2.1*deriv Z₂ p.2.2‖*
      ‖dysonGraphResidueAnalyticPointKernel x GB t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        (W p.1) (Z₁ p.2.1) (Z₂ p.2.2)‖ := norm_mul _ _
    rw [hNorm]
    have h := mul_le_mul hV hPoint (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 27)
    exact h.trans_eq (by dsimp only [U,curvedSharedPoleBoxKernel];ring)
  obtain ⟨hU,hUB⟩ := dysonMorse_shared_descent_poles_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  let A := 1944*‖dysonSaddleHessian x u₂ v₂‖*ρ
  have hMajor : Integrable (fun p => A*U p) (μ.prod (μ.prod μ)) := hU.const_mul A
  have hI : Integrable F (μ.prod (μ.prod μ)) := hMajor.mono' hFMeas (hAE.mono hDom)
  refine ⟨hI,?_⟩
  have hBound := integral_mono_ae hI.norm hMajor (hAE.mono hDom)
  rw [integral_const_mul] at hBound
  have h := mul_le_mul_of_nonneg_left hUB (show 0 ≤ A by dsimp only [A];positivity)
  dsimp only [A] at hBound h
  nlinarith only [hBound,h,hBudget₂]

end
end
end AggarwalHuang
