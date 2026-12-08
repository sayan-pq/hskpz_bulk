import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel
import AggarwalHuang.DysonMorseGraphResiduePointData
import AggarwalHuang.DysonMorseTriplePoleMoments

/-! # Every reflected analytic graph–residue local triple has a uniform genuine integral -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def dysonMorseSignedGraphResidueAnalyticKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (eW f₁ f₂ : Bool) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  dysonConjugateIf eW (deriv (dysonMorseRay G₁ d) p.1)*
    dysonConjugateIf f₁ (deriv (dysonMorseRay G₂ (I*e)) p.2.1)*
    dysonConjugateIf f₂ (deriv (dysonMorseRay G₁ (I*d)) p.2.2)*
      dysonSignedGraphResidueAnalyticPointKernel x GB t a b
        (dysonMorseRay G₁ d p.1) (dysonMorseRay G₂ (I*e) p.2.1) (dysonMorseRay G₁ (I*d) p.2.2) eW f₁ f₂

theorem dysonMorse_signed_graph_residue_analytic_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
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
    (GB : VerticalGraph)
    (hBudget₁ : ‖dysonSaddleHessian x u₁ v₁‖*(4*ρ)^2 ≤ 1/10)
    (hBudget₂ : ‖dysonSaddleHessian x u₂ v₂‖*(4*ρ)^2 ≤ 1/10)
    (eW f₁ f₂ : Bool) :
    let K := dysonMorseSignedGraphResidueAnalyticKernel x GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) G₁ G₂ d e eW f₁ f₂
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    Integrable K (μ.prod (μ.prod μ)) ∧ (∫ p,‖K p‖ ∂μ.prod (μ.prod μ)) ≤ 3000000 := by
  intro K μ
  let J := Icc (-ρ) ρ
  let S := J ×ˢ (J ×ˢ J)
  let W := dysonMorseRay G₁ d
  let Z₁ := dysonMorseRay G₂ (I*e)
  let Z₂ := dysonMorseRay G₁ (I*d)
  let U := curvedSharedPoleBoxKernel W Z₁ Z₂
  let V₁ (p : ℝ × (ℝ × ℝ)) := ‖W p.1-Z₁ p.2.1‖⁻¹
  let V₂ (p : ℝ × (ℝ × ℝ)) := ‖W p.1-Z₂ p.2.2‖⁻¹
  let A := 1944*‖dysonSaddleHessian x u₂ v₂‖*ρ
  let B := 324/ρ^2
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₁ : ContinuousOn Z₁ J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hρ₂
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₂ : ContinuousOn Z₂ J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hρ₁
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hMapC : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (W p.1,(Z₁ p.2.1,Z₂ p.2.2))) S :=
    (hW.comp continuous_fst.continuousOn (fun _ (hp : _ ∈ S) => hp.1)).prodMk
      ((hZ₁.comp continuous_snd.fst.continuousOn (fun _ (hp : _ ∈ S) => hp.2.1)).prodMk
        (hZ₂.comp continuous_snd.snd.continuousOn (fun _ (hp : _ ∈ S) => hp.2.2)))
  have hMapM : AEMeasurable (fun p : ℝ × (ℝ × ℝ) => (W p.1,(Z₁ p.2.1,Z₂ p.2.2))) (μ.prod (μ.prod μ)) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (hMapC.aestronglyMeasurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).aemeasurable
  have hPointM := (measurable_dysonSignedGraphResidueAnalyticPointKernel x GB t
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) eW f₁ f₂).comp_aemeasurable hMapM
  have hDW : Measurable (deriv W) := measurable_deriv W
  have hDZ₁ : Measurable (deriv Z₁) := measurable_deriv Z₁
  have hDZ₂ : Measurable (deriv Z₂) := measurable_deriv Z₂
  have hCw := (continuous_dysonConjugateIf eW).measurable
  have hC₁ := (continuous_dysonConjugateIf f₁).measurable
  have hC₂ := (continuous_dysonConjugateIf f₂).measurable
  have hVelM : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      dysonConjugateIf eW (deriv W p.1)*dysonConjugateIf f₁ (deriv Z₁ p.2.1)*dysonConjugateIf f₂ (deriv Z₂ p.2.2)) := by fun_prop
  have hKM : AEStronglyMeasurable K (μ.prod (μ.prod μ)) := (hVelM.aemeasurable.mul hPointM).aestronglyMeasurable
  obtain ⟨hU,hUB⟩ := dysonMorse_shared_descent_poles_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  obtain ⟨⟨hV₁,hV₁B⟩,⟨hV₂,hV₂B⟩,hNe⟩ := dysonMorse_triple_single_pole_moments x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hAE : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p ∈ S := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have hDom : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),‖K p‖ ≤ A*U p+B*(V₁ p+V₂ p) := by
    filter_upwards [hAE,hNe] with p hp hN
    have hData := dysonMorse_graph_residue_local_point_data x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
      hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hdU he hρ hρ₁ hρ₂ hCenters hBudget₁ hBudget₂ p hp
    have hPoint := norm_signed_graph_residue_analytic_point_le x GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) hρ hData.1.1 hData.1.2.1 hData.1.2.2 hN.1 hN.2
      hData.2.1 hData.2.2.1 hData.2.2.2.1 eW f₁ f₂
    have hVel : ‖dysonConjugateIf eW (deriv W p.1)*dysonConjugateIf f₁ (deriv Z₁ p.2.1)*
        dysonConjugateIf f₂ (deriv Z₂ p.2.2)‖ ≤ 27 := by
      simpa only [norm_mul,norm_dysonConjugateIf] using hData.2.2.2.2
    have hNorm : ‖K p‖=‖dysonConjugateIf eW (deriv W p.1)*dysonConjugateIf f₁ (deriv Z₁ p.2.1)*
        dysonConjugateIf f₂ (deriv Z₂ p.2.2)‖*
      ‖dysonSignedGraphResidueAnalyticPointKernel x GB t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        (W p.1) (Z₁ p.2.1) (Z₂ p.2.2) eW f₁ f₂‖ := norm_mul _ _
    rw [hNorm]
    have h := mul_le_mul hVel hPoint (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 27)
    exact h.trans_eq (by dsimp only [A,B,U,V₁,V₂,curvedSharedPoleBoxKernel];ring)
  let D (p : ℝ × (ℝ × ℝ)) := A*U p+B*(V₁ p+V₂ p)
  have hDI : Integrable D (μ.prod (μ.prod μ)) := (hU.const_mul A).add ((hV₁.add hV₂).const_mul B)
  have hI : Integrable K (μ.prod (μ.prod μ)) := hDI.mono' hKM hDom
  refine ⟨hI,?_⟩
  have hBound := integral_mono_ae hI.norm hDI hDom
  have hAdd := integral_add (hU.const_mul A) ((hV₁.add hV₂).const_mul B)
  have hInner := integral_add hV₁ hV₂
  simp only [Pi.add_apply] at hAdd hInner
  change (∫ p,‖K p‖ ∂μ.prod (μ.prod μ)) ≤ ∫ p,A*U p+B*(V₁ p+V₂ p) ∂μ.prod (μ.prod μ) at hBound
  rw [hAdd,integral_const_mul,integral_const_mul,hInner] at hBound
  have hA0 : 0 ≤ A := by dsimp only [A];positivity
  have hB0 : 0 ≤ B := by dsimp only [B];positivity
  have hScaledU := mul_le_mul_of_nonneg_left hUB hA0
  have hScaledV := mul_le_mul_of_nonneg_left (add_le_add hV₁B hV₂B) hB0
  have hVExact : B*(1500*ρ^2+1500*ρ^2)=972000 := by dsimp only [B];field_simp;norm_num
  rw [hVExact] at hScaledV
  dsimp only [A] at hBound hScaledU
  nlinarith only [hBound,hScaledU,hScaledV,hBudget₂]

end
end AggarwalHuang
