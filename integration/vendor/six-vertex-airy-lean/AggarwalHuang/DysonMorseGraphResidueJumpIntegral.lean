import AggarwalHuang.DysonMorseGraphResidueJumpGeometry
import AggarwalHuang.DysonGraphResidueJumpKernel
import AggarwalHuang.DysonMorseGraphResiduePointData

/-! # The actual weighted jump kernel in the reversed local Morse frame -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def dysonMorseSignedGraphResidueJumpKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (eW f₁ f₂ : Bool) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  dysonConjugateIf eW (deriv (dysonMorseRay G₂ e) p.1)*
    dysonConjugateIf f₁ (deriv (dysonMorseRay G₁ (I*d)) p.2.1)*
    dysonConjugateIf f₂ (deriv (dysonMorseRay G₂ (I*e)) p.2.2)*
      dysonSignedGraphResidueJumpPointKernel x GB t a b
        (dysonMorseRay G₂ e p.1) (dysonMorseRay G₁ (I*d) p.2.1) (dysonMorseRay G₂ (I*e) p.2.2) eW f₁ f₂

theorem dysonMorse_graph_residue_jump_measurable_and_point_bound {m : ℕ}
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
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (GB : VerticalGraph)
    (hBudget₁ : ‖dysonSaddleHessian x u₁ v₁‖*(4*ρ)^2 ≤ 1/10)
    (hBudget₂ : ‖dysonSaddleHessian x u₂ v₂‖*(4*ρ)^2 ≤ 1/10)
    (eW f₁ f₂ : Bool) :
    let K := dysonMorseSignedGraphResidueJumpKernel x GB t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) G₁ G₂ d e eW f₁ f₂
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    AEStronglyMeasurable K (μ.prod (μ.prod μ)) ∧
      ∀ p ∈ Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),
        dysonMorseRay G₂ e p.1 ≠ dysonMorseRay G₁ (I*d) p.2.1 →
        dysonMorseRay G₂ e p.1 ≠ dysonMorseRay G₂ (I*e) p.2.2 →
        dysonMorseRay G₁ (I*d) p.2.1 ≠ dysonMorseRay G₂ (I*e) p.2.2 →
        ‖K p‖ ≤ 243/(‖dysonMorseRay G₂ e p.1-dysonMorseRay G₁ (I*d) p.2.1‖*
          ‖dysonMorseRay G₂ e p.1-dysonMorseRay G₂ (I*e) p.2.2‖*
          ‖dysonMorseRay G₁ (I*d) p.2.1-dysonMorseRay G₂ (I*e) p.2.2‖) := by
  intro K μ
  let J := Icc (-ρ) ρ
  let S := J ×ˢ (J ×ˢ J)
  let W := dysonMorseRay G₂ e
  let Z₁ := dysonMorseRay G₁ (I*d)
  let Z₂ := dysonMorseRay G₂ (I*e)
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hd
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₁ : ContinuousOn Z₁ J := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₂ : ContinuousOn Z₂ J := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hMapC : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (W p.1,(Z₁ p.2.1,Z₂ p.2.2))) S :=
    (hW.comp continuous_fst.continuousOn (fun _ (hp : _ ∈ S) => hp.1)).prodMk
      ((hZ₁.comp continuous_snd.fst.continuousOn (fun _ (hp : _ ∈ S) => hp.2.1)).prodMk
        (hZ₂.comp continuous_snd.snd.continuousOn (fun _ (hp : _ ∈ S) => hp.2.2)))
  have hMapM : AEMeasurable (fun p : ℝ × (ℝ × ℝ) => (W p.1,(Z₁ p.2.1,Z₂ p.2.2))) (μ.prod (μ.prod μ)) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact (hMapC.aestronglyMeasurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).aemeasurable
  have hPointM := (measurable_dysonSignedGraphResidueJumpPointKernel x GB t
    (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) eW f₁ f₂).comp_aemeasurable hMapM
  have hDW : Measurable (deriv W) := measurable_deriv W
  have hDZ₁ : Measurable (deriv Z₁) := measurable_deriv Z₁
  have hDZ₂ : Measurable (deriv Z₂) := measurable_deriv Z₂
  have hCw := (continuous_dysonConjugateIf eW).measurable
  have hC₁ := (continuous_dysonConjugateIf f₁).measurable
  have hC₂ := (continuous_dysonConjugateIf f₂).measurable
  have hVelM : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      dysonConjugateIf eW (deriv W p.1)*dysonConjugateIf f₁ (deriv Z₁ p.2.1)*dysonConjugateIf f₂ (deriv Z₂ p.2.2)) := by fun_prop
  refine ⟨(hVelM.aemeasurable.mul hPointM).aestronglyMeasurable,?_⟩
  intro p hp hN₁ hN₂ hN₃
  have hReverse : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ ρ := by
    simpa only [norm_sub_rev] using hCenters
  have hData := dysonMorse_graph_residue_local_point_data x ht hv₂ hv₁ hMass₂ hMass₁ G₂ G₁
    hG₂ hG₁ hSrc₂ hSrc₁ hTarget₂ hTarget₁ he hd hρ hρ₂ hρ₁ hReverse hBudget₂ hBudget₁ p hp
  have hPoint := norm_signed_graph_residue_jump_point_le x GB t (dysonGraphEdge t x u₂ v₂)
    (dysonGraphEdge t x u₁ v₁) (hρ.le.trans hData.1.1) (hρ.le.trans hData.1.2.1)
    (hρ.le.trans hData.1.2.2) hN₁ hN₂ hN₃ hData.2.1 hData.2.2.2.1 eW f₁ f₂
  have hVel : ‖dysonConjugateIf eW (deriv W p.1)*dysonConjugateIf f₁ (deriv Z₁ p.2.1)*
      dysonConjugateIf f₂ (deriv Z₂ p.2.2)‖ ≤ 27 := by
    simpa only [norm_mul,norm_dysonConjugateIf] using hData.2.2.2.2
  have hNorm : ‖K p‖=‖dysonConjugateIf eW (deriv W p.1)*dysonConjugateIf f₁ (deriv Z₁ p.2.1)*
      dysonConjugateIf f₂ (deriv Z₂ p.2.2)‖*
    ‖dysonSignedGraphResidueJumpPointKernel x GB t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁)
      (W p.1) (Z₁ p.2.1) (Z₂ p.2.2) eW f₁ f₂‖ := norm_mul _ _
  rw [hNorm]
  have h := mul_le_mul hVel hPoint (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 27)
  exact h.trans_eq (by simp only [div_eq_mul_inv,mul_inv];ring)

end
end AggarwalHuang
