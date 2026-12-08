import AggarwalHuang.DysonClosedRadialArmExceptional
import AggarwalHuang.DysonCappedFarCauchyGeometry

/-! # Almost every point of a distinct capped ascent avoids the entire other arc -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_distinct_capped_radial_ascent_ae_avoids_whole_arc
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r₁ r₂ T : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hLeft₁ : Tendsto (fun p => (S₁ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (GA GB : VerticalGraph)
    (C₁ : DysonRealCappedFarArcPair S₁ GA GB r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GB GA r₂ T) (left : Bool)
    (hCapReal : (S₁ (if left then -T else T)).re ≠ (S₂ (if left then -T else T)).re)
    (e f : Bool) :
    ∀ᵐ q ∂volume.restrict (dysonClosedCappedFarInterval r₂ T left),
      ∀ p ∈ dysonClosedCappedFarInterval r₁ T left,
      dysonConjugateIf e ((C₁.selectArc left).path p) ≠
        dysonConjugateIf f ((C₂.selectArc left).path q) := by
  have hProj₁ := dyson_closed_radial_arm_real_projection x ht hv₁ hMass₁ S₁ hS₁ hUpper₁ hPhase₁
    hLeft₁ hRight₁ hr₁ C₁.order left (S₂ (if left then -T else T)).re
  have hProj₂ := dyson_closed_radial_arm_real_projection x ht hv₂ hMass₂ S₂ hS₂ hUpper₂ hPhase₂
    hLeft₂ hRight₂ hr₂ C₂.order left (S₁ (if left then -T else T)).re
  have hRR := dyson_distinct_closed_radial_arm_ae_avoids_whole_curve x ht hv₂ hMass₂ hObs S₁ S₂
    hS₂ hUpper₂ hPhase₁ hPhase₂ hr₂ C₂.order left
  have hCR := ae_affine_cap_avoids_radial_image_of_countable_projection S₂ S₁ hUpper₂ T left
    (dysonClosedRadialArmInterval r₁ T left) hProj₁.2.1
  have hOrd : ∀ᵐ q ∂volume.restrict (dysonClosedCappedFarInterval r₂ T left),
      ∀ p ∈ dysonClosedCappedFarInterval r₁ T left,
        (C₁.selectArc left).path p ≠ (C₂.selectArc left).path q := by
    rw [dysonClosedCappedFarInterval_eq_union C₂.order left,ae_restrict_union_iff]
    constructor
    · filter_upwards [hCR,ae_restrict_mem (by cases left <;> exact measurableSet_Icc)] with q hq hqMem
      intro p hp
      rw [dysonClosedCappedFarInterval_eq_union C₁.order left] at hp
      rcases hp with hp | hp
      · intro he
        have h := congrArg Complex.re he
        rw [C₁.selectArc_cap_path left p hp] at h
        rw [C₂.selectArc_cap_path left q hqMem,dysonFarVerticalCapPath_re,
          dysonFarVerticalCapPath_re] at h
        exact hCapReal h
      · rw [C₁.selectArc_radial_path left p hp,C₂.selectArc_cap_path left q hqMem]
        exact (hq p hp).symm
    · filter_upwards [hRR,hProj₂.2.2,ae_restrict_mem (measurableSet_dysonClosedRadialArmInterval r₂ T left)]
        with q hq hqRe hqMem
      intro p hp
      rw [dysonClosedCappedFarInterval_eq_union C₁.order left] at hp
      rw [C₂.selectArc_radial_path left q hqMem]
      rcases hp with hp | hp
      · intro he
        have h := congrArg Complex.re he
        rw [C₁.selectArc_cap_path left p hp,dysonFarVerticalCapPath_re] at h
        exact hqRe h.symm
      · rw [C₁.selectArc_radial_path left p hp]
        exact hq p
  filter_upwards [hOrd,ae_restrict_mem (by cases left <;> exact measurableSet_Icc)] with q hq hqMem
  intro p hp he
  have hDist := norm_sub_le_norm_conjugateIf_sub
    (C₁.selectArc_weak_upper left p hp) (C₂.selectArc_weak_upper left q hqMem) e f
  rw [he,sub_self,norm_zero] at hDist
  exact hq p hp (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hDist (norm_nonneg _))))

end
end AggarwalHuang
