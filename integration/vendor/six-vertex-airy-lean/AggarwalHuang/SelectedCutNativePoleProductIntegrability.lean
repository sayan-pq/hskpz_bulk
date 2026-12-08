import AggarwalHuang.SelectedPoleOrientation

/-! # Each selected ordinary or reflected native pole product is genuinely integrable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem selected_cut_native_pole_product_integrable
    {a b d f δ σ : ℝ} (hdf : d ≤ f) (G : VerticalGraph)
    (X V : ℝ → ℂ) (hX : Continuous X) (hV : Continuous V)
    (hXU : ∀ r ∈ Icc a b,0 < (X r).im)
    (γ : DysonContourArc d f) (hNonneg : ∀ q ∈ Icc d f,0 ≤ (γ.path q).im)
    (left reflect : Bool)
    (hSide : ∀ q ∈ Icc d f,if left then (γ.path q).re < (G.path (γ.path q).im).re
      else (G.path (γ.path q).im).re < (γ.path q).re) :
    let c := fun r => (if left then verticalGraphCutValue G (X r) else 1-verticalGraphCutValue G (X r))*V r
    IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity c reflect)
      (Icc a b ×ˢ Icc d f) (volume.prod volume) := by
  intro c
  have hCutM : Measurable (fun r => verticalGraphCutValue G (X r)) :=
    (measurable_verticalGraphCutValue G).comp hX.measurable
  have hτM : Measurable (fun r => if left then verticalGraphCutValue G (X r) else 1-verticalGraphCutValue G (X r)) := by
    cases left
    · exact measurable_const.sub hCutM
    · exact hCutM
  have hCM : Measurable c := hτM.mul hV.measurable
  have hτBound (r : ℝ) : ‖if left then verticalGraphCutValue G (X r) else 1-verticalGraphCutValue G (X r)‖ ≤ 1 := by
    cases left
    · change ‖(1:ℂ)-verticalGraphCutValue G (X r)‖ ≤ 1
      rw [norm_sub_rev]
      exact norm_verticalGraphCutValue_sub_one_le_one G (X r)
    · exact norm_verticalGraphCutValue_le_one G (X r)
  have hDom (r : ℝ) : ‖c r‖ ≤ ‖V r‖ := by
    change ‖(if left then verticalGraphCutValue G (X r) else 1-verticalGraphCutValue G (X r))*V r‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hτBound r) (norm_nonneg _)).trans_eq (one_mul _)
  have hVI : IntegrableOn V (Icc a b) volume := hV.continuousOn.integrableOn_compact isCompact_Icc
  have hCI : IntegrableOn c (Icc a b) volume := hVI.norm.mono' hCM.aestronglyMeasurable (ae_of_all _ hDom)
  exact selectedNativePoleProductKernel_integrable hdf G X c γ hX.continuousOn hCI hXU hNonneg left reflect hSide
    (fun r _ hr => selected_cut_weight_weak_opposite_side G X V left r hr)

end
end AggarwalHuang
