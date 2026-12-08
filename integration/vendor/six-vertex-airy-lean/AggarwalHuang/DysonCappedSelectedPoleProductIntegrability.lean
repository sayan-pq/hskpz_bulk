import AggarwalHuang.SelectedCutNativePoleProductIntegrability
import AggarwalHuang.DysonActualCappedGaussianStrip

/-! # Both individual reflected pole terms are integrable on the actual capped far arcs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_capped_far_individual_selected_pole_products_integrable
    {S X V : ℝ → ℂ} {GA GB : VerticalGraph} {r T a b δ σ : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hX : Continuous X) (hV : Continuous V) (hXU : ∀ q ∈ Icc a b,0 < (X q).im)
    (left reflect : Bool) :
    let γ := C.selectArc left
    let cA := fun q => (if left then verticalGraphCutValue GA (X q) else 1-verticalGraphCutValue GA (X q))*V q
    let cB := fun q => (if left then verticalGraphCutValue GB (X q) else 1-verticalGraphCutValue GB (X q))*V q
    let E := Icc a b ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1)
    IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity cA reflect) E (volume.prod volume) ∧
      IntegrableOn (selectedPoleProductKernel δ σ X γ.path γ.velocity cB reflect) E (volume.prod volume) := by
  intro γ cA cB E
  have hOrder : (if left then -T-1 else r) ≤ (if left then -r else T+1) := by
    cases left <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith only [C.order]
  have hNonneg : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),0 ≤ (γ.path q).im := by
    cases left
    · exact fun q hq => (C.right_data q hq).1
    · exact fun q hq => (C.left_data q hq).1
  have hSideA : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      if left then (γ.path q).re < (GA.path (γ.path q).im).re else (GA.path (γ.path q).im).re < (γ.path q).re := by
    cases left
    · exact fun q hq => (C.right_data q hq).2.1
    · exact fun q hq => (C.left_data q hq).2.1
  have hSideB : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      if left then (γ.path q).re < (GB.path (γ.path q).im).re else (GB.path (γ.path q).im).re < (γ.path q).re := by
    cases left
    · exact fun q hq => (C.right_data q hq).2.2
    · exact fun q hq => (C.left_data q hq).2.2
  exact ⟨selected_cut_native_pole_product_integrable hOrder GA X V hX hV hXU γ hNonneg left reflect hSideA,
    selected_cut_native_pole_product_integrable hOrder GB X V hX hV hXU γ hNonneg left reflect hSideB⟩

end
end AggarwalHuang
