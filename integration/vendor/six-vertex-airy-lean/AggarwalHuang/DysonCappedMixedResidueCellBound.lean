import AggarwalHuang.DysonMixedResidueSignedAssembly
import AggarwalHuang.DysonCappedSelectedPoleProductIntegrability
import AggarwalHuang.DysonSourceCappedResidueProducts
import AggarwalHuang.DysonCappedMixedResidueGeometry

/-! # Original mixed cells inherit the selected signed bound and the proved Gaussian mass -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_capped_first_mixed_residue_cell_bound {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b cR cL δ P B R r T : ℝ) (hDelta : δ=(a-b)/t)
    (X S : ℝ → ℂ) (hX : Differentiable ℝ X) (hV : Continuous (deriv X))
    (hUpperX : ∀ q,0 < (X q).im) (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool)
    (hXWindow : ∀ q ∈ Icc (-R) R,cL < (X q).re ∧ (X q).re < cR)
    (hCWindow : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      cL < ((C.selectArc left).path q).re ∧ ((C.selectArc left).path q).re < cR)
    (hNodes : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      ∀ i,(C.selectArc left).path q ≠ (x i:ℂ))
    (hSelected : dysonSelectedCappedResidueProductBounds X GA GB R δ P (C.selectArc left) left) :
    let γ := C.selectArc left
    let E := Icc (-R) R ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1)
    let τ := fun p : ℝ × ℝ => verticalGraphCutValue GA (X p.1)*(1-verticalGraphCutValue GB (X p.1))
    let G := fun e => gaussianCoreReflectedPoleProduct
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) X (deriv X) γ.path γ.velocity τ e
    (∀ e,IntegrableOn (G e) E (volume.prod volume) ∧ (∫ p in E,‖G e p‖ ∂volume.prod volume) ≤ B) →
    (∀ e,IntegrableOn (dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity e)
      E (volume.prod volume)) ∧
    |(∫ p in E,dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity false p-
      dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity true p ∂volume.prod volume).re| ≤
        (if left then 160 else 1600*Real.log P)+B+B := by
  intro γ E τ G hG
  subst δ
  let c := fun q => (if left then verticalGraphCutValue GA (X q) else 1-verticalGraphCutValue GB (X q))*deriv X q
  let Pole := fun e => if left then selectedPoleProductKernel 0 1 X γ.path γ.velocity c e else
    selectedPoleProductKernel ((a-b)/t) 1 X γ.path γ.velocity c e
  have hPI (e : Bool) : IntegrableOn (Pole e) E (volume.prod volume) := by
    cases left
    · exact (dyson_capped_far_individual_selected_pole_products_integrable
        (δ:=(a-b)/t) (σ:=1) C hX.continuous hV (fun q _ => hUpperX q) false e).2
    · exact (dyson_capped_far_individual_selected_pole_products_integrable
        (δ:=0) (σ:=1) C hX.continuous hV (fun q _ => hUpperX q) true e).1
  have hBP : |(∫ p in E,Pole false p-Pole true p ∂volume.prod volume).re| ≤
      (if left then 160 else 1600*Real.log P) := by
    cases left
    · exact hSelected.2.2.2
    · exact hSelected.2.1
  exact dyson_mixed_residue_first_native_integrable_signed_bound x GA GB hEvenA hEvenB ht a b cR cL
    X (deriv X) γ.path γ.velocity left ((volume.prod volume).restrict E)
    (fun e => dyson_capped_mixed_residue_geometry x C left e hUpperX hXWindow hCWindow hNodes)
    hPI (fun e => (hG e).1) hBP (hG false).2 (hG true).2


theorem dyson_capped_second_mixed_residue_cell_bound {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b cR cL δ P B R r T : ℝ) (hDelta : δ=(a-b)/t)
    (X S : ℝ → ℂ) (hX : Differentiable ℝ X) (hV : Continuous (deriv X))
    (hUpperX : ∀ q,0 < (X q).im) (C : DysonRealCappedFarArcPair S GB GA r T) (left : Bool)
    (hXWindow : ∀ q ∈ Icc (-R) R,cL < (X q).re ∧ (X q).re < cR)
    (hCWindow : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      cL < ((C.selectArc left).path q).re ∧ ((C.selectArc left).path q).re < cR)
    (hNodes : ∀ q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1),
      ∀ i,(C.selectArc left).path q ≠ (x i:ℂ))
    (hSelected : dysonSelectedCappedResidueProductBounds X GB GA R δ P (C.selectArc left) left) :
    let γ := C.selectArc left
    let E := Icc (-R) R ×ˢ Icc (if left then -T-1 else r) (if left then -r else T+1)
    let τ := fun p : ℝ × ℝ => verticalGraphCutValue GA (X p.1)*(1-verticalGraphCutValue GB (X p.1))
    let G := fun e => gaussianCoreReflectedPoleProduct
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) X (deriv X) γ.path γ.velocity τ e
    (∀ e,IntegrableOn (G e) E (volume.prod volume) ∧ (∫ p in E,‖G e p‖ ∂volume.prod volume) ≤ B) →
    (∀ e,IntegrableOn (dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity e)
      E (volume.prod volume)) ∧
    |(∫ p in E,dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity false p-
      dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity true p ∂volume.prod volume).re| ≤
        (if left then 1600*Real.log P else 160)+B+B := by
  intro γ E τ G hG
  subst δ
  let c := fun q => (if left then verticalGraphCutValue GA (X q) else 1-verticalGraphCutValue GB (X q))*deriv X q
  let Pole := fun e => if left then selectedPoleProductKernel ((a-b)/t) (-1) X γ.path γ.velocity c e else
    selectedPoleProductKernel 0 1 X γ.path γ.velocity c e
  have hPI (e : Bool) : IntegrableOn (Pole e) E (volume.prod volume) := by
    cases left
    · exact (dyson_capped_far_individual_selected_pole_products_integrable
        (δ:=0) (σ:=1) C hX.continuous hV (fun q _ => hUpperX q) false e).1
    · exact (dyson_capped_far_individual_selected_pole_products_integrable
        (δ:=(a-b)/t) (σ:= -1) C hX.continuous hV (fun q _ => hUpperX q) true e).2
  have hBP : |(∫ p in E,Pole false p-Pole true p ∂volume.prod volume).re| ≤
      (if left then 1600*Real.log P else 160) := by
    cases left
    · exact hSelected.2.1
    · exact hSelected.2.2.2
  have hGeom (e : Bool) := dyson_capped_mixed_residue_geometry x C left e hUpperX hXWindow hCWindow hNodes
  apply dyson_mixed_residue_second_native_integrable_signed_bound x GA GB hEvenA hEvenB ht a b cR cL
    X (deriv X) γ.path γ.velocity left ((volume.prod volume).restrict E)
    ?_ hPI (fun e => (hG e).1) hBP (hG false).2 (hG true).2
  intro e
  filter_upwards [hGeom e] with p hp
  obtain ⟨hRZ,hRX,hLZ,hLX,hNZ,hNX,hGb,hGa⟩ := hp
  exact ⟨hRZ,hRX,hLZ,hLX,hNZ,hNX,hGa,hGb⟩

end
end AggarwalHuang
