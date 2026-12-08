import AggarwalHuang.DysonMixedAscentSmallTailCuts
import AggarwalHuang.DysonMixedResidueStripAlgebra

/-! # The Gaussian strip correction is confined to the smaller phase core -/

namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem cut_product_ne_zero_implies_different_cuts (GA GB : VerticalGraph) (z : ℂ)
    (h : verticalGraphCutValue GA z*(1-verticalGraphCutValue GB z) ≠ 0) :
    ((GA.path z.im).re < z.re) ≠ ((GB.path z.im).re < z.re) := by
  intro hEq
  have hValue : verticalGraphCutValue GA z=verticalGraphCutValue GB z := by
    unfold verticalGraphCutValue
    simp only [hEq]
  apply h
  rw [hValue]
  by_cases hB : (GB.path z.im).re < z.re <;> simp [verticalGraphCutValue,hB]

theorem dyson_radial_different_mixed_cuts_implies_small_phase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P BA BB : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (GA GB : VerticalGraph) (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S : ℝ → ℂ) (hCont : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) {r : ℝ}
    (hDiff : ((GA.path (S r).im).re < (S r).re) ≠ ((GB.path (S r).im).re < (S r).re)) :
    ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 < (P^2)⁻¹/1000 := by
  by_contra hNotSmall
  have hCut := le_of_not_gt hNotSmall
  have hP0 : 0 < P := by linarith only [hP]
  have hShiftZero : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hCutA := dyson_mixed_radial_graph_rightCut_iff_pos_of_thousandth_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift GA hBA hGA S hCont hUpper hPhase hRight hLeft hCut
  have hCutB := dyson_mixed_radial_graph_rightCut_iff_pos_of_thousandth_cutoff x ht hv₂ hv₂ hMass₂ hMass₂
    hP hN hT hInv hA hAP hX hb hb hShiftZero GB hBB hGB S hCont hUpper hPhase hRight hLeft hCut
  exact hDiff (propext (hCutA.trans hCutB.symm))

end
end AggarwalHuang
