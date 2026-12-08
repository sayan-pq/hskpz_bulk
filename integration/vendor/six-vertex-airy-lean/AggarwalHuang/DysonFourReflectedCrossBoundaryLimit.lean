import AggarwalHuang.DysonCombinedCrossPhysicalBoundaryLimit
import AggarwalHuang.DysonFiniteCrossCoefficient

/-! # The original four-reflection mixed boundary error vanishes with its covariance coefficient -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem dyson_source_four_reflected_cross_boundary_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |dysonGraphEdge t x ub vb-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x ua va-dysonGraphEdge t x ub vb|=(10000*P^10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i,|x i| ≤ A)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Se : ℝ → ℂ) (hSeD : Differentiable ℝ Se) (hSeDC : Continuous (deriv Se))
    (hSe0 : Se 0=stieltjesSpectralPoint ub vb) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hSeLeft : Tendsto (fun r => (Se r).re) atBot atBot)
    (hSeRight : Tendsto (fun r => (Se r).re) atTop atTop)
    (S : ℝ → ℂ) (hSD : Differentiable ℝ S) (hSDC : Continuous (deriv S))
    (hS0 : S 0=stieltjesSpectralPoint ua va) (hSU : ∀ r,0 < (S r).im)
    (hSP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hSLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (hSRight : Tendsto (fun r => (S r).re) atTop atTop)
    (cR cL : ℝ → ℝ)
    (hLines : ∀ᶠ T in atTop,∀ r ∈ Icc (-T) T,
      cL T < (Se r).re ∧ (Se r).re < cR T ∧ cL T < (S r).re ∧ (S r).re < cR T) :
    let H := fun T => dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T)
    let K := fun (e f : Bool) (i : Fin 3 × Fin 3) (T : ℝ) =>
      dysonPhysicalContourProductTerm Se S hSeD hSeDC hSD hSDC (-T) T (-T) T
        (Se (-T)) (Se T) (S (-T)) (S T) e f (H T) i.1 i.2
    let C₁ := fun T => c1DysonContourArc Se hSeD hSeDC (-T) T
    let C₂ := fun T => c1DysonContourArc S hSD hSDC (-T) T
    let Error := fun T =>
      (∑ i : Fin 3 × Fin 3,K false false i T)-(∑ i : Fin 3 × Fin 3,K false true i T)-
        (∑ i : Fin 3 × Fin 3,K true false i T)+(∑ i : Fin 3 × Fin 3,K true true i T)-
          nativeFourReflectedDoubleIntegral (C₁ T) (C₂ T) (H T)
    Tendsto Error atTop (𝓝 0) ∧
      Tendsto (fun T => (-I/(8*(Real.pi:ℂ)^3))*Error T) atTop (𝓝 0) := by
  intro H K C₁ C₂ Error
  have hEach (e f : Bool) :=
    (dyson_source_combined_cross_physical_boundary_tendsto_zero x ht hv hMass k hHalf
      hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource DA DB
      Se hSeD hSeDC hSe0 hSeU hSeP hSeLeft hSeRight S hSD hSDC hS0 hSU hSP hSLeft hSRight
      cR cL e f hLines).2
  have hCore (T : ℝ) : nativeFourReflectedDoubleIntegral (C₁ T) (C₂ T) (H T)=
      K false false (1,1) T-K false true (1,1) T-K true false (1,1) T+K true true (1,1) T := rfl
  have hRaw := (((hEach false false).sub (hEach false true)).sub (hEach true false)).add (hEach true true)
  have hLimit : Tendsto Error atTop (𝓝 0) := by
    have h : Tendsto (fun T =>
        ((∑ i : Fin 3 × Fin 3,K false false i T)-K false false (1,1) T)-
        ((∑ i : Fin 3 × Fin 3,K false true i T)-K false true (1,1) T)-
        ((∑ i : Fin 3 × Fin 3,K true false i T)-K true false (1,1) T)+
        ((∑ i : Fin 3 × Fin 3,K true true i T)-K true true (1,1) T)) atTop (𝓝 0) := by
      simpa only [sub_zero,add_zero] using hRaw
    apply h.congr'
    exact Eventually.of_forall fun T => by
      dsimp only [Error]
      rw [hCore]
      ring
  exact ⟨hLimit,by simpa only [mul_zero] using hLimit.const_mul (-I/(8*(Real.pi:ℂ)^3))⟩

end
end AggarwalHuang
