import AggarwalHuang.DysonPhysicalFirstCapSourceLimit
import AggarwalHuang.DysonPhysicalSecondCapSourceLimit
import AggarwalHuang.DysonPhysicalCapCornersLimit
import AggarwalHuang.DysonPhysicalRemainderLimit

/-! # The entire physical boundary remainder of the original combined mixed kernel vanishes -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem dyson_source_combined_cross_physical_boundary_tendsto_zero {m : ℕ}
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
    (cR cL : ℝ → ℝ) (e f : Bool)
    (hLines : ∀ᶠ T in atTop,∀ r ∈ Icc (-T) T,
      cL T < (Se r).re ∧ (Se r).re < cR T ∧ cL T < (S r).re ∧ (S r).re < cR T) :
    let H := fun T => dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T)
    let K := fun (i : Fin 3 × Fin 3) (T : ℝ) =>
      dysonPhysicalContourProductTerm Se S hSeD hSeDC hSD hSDC (-T) T (-T) T
        (Se (-T)) (Se T) (S (-T)) (S T) e f (H T) i.1 i.2
    (∀ i : Fin 3 × Fin 3,i ≠ (1,1) → Tendsto (K i) atTop (𝓝 0)) ∧
    Tendsto (fun T => (∑ i : Fin 3 × Fin 3,K i T)-K (1,1) T) atTop (𝓝 0) := by
  intro H K
  have hEnd (T : ℝ) (hT : 0 ≤ T) (left : Bool) :
      (if left then -T else T) ∈ Icc (-T) T := by
    cases left
    · change -T ≤ T ∧ T ≤ T
      exact ⟨by linarith only [hT],le_rfl⟩
    · change -T ≤ -T ∧ -T ≤ T
      exact ⟨le_rfl,by linarith only [hT]⟩
  have hRowLines (left : Bool) : ∀ᶠ T in atTop,
      cL T < (Se (if left then -T else T)).re ∧ (Se (if left then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T,cL T < (S r).re ∧ (S r).re < cR T := by
    filter_upwards [hLines,eventually_ge_atTop (0:ℝ)] with T hT h0
    have he := hT _ (hEnd T h0 left)
    exact ⟨he.1,he.2.1,fun r hr => ⟨(hT r hr).2.2.1,(hT r hr).2.2.2⟩⟩
  have hColLines (left : Bool) : ∀ᶠ T in atTop,
      cL T < (S (if left then -T else T)).re ∧ (S (if left then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T,cL T < (Se r).re ∧ (Se r).re < cR T := by
    filter_upwards [hLines,eventually_ge_atTop (0:ℝ)] with T hT h0
    have he := hT _ (hEnd T h0 left)
    exact ⟨he.2.2.1,he.2.2.2,fun r hr => ⟨(hT r hr).1,(hT r hr).2.1⟩⟩
  have hRows (left : Bool) := dyson_physical_first_cap_tendsto_zero x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource DA DB
    Se hSeD.continuous hSeU hSeP hSeLeft hSeRight S hSD hSDC hS0 hSU hSP hSLeft hSRight
    cR cL left e f (!left) (hRowLines left)
  have hCols (left : Bool) := dyson_physical_second_cap_tendsto_zero x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP hSource haCap hbCap DA DB
    S hSD.continuous hSU hSP hSLeft hSRight Se hSeD hSeDC hSe0 hSeU hSeP hSeLeft hSeRight
    cR cL left f e (!left) (hColLines left)
  have hCornerCuts (left₁ left₂ : Bool) : ∀ᶠ T in atTop,
      cL T < (Se (if left₁ then -T else T)).re ∧ (Se (if left₁ then -T else T)).re < cR T ∧
      cL T < (S (if left₂ then -T else T)).re ∧ (S (if left₂ then -T else T)).re < cR T := by
    filter_upwards [hLines,eventually_ge_atTop (0:ℝ)] with T hT h0
    have h₁ := hT _ (hEnd T h0 left₁)
    have h₂ := hT _ (hEnd T h0 left₂)
    exact ⟨h₁.1,h₁.2.1,h₂.2.2.1,h₂.2.2.2⟩
  have hCorners (left₁ left₂ : Bool) := dyson_actual_physical_cap_corners_tendsto_zero x ht hab hvb hva hMassb hMassa
    hA hSource DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound Se S hSeD hSeDC hSe0 hSeU hSeP
    hSD hSDC hS0 hSU hSP cR cL left₁ left₂ e f (!left₁) (!left₂) (hCornerCuts left₁ left₂)
  have hBoundary (i : Fin 3 × Fin 3) (hi : i ≠ (1,1)) : Tendsto (K i) atTop (𝓝 0) := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact hCorners true true
    · exact hRows true
    · exact hCorners true false
    · exact hCols true
    · exact False.elim (hi rfl)
    · exact hCols false
    · exact hCorners false true
    · exact hRows false
    · exact hCorners false false
  exact ⟨hBoundary,tendsto_finite_sum_sub_core_zero K (1,1) hBoundary⟩

end
end AggarwalHuang
