import AggarwalHuang.DysonCombinedCrossPhysicalBoundaryLimit
import AggarwalHuang.PhysicalVerticalCapProductIntegrability
import AggarwalHuang.IndicatorNativeProductTransfer

/-! # Every actual physical boundary block has genuine native joint integrability -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_source_combined_cross_physical_boundary_integrable {m : ℕ}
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
    let P := fun T => dysonCappedPhysicalPieces Se hSeD hSeDC (-T) T (Se (-T)) (Se T)
    let Q := fun T => dysonCappedPhysicalPieces S hSD hSDC (-T) T (S (-T)) (S T)
    ∀ᶠ T in atTop,∀ i : Fin 3 × Fin 3,i ≠ (1,1) →
      IntegrableOn (dysonNativeProductKernel (if e then (P T i.1).2.2.conjugate else (P T i.1).2.2)
        (if f then (Q T i.2).2.2.conjugate else (Q T i.2).2.2) (H T))
        (uIcc (P T i.1).1 (P T i.1).2.1 ×ˢ uIcc (Q T i.2).1 (Q T i.2).2.1) (volume.prod volume) := by
  intro H P Q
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
  have hCornerCuts (left₁ left₂ : Bool) : ∀ᶠ T in atTop,
      cL T < (Se (if left₁ then -T else T)).re ∧ (Se (if left₁ then -T else T)).re < cR T ∧
      cL T < (S (if left₂ then -T else T)).re ∧ (S (if left₂ then -T else T)).re < cR T := by
    filter_upwards [hLines,eventually_ge_atTop (0:ℝ)] with T hT h0
    have h₁ := hT _ (hEnd T h0 left₁)
    have h₂ := hT _ (hEnd T h0 left₂)
    exact ⟨h₁.1,h₁.2.1,h₂.2.2.1,h₂.2.2.2⟩
  have hRowsI (left : Bool) : ∀ᶠ T in atTop,
      let Z := Se (if left then -T else T)
      let C := physicalVerticalCap Z.re Z.im e (!left)
      let V := if f then (c1DysonContourArc S hSD hSDC (-T) T).conjugate else c1DysonContourArc S hSD hSDC (-T) T
      IntegrableOn (dysonNativeProductKernel C.2.2 V (H T))
        (uIcc C.1 C.2.1 ×ˢ uIcc (-T) T) (volume.prod volume) := by
    have h := dyson_source_first_cap_full_window_native_mass_tendsto_zero x ht hv hMass k hHalf
      hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource DA DB
      Se hSeD.continuous hSeU hSeP hSeLeft hSeRight S hSD hSDC hS0 hSU hSP hSLeft hSRight
      cR cL left e f (hRowLines left)
    filter_upwards [h.1,eventually_ge_atTop (0:ℝ)] with T hI hT
    exact physical_first_cap_product_integrable (H T) S hSD hSDC _ _ (-T) T
      (hSeU _).le (by linarith only [hT]) e f (!left) hI
  have hColsI (left : Bool) : ∀ᶠ T in atTop,
      let Z := S (if left then -T else T)
      let C := physicalVerticalCap Z.re Z.im f (!left)
      let V := if e then (c1DysonContourArc Se hSeD hSeDC (-T) T).conjugate else c1DysonContourArc Se hSeD hSeDC (-T) T
      IntegrableOn (dysonNativeProductKernel V C.2.2 (H T))
        (uIcc (-T) T ×ˢ uIcc C.1 C.2.1) (volume.prod volume) := by
    have h := dyson_source_second_cap_full_window_native_mass_tendsto_zero x ht hv hMass k hHalf
      hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP hSource haCap hbCap DA DB
      S hSD.continuous hSU hSP hSLeft hSRight Se hSeD hSeDC hSe0 hSeU hSeP hSeLeft hSeRight
      cR cL left f e (hColLines left)
    filter_upwards [h.1,eventually_ge_atTop (0:ℝ)] with T hI hT
    exact physical_second_cap_product_integrable (H T) Se hSeD hSeDC _ _ (-T) T
      (hSU _).le (by linarith only [hT]) f e (!left) hI
  have hCornersI (left₁ left₂ : Bool) : ∀ᶠ T in atTop,
      let Z₁ := Se (if left₁ then -T else T)
      let Z₂ := S (if left₂ then -T else T)
      let C := physicalVerticalCap Z₁.re Z₁.im e (!left₁)
      let D := physicalVerticalCap Z₂.re Z₂.im f (!left₂)
      IntegrableOn (dysonNativeProductKernel C.2.2 D.2.2 (H T))
        (uIcc C.1 C.2.1 ×ˢ uIcc D.1 D.2.1) (volume.prod volume) := by
    let Z₁ := fun T => Se (if left₁ then -T else T)
    let Z₂ := fun T => S (if left₂ then -T else T)
    let B := fun T (p : ℝ×ℝ) => dysonConjugateIf e I*dysonConjugateIf f I*
      H T (dysonConjugateIf e (((Z₁ T).re:ℂ)+(p.1:ℂ)*I))
        (dysonConjugateIf f (((Z₂ T).re:ℂ)+(p.2:ℂ)*I))
    let F := fun T => ((Icc 0 (Z₁ T).im) ×ˢ (Icc 0 (Z₂ T).im)).indicator (B T)
    have h := dyson_actual_cap_corners_tendsto_zero x ht hab hvb hva hMassb hMassa
      hA hSource DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
      DB.bounded_re DB.velocity_measurable DB.velocity_bound Se S hSeD hSeDC hSe0 hSeU hSeP
      hSD hSDC hS0 hSU hSP cR cL left₁ left₂ e f (hCornerCuts left₁ left₂)
    have hI : ∀ᶠ T in atTop,Integrable (F T) (volume.prod volume) := by
      cases e <;> cases f <;> exact h.1
    filter_upwards [hI] with T hT
    have hCanonical := (native_product_integrable_and_norm_eq_indicator measurableSet_Icc measurableSet_Icc (B T) hT).1
    exact physical_cap_corner_product_integrable (H T) (Z₁ T).re (Z₁ T).im (Z₂ T).re (Z₂ T).im
      (hSeU _).le (hSU _).le e f (!left₁) (!left₂) hCanonical
  have hBoundary (i : Fin 3 × Fin 3) (hi : i ≠ (1,1)) : ∀ᶠ T in atTop,
      IntegrableOn (dysonNativeProductKernel (if e then (P T i.1).2.2.conjugate else (P T i.1).2.2)
        (if f then (Q T i.2).2.2.conjugate else (Q T i.2).2.2) (H T))
        (uIcc (P T i.1).1 (P T i.1).2.1 ×ˢ uIcc (Q T i.2).1 (Q T i.2).2.1) (volume.prod volume) := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact hCornersI true true
    · exact hRowsI true
    · exact hCornersI true false
    · exact hColsI true
    · exact False.elim (hi rfl)
    · exact hColsI false
    · exact hCornersI false true
    · exact hRowsI false
    · exact hCornersI false false
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : i=(1,1)
  · exact Eventually.of_forall fun _ h => False.elim (h hi)
  · exact (hBoundary i hi).mono fun _ h _ => h

end
end AggarwalHuang
