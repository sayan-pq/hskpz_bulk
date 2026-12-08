import AggarwalHuang.DysonSourceSecondCapFullWindowNativeLimit
import AggarwalHuang.PhysicalVerticalCapNorm

/-! # The actual physical oriented closing-cap limit -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_physical_second_cap_tendsto_zero {m : ℕ}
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
    (hA : 0 ≤ A) (hAP : A ≤ P) (hSource : ∀ i,|x i| ≤ A)
    (hObsA : |dysonGraphEdge t x ua va| ≤ P) (hObsB : |dysonGraphEdge t x ub vb| ≤ P)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hSeLeft : Tendsto (fun r => (Se r).re) atBot atBot)
    (hSeRight : Tendsto (fun r => (Se r).re) atTop atTop)
    (S : ℝ → ℂ) (hSD : Differentiable ℝ S) (hSDC : Continuous (deriv S))
    (hS0 : S 0=stieltjesSpectralPoint ub vb) (hSU : ∀ r,0 < (S r).im)
    (hSP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hSLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (hSRight : Tendsto (fun r => (S r).re) atTop atTop)
    (cR cL : ℝ → ℝ) (capLeft e f reverse : Bool)
    (hLines : ∀ᶠ T in atTop,
      cL T < (Se (if capLeft then -T else T)).re ∧ (Se (if capLeft then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T,
        cL T < (S r).re ∧ (S r).re < cR T) :
    let Z := fun T => Se (if capLeft then -T else T)
    let C := fun T => physicalVerticalCap (Z T).re (Z T).im e reverse
    let V := fun T => if f then (c1DysonContourArc S hSD hSDC (-T) T).conjugate else c1DysonContourArc S hSD hSDC (-T) T
    let K := fun T => dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T)
    Tendsto (fun T => (V T).integral (fun w => (C T).2.2.integral (K T w))) atTop (𝓝 0) := by
  intro Z C V K
  let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (Icc (-T) T))
  let F := fun T => dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t
    (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) (Z T).re S e f
  have hData := dyson_source_second_cap_full_window_native_mass_tendsto_zero x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP hSource hObsA hObsB DA DB
    Se hSe hSeU hSeP hSeLeft hSeRight S hSD hSDC hS0 hSU hSP hSLeft hSRight cR cL capLeft e f hLines
  have hI : ∀ᶠ T in atTop,Integrable (F T) (μ T) := hData.1
  have hMass : Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) := hData.2.1
  have hBound : ∀ᶠ T in atTop,‖(V T).integral (fun w => (C T).2.2.integral (K T w))‖ ≤ ∫ p,‖F T p‖ ∂μ T := by
    filter_upwards [hI,eventually_ge_atTop (0:ℝ)] with T hIT hT
    exact physical_second_cap_integral_norm_le (K T) S hSD hSDC (Z T).re (Z T).im (-T) T
      (hSeU _).le (by linarith only [hT]) e f reverse hIT
  exact squeeze_zero_norm' hBound hMass

end
end AggarwalHuang
