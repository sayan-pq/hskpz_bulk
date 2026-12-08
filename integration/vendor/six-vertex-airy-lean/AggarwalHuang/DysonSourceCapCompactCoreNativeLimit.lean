import AggarwalHuang.DysonCapCompactCoreNativeLimit
import AggarwalHuang.DysonSourceGraphGaussianNativeCoreProduct
import AggarwalHuang.DysonSourceGraphGaussianSelfCoreProduct
import AggarwalHuang.DysonRadialCoreGraphAvoidance

/-! # Actual source-window compact-core closing-cap limits -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_source_first_cap_compact_core_native_mass_tendsto_zero {m : ℕ}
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
    (hSource : ∀ i,|x i| ≤ A)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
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
    (cR cL : ℝ → ℝ) (capLeft e f : Bool)
    (hLines : ∀ᶠ T in atTop,
      cL T < (Se (if capLeft then -T else T)).re ∧ (Se (if capLeft then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-(dysonResidueRadialCutoff x ua va P)) (dysonResidueRadialCutoff x ua va P),
        cL T < (S r).re ∧ (S r).re < cR T) :
    let R := dysonResidueRadialCutoff x ua va P
    let Z := fun T => Se (if capLeft then -T else T)
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (Icc (-R) R))
    let F := fun T => dysonCombinedFirstVerticalCapKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) (Z T).re S e f
    (∀ᶠ T in atTop,Integrable (F T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,F T p ∂μ T) atTop (𝓝 0) := by
  intro R Z μ F
  have hShiftBA : |dysonGraphEdge t x ub vb-dysonGraphEdge t x ua va|=(10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hObs : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    have hPos : 0 < (10000*P^10:ℝ)⁻¹ := by
      have hP0 : 0 < P := by linarith only [hP]
      positivity
    linarith only [hShift,hPos]
  have hIA := dyson_graph_gaussian_native_self_core_product_integrable_of_halfPhase_window x ht hv hMass k hHalf
    hva hvb hMassa hMassb rfl rfl hP hN hTime hInv ha hb hShiftBA DA
    S hSD.continuous hSDC hSU hSP (dysonGraphEdge t x ua va) (dysonGraphEdge t x ua va) false f
  have hIB := dyson_graph_gaussian_native_core_product_integrable_of_halfPhase_window x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP hN hTime hInv hb ha hShift DB
    S hSD.continuous hSDC hSU hSP (dysonGraphEdge t x ub vb) (dysonGraphEdge t x ua va) false f
  exact dyson_cap_compact_core_native_mass_tendsto_zero_of_cauchy_products x ht hab hvb hSource
    DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound Se hSe hSeU hSeP hSeLeft hSeRight
    S hSD hSU cR cL capLeft true e f hLines hIA hIB
    (DA.ae_radial_self_graph_avoidance S hS0 hSU hSP f)
    (DB.ae_radial_mixed_graph_avoidance hva hObs.symm S hSU hSP f)

theorem dyson_source_second_cap_compact_core_native_mass_tendsto_zero {m : ℕ}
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
    (hSource : ∀ i,|x i| ≤ A)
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
    (cR cL : ℝ → ℝ) (capLeft e f : Bool)
    (hLines : ∀ᶠ T in atTop,
      cL T < (Se (if capLeft then -T else T)).re ∧ (Se (if capLeft then -T else T)).re < cR T ∧
      ∀ r ∈ Icc (-(dysonResidueRadialCutoff x ub vb P)) (dysonResidueRadialCutoff x ub vb P),
        cL T < (S r).re ∧ (S r).re < cR T) :
    let R := dysonResidueRadialCutoff x ub vb P
    let Z := fun T => Se (if capLeft then -T else T)
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (Icc (-R) R))
    let F := fun T => dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) (Z T).re S e f
    (∀ᶠ T in atTop,Integrable (F T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,F T p ∂μ T) atTop (𝓝 0) := by
  intro R Z μ F
  have hShiftBA : |dysonGraphEdge t x ub vb-dysonGraphEdge t x ua va|=(10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hObs : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    have hPos : 0 < (10000*P^10:ℝ)⁻¹ := by
      have hP0 : 0 < P := by linarith only [hP]
      positivity
    linarith only [hShift,hPos]
  have hIA := dyson_graph_gaussian_native_core_product_integrable_of_halfPhase_window x ht hv hMass k hHalf
    hva hvb hMassa hMassb rfl rfl hP hN hTime hInv ha hb hShiftBA DA
    S hSD.continuous hSDC hSU hSP (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) false f
  have hIB := dyson_graph_gaussian_native_self_core_product_integrable_of_halfPhase_window x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP hN hTime hInv hb ha hShift DB
    S hSD.continuous hSDC hSU hSP (dysonGraphEdge t x ub vb) (dysonGraphEdge t x ub vb) false f
  exact dyson_cap_compact_core_native_mass_tendsto_zero_of_cauchy_products x ht hab hva hSource
    DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound Se hSe hSeU hSeP hSeLeft hSeRight
    S hSD hSU cR cL capLeft false e f hLines hIA hIB
    (DA.ae_radial_mixed_graph_avoidance hvb hObs S hSU hSP f)
    (DB.ae_radial_self_graph_avoidance S hS0 hSU hSP f)

end
end AggarwalHuang
