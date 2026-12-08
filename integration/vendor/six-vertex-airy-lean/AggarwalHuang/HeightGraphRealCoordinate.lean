import AggarwalHuang.VerticalGraphPole
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Full real derivatives of coordinates on a native height graph -/
namespace AggarwalHuang
open Set Filter Complex
open scoped Topology
noncomputable section

theorem height_right_inverse_parameter_hasDerivAt
    {Q : ℝ → ℝ} {ray : ℝ → ℂ} {y Qright : ℝ} {V : ℂ}
    (hQ : ContinuousAt Q y) (hQRight : HasDerivWithinAt Q Qright (Ioi y) y)
    (hRay : HasDerivAt ray V (Q y))
    (hHeight : ∀ᶠ z in 𝓝 y,(ray (Q z)).im=z) :
    V.im ≠ 0 ∧ HasDerivAt Q (V.im)⁻¹ y := by
  have hRayIm : HasDerivAt (fun p => (ray p).im) V.im (Q y) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (Q y) hRay
  have hComp : HasDerivWithinAt (fun z => (ray (Q z)).im) (V.im*Qright) (Ioi y) y :=
    hRayIm.comp_hasDerivWithinAt y hQRight
  have hHeightWithin : (fun z => (ray (Q z)).im) =ᶠ[𝓝[Ioi y] y] (fun z : ℝ => z) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hHeight
  have hId : HasDerivWithinAt (fun z : ℝ => z) (V.im*Qright) (Ioi y) y :=
    hComp.congr_of_eventuallyEq hHeightWithin.symm hHeight.self_of_nhds.symm
  have hProd : V.im*Qright=1 :=
    (hId.derivWithin (uniqueDiffWithinAt_Ioi y)).symm.trans
      ((hasDerivAt_id y).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y))
  have hNe : V.im ≠ 0 := by intro h;rw [h,zero_mul] at hProd;norm_num at hProd
  exact ⟨hNe,HasDerivAt.of_local_left_inverse hQ hRayIm hNe hHeight⟩

theorem native_height_velocity_eq_coordinate_velocity
    {γ : VerticalGraph} {Q : ℝ → ℝ} {ray : ℝ → ℂ} {y D : ℝ} {V : ℂ}
    (hQ : HasDerivAt Q D y) (hRay : HasDerivAt ray V (Q y))
    (hEq : ∀ᶠ z in 𝓝 y,γ.path z=ray (Q z)) :
    γ.velocity y=(D:ℂ)*V := by
  have hComp : HasDerivAt (fun z => ray (Q z)) ((D:ℂ)*V) y := by
    simpa only [Function.comp_def,Complex.real_smul] using hRay.scomp y hQ
  have hEqWithin : γ.path =ᶠ[𝓝[Ioi y] y] (fun z => ray (Q z)) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hEq
  have hγ : HasDerivWithinAt γ.path ((D:ℂ)*V) (Ioi y) y :=
    hComp.hasDerivWithinAt.congr_of_eventuallyEq hEqWithin hEq.self_of_nhds
  exact ((γ.hasDerivWithinAt_path y).derivWithin (uniqueDiffWithinAt_Ioi y)).symm.trans
    (hγ.derivWithin (uniqueDiffWithinAt_Ioi y))

theorem injOn_real_coordinate_of_height_graph {γ : VerticalGraph} {Q : ℝ → ℝ}
    {ray : ℝ → ℂ} {S : Set ℝ} (hEq : ∀ y ∈ S,γ.path y=ray (Q y)) : InjOn Q S := by
  intro y hy z hz hQ
  have hγ : γ.path y=γ.path z := by rw [hEq y hy,hEq z hz,hQ]
  simpa only [γ.im_path] using congrArg Complex.im hγ

end
end AggarwalHuang
