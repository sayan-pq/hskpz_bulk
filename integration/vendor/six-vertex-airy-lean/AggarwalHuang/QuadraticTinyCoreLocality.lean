import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A tiny quadratic phase lies in one thirtieth of the cutoff radius -/
namespace AggarwalHuang
open Filter Set
open scoped Topology

theorem abs_le_thirtieth_of_quadratic_phase_cutoff {H r p ε : ℝ}
    (hH : 0 < H) (hr : 0 < r) (hScale : H*r^2/2=ε)
    (hPhase : H*p^2/2 ≤ ε/1000) : |p| ≤ r/30 := by
  have hSq : p^2 ≤ r^2/1000 := by nlinarith only [hPhase,hScale,hH]
  have hAbs := sq_abs p
  nlinarith only [hSq,hAbs,abs_nonneg p,hr]

theorem eventuallyEq_of_quadratic_phase_core {𝔼 : Type*} {f g : ℝ → 𝔼}
    {H Q p : ℝ} (hEq : ∀ r : ℝ,0 < r → H*r^2/2 ≤ Q → f r=g r)
    (hp : 0 < p) (hSmall : H*p^2/2 < Q) : f =ᶠ[𝓝 p] g := by
  have hCont : Continuous (fun r : ℝ => H*r^2/2) := by fun_prop
  have hNear : ∀ᶠ r : ℝ in 𝓝 p,H*r^2/2 < Q :=
    hCont.continuousAt.eventually (isOpen_Iio.mem_nhds hSmall)
  filter_upwards [isOpen_Ioi.mem_nhds (show p ∈ Ioi (0 : ℝ) from hp), hNear] with r hr hq
  exact hEq r (mem_Ioi.mp hr) hq.le

end AggarwalHuang
