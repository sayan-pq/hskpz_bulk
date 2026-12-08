import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A genuine holomorphic logarithm on a disk

The primitive of g'/g is normalized at the disk center. A zero-derivative
identity proves its exponential equals the original nonvanishing map.
-/
namespace AggarwalHuang
open Set Metric Complex
open scoped Topology
noncomputable section

theorem exists_holomorphic_log_on_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hNonzero : ∀ w ∈ ball c R,g w ≠ 0) :
    ∃ L : ℂ → ℂ,∀ w ∈ ball c R,
      HasDerivAt L (deriv g w/g w) w ∧ Complex.exp (L w)=g w := by
  have hD : DifferentiableOn ℂ (fun w => deriv g w/g w) (ball c R) :=
    (hg.deriv isOpen_ball).div hg hNonzero
  obtain ⟨H,hH⟩ := hD.isExactOn_ball
  let U (w : ℂ) := Complex.exp (-H w)*g w
  have hU : ∀ w ∈ ball c R,HasDerivAt U 0 w := by
    intro w hw
    have hgw := (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h := ((hH w hw).neg.cexp).mul hgw
    convert h using 1
    dsimp [U]
    field_simp [hNonzero w hw]
    ring
  have hConst (w : ℂ) (hw : w ∈ ball c R) : U w=U c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun z hz => (hU z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hU z hz).deriv) hw (mem_ball_self hR)
  let L (w : ℂ) := H w-H c+Complex.log (g c)
  refine ⟨L,?_⟩
  intro w hw
  refine ⟨((hH w hw).sub_const (H c)).add_const (Complex.log (g c)),?_⟩
  have hEq : g w/Complex.exp (H w)=g c/Complex.exp (H c) := by
    simpa only [U,Complex.exp_neg,div_eq_mul_inv,mul_comm] using hConst w hw
  calc
    Complex.exp (L w)=Complex.exp (H w)/Complex.exp (H c)*g c := by
      dsimp [L]
      rw [Complex.exp_add,Complex.exp_sub,Complex.exp_log (hNonzero c (mem_ball_self hR))]
    _ = Complex.exp (H w)*(g c/Complex.exp (H c)) := by ring
    _ = Complex.exp (H w)*(g w/Complex.exp (H w)) := by rw [←hEq]
    _ = g w := mul_div_cancel₀ _ (Complex.exp_ne_zero _)

end
end AggarwalHuang
