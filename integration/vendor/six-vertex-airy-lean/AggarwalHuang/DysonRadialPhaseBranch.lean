import AggarwalHuang.DysonGlobalRadialAscent
import AggarwalHuang.DysonGlobalSteepArcs
import AggarwalHuang.DysonContourReparametrization
import AggarwalHuang.DysonContourSubarcs

/-! # The phase coordinate on a positive radial ascent segment -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 700000

def dysonRadialPhaseBranch (S : ℝ → ℂ) (hS : Continuous S) (H : ℝ) : C(Ioi (0:ℝ),ℂ) where
  toFun q := S (Real.sqrt (2*q.val/H))
  continuous_toFun := hS.comp (Real.continuous_sqrt.comp
    ((continuous_const.mul continuous_subtype_val).div_const H))

theorem dysonRadialPhaseBranch_endpoint (S : ℝ → ℂ) (hS : Continuous S) (H : ℝ) :
    Tendsto (dysonRadialPhaseBranch S hS H)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (S 0)) := by
  have h : Tendsto (fun q : Ioi (0:ℝ) => q.val)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp ((h.const_mul 2).div_const H)
  have hRoot' : Tendsto (fun q : Ioi (0:ℝ) => Real.sqrt (2*q.val/H))
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := by simpa only [Function.comp_def,mul_zero,zero_div,Real.sqrt_zero] using hRoot
  exact (hS.continuousAt.tendsto.comp hRoot')

theorem dysonRadialPhaseBranch_at_quadratic (S : ℝ → ℂ) (hS : Continuous S)
    {H r : ℝ} (hH : 0 < H) (hr : 0 < r) :
    dysonRadialPhaseBranch S hS H ⟨H*r^2/2,by change 0 < H*r^2/2;positivity⟩=S r := by
  change S (Real.sqrt (2*(H*r^2/2)/H))=S r
  rw [show 2*(H*r^2/2)/H=r^2 by field_simp,Real.sqrt_sq hr.le]

theorem dysonRadialPhaseBranch_properties {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (hv : 0 < v)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) :
    let Z := dysonRadialPhaseBranch S hS ‖dysonSaddleHessian x u v‖
    (∀ q,0 < (Z q).im) ∧
    (∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) := by
  intro Z
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  refine ⟨fun q => hUpper _,fun q => ?_⟩
  have hq : 0 ≤ 2*q.val/‖dysonSaddleHessian x u v‖ :=
    div_nonneg (mul_nonneg (by norm_num) q.property.le) hH.le
  have hP := hPhase (Real.sqrt (2*q.val/‖dysonSaddleHessian x u v‖))
  have hCancel : ‖dysonSaddleHessian x u v‖*(Real.sqrt (2*q.val/‖dysonSaddleHessian x u v‖))^2/2=q.val := by
    rw [Real.sq_sqrt hq]
    field_simp
  change finiteDysonPhase t (dysonGraphEdge t x u v) x (S √(2*q.val/‖dysonSaddleHessian x u v‖)) = _
  simpa only [hCancel] using hP

end
end AggarwalHuang
