import AggarwalHuang.GaussianPoleStripNorm
import AggarwalHuang.RadialProductQuadrantAssembly

/-! # Exact signed-arm identities for the Gaussian pole strip -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

theorem gaussianPoleStripKernel_signed_arms (F : ℂ → ℂ) (S₁ S₂ : ℝ → ℂ)
    (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (τ : ℂ → ℂ) (e e₁ e₂ : Bool) (p : ℝ × ℝ) :
    gaussianPoleStripKernel F
      (fun r => S₁ (signedPositiveParameter e₁ r))
      (deriv (fun r => S₁ (signedPositiveParameter e₁ r)))
      (fun r => S₂ (signedPositiveParameter e₂ r))
      (deriv (fun r => S₂ (signedPositiveParameter e₂ r)))
      (fun q => τ (S₁ (signedPositiveParameter e₁ q.1))) e p=
    ((((if e₁ then (1:ℝ) else -1)*(if e₂ then (1:ℝ) else -1):ℝ):ℂ))*
      gaussianPoleStripKernel F S₁ (deriv S₁) S₂ (deriv S₂) (fun q => τ (S₁ q.1)) e
        (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) := by
  dsimp only [gaussianPoleStripKernel]
  rw [deriv_signedPositiveParameter_comp S₁ hDiff₁,deriv_signedPositiveParameter_comp S₂ hDiff₂]
  cases e₁ <;> cases e₂ <;> cases e <;> simp [poleStripReflection,mul_assoc,neg_div]

@[simp] theorem signedPositiveParameter_sq (e : Bool) (r : ℝ) :
    (signedPositiveParameter e r)^2=r^2 := by
  cases e <;> simp [signedPositiveParameter]

end
end AggarwalHuang
