import AggarwalHuang.TwoSignedQuadrantIntegral
import AggarwalHuang.DysonPositiveRadialProductTransfer
import AggarwalHuang.DysonRadialReflection

/-! # Combining the four genuine radial arm products -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem deriv_signedPositiveParameter_comp (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (e : Bool) (r : ℝ) :
    deriv (fun q => S (signedPositiveParameter e q)) r=
      ((if e then (1:ℝ) else -1):ℂ)*deriv S (signedPositiveParameter e r) := by
  cases e
  · simpa only [signedPositiveParameter,Bool.false_eq_true,↓reduceIte,neg_one_mul,
      Complex.ofReal_neg,Complex.ofReal_one] using deriv_negParameter S hDiff r
  · simp only [signedPositiveParameter,↓reduceIte,one_mul,Complex.ofReal_one]

set_option maxHeartbeats 800000 in
theorem radialProduct_integrable_integral_norm_le_of_positive_arm_bounds
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ) {B : ℝ}
    (hPositive : ∀ e₁ e₂ : Bool,
      let T₁ := fun r => S₁ (signedPositiveParameter e₁ r)
      let T₂ := fun r => S₂ (signedPositiveParameter e₂ r)
      IntegrableOn (dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F) (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) ∧
      (∫ p in Ioi 0 ×ˢ Ioi 0,‖dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F p‖ ∂volume.prod volume) ≤ B) :
    Integrable (dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F) (volume.prod volume) ∧
      (∫ p,‖dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F p‖ ∂volume.prod volume) ≤ 4*B := by
  let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F
  let T := fun e₁ e₂ => dysonPositiveRadialProductKernel
    (fun r => S₁ (signedPositiveParameter e₁ r)) (fun r => S₂ (signedPositiveParameter e₂ r)) f₁ f₂ F
  let c := fun e₁ e₂ : Bool => (((if e₁ then (1:ℝ) else -1)*(if e₂ then (1:ℝ) else -1):ℝ):ℂ)
  have hCN (e₁ e₂ : Bool) : ‖c e₁ e₂‖=1 := by cases e₁ <;> cases e₂ <;> norm_num [c]
  have hCSq (e₁ e₂ : Bool) : c e₁ e₂*c e₁ e₂=1 := by cases e₁ <;> cases e₂ <;> norm_num [c]
  have hForward (e₁ e₂ : Bool) (p : ℝ×ℝ) : T e₁ e₂ p=
      c e₁ e₂*K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) := by
    dsimp only [T,K,dysonPositiveRadialProductKernel,c]
    rw [deriv_signedPositiveParameter_comp S₁ hDiff₁,deriv_signedPositiveParameter_comp S₂ hDiff₂]
    cases e₁ <;> cases e₂ <;> cases f₁ <;> cases f₂ <;> simp [dysonConjugateIf,mul_assoc]
  have hInverse (e₁ e₂ : Bool) (p : ℝ×ℝ) :
      K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)=c e₁ e₂*T e₁ e₂ p := by
    rw [hForward,←mul_assoc,hCSq,one_mul]
  have hI (e₁ e₂ : Bool) : IntegrableOn
      (fun p : ℝ×ℝ => K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    have hFun : (fun p : ℝ×ℝ => K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))=
        (fun p => c e₁ e₂*T e₁ e₂ p) := funext (hInverse e₁ e₂)
    rw [hFun]
    exact (hPositive e₁ e₂).1.const_mul _
  have hB (e₁ e₂ : Bool) : (∫ p in Ioi 0 ×ˢ Ioi 0,
      ‖K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤ B := by
    have hNorm (p : ℝ×ℝ) : ‖K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖=‖T e₁ e₂ p‖ :=
      (congrArg norm (hInverse e₁ e₂ p)).trans (by rw [norm_mul,hCN,one_mul])
    exact (integral_congr_ae (Filter.Eventually.of_forall hNorm)).trans_le (hPositive e₁ e₂).2
  exact four_signed_quadrants_integrable_integral_norm_le K hI hB

end
end AggarwalHuang
