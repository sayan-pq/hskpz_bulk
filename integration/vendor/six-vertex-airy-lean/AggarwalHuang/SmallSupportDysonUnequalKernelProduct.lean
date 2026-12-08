import AggarwalHuang.SmallSupportDysonActualUnequalKernelBound
import AggarwalHuang.SmallSupportDysonKernelProductBound

/-!
# Cancellation of the saddle gauge in the actual two-point kernel product
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

attribute [local irreducible] dysonTwoSaddleKernelGauge

theorem norm_smallSupport_dysonDeformedKernel_reverseProduct_unequal_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0≤u₁) (hu₂ : 0≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖(dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤
      16000000000000000000*((v₁+v₂)/min v₁ v₂)^2/|y₂-y₁|^2 := by
  intro t y₁ y₂
  let Q₁ := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let Q₂ := dysonTwoSaddleKernelGauge t u₂ v₂ u₁ v₁ x
  have hQ : Q₁*Q₂=1 := dysonTwoSaddleKernelGauge_mul_reverse _ _ _ _ _ _
  have h₁ := norm_smallSupport_dysonDeformedKernel_twoSaddle_unequal_le hxStrict hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY
  have h₂ := norm_smallSupport_dysonDeformedKernel_twoSaddle_unequal_le hxStrict hx hu₂ hu₁
    hv₂ hv₁ hv₂' hv₁' hMass₂ hMass₁ hY.symm
  dsimp only at h₁ h₂
  have hIdent : (dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)=
      (Q₁*(dysonDeformedKernel t x y₁ y₂:ℂ))*(Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by
    calc
      _ = (Q₁*Q₂)*((dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)) := by rw [hQ,one_mul]
      _ = _ := by ring
  rw [hIdent,norm_mul]
  have h₂' : ‖Q₂*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤4000000000*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
    simpa only [abs_sub_comm,min_comm,add_comm] using h₂
  exact (mul_le_mul h₁ h₂' (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end AggarwalHuang
