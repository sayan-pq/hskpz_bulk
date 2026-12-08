import AggarwalHuang.SmallSupportDysonUnequalKernelProduct
import AggarwalHuang.SaddleHeightDepthRatio
import AggarwalHuang.CrossThresholdDepthGeometry

/-!
# The actual kernel product outside a local edge-depth window
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem norm_smallSupport_dysonKernel_reverseProduct_farDepth_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ E : ℝ} (hu₁ : 0≤u₁) (hu₂ : 0≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hd₁ : 0<E-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁)
    (hd₂ : 0<E-dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂)
    (hLower₁ : (E-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁)/30≤v₁^2)
    (hLower₂ : (E-dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂)/30≤v₂^2)
    (hUpper₁ : v₁^2≤3*(E-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁))
    (hUpper₂ : v₂^2≤3*(E-dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂))
    (hFar : (E-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁)+
      (E-dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂)≤
      5*|dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖(dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤
      72000000000000000000000/((E-y₁)*(E-y₂)) := by
  intro t y₁ y₂
  have hD : 0 < |y₂-y₁| := by
    have hPos : 0<(E-y₁)+(E-y₂) := add_pos hd₁ hd₂
    nlinarith only [hFar,hPos,abs_nonneg (y₂-y₁)]
  have hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂ :=
    (sub_ne_zero.mp (abs_pos.mp hD)).symm
  have hK := norm_smallSupport_dysonDeformedKernel_reverseProduct_unequal_le hxStrict hx hu₁ hu₂
    hv₁ hv₂ hv₁' hv₂' hMass₁ hMass₂ hY
  have hR := saddleHeightRatio_sq_div_distance_le_depth_product hv₁ hv₂ hd₁ hd₂ hD
    hLower₁ hLower₂ hUpper₁ hUpper₂ hFar
  calc
    _ ≤ 16000000000000000000*((v₁+v₂)/min v₁ v₂)^2/|y₂-y₁|^2 := hK
    _ = 16000000000000000000*(((v₁+v₂)/min v₁ v₂)^2/|y₂-y₁|^2) := by ring
    _ ≤ 16000000000000000000*(4500/((E-y₁)*(E-y₂))) :=
      mul_le_mul_of_nonneg_left hR (by norm_num)
    _ = _ := by ring

end
end AggarwalHuang
