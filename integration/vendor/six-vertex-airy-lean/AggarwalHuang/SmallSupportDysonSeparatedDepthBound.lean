import AggarwalHuang.SmallSupportDysonSeparatedKernel
import AggarwalHuang.SmallSupportDysonLeftEdge

/-!
# Separated kernel products controlled by the two actual edge depths
-/

namespace AggarwalHuang

open Set Complex

noncomputable section

set_option maxHeartbeats 1000000

theorem norm_smallSupport_dysonKernel_reverseProduct_globalDepth_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x)
    {u₁ v₁ u₂ v₂ d d₁ d₂ : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hd : 0<d) (hd₁ : 0<d₁) (hd₂ : 0<d₂)
    (hLow₁ : d₁/30≤v₁^2) (hLow₂ : d₂/30≤v₂^2)
    (hGap : d≤|dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖(dysonDeformedKernel t x y₁ y₂:ℂ)*(dysonDeformedKernel t x y₂ y₁:ℂ)‖≤
      (900*(separatedDysonKernelConstant d)^2)/(d₁*d₂) := by
  intro t y₁ y₂
  have h := norm_smallSupport_dysonDeformedKernel_reverseProduct_observationSeparated_le
    hx hxStrict hv₁ hv₂ hMass₁ hMass₂ hd hGap
  dsimp only at h
  apply h.trans
  have hDen : (d₁/30)*(d₂/30)≤v₁^2*v₂^2 :=
    mul_le_mul hLow₁ hLow₂ (by positivity) (sq_nonneg _)
  calc
    _ ≤ (separatedDysonKernelConstant d)^2/((d₁/30)*(d₂/30)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDen
    _ = _ := by ring

theorem exists_smallSupport_dysonKernel_globalSeparatedDepth_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : ∀ i, |x i|≤(1/100:ℝ)) (hxStrict : StrictMono x) :
    ∃ El Er : ℝ,El∈Icc (-3:ℝ) 3 ∧ Er∈Icc (-3:ℝ) 3 ∧ El<Er ∧ Er-El≤6 ∧
      ∀ d : ℝ,0<d → ∀ y∈Ioo El Er,∀ z∈Ioo El Er,d≤|z-y| →
        |dysonDeformedKernel (criticalCount m)⁻¹ x y z*dysonDeformedKernel (criticalCount m)⁻¹ x z y|≤
          (900*(separatedDysonKernelConstant d)^2)/
            (min (y-El) (Er-y)*min (z-El) (Er-z)) := by
  obtain ⟨El,Er,hEl,hEr,hOrder,hWidth,_hLeft,_hRight,hSaddle⟩ :=
    exists_smallSupport_globalDepthSaddle_witnesses x hx
  refine ⟨El,Er,hEl,hEr,hOrder,hWidth,?_⟩
  intro d hd y hy z hz hGap
  obtain ⟨u₁,v₁,hv₁,hM₁,hY₁,hLow₁⟩ := hSaddle y hy
  obtain ⟨u₂,v₂,hv₂,hM₂,hY₂,hLow₂⟩ := hSaddle z hz
  have h := norm_smallSupport_dysonKernel_reverseProduct_globalDepth_le hx hxStrict hv₁ hv₂ hM₁ hM₂
    hd (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
    (lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)) hLow₁ hLow₂
    (by simpa only [hY₁,hY₂] using hGap)
  dsimp only at h
  rw [hY₁,hY₂,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end
end AggarwalHuang
