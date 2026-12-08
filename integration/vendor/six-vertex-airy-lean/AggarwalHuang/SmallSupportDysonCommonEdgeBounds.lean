import AggarwalHuang.SmallSupportDysonBulkLocalVariance
import AggarwalHuang.SmallSupportDysonSeparatedVariance

/-!
# Bulk and separated variance estimates with a common pair of actual edges
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_smallSupport_dysonKernel_bulkWindow_of_globalDepth_saddles_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er s η : ℝ} (hN : 2 ≤ criticalCount m) (hη : 0<η)
    (hs : η ≤ min (s-El) (Er-s))
    (hSaddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-El) (Er-y)/30 ≤ v^2) :
    let D := η/3840
    let h := Real.sqrt (η/60)
    let t := (criticalCount m)⁻¹
    |∫ p in Ioc s (s+D) ×ˢ Ioc (s-D) s,
      dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)| ≤ (4*(bulkDysonKernelConstant h)^2)*Real.log (1+criticalCount m*D) := by
  intro D h t
  have hD : 0<D := by unfold D; positivity
  have hh : 0<h := Real.sqrt_pos.mpr (by positivity)
  have hSq : h^2=η/60 := Real.sq_sqrt (by positivity)
  have hDHi : D ≤ η/2 := by unfold D; linarith only [hη]
  have hsLeft : η ≤ s-El := hs.trans (min_le_left _ _)
  have hsRight : η ≤ Er-s := hs.trans (min_le_right _ _)
  have hFloor : ∀ y∈Icc (s-D) (s+D),∃ u v : ℝ,h ≤ v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y := by
    intro y hy
    have hyInterior : y∈Ioo El Er :=
      ⟨by linarith only [hy.1,hsLeft,hDHi,hη],by linarith only [hy.2,hsRight,hDHi,hη]⟩
    obtain ⟨u,v,hv,hM,hY,hLow⟩ := hSaddle y hyInterior
    have hDepth : η/2 ≤ min (y-El) (Er-y) := le_min
      (by linarith only [hy.1,hsLeft,hDHi]) (by linarith only [hy.2,hsRight,hDHi])
    have hLower : η/60 ≤ v^2 := by linarith only [hDepth,hLow]
    refine ⟨u,v,?_,hM,hY⟩
    exact (Real.sqrt_le_iff).2 ⟨hv.le,hLower⟩
  apply abs_smallSupport_dysonKernel_bulk_crossWindow_le hx hxStrict hN hD.le hh _ hFloor
  rw [hSq]
  unfold D
  linarith

theorem abs_smallSupport_dysonKernel_separatedRegion_of_globalDepth_saddles_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er δ d : ℝ} (hδ : 0<δ) (hCut : 2*δ ≤ Er-El) (hWidth : Er-El ≤ 6) (hd : 0<d)
    (hSaddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-El) (Er-y)/30 ≤ v^2)
    (R : Set (ℝ×ℝ)) (hR : MeasurableSet R)
    (hSub : R⊆Ioc (El+δ) (Er-δ) ×ˢ Ioc (El+δ) (Er-δ))
    (hGap : ∀ p∈R,d ≤ |p.2-p.1|) :
    |∫ p in R,dysonDeformedKernel (criticalCount m)⁻¹ x p.1 p.2*
      dysonDeformedKernel (criticalCount m)⁻¹ x p.2 p.1 ∂((volume : Measure ℝ).prod volume)| ≤ 3600*(separatedDysonKernelConstant d)^2*Real.log (6/δ)^2 := by
  let K (p : ℝ×ℝ) := dysonDeformedKernel (criticalCount m)⁻¹ x p.1 p.2*
    dysonDeformedKernel (criticalCount m)⁻¹ x p.2 p.1
  have hPoint (p : ℝ×ℝ) (hp : p∈R) :
      ‖K p‖ ≤ (900*(separatedDysonKernelConstant d)^2)/
        (min (p.1-El) (Er-p.1)*min (p.2-El) (Er-p.2)) := by
    have hSquare := hSub hp
    have hFirst : p.1∈Ioo El Er :=
      ⟨by linarith only [hSquare.1.1,hδ],by linarith only [hSquare.1.2,hδ]⟩
    have hSecond : p.2∈Ioo El Er :=
      ⟨by linarith only [hSquare.2.1,hδ],by linarith only [hSquare.2.2,hδ]⟩
    obtain ⟨u₁,v₁,hv₁,hM₁,hY₁,hLow₁⟩ := hSaddle p.1 hFirst
    obtain ⟨u₂,v₂,hv₂,hM₂,hY₂,hLow₂⟩ := hSaddle p.2 hSecond
    have h := norm_smallSupport_dysonKernel_reverseProduct_globalDepth_le hx hxStrict hv₁ hv₂ hM₁ hM₂ hd
      (lt_min (sub_pos.mpr hFirst.1) (sub_pos.mpr hFirst.2))
      (lt_min (sub_pos.mpr hSecond.1) (sub_pos.mpr hSecond.2)) hLow₁ hLow₂
      (by simpa only [hY₁,hY₂] using hGap p hp)
    dsimp only at h
    rw [hY₁,hY₂,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at h
    simpa only [K,Real.norm_eq_abs] using h
  have hIntegral := norm_integral_on_subset_reciprocalMinDepthRectangle_le_width_six
    K hδ hCut hWidth (by positivity) hR hSub hPoint
  simpa only [K,Real.norm_eq_abs,show (4:ℝ)*(900*(separatedDysonKernelConstant d)^2)=
    3600*(separatedDysonKernelConstant d)^2 by ring] using hIntegral

end
end AggarwalHuang
