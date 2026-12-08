import AggarwalHuang.SmallSupportDysonCommonEdgeBounds
import AggarwalHuang.DeformedDysonVarianceEdgeCutoff

/-!
# The complete truncated bulk rectangle with common actual edges
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_smallSupport_dysonKernel_bulkCentralRectangle_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er s η δ : ℝ} (hN : 2 ≤ criticalCount m) (hη : 0<η)
    (hs : η ≤ min (s-El) (Er-s)) (hδ : 0<δ) (hδη : δ ≤ η/2) (hWidth : Er-El ≤ 6)
    (hSaddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-El) (Er-y)/30 ≤ v^2) :
    let D := η/3840
    let h := Real.sqrt (η/60)
    let t := (criticalCount m)⁻¹
    let R := Ioc s (Er-δ) ×ˢ Ioc (El+δ) s
    |∫ p in R,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume)| ≤ (4*(bulkDysonKernelConstant h)^2)*Real.log (1+criticalCount m*D)+
          3600*(separatedDysonKernelConstant D)^2*Real.log (6/δ)^2 := by
  intro D h t R
  let L := Ioc s (s+D) ×ˢ Ioc (s-D) s
  let K (p : ℝ×ℝ) := dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
  have hD : 0<D := by unfold D; positivity
  have hDHi : D ≤ η/2 := by unfold D; linarith only [hη]
  have hsLeft : η ≤ s-El := hs.trans (min_le_left _ _)
  have hsRight : η ≤ Er-s := hs.trans (min_le_right _ _)
  have hL : MeasurableSet L := measurableSet_Ioc.prod measurableSet_Ioc
  have hRm : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hSub : L⊆R := by
    intro p hp
    exact ⟨⟨hp.1.1,by linarith only [hp.1.2,hDHi,hδη,hsRight]⟩,
      ⟨by linarith only [hp.2.1,hDHi,hδη,hsLeft],hp.2.2⟩⟩
  have hSquare : R\L⊆Ioc (El+δ) (Er-δ) ×ˢ Ioc (El+δ) (Er-δ) := by
    intro p hp
    exact ⟨⟨by linarith only [hp.1.1.1,hsLeft,hδη,hη],hp.1.1.2⟩,
      ⟨hp.1.2.1,by linarith only [hp.1.2.2,hsRight,hδη,hη]⟩⟩
  have hGap (p : ℝ×ℝ) (hp : p∈R\L) : D ≤ |p.2-p.1| := by
    have hOrder : p.2 ≤ p.1 := hp.1.2.2.trans hp.1.1.1.le
    rw [abs_of_nonpos (sub_nonpos.mpr hOrder)]
    by_contra hg
    have hClose : p.1-p.2<D := by linarith only [not_le.mp hg]
    apply hp.2
    exact ⟨⟨hp.1.1.1,by linarith only [hClose,hp.1.2.2]⟩,
      ⟨by linarith only [hClose,hp.1.1.1],hp.1.2.2⟩⟩
  have hCut : 2*δ ≤ Er-El := by linarith only [hsLeft,hsRight,hδη,hη]
  have hLocal := abs_smallSupport_dysonKernel_bulkWindow_of_globalDepth_saddles_le hx hxStrict hN hη hs hSaddle
  have hFar := abs_smallSupport_dysonKernel_separatedRegion_of_globalDepth_saddles_le hx hxStrict
    hδ hCut hWidth hD hSaddle (R\L) (hRm.diff hL) hSquare hGap
  dsimp only at hLocal hFar
  have hKC : Continuous K := by
    have h := continuous_dysonDeformedKernel_pair t x
    have hSwap := h.comp (continuous_swap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    exact h.mul hSwap
  have hKI : IntegrableOn K R ((volume : Measure ℝ).prod volume) :=
    (hKC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hSplit := integral_inter_add_diff hL hKI
  rw [inter_eq_right.mpr hSub] at hSplit
  change |∫ p in R,K p ∂((volume : Measure ℝ).prod volume)| ≤ _
  rw [←hSplit]
  exact (abs_add_le _ _).trans (add_le_add hLocal hFar)

theorem smallSupport_dysonCountVariance_bulk_le_of_extreme_caps {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er s η δ C : ℝ} (hm : 2 ≤ m+1) (hη : 0<η)
    (hs : η ≤ min (s-El) (Er-s)) (hδ : 0<δ) (hδη : δ ≤ η/2) (hWidth : Er-El ≤ 6)
    (hSaddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-El) (Er-y)/30 ≤ v^2)
    (hUpper : deformedDysonCountVariance (criticalCount m)⁻¹ x (Er-δ) ≤ C)
    (hLower : deformedDysonCountVariance (criticalCount m)⁻¹ x (El+δ) ≤ C) :
    let D := η/3840
    let h := Real.sqrt (η/60)
    deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ 2*((4*(bulkDysonKernelConstant h)^2)*Real.log (1+criticalCount m*D)+
        3600*(separatedDysonKernelConstant D)^2*Real.log (6/δ)^2)+6*C := by
  intro D h
  have hN : 2 ≤ criticalCount m := by unfold criticalCount; exact_mod_cast hm
  apply deformedDysonCountVariance_le_of_central_and_extreme_bounds hm
    (inv_pos.mpr (criticalCount_pos m)) hxStrict
    (by have h := hs.trans (min_le_left _ _); linarith only [h,hδη,hη] : El+δ ≤ s)
    (by have h := hs.trans (min_le_right _ _); linarith only [h,hδη,hη] : s ≤ Er-δ)
    _ hUpper hLower
  exact (le_abs_self _).trans
    (abs_smallSupport_dysonKernel_bulkCentralRectangle_le hx hxStrict hN hη hs hδ hδη hWidth hSaddle)

end
end AggarwalHuang
