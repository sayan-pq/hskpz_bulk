import AggarwalHuang.SmallSupportDysonTruncatedVariance
import AggarwalHuang.SmallSupportDysonCommonEdgeBounds
import AggarwalHuang.SmallSupportDysonExtremeCount
import AggarwalHuang.DeformedDysonVarianceEdgeCutoff

/-!
# The full truncated near-edge rectangle, including its separated complement
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_smallSupport_dysonKernel_nearEdgeCentralRectangle_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er s δ D ε : ℝ} (hδ : 0<δ) (hδw : δ ≤ (Er-s)/2)
    (hBand : 2*(Er-s) ≤ D) (hD : D<(1/768:ℝ)) (hLeftCut : El+δ ≤ Er-D)
    (hWidth : Er-El ≤ 6) (hε : 0<ε) (hNε : 1 ≤ criticalCount m*ε^3) (hCut : 60*ε^2 ≤ Er-s)
    (hSaddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-El) (Er-y)/30 ≤ v^2)
    (hRight : ∃ b∈Icc (99/100:ℝ) (101/100:ℝ),dysonHeightMass x b 0=criticalCount m ∧
      dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er) :
    let t := (criticalCount m)⁻¹
    let R := Ioc s (Er-δ) ×ˢ Ioc (El+δ) s
    |∫ p in R,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume)| ≤ 1000000000000000000000000*Real.log (1+criticalCount m*((Er-s)/2))+
        72000000000000000000000*Real.log ((Er-s)/δ)*Real.log (D/(Er-s))+
        3600*(separatedDysonKernelConstant (D/2))^2*Real.log (6/δ)^2 := by
  intro t R
  let L := Ioc s (Er-δ) ×ˢ Ioc (Er-D) s
  let K (p : ℝ×ℝ) := dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
  have hs : 0<Er-s := by linarith only [hδ,hδw]
  have hDPos : 0<D := by linarith only [hBand,hs]
  have hL : MeasurableSet L := measurableSet_Ioc.prod measurableSet_Ioc
  have hRm : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hsLeft : El+δ ≤ s := by linarith only [hLeftCut,hBand,hs]
  have hsRight : s ≤ Er-δ := by linarith only [hδw,hs]
  have hSub : L⊆R := fun _ hp => ⟨hp.1,⟨hLeftCut.trans_lt hp.2.1,hp.2.2⟩⟩
  have hSquare : R\L⊆Ioc (El+δ) (Er-δ) ×ˢ Ioc (El+δ) (Er-δ) := by
    intro p hp
    exact ⟨⟨hsLeft.trans_lt hp.1.1.1,hp.1.1.2⟩,⟨hp.1.2.1,hp.1.2.2.trans hsRight⟩⟩
  have hGap (p : ℝ×ℝ) (hp : p∈R\L) : D/2 ≤ |p.2-p.1| := by
    have hpLow : p.2 ≤ Er-D := by
      by_contra hpLow
      exact hp.2 ⟨hp.1.1,⟨lt_of_not_ge hpLow,hp.1.2.2⟩⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hp.1.2.2.trans hp.1.1.1.le))]
    linarith only [hpLow,hp.1.1.1,hBand]
  have hCutoff : 2*δ ≤ Er-El := by linarith only [hsLeft,hsRight]
  obtain ⟨b,hb,hM,hEr⟩ := hRight
  have hEdgeSaddle : ∀ y∈Icc (Er-D) (Er-δ),HasNearEdgeDysonSaddleAt x Er y := by
    intro y hy
    rw [←hEr]
    apply smallSupport_nearEdgeSaddleAt_of_rightRoot hx hb hM
    rw [hEr]
    exact ⟨by linarith only [hy.1,hD],by linarith only [hy.2,hδ]⟩
  have hNear := abs_integral_smallSupport_dysonKernel_truncated_nearEdge_le hxStrict hx hδ hδw hBand
    hε hNε hCut hEdgeSaddle
  have hFar := abs_smallSupport_dysonKernel_separatedRegion_of_globalDepth_saddles_le hx hxStrict hδ
    hCutoff hWidth (half_pos hDPos) hSaddle (R\L) (hRm.diff hL) hSquare hGap
  dsimp only at hNear hFar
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
  exact ((abs_add_le _ _).trans (add_le_add hNear hFar)).trans_eq (by ring)

theorem smallSupport_dysonCountVariance_nearEdge_le_of_extreme_caps {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er s δ D ε C : ℝ} (hm : 2 ≤ m+1) (hδ : 0<δ) (hδw : δ ≤ (Er-s)/2)
    (hBand : 2*(Er-s) ≤ D) (hD : D<(1/768:ℝ)) (hLeftCut : El+δ ≤ Er-D)
    (hWidth : Er-El ≤ 6) (hε : 0<ε) (hNε : 1 ≤ criticalCount m*ε^3) (hCut : 60*ε^2 ≤ Er-s)
    (hSaddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧
      dysonHeightMass x u v=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧
        min (y-El) (Er-y)/30 ≤ v^2)
    (hRight : ∃ b∈Icc (99/100:ℝ) (101/100:ℝ),dysonHeightMass x b 0=criticalCount m ∧
      dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er)
    (hUpper : deformedDysonCountVariance (criticalCount m)⁻¹ x (Er-δ) ≤ C)
    (hLower : deformedDysonCountVariance (criticalCount m)⁻¹ x (El+δ) ≤ C) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ 2*(1000000000000000000000000*Real.log (1+criticalCount m*((Er-s)/2))+
        72000000000000000000000*Real.log ((Er-s)/δ)*Real.log (D/(Er-s))+
        3600*(separatedDysonKernelConstant (D/2))^2*Real.log (6/δ)^2)+6*C := by
  have hs : 0<Er-s := by linarith only [hδ,hδw]
  apply deformedDysonCountVariance_le_of_central_and_extreme_bounds hm
    (inv_pos.mpr (criticalCount_pos m)) hxStrict
    (by linarith only [hLeftCut,hBand,hs] : El+δ ≤ s)
    (by linarith only [hδw,hs] : s ≤ Er-δ)
    _ hUpper hLower
  exact (le_abs_self _).trans
    (abs_smallSupport_dysonKernel_nearEdgeCentralRectangle_le hx hxStrict hδ hδw hBand hD hLeftCut hWidth
      hε hNε hCut hSaddle hRight)

end
end AggarwalHuang
