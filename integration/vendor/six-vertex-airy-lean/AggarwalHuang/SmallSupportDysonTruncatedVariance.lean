import AggarwalHuang.SmallSupportDysonDepthWindowVariance
import AggarwalHuang.SmallSupportDysonNearEdgeComplement

/-!
# The complete truncated near-edge contribution to count variance
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem abs_integral_smallSupport_dysonKernel_truncated_nearEdge_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {E s δ D ε : ℝ} (hδ : 0<δ) (hδw : δ≤(E-s)/2) (hBand : 2*(E-s)≤D)
    (hε : 0<ε) (hNε : 1≤criticalCount m*ε^3) (hCut : 60*ε^2≤E-s)
    (hSaddle : ∀ y∈Icc (E-D) (E-δ), HasNearEdgeDysonSaddleAt x E y) :
    let t := (criticalCount m)⁻¹
    let R := Ioc s (E-δ) ×ˢ Ioc (E-D) s
    |∫ p in R, dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume)|≤
      1000000000000000000000000*Real.log (1+criticalCount m*((E-s)/2))+
      72000000000000000000000*Real.log ((E-s)/δ)*Real.log (D/(E-s)) := by
  intro t R
  let w := (E-s)/2
  let L := Ioc s (s+w) ×ˢ Ioc (s-w) s
  let K (p : ℝ×ℝ) := dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
  have hs : 0<E-s := by linarith only [hδ,hδw]
  have hw : 0≤w := by dsimp only [w]; positivity
  have hL : MeasurableSet L := measurableSet_Ioc.prod measurableSet_Ioc
  have hSub : L⊆R := by
    intro p hp
    exact ⟨⟨hp.1.1,by have h := hp.1.2; dsimp only [w] at h; linarith only [h,hδw]⟩,
      ⟨by have h := hp.2.1; dsimp only [w] at h; linarith only [h,hBand,hs],hp.2.2⟩⟩
  have hWindow : ∀ y∈Icc (s-w) (s+w), HasNearEdgeDysonSaddleAt x E y := by
    intro y hy
    apply hSaddle y
    dsimp only [w] at hy
    constructor <;> linarith only [hy.1,hy.2,hBand,hδw,hs]
  have hLocal := abs_smallSupport_dysonKernel_depthWindow_le hxStrict hx hw (le_refl w)
    hε hNε hCut hWindow
  have hFar := abs_integral_smallSupport_dysonKernel_nearEdge_complement_le hxStrict hx hδ
    (show δ≤E-s by linarith only [hδw,hs]) (show E-s≤D by linarith only [hBand,hs]) hSaddle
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
  change |∫ p in R, K p ∂((volume : Measure ℝ).prod volume)|≤_
  rw [←hSplit]
  exact (abs_add_le _ _).trans (add_le_add hLocal hFar)

theorem smallSupport_dysonCountVariance_le_truncated_nearEdge_add_tail {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ))
    {E s δ D ε T : ℝ} (hδ : 0<δ) (hδw : δ≤(E-s)/2) (hBand : 2*(E-s)≤D)
    (hε : 0<ε) (hNε : 1≤criticalCount m*ε^3) (hCut : 60*ε^2≤E-s)
    (hSaddle : ∀ y∈Icc (E-D) (E-δ), HasNearEdgeDysonSaddleAt x E y)
    (hTail : (∫ p in (Ioi s ×ˢ Iic s)\(Ioc s (E-δ) ×ˢ Ioc (E-D) s),
      dysonDeformedKernel (criticalCount m)⁻¹ x p.1 p.2*
        dysonDeformedKernel (criticalCount m)⁻¹ x p.2 p.1
          ∂((volume : Measure ℝ).prod volume))≤T) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s≤
      1000000000000000000000000*Real.log (1+criticalCount m*((E-s)/2))+
      72000000000000000000000*Real.log ((E-s)/δ)*Real.log (D/(E-s))+T := by
  apply deformedDysonCountVariance_le_of_crossProduct_bounds (inv_pos.mpr (criticalCount_pos m))
    hxStrict s (Ioc s (E-δ) ×ˢ Ioc (E-D) s) (measurableSet_Ioc.prod measurableSet_Ioc)
    (prod_mono Ioc_subset_Ioi_self Ioc_subset_Iic_self) _ hTail
  exact (le_abs_self _).trans
    (abs_integral_smallSupport_dysonKernel_truncated_nearEdge_le hxStrict hx hδ hδw hBand hε hNε hCut hSaddle)

/-- Every actual small deterministic source has a fixed edge such that
the full truncated edge rectangle obeys the quantitative contour bound. -/
theorem exists_smallSupport_dysonKernel_truncated_nearEdge_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i, |x i|≤(1/100:ℝ)) :
    ∃ E : ℝ, ∀ s δ D ε : ℝ, 0<δ → δ≤(E-s)/2 → 2*(E-s)≤D → D<(1/768:ℝ) →
      0<ε → 1≤criticalCount m*ε^3 → 60*ε^2≤E-s →
      let t := (criticalCount m)⁻¹
      let R := Ioc s (E-δ) ×ˢ Ioc (E-D) s
      |∫ p in R, dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)|≤
        1000000000000000000000000*Real.log (1+criticalCount m*((E-s)/2))+
        72000000000000000000000*Real.log ((E-s)/δ)*Real.log (D/(E-s)) := by
  obtain ⟨E,hE⟩ := exists_smallSupport_nearEdgeSaddle_witnesses x hx
  refine ⟨E,fun s δ D ε hδ hδw hBand hD hε hNε hCut => ?_⟩
  apply abs_integral_smallSupport_dysonKernel_truncated_nearEdge_le hxStrict hx hδ hδw hBand hε hNε hCut
  intro y hy
  apply hE y
  constructor <;> linarith only [hy.1,hy.2,hD,hδ]

end
end AggarwalHuang
