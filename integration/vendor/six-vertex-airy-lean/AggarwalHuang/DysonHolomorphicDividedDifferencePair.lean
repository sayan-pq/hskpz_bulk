import AggarwalHuang.HolomorphicJointDividedDifference
import AggarwalHuang.DysonReflectedCauchyReciprocity

/-! # Two-contour path independence after removal of the common pole -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem nativeDividedDifferencePair_swap_on_ball
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hU : U.path '' Icc a b ⊆ ball z₀ R) (hV : V.path '' Icc c d ⊆ ball z₀ R) :
    nativeDividedDifferencePair U V f=nativeDividedDifferencePair V U f := by
  classical
  let J := (ball z₀ R) ×ˢ (ball z₀ R)
  let K : ℂ × ℂ → ℂ := J.piecewise (fun p => dslope f p.1 p.2) 0
  have hJoint := continuousOn_joint_dslope_of_differentiableOn isOpen_ball hf
  have hKM : Measurable K := hJoint.measurable_piecewise continuousOn_const
    (measurableSet_ball.prod measurableSet_ball)
  have hKOn : ContinuousOn K J := hJoint.congr (fun p hp => piecewise_eq_of_mem J _ _ hp)
  have hPaths : ContinuousOn (fun p : ℝ × ℝ => (U.path p.1,V.path p.2)) ((Icc a b) ×ˢ (Icc c d)) := by
    have h₁ : MapsTo (Prod.fst : ℝ × ℝ → ℝ) ((Icc a b) ×ˢ (Icc c d)) (Icc a b) := fun _ hp => hp.1
    have h₂ : MapsTo (Prod.snd : ℝ × ℝ → ℝ) ((Icc a b) ×ˢ (Icc c d)) (Icc c d) := fun _ hp => hp.2
    exact (U.continuousOn_path.comp continuousOn_fst h₁).prodMk
      (V.continuousOn_path.comp continuousOn_snd h₂)
  have hMaps : MapsTo (fun p : ℝ × ℝ => (U.path p.1,V.path p.2)) ((Icc a b) ×ˢ (Icc c d)) J :=
    fun p hp => ⟨hU (mem_image_of_mem _ hp.1),hV (mem_image_of_mem _ hp.2)⟩
  have hSwap := U.integral_integral_swap_of_parameter_continuous_kernel hab hcd V K hKM
    (hKOn.comp hPaths hMaps)
  have hEq (q : ℝ) (hq : q ∈ Icc a b) (r : ℝ) (hr : r ∈ Icc c d) :
      K (U.path q,V.path r)=dslope f (U.path q) (V.path r) :=
    piecewise_eq_of_mem J _ _ ⟨hU (mem_image_of_mem _ hq),hV (mem_image_of_mem _ hr)⟩
  unfold nativeDividedDifferencePair DysonContourArc.integral at *
  convert hSwap.symm using 1
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hcd] at hr
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hab] at hq
    dsimp only
    rw [hEq q hq r hr]
  · apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hab] at hq
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hcd] at hr
    dsimp only
    rw [hEq q hq r hr,complex_dslope_swap f (U.path q) (V.path r)]

theorem nativeDividedDifferencePair_eq_of_same_endpoints_on_ball
    {a b c d a' b' c' d' : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d')
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (U' : DysonContourArc a' b') (V' : DysonContourArc c' d')
    {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hU : U.path '' Icc a b ⊆ ball z₀ R) (hV : V.path '' Icc c d ⊆ ball z₀ R)
    (hU' : U'.path '' Icc a' b' ⊆ ball z₀ R) (hV' : V'.path '' Icc c' d' ⊆ ball z₀ R)
    (hUS : U.path a=U'.path a') (hUE : U.path b=U'.path b')
    (hVS : V.path c=V'.path c') (hVE : V.path d=V'.path d') :
    nativeDividedDifferencePair U V f=nativeDividedDifferencePair U' V' f := by
  have hInner : nativeDividedDifferencePair U V f=nativeDividedDifferencePair U' V f := by
    unfold nativeDividedDifferencePair DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hcd] at hr
    dsimp only
    congr 1
    exact U.integral_dslope_eq_of_same_endpoints_on_ball hab hab' U' hf
      (hV (mem_image_of_mem _ hr)) hU hU' hUS hUE
  have hInner' : nativeDividedDifferencePair V U' f=nativeDividedDifferencePair V' U' f := by
    unfold nativeDividedDifferencePair DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hab'] at hq
    dsimp only
    congr 1
    exact V.integral_dslope_eq_of_same_endpoints_on_ball hcd hcd' V' hf
      (hU' (mem_image_of_mem _ hq)) hV hV' hVS hVE
  rw [hInner,nativeDividedDifferencePair_swap_on_ball hab' hcd U' V hf hU' hV,hInner',
    nativeDividedDifferencePair_swap_on_ball hcd' hab' V' U' hf hV' hU']

end
end AggarwalHuang
