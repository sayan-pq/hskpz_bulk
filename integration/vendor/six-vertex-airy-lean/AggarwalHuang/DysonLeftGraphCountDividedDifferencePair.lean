import AggarwalHuang.DysonLeftGraphCountDividedDifferencePathIndependence
import AggarwalHuang.DysonHolomorphicDividedDifferencePair

/-! # Finite two-contour deformation of the left graph-count divided difference -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_left_graph_count_dslope_eq_verticalKernel {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) {u v : ℂ}
    (hu : u.re < (G.path u.im).re) (hv : v.re < (G.path v.im).re)
    (hcu : u.re < c) (hcv : v.re < c) :
    dslope (dysonGraphCountIntegrand x t E G) u v=
      dslope (fun z => I*dysonVerticalCountKernel x t E c z) u v := by
  have hU := dyson_left_graph_count_eventuallyEq_verticalKernel x ht E c G hBound hVel hVelocity hu hcu
  have hV := dyson_left_graph_count_eventuallyEq_verticalKernel x ht E c G hBound hVel hVelocity hv hcv
  by_cases h : u=v
  · rw [h,dslope_same,dslope_same]
    exact hV.deriv_eq
  · rw [dslope_of_ne _ (Ne.symm h),dslope_of_ne _ (Ne.symm h),slope_def_field,slope_def_field,
      hU.eq_of_nhds,hV.eq_of_nhds]

theorem nativeDividedDifferencePair_congr_on_paths
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) {f g : ℂ → ℂ}
    (hEq : ∀ u ∈ U.path '' Icc a b,∀ v ∈ V.path '' Icc c d,dslope f u v=dslope g u v) :
    nativeDividedDifferencePair U V f=nativeDividedDifferencePair U V g := by
  unfold nativeDividedDifferencePair DysonContourArc.integral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hcd] at hr
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hab] at hq
  dsimp only
  rw [hEq _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ hr)]

theorem dyson_left_graph_count_native_pair_path_independence {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M)
    {a b c d a' b' c' d' : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d')
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (U' : DysonContourArc a' b') (V' : DysonContourArc c' d')
    (hMeta : ∀ z ∈ (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
        (U'.path '' Icc a' b' ∪ V'.path '' Icc c' d'),
      0 < z.im ∧ z.re < (G.path z.im).re)
    (hUS : U.path a=U'.path a') (hUE : U.path b=U'.path b')
    (hVS : V.path c=V'.path c') (hVE : V.path d=V'.path d') :
    nativeDividedDifferencePair U V (dysonGraphCountIntegrand x t E G)=
      nativeDividedDifferencePair U' V' (dysonGraphCountIntegrand x t E G) := by
  let K := (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
    (U'.path '' Icc a' b' ∪ V'.path '' Icc c' d')
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn U.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn V.continuousOn_path)).union
    ((isCompact_Icc.image_of_continuousOn U'.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn V'.continuousOn_path))
  obtain ⟨R,_hR,hBall⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball hK
    (fun z hz => (hMeta z hz).1)
  let H := fun z => I*dysonVerticalCountKernel x t E (R+1) z
  have hHD : DifferentiableOn ℂ H (ball ((R:ℂ)*I) R) :=
    ((differentiableOn_dysonVerticalCountKernel_upper_left x ht E (R+1)).mono
      (upper_tangent_ball_subset_upper_left R)).const_mul I
  have hUB : U.path '' Icc a b ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inl (Or.inl hz))
  have hVB : V.path '' Icc c d ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inl (Or.inr hz))
  have hU'B : U'.path '' Icc a' b' ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inr (Or.inl hz))
  have hV'B : V'.path '' Icc c' d' ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inr (Or.inr hz))
  have hEq (u : ℂ) (hu : u ∈ K) (v : ℂ) (hv : v ∈ K) :
      dslope (dysonGraphCountIntegrand x t E G) u v=dslope H u v :=
    dyson_left_graph_count_dslope_eq_verticalKernel x ht E (R+1) G hBound hVel hVelocity
      (hMeta u hu).2 (hMeta v hv).2
      (upper_tangent_ball_subset_upper_left R (hBall hu)).2
      (upper_tangent_ball_subset_upper_left R (hBall hv)).2
  calc
    _ = nativeDividedDifferencePair U V H := nativeDividedDifferencePair_congr_on_paths hab hcd U V
      (fun u hu v hv => hEq u (Or.inl (Or.inl hu)) v (Or.inl (Or.inr hv)))
    _ = nativeDividedDifferencePair U' V' H := nativeDividedDifferencePair_eq_of_same_endpoints_on_ball
      hab hcd hab' hcd' U V U' V' hHD hUB hVB hU'B hV'B hUS hUE hVS hVE
    _ = _ := (nativeDividedDifferencePair_congr_on_paths hab' hcd' U' V'
      (fun u hu v hv => hEq u (Or.inr (Or.inl hu)) v (Or.inr (Or.inr hv)))).symm

end
end AggarwalHuang
