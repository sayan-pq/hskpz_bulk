import AggarwalHuang.DysonLeftGraphCountPathIndependence
import AggarwalHuang.DysonArcHolomorphicDividedDifference

/-! # Left graph-count divided differences have finite path independence

Both endpoints of the divided difference may coincide. The derivative at
the diagonal is identified using the actual open left side of the graph.
-/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_left_graph_count_eventuallyEq_verticalKernel {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) {z : ℂ}
    (hLeft : z.re < (G.path z.im).re) (hc : z.re < c) :
    dysonGraphCountIntegrand x t E G =ᶠ[nhds z] (fun w => I*dysonVerticalCountKernel x t E c w) := by
  let S := {w : ℂ | w.re < (G.path w.im).re ∧ w.re < c}
  have hS : IsOpen S :=
    (isOpen_lt Complex.continuous_re
      (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im))).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  filter_upwards [hS.mem_nhds (show z ∈ S from ⟨hLeft,hc⟩)] with w hw
  exact dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c G hBound hVel hVelocity hw.1 hw.2

theorem dyson_left_graph_count_native_dslope_path_independence {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hγUpper : ∀ q ∈ Icc a b,0 < (γ.path q).im) (hηUpper : ∀ q ∈ Icc c d,0 < (η.path q).im)
    (hγLeft : ∀ q ∈ Icc a b,(γ.path q).re < (G.path (γ.path q).im).re)
    (hηLeft : ∀ q ∈ Icc c d,(η.path q).re < (G.path (η.path q).im).re)
    (hStart : γ.path a=η.path c) (hEnd : γ.path b=η.path d)
    {v : ℂ} (hvUpper : 0 < v.im) (hvLeft : v.re < (G.path v.im).re) :
    γ.integral (fun u => dslope (dysonGraphCountIntegrand x t E G) u v)=
      η.integral (fun u => dslope (dysonGraphCountIntegrand x t E G) u v) := by
  let K := (γ.path '' Icc a b ∪ η.path '' Icc c d) ∪ {v}
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn γ.continuousOn_path).union
    (isCompact_Icc.image_of_continuousOn η.continuousOn_path)).union isCompact_singleton
  have hUpper (z : ℂ) (hz : z ∈ K) : 0 < z.im := by
    rcases hz with (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)|hz
    · exact hγUpper q hq
    · exact hηUpper q hq
    · simpa only [mem_singleton_iff] using hz ▸ hvUpper
  obtain ⟨R,_hR,hBall⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball hK hUpper
  let H := fun z => I*dysonVerticalCountKernel x t E (R+1) z
  have hHD : DifferentiableOn ℂ H (ball ((R:ℂ)*I) R) :=
    ((differentiableOn_dysonVerticalCountKernel_upper_left x ht E (R+1)).mono
      (upper_tangent_ball_subset_upper_left R)).const_mul I
  have hγBall : γ.path '' Icc a b ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inl (Or.inl hz))
  have hηBall : η.path '' Icc c d ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inl (Or.inr hz))
  have hvBall : v ∈ ball ((R:ℂ)*I) R := hBall (Or.inr (mem_singleton v))
  have hV := dyson_left_graph_count_eventuallyEq_verticalKernel x ht E (R+1) G hBound hVel hVelocity hvLeft
    (upper_tangent_ball_subset_upper_left R hvBall).2
  have hEq (z : ℂ) (hzB : z ∈ ball ((R:ℂ)*I) R) (hzL : z.re < (G.path z.im).re) :
      dslope (dysonGraphCountIntegrand x t E G) z v=dslope H z v := by
    by_cases hz : z=v
    · rw [hz,dslope_same,dslope_same]
      exact hV.deriv_eq
    · rw [dslope_of_ne _ (Ne.symm hz),dslope_of_ne _ (Ne.symm hz),slope_def_field,slope_def_field]
      rw [hV.eq_of_nhds,dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E (R+1) G
        hBound hVel hVelocity hzL (upper_tangent_ball_subset_upper_left R hzB).2]
  calc
    _ = γ.integral (fun u => dslope H u v) := by
      unfold DysonContourArc.integral
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hab] at hq
      dsimp only
      rw [hEq _ (hγBall (mem_image_of_mem _ hq)) (hγLeft q hq)]
    _ = η.integral (fun u => dslope H u v) := γ.integral_dslope_eq_of_same_endpoints_on_ball
      hab hcd η hHD hvBall hγBall hηBall hStart hEnd
    _ = _ := by
      unfold DysonContourArc.integral
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hcd] at hq
      dsimp only
      rw [hEq _ (hηBall (mem_image_of_mem _ hq)) (hηLeft q hq)]

end
end AggarwalHuang
