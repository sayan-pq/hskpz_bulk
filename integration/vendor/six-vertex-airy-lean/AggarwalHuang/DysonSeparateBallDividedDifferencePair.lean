import AggarwalHuang.DysonHolomorphicDividedDifferencePair

/-! # Finite divided-difference deformation in two separate holomorphic disks -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.integral_dslope_eq_of_same_endpoints_on_ball_any_second
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    {f : ℂ → ℂ} {z₀ v : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hγ : γ.path '' Icc a b ⊆ ball z₀ R) (hη : η.path '' Icc c d ⊆ ball z₀ R)
    (hStart : γ.path a=η.path c) (hEnd : γ.path b=η.path d) :
    γ.integral (fun u => dslope f u v)=η.integral (fun u => dslope f u v) := by
  have hD : DifferentiableOn ℂ (dslope f v) (ball z₀ R) := by
    by_cases hv : v ∈ ball z₀ R
    · exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv)).mpr hf
    · exact (differentiableOn_dslope_of_notMem hv).mpr hf
  obtain ⟨P,hP⟩ := hD.isExactOn_ball
  have hγI : γ.integral (fun u => dslope f u v)=P (γ.path b)-P (γ.path a) := by
    apply γ.integral_eq_sub_of_primitive hab
    · intro z hz
      rw [complex_dslope_swap f z v]
      exact hP z (hγ hz)
    · exact (hD.continuousOn.mono hγ).congr (fun z _ => complex_dslope_swap f z v)
  have hηI : η.integral (fun u => dslope f u v)=P (η.path d)-P (η.path c) := by
    apply η.integral_eq_sub_of_primitive hcd
    · intro z hz
      rw [complex_dslope_swap f z v]
      exact hP z (hη hz)
    · exact (hD.continuousOn.mono hη).congr (fun z _ => complex_dslope_swap f z v)
  rw [hγI,hηI,hStart,hEnd]

theorem nativeDividedDifferencePair_swap_on_open
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    {f : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S) :
    nativeDividedDifferencePair U V f=nativeDividedDifferencePair V U f := by
  classical
  let J := S ×ˢ S
  let K : ℂ × ℂ → ℂ := J.piecewise (fun p => dslope f p.1 p.2) 0
  have hJoint := continuousOn_joint_dslope_of_differentiableOn hS hf
  have hKM : Measurable K := hJoint.measurable_piecewise continuousOn_const (hS.measurableSet.prod hS.measurableSet)
  have hKOn : ContinuousOn K J := hJoint.congr (fun p hp => piecewise_eq_of_mem J _ _ hp)
  have hPaths : ContinuousOn (fun p : ℝ × ℝ => (U.path p.1,V.path p.2)) ((Icc a b) ×ˢ (Icc c d)) := by
    have h₁ : MapsTo (Prod.fst : ℝ × ℝ → ℝ) ((Icc a b) ×ˢ (Icc c d)) (Icc a b) := fun _ hp => hp.1
    have h₂ : MapsTo (Prod.snd : ℝ × ℝ → ℝ) ((Icc a b) ×ˢ (Icc c d)) (Icc c d) := fun _ hp => hp.2
    exact (U.continuousOn_path.comp continuousOn_fst h₁).prodMk
      (V.continuousOn_path.comp continuousOn_snd h₂)
  have hMaps : MapsTo (fun p : ℝ × ℝ => (U.path p.1,V.path p.2)) ((Icc a b) ×ˢ (Icc c d)) J :=
    fun p hp => ⟨hU (mem_image_of_mem _ hp.1),hV (mem_image_of_mem _ hp.2)⟩
  have hSwap := U.integral_integral_swap_of_parameter_continuous_kernel hab hcd V K hKM (hKOn.comp hPaths hMaps)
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

theorem nativeDividedDifferencePair_eq_of_same_endpoints_on_two_balls
    {a b c d a' b' c' d' : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d')
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (U' : DysonContourArc a' b') (V' : DysonContourArc c' d')
    {f : ℂ → ℂ} {z₁ z₂ : ℂ} {R₁ R₂ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₁ R₁ ∪ ball z₂ R₂))
    (hU : U.path '' Icc a b ⊆ ball z₁ R₁) (hV : V.path '' Icc c d ⊆ ball z₂ R₂)
    (hU' : U'.path '' Icc a' b' ⊆ ball z₁ R₁) (hV' : V'.path '' Icc c' d' ⊆ ball z₂ R₂)
    (hUS : U.path a=U'.path a') (hUE : U.path b=U'.path b')
    (hVS : V.path c=V'.path c') (hVE : V.path d=V'.path d') :
    nativeDividedDifferencePair U V f=nativeDividedDifferencePair U' V' f := by
  have hF₁ := hf.mono (subset_union_left : ball z₁ R₁ ⊆ ball z₁ R₁ ∪ ball z₂ R₂)
  have hF₂ := hf.mono (subset_union_right : ball z₂ R₂ ⊆ ball z₁ R₁ ∪ ball z₂ R₂)
  have hInner : nativeDividedDifferencePair U V f=nativeDividedDifferencePair U' V f := by
    unfold nativeDividedDifferencePair DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    congr 1
    exact U.integral_dslope_eq_of_same_endpoints_on_ball_any_second hab hab' U' hF₁ hU hU' hUS hUE
  have hInner' : nativeDividedDifferencePair V U' f=nativeDividedDifferencePair V' U' f := by
    unfold nativeDividedDifferencePair DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    congr 1
    exact V.integral_dslope_eq_of_same_endpoints_on_ball_any_second hcd hcd' V' hF₂ hV hV' hVS hVE
  rw [hInner,nativeDividedDifferencePair_swap_on_open hab' hcd U' V (isOpen_ball.union isOpen_ball) hf
      (hU'.trans subset_union_left) (hV.trans subset_union_right),hInner',
    nativeDividedDifferencePair_swap_on_open hcd' hab' V' U' (isOpen_ball.union isOpen_ball) hf
      (hV'.trans subset_union_right) (hU'.trans subset_union_left)]

end
end AggarwalHuang
