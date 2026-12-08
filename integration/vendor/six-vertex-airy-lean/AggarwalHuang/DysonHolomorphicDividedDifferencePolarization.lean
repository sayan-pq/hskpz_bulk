import AggarwalHuang.DysonSeparateBallDividedDifferencePair
import AggarwalHuang.DysonArcBranchDefectReciprocity

/-! # Finite polarization of a holomorphic divided difference along endpoint chains -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.intervalIntegrable_outer_dslope_on_open
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    {f : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S) :
    IntervalIntegrable (fun r => V.velocity r*U.integral (fun u => dslope f u (V.path r))) volume c d := by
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
  apply (U.intervalIntegrable_outer_of_parameter_continuous_kernel hab hcd V K hKM
    (hKOn.comp hPaths hMaps)).congr
  intro r hr
  have hrC : r ∈ Icc c d := by
    rw [uIoc_of_le hcd] at hr
    exact ⟨hr.1.le,hr.2⟩
  dsimp only
  congr 1
  unfold DysonContourArc.integral
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hab] at hq
  dsimp only [K]
  rw [piecewise_eq_of_mem J _ _ ⟨hU (mem_image_of_mem _ hq),hV (mem_image_of_mem _ hrC)⟩]

theorem DysonContourArc.integral_dslope_endpoint_chain_on_ball
    {a b c d j k : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (C : DysonContourArc j k)
    {f : ℂ → ℂ} {z₀ v : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hU : U.path '' Icc a b ⊆ ball z₀ R) (hV : V.path '' Icc c d ⊆ ball z₀ R)
    (hC : C.path '' Icc j k ⊆ ball z₀ R)
    (hRemote : U.path b=V.path d) (hStart : C.path j=U.path a) (hEnd : C.path k=V.path c) :
    U.integral (fun u => dslope f u v)-V.integral (fun u => dslope f u v)=
      C.integral (fun u => dslope f u v) := by
  have hD : DifferentiableOn ℂ (dslope f v) (ball z₀ R) := by
    by_cases hv : v ∈ ball z₀ R
    · exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv)).mpr hf
    · exact (differentiableOn_dslope_of_notMem hv).mpr hf
  obtain ⟨P,hP⟩ := hD.isExactOn_ball
  have hI {l u : ℝ} (hlu : l ≤ u) (A : DysonContourArc l u) (hA : A.path '' Icc l u ⊆ ball z₀ R) :
      A.integral (fun z => dslope f z v)=P (A.path u)-P (A.path l) := by
    apply A.integral_eq_sub_of_primitive hlu
    · intro z hz
      rw [complex_dslope_swap f z v]
      exact hP z (hA hz)
    · exact (hD.continuousOn.mono hA).congr (fun z _ => complex_dslope_swap f z v)
  rw [hI hab U hU,hI hcd V hV,hI hjk C hC,hRemote,hStart,hEnd]
  ring

theorem nativeDividedDifferencePair_endpoint_chain_on_ball
    {a b c d j k l u : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (C : DysonContourArc j k) (T : DysonContourArc l u)
    {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hU : U.path '' Icc a b ⊆ ball z₀ R) (hV : V.path '' Icc c d ⊆ ball z₀ R)
    (hC : C.path '' Icc j k ⊆ ball z₀ R) (hT : T.path '' Icc l u ⊆ ball z₀ R)
    (hRemote : U.path b=V.path d) (hStart : C.path j=U.path a) (hEnd : C.path k=V.path c) :
    nativeDividedDifferencePair U T f-nativeDividedDifferencePair V T f=nativeDividedDifferencePair C T f := by
  have hIU := U.intervalIntegrable_outer_dslope_on_open hab hlu T isOpen_ball hf hU hT
  have hIV := V.intervalIntegrable_outer_dslope_on_open hcd hlu T isOpen_ball hf hV hT
  change (∫ r in l..u,T.velocity r*U.integral (fun z => dslope f z (T.path r)))-
    (∫ r in l..u,T.velocity r*V.integral (fun z => dslope f z (T.path r)))=
    ∫ r in l..u,T.velocity r*C.integral (fun z => dslope f z (T.path r))
  rw [←intervalIntegral.integral_sub hIU hIV]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [←mul_sub]
  congr 1
  exact U.integral_dslope_endpoint_chain_on_ball hab hcd hjk V C hf hU hV hC hRemote hStart hEnd

theorem nativeDividedDifferencePair_polarization_on_ball
    {a b c d j k : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (C : DysonContourArc j k)
    {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hU : U.path '' Icc a b ⊆ ball z₀ R) (hV : V.path '' Icc c d ⊆ ball z₀ R)
    (hC : C.path '' Icc j k ⊆ ball z₀ R)
    (hRemote : U.path b=V.path d) (hStart : C.path j=U.path a) (hEnd : C.path k=V.path c) :
    nativeDividedDifferencePair U U f-nativeDividedDifferencePair U V f-
      nativeDividedDifferencePair V U f+nativeDividedDifferencePair V V f=nativeDividedDifferencePair C C f := by
  have h₁ := nativeDividedDifferencePair_endpoint_chain_on_ball hab hcd hjk hab U V C U hf hU hV hC hU hRemote hStart hEnd
  have h₂ := nativeDividedDifferencePair_endpoint_chain_on_ball hab hcd hjk hcd U V C V hf hU hV hC hV hRemote hStart hEnd
  have h₃ := nativeDividedDifferencePair_endpoint_chain_on_ball hab hcd hjk hjk U V C C hf hU hV hC hC hRemote hStart hEnd
  rw [nativeDividedDifferencePair_swap_on_ball hjk hab C U hf hC hU] at h₁
  rw [nativeDividedDifferencePair_swap_on_ball hjk hcd C V hf hC hV] at h₂
  linear_combination h₁-h₂+h₃

end
end AggarwalHuang
