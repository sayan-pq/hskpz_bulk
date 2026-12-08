import AggarwalHuang.DysonFourEndpointPairPolarization
import AggarwalHuang.DysonReflectedDividedDifferenceChain
import AggarwalHuang.CompactLeftHalfPlaneBall

/-! # A holomorphic half-plane self-pair deforms with both vertical endpoints retained -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem nativeReflected_self_pair_endpoint_deformation_on_left_halfPlane
    (f : ℂ → ℂ) (c₀ : ℝ) (hf : DifferentiableOn ℂ f {z : ℂ | z.re < c₀})
    {a b j k l u : ℝ} (hab : a ≤ b) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (C : DysonContourArc j k) (T : DysonContourArc l u)
    (hU : ∀ z ∈ U.path '' Icc a b,z.re < c₀)
    (hC : ∀ z ∈ C.path '' Icc j k,z.re < c₀)
    (hT : ∀ z ∈ T.path '' Icc l u,z.re < c₀)
    (hCS : C.path j=U.path a) (hCE : C.path k=conj (U.path a))
    (hTS : T.path l=U.path b) (hTE : T.path u=conj (U.path b)) :
    nativeReflectedDividedDifferencePair U U f=
      nativeDividedDifferencePair C C f+nativeDividedDifferencePair T T f-
        2*nativeDividedDifferencePair C T f := by
  let K := (U.path '' Icc a b ∪ U.conjugate.path '' Icc a b) ∪
    (C.path '' Icc j k ∪ T.path '' Icc l u)
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn U.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn U.conjugate.continuousOn_path)).union
    ((isCompact_Icc.image_of_continuousOn C.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn T.continuousOn_path))
  have hLeft (z : ℂ) (hz : z ∈ K) : z.re < c₀ := by
    rcases hz with (hz|hz)|(hz|hz)
    · exact hU z hz
    · obtain ⟨q,hq,rfl⟩ := hz
      change (conj (U.path q)).re < c₀
      exact hU (U.path q) (mem_image_of_mem U.path hq)
    · exact hC z hz
    · exact hT z hz
  obtain ⟨r,_,hBall,hBallLeft⟩ := AggarwalHuang.IsCompact.exists_left_halfPlane_ball hK hLeft
  have hRD : DifferentiableOn ℂ f (ball ((c₀-r:ℝ):ℂ) r) := hf.mono hBallLeft
  have hUB : U.path '' Icc a b ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inl (Or.inl hz))
  have hUSB : U.conjugate.path '' Icc a b ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inl (Or.inr hz))
  have hCB : C.path '' Icc j k ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inr (Or.inl hz))
  have hTB : T.path '' Icc l u ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inr (Or.inr hz))
  exact nativeDividedDifferencePair_four_endpoint_polarization_on_ball hab hab hjk hlu U U.conjugate C T
    hRD hUB hUSB hCB hTB hCS hCE hTS hTE

end
end AggarwalHuang
