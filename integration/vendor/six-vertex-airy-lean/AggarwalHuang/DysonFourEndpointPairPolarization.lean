import AggarwalHuang.DysonFourEndpointDividedDifferenceChain

/-! # Finite endpoint polarization for a holomorphic pair, including across real points -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem nativeDividedDifferencePair_four_endpoint_polarization_on_ball
    {a b c d j k l u : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C : DysonContourArc j k) (T : DysonContourArc l u)
    {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball z R))
    (hU : U.path '' Icc a b ⊆ ball z R) (hV : V.path '' Icc c d ⊆ ball z R)
    (hC : C.path '' Icc j k ⊆ ball z R) (hT : T.path '' Icc l u ⊆ ball z R)
    (hCS : C.path j=U.path a) (hCE : C.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    nativeDividedDifferencePair U U f-nativeDividedDifferencePair U V f-
      nativeDividedDifferencePair V U f+nativeDividedDifferencePair V V f=
    nativeDividedDifferencePair C C f+nativeDividedDifferencePair T T f-
      2*nativeDividedDifferencePair C T f := by
  have hF : DifferentiableOn ℂ f (ball z R ∪ ball z R) := by simpa only [union_self] using hf
  have h₁ := nativeDividedDifferencePair_four_endpoint_chain_on_two_balls hab hcd hjk hlu hab U V C T U
    hF hU hV hC hT hU hCS hCE hTS hTE
  have h₂ := nativeDividedDifferencePair_four_endpoint_chain_on_two_balls hab hcd hjk hlu hcd U V C T V
    hF hU hV hC hT hV hCS hCE hTS hTE
  have h₃ := nativeDividedDifferencePair_four_endpoint_chain_on_two_balls hab hcd hjk hlu hjk U V C T C
    hF hU hV hC hT hC hCS hCE hTS hTE
  have h₄ := nativeDividedDifferencePair_four_endpoint_chain_on_two_balls hab hcd hjk hlu hlu U V C T T
    hF hU hV hC hT hT hCS hCE hTS hTE
  rw [nativeDividedDifferencePair_swap_on_open hjk hab C U isOpen_ball hf hC hU,
    nativeDividedDifferencePair_swap_on_open hlu hab T U isOpen_ball hf hT hU] at h₁
  rw [nativeDividedDifferencePair_swap_on_open hjk hcd C V isOpen_ball hf hC hV,
    nativeDividedDifferencePair_swap_on_open hlu hcd T V isOpen_ball hf hT hV] at h₂
  rw [nativeDividedDifferencePair_swap_on_open hlu hjk T C isOpen_ball hf hT hC] at h₃
  linear_combination h₁-h₂+h₃-h₄

end
end AggarwalHuang
