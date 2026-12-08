import AggarwalHuang.DysonRightSelfPairWeightedSource
import AggarwalHuang.DysonHalfPlaneSelfPairEndpoint

/-! # The exact self-DD decomposition retains every weighted actual source residue -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_right_graphCount_reflected_self_pair_eq_endpoint_remainder_sub_weighted_sources
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x) {t : ℝ} (ht : 0 < t) (E c₀ : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hSource : ∀ i,x i < c₀)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b j k l u : ℝ} (hab : a ≤ b) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (C : DysonContourArc j k) (T : DysonContourArc l u)
    (hU : ∀ z ∈ U.path '' Icc a b,0 < z.im ∧ z.re < c₀ ∧ (G.path z.im).re < z.re)
    (hC : ∀ z ∈ C.path '' Icc j k,z.re < c₀)
    (hT : ∀ z ∈ T.path '' Icc l u,z.re < c₀)
    (hCS : C.path j=U.path a) (hCE : C.path k=conj (U.path a))
    (hTS : T.path l=U.path b) (hTE : T.path u=conj (U.path b)) :
    let R := dysonCountRightAnalyticRemainder x t E c₀
    nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t E G)=
      nativeDividedDifferencePair C C R+nativeDividedDifferencePair T T R-
        2*nativeDividedDifferencePair C T R-
        (∑ i : Fin n,dysonCountRightSourceResidue x t E c₀ i*(nativeReflectedPoleIntegral U (x i:ℂ))^2) := by
  intro R
  rw [dyson_right_graphCount_reflected_self_pair_eq_analyticRemainder_sub_weighted_sources x hx ht E c₀ G
    hBound hVel hVelocity hSource hReflection hab U hU,
    nativeReflected_self_pair_endpoint_deformation_on_left_halfPlane
      (dysonCountRightAnalyticRemainder x t E c₀) c₀
      (differentiableOn_dysonCountRightAnalyticRemainder x ht E c₀ hSource) hab hjk hlu U C T
      (fun z hz => (hU z hz).2.1) hC hT hCS hCE hTS hTE]

end
end AggarwalHuang
