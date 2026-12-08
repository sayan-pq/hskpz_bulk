import AggarwalHuang.DysonCountSourcePoleNativePair
import AggarwalHuang.DysonFourEndpointPairPolarization
import AggarwalHuang.CompactLeftHalfPlaneBall

/-! # Self-pairs deform across the real axis only after retaining all source poles -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_sourceNewtonRemainder_reflected_self_pair_endpoint_deformation
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E c₀ : ℝ) (hSource : ∀ i,x i < c₀)
    {a b j k l u : ℝ} (hab : a ≤ b) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (C : DysonContourArc j k) (T : DysonContourArc l u)
    (hU : ∀ z ∈ U.path '' Icc a b,z.re < c₀)
    (hC : ∀ z ∈ C.path '' Icc j k,z.re < c₀)
    (hT : ∀ z ∈ T.path '' Icc l u,z.re < c₀)
    (hCS : C.path j=U.path a) (hCE : C.path k=conj (U.path a))
    (hTS : T.path l=U.path b) (hTE : T.path u=conj (U.path b)) :
    let R := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    nativeReflectedDividedDifferencePair U U R=
      nativeDividedDifferencePair C C R+nativeDividedDifferencePair T T R-
        2*nativeDividedDifferencePair C T R := by
  intro R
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
  have hRD : DifferentiableOn ℂ R (ball ((c₀-r:ℝ):ℂ) r) :=
    (differentiableOn_dysonCountSourceNewtonRemainder x ht E c₀ hSource).mono hBallLeft
  have hUB : U.path '' Icc a b ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inl (Or.inl hz))
  have hUSB : U.conjugate.path '' Icc a b ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inl (Or.inr hz))
  have hCB : C.path '' Icc j k ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inr (Or.inl hz))
  have hTB : T.path '' Icc l u ⊆ ball ((c₀-r:ℝ):ℂ) r := fun z hz => hBall (Or.inr (Or.inr hz))
  exact nativeDividedDifferencePair_four_endpoint_polarization_on_ball hab hab hjk hlu U U.conjugate C T
    hRD hUB hUSB hCB hTB hCS hCE hTS hTE

theorem dyson_left_graphCount_reflected_self_pair_eq_endpoint_remainder_add_source_poles
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E c₀ : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hSource : ∀ i,x i < c₀)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b j k l u : ℝ} (hab : a ≤ b) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (C : DysonContourArc j k) (T : DysonContourArc l u)
    (hU : ∀ z ∈ U.path '' Icc a b,0 < z.im ∧ z.re < c₀ ∧ z.re < (G.path z.im).re)
    (hC : ∀ z ∈ C.path '' Icc j k,z.re < c₀)
    (hT : ∀ z ∈ T.path '' Icc l u,z.re < c₀)
    (hCS : C.path j=U.path a) (hCE : C.path k=conj (U.path a))
    (hTS : T.path l=U.path b) (hTE : T.path u=conj (U.path b)) :
    let R := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    let P := finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t E G)=
      nativeDividedDifferencePair C C R+nativeDividedDifferencePair T T R-
        2*nativeDividedDifferencePair C T R+nativeReflectedDividedDifferencePair U U P := by
  intro R P
  rw [dyson_left_graphCount_reflected_self_pair_eq_sourceNewton_add_poles x ht E c₀ G hBound hVel hVelocity
    hSource hReflection hab U hU,
    dyson_sourceNewtonRemainder_reflected_self_pair_endpoint_deformation x ht E c₀ hSource hab hjk hlu U C T
      (fun z hz => (hU z hz).2.1) hC hT hCS hCE hTS hTE]

end
end AggarwalHuang
