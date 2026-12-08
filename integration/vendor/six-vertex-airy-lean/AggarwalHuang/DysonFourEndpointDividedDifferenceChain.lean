import AggarwalHuang.DysonHolomorphicDividedDifferencePolarization

/-! # Exact finite divided-difference chains with both endpoint connectors retained -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonContourArc.integral_dslope_four_endpoint_chain_on_ball
    {a b c d j k l u : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C : DysonContourArc j k) (T : DysonContourArc l u)
    {f : ℂ → ℂ} {z₀ v : ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hU : U.path '' Icc a b ⊆ ball z₀ R) (hV : V.path '' Icc c d ⊆ ball z₀ R)
    (hC : C.path '' Icc j k ⊆ ball z₀ R) (hT : T.path '' Icc l u ⊆ ball z₀ R)
    (hCS : C.path j=U.path a) (hCE : C.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    U.integral (fun z => dslope f z v)-V.integral (fun z => dslope f z v)=
      C.integral (fun z => dslope f z v)-T.integral (fun z => dslope f z v) := by
  have hD : DifferentiableOn ℂ (dslope f v) (ball z₀ R) := by
    by_cases hv : v ∈ ball z₀ R
    · exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv)).mpr hf
    · exact (differentiableOn_dslope_of_notMem hv).mpr hf
  obtain ⟨P,hP⟩ := hD.isExactOn_ball
  have hI {p q : ℝ} (hpq : p ≤ q) (A : DysonContourArc p q)
      (hA : A.path '' Icc p q ⊆ ball z₀ R) :
      A.integral (fun z => dslope f z v)=P (A.path q)-P (A.path p) := by
    apply A.integral_eq_sub_of_primitive hpq
    · intro z hz
      rw [complex_dslope_swap f z v]
      exact hP z (hA hz)
    · exact (hD.continuousOn.mono hA).congr (fun z _ => complex_dslope_swap f z v)
  rw [hI hab U hU,hI hcd V hV,hI hjk C hC,hI hlu T hT,hCS,hCE,hTS,hTE]
  ring

theorem nativeDividedDifferencePair_four_endpoint_chain_on_two_balls
    {a b c d j k l u p q : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u) (hpq : p ≤ q)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C : DysonContourArc j k) (T : DysonContourArc l u) (A : DysonContourArc p q)
    {f : ℂ → ℂ} {z₀ z₁ : ℂ} {R₀ R₁ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R₀ ∪ ball z₁ R₁))
    (hU : U.path '' Icc a b ⊆ ball z₀ R₀) (hV : V.path '' Icc c d ⊆ ball z₀ R₀)
    (hC : C.path '' Icc j k ⊆ ball z₀ R₀) (hT : T.path '' Icc l u ⊆ ball z₀ R₀)
    (hA : A.path '' Icc p q ⊆ ball z₁ R₁)
    (hCS : C.path j=U.path a) (hCE : C.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    nativeDividedDifferencePair U A f-nativeDividedDifferencePair V A f=
      nativeDividedDifferencePair C A f-nativeDividedDifferencePair T A f := by
  have hF₀ := hf.mono (subset_union_left : ball z₀ R₀ ⊆ ball z₀ R₀ ∪ ball z₁ R₁)
  have hIU := U.intervalIntegrable_outer_dslope_on_open hab hpq A (isOpen_ball.union isOpen_ball) hf
    (hU.trans subset_union_left) (hA.trans subset_union_right)
  have hIV := V.intervalIntegrable_outer_dslope_on_open hcd hpq A (isOpen_ball.union isOpen_ball) hf
    (hV.trans subset_union_left) (hA.trans subset_union_right)
  have hIC := C.intervalIntegrable_outer_dslope_on_open hjk hpq A (isOpen_ball.union isOpen_ball) hf
    (hC.trans subset_union_left) (hA.trans subset_union_right)
  have hIT := T.intervalIntegrable_outer_dslope_on_open hlu hpq A (isOpen_ball.union isOpen_ball) hf
    (hT.trans subset_union_left) (hA.trans subset_union_right)
  change (∫ r in p..q,A.velocity r*U.integral (fun z => dslope f z (A.path r)))-
    (∫ r in p..q,A.velocity r*V.integral (fun z => dslope f z (A.path r)))=
    (∫ r in p..q,A.velocity r*C.integral (fun z => dslope f z (A.path r)))-
    (∫ r in p..q,A.velocity r*T.integral (fun z => dslope f z (A.path r)))
  rw [←intervalIntegral.integral_sub hIU hIV,←intervalIntegral.integral_sub hIC hIT]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [←mul_sub,←mul_sub]
  congr 1
  exact U.integral_dslope_four_endpoint_chain_on_ball hab hcd hjk hlu V C T hF₀
    hU hV hC hT hCS hCE hTS hTE

end
end AggarwalHuang
