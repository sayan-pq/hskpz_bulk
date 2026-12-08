import AggarwalHuang.DysonSelfPairWeightedSourceDecomposition
import AggarwalHuang.DysonRightSelfPairSourceEndpoint

/-! # The genuine weighted source term in the left-minus-right self-DD combination

Only the self-DD part of the finite polarization is expanded here.  The analytic
remainders, connector pairs and endpoint-log terms are not discarded.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2600000

def nativeTwoArmSourcePoleWeight {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (s : ℂ) : ℂ :=
  (nativeReflectedPoleIntegral U s)^2+(nativeReflectedPoleIntegral V s)^2

def dysonFourArmWeightedSelfSourceTerm {n : ℕ} (x : Fin n → ℝ) (t a b c₀ : ℝ)
    {l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ : ℝ}
    (LA : DysonContourArc l₁ l₂) (LB : DysonContourArc l₃ l₄)
    (RA : DysonContourArc r₁ r₂) (RB : DysonContourArc r₃ r₄) : ℂ :=
  ∑ i : Fin n,(dysonCountRightSourceResidue x t b c₀ i*nativeTwoArmSourcePoleWeight RA RB (x i:ℂ)-
    dysonCountSourceResidue x t a c₀ i*nativeTwoArmSourcePoleWeight LA LB (x i:ℂ))

theorem dysonFourArmWeightedSelfSourceTerm_eq_weighted_observation_and_endpoint_differences
    {n : ℕ} (x : Fin n → ℝ) (t a b c₀ : ℝ)
    {l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ : ℝ}
    (LA : DysonContourArc l₁ l₂) (LB : DysonContourArc l₃ l₄)
    (RA : DysonContourArc r₁ r₂) (RB : DysonContourArc r₃ r₄) :
    dysonFourArmWeightedSelfSourceTerm x t a b c₀ LA LB RA RB=
      (∑ i : Fin n,((dysonCountSourceResidue x t b c₀ i-dysonCountSourceResidue x t a c₀ i)*
        nativeTwoArmSourcePoleWeight RA RB (x i:ℂ)+dysonCountSourceResidue x t a c₀ i*
          (nativeTwoArmSourcePoleWeight RA RB (x i:ℂ)-nativeTwoArmSourcePoleWeight LA LB (x i:ℂ))))-
      (2*Real.pi*I:ℂ)*(∑ i : Fin n,nativeTwoArmSourcePoleWeight RA RB (x i:ℂ)) := by
  unfold dysonFourArmWeightedSelfSourceTerm dysonCountRightSourceResidue
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dyson_four_arm_self_pairs_eq_analytic_remainders_add_weighted_sources
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : 0 < t) (a b c₀ : ℝ) (GA GB : VerticalGraph)
    {BA BB MA MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hSource : ∀ i,x i < c₀)
    (hReflectA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y))
    {l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ : ℝ}
    (hLAOrder : l₁ ≤ l₂) (hLBOrder : l₃ ≤ l₄) (hRAOrder : r₁ ≤ r₂) (hRBOrder : r₃ ≤ r₄)
    (LA : DysonContourArc l₁ l₂) (LB : DysonContourArc l₃ l₄)
    (RA : DysonContourArc r₁ r₂) (RB : DysonContourArc r₃ r₄)
    (hLA : ∀ z ∈ LA.path '' Icc l₁ l₂,0 < z.im ∧ z.re < c₀ ∧ z.re < (GA.path z.im).re)
    (hLB : ∀ z ∈ LB.path '' Icc l₃ l₄,0 < z.im ∧ z.re < c₀ ∧ z.re < (GA.path z.im).re)
    (hRA : ∀ z ∈ RA.path '' Icc r₁ r₂,0 < z.im ∧ z.re < c₀ ∧ (GB.path z.im).re < z.re)
    (hRB : ∀ z ∈ RB.path '' Icc r₃ r₄,0 < z.im ∧ z.re < c₀ ∧ (GB.path z.im).re < z.re) :
    let RLeft := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t a c₀)
    let RRight := dysonCountRightAnalyticRemainder x t b c₀
    (nativeReflectedDividedDifferencePair LA LA (dysonGraphCountIntegrand x t a GA)+
      nativeReflectedDividedDifferencePair LB LB (dysonGraphCountIntegrand x t a GA))-
      (nativeReflectedDividedDifferencePair RA RA (dysonGraphCountIntegrand x t b GB)+
        nativeReflectedDividedDifferencePair RB RB (dysonGraphCountIntegrand x t b GB))=
      (nativeReflectedDividedDifferencePair LA LA RLeft+nativeReflectedDividedDifferencePair LB LB RLeft)-
        (nativeReflectedDividedDifferencePair RA RA RRight+nativeReflectedDividedDifferencePair RB RB RRight)+
          dysonFourArmWeightedSelfSourceTerm x t a b c₀ LA LB RA RB := by
  intro RLeft RRight
  have hLeft {j k : ℝ} (hjk : j ≤ k) (U : DysonContourArc j k)
      (hU : ∀ z ∈ U.path '' Icc j k,0 < z.im ∧ z.re < c₀ ∧ z.re < (GA.path z.im).re) :
      nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t a GA)=
        nativeReflectedDividedDifferencePair U U RLeft-
          (∑ i : Fin n,dysonCountSourceResidue x t a c₀ i*(nativeReflectedPoleIntegral U (x i:ℂ))^2) := by
    rw [dyson_left_graphCount_reflected_self_pair_eq_sourceNewton_add_poles x ht a c₀ GA hBA hVA hMA
      hSource hReflectA hjk U hU,
      dysonCountSourceNewtonPolePart_reflected_self_pair_eq_weighted_sources x hx t a c₀ hjk U
        (fun q hq => (hU _ (mem_image_of_mem _ hq)).1)]
    rfl
  have hLAEq := hLeft hLAOrder LA hLA
  have hLBEq := hLeft hLBOrder LB hLB
  have hRAEq := dyson_right_graphCount_reflected_self_pair_eq_analyticRemainder_sub_weighted_sources
    x hx ht b c₀ GB hBB hVB hMB hSource hReflectB hRAOrder RA hRA
  have hRBEq := dyson_right_graphCount_reflected_self_pair_eq_analyticRemainder_sub_weighted_sources
    x hx ht b c₀ GB hBB hVB hMB hSource hReflectB hRBOrder RB hRB
  rw [hLAEq,hLBEq,hRAEq,hRBEq]
  simp only [dysonFourArmWeightedSelfSourceTerm,nativeTwoArmSourcePoleWeight,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end
end AggarwalHuang
