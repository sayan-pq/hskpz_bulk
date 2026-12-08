import AggarwalHuang.DysonCountSourceSimpleResidues
import AggarwalHuang.DysonCountSourcePoleSlope
import AggarwalHuang.DysonSourceResidueMeanSum
import AggarwalHuang.DysonCircularPhaseResidue

/-! # The actual right count transform retains the full source-residue complement -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def dysonCountRightSourceResidue {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (i : Fin n) : ℂ :=
  dysonCountSourceResidue x t E c i-(2*Real.pi*I:ℂ)

def dysonCountRightAnalyticRemainder {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (z : ℂ) : ℂ :=
  finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z-
    (2*Real.pi*I:ℂ)*((z-(E:ℂ))/(t:ℂ))

theorem differentiableOn_dysonCountRightAnalyticRemainder {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (hSource : ∀ i,x i < c) :
    DifferentiableOn ℂ (dysonCountRightAnalyticRemainder x t E c) {z : ℂ | z.re < c} :=
  (differentiableOn_dysonCountSourceNewtonRemainder x ht E c hSource).sub
    (((differentiable_id.sub_const (E:ℂ)).div_const (t:ℂ)).const_mul (2*Real.pi*I:ℂ)).differentiableOn

theorem dyson_right_graphCount_eq_analyticRemainder_add_simpleResidues
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) {z : ℂ}
    (hRight : (G.path z.im).re < z.re) (hcz : z.re < c) (hNonreal : z.im ≠ 0) :
    dysonGraphCountIntegrand x t E G z=
      dysonCountRightAnalyticRemainder x t E c z+
      ∑ i : Fin n,dysonCountRightSourceResidue x t E c i/(z-(x i:ℂ)) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hD : (F z)⁻¹*deriv F z=(z-(E:ℂ))/(t:ℂ)+∑ i : Fin n,(z-(x i:ℂ))⁻¹ :=
    deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht E z (fun i =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hNonreal)))
  rw [dysonGraphCountIntegrand_eq_extension_of_separated x ht E c G hBound hVel hVelocity
    (ne_of_lt hRight) hcz]
  simp only [dysonGraphCountExtension,dysonGraphCutLogDerivative,if_pos hRight]
  change I*dysonVerticalCountKernel x t E c z-(2*Real.pi*I:ℂ)*((F z)⁻¹*deriv F z)=_
  rw [hD,(dysonVerticalCountKernel_eventuallyEq_sourceNewton x t E c hNonreal).eq_of_nhds,
    dysonCountSourceNewtonPolePart_eq_sum_simpleResidues x hx t E c hNonreal]
  simp only [dysonCountRightAnalyticRemainder,dysonCountRightSourceResidue,div_eq_mul_inv,
    sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

theorem sum_dysonCountRightSourceResidue_eq_countMean_sub_count {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c)
    (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (E : ℝ) :
    (∑ i : Fin n,dysonCountRightSourceResidue x t E c i)=
      (2*Real.pi*I:ℂ)*((deformedDysonCountMean t x E:ℂ)-(n:ℂ)) := by
  simp only [dysonCountRightSourceResidue,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [sum_dysonCountSourceResidue_eq_countMean x ht hr hc hx hInside E]
  ring

end
end AggarwalHuang
