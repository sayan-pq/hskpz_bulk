import AggarwalHuang.DysonGraphResidueBranchColorConversion
import AggarwalHuang.DysonReflectedBranchCorrectionPair

/-! # The two original observation colors give one finite reflected correction pair

The exponential gauge and its constant are retained as complex factors.
No estimate on a winding defect is used.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def normalizedRationalGraphBranchCorrection {n : ℕ} (x : Fin n → ℝ)
    (t a : ℝ) (G : VerticalGraph) {l u : ℝ} (A : DysonContourArc l u) (v : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹*
    nativeReflectedSimplePoleLogDefect A v*
      (∫ y,G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)/(G.path y-v)^2))

def normalizedExponentialGraphBranchCorrection {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (G : VerticalGraph) {l u : ℝ} (A : DysonContourArc l u) (v : ℂ) : ℂ :=
  Complex.exp (-((((a-b)/t*(a+b)/2:ℝ):ℂ)))*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
    Complex.exp ((((a-b)/t:ℝ):ℂ)*v)*nativeReflectedSimplePoleLogDefect A v*
      (∫ y,G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)/(G.path y-v)^2))

def nativeOriginalColoredBranchCorrectionPair {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (G : VerticalGraph) {l u j k : ℝ}
    (A : DysonContourArc l u) (B : DysonContourArc j k) : ℂ :=
  (B.integral (normalizedRationalGraphBranchCorrection x t a G A)-
    B.conjugate.integral (normalizedRationalGraphBranchCorrection x t a G A))+
  (A.integral (normalizedExponentialGraphBranchCorrection x t a b G B)-
    A.conjugate.integral (normalizedExponentialGraphBranchCorrection x t a b G B))

theorem normalizedRationalGraphBranchCorrection_eq_count {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a : ℝ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {l u : ℝ} (A : DysonContourArc l u)
    {v : ℂ} (hGraph : (G.path v.im).re ≠ v.re) :
    normalizedRationalGraphBranchCorrection x t a G A v=
      dysonGraphCountIntegrand x t a G v*nativeReflectedSimplePoleLogDefect A v := by
  rw [normalizedRationalGraphBranchCorrection,
    dyson_normalized_rational_graph_branch_correction_eq_count x ht a G hBound hVel hM hGraph]
  ring

theorem normalizedExponentialGraphBranchCorrection_eq_count {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {l u : ℝ} (A : DysonContourArc l u)
    {v : ℂ} (hGraph : (G.path v.im).re ≠ v.re) (hNodes : ∀ i,v ≠ (x i:ℂ)) :
    normalizedExponentialGraphBranchCorrection x t a b G A v=
      dysonGraphCountIntegrand x t a G v*nativeReflectedSimplePoleLogDefect A v := by
  rw [normalizedExponentialGraphBranchCorrection,
    dyson_normalized_exponential_graph_branch_correction_eq_count x ht a b G hBound hVel hM hNodes hGraph]
  ring

theorem nativeOriginalColoredBranchCorrectionPair_eq_count_correction_pair {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {l u j k : ℝ} (hlu : l ≤ u) (hjk : j ≤ k)
    (A : DysonContourArc l u) (B : DysonContourArc j k)
    (hAUpper : ∀ q ∈ Icc l u,0 < (A.path q).im)
    (hAGraph : ∀ q ∈ Icc l u,(G.path (A.path q).im).re ≠ (A.path q).re)
    (hBGraph : ∀ q ∈ Icc j k,(G.path (B.path q).im).re ≠ (B.path q).re) :
    nativeOriginalColoredBranchCorrectionPair x t a b G A B=
      nativeReflectedBranchCorrectionPair A B (dysonGraphCountIntegrand x t a G) := by
  have hSepConj (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact h
  have hR (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      normalizedRationalGraphBranchCorrection x t a G A z=
        dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect A z := by
    rw [normalizedRationalGraphBranchCorrection,
      dyson_normalized_rational_graph_branch_correction_eq_count x ht a G hBound hVel hM h]
    ring
  have hE (z : ℂ) (h : (G.path z.im).re ≠ z.re) (hz : z.im ≠ 0) :
      normalizedExponentialGraphBranchCorrection x t a b G B z=
        dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect B z := by
    rw [normalizedExponentialGraphBranchCorrection,
      dyson_normalized_exponential_graph_branch_correction_eq_count x ht a b G hBound hVel hM
        (fun i he => hz (by rw [he,Complex.ofReal_im])) h]
    ring
  have hR₁ : B.integral (normalizedRationalGraphBranchCorrection x t a G A)=
      B.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect A z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hjk] at hq
    dsimp only
    rw [hR _ (hBGraph q hq)]
  have hR₂ : B.conjugate.integral (normalizedRationalGraphBranchCorrection x t a G A)=
      B.conjugate.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect A z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hjk] at hq
    dsimp only [DysonContourArc.conjugate]
    rw [hR _ (hSepConj _ (hBGraph q hq))]
  have hE₁ : A.integral (normalizedExponentialGraphBranchCorrection x t a b G B)=
      A.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect B z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hlu] at hq
    dsimp only
    rw [hE _ (hAGraph q hq) (ne_of_gt (hAUpper q hq))]
  have hE₂ : A.conjugate.integral (normalizedExponentialGraphBranchCorrection x t a b G B)=
      A.conjugate.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect B z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hlu] at hq
    dsimp only [DysonContourArc.conjugate]
    have hNZ : (conj (A.path q)).im ≠ 0 := by
      rw [Complex.conj_im]
      exact neg_ne_zero.mpr (ne_of_gt (hAUpper q hq))
    rw [hE _ (hSepConj _ (hAGraph q hq)) hNZ]
  unfold nativeOriginalColoredBranchCorrectionPair nativeReflectedBranchCorrectionPair
  rw [hR₁,hR₂,hE₁,hE₂]

end
end AggarwalHuang
