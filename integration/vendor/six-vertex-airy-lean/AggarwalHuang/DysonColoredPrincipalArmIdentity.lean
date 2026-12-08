import AggarwalHuang.DysonGraphResidueExactBranchCorrection
import AggarwalHuang.DysonColoredReflectedBranchCorrectionPair
import AggarwalHuang.DysonLeftGraphResidueKernels

/-! # Finite principal endpoint terms with the original Gaussian colors -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def nativePrincipalRationalGraphArm {n : ℕ} (x : Fin n → ℝ) (t a : ℝ)
    (G : VerticalGraph) {l u : ℝ} (U : DysonContourArc l u) (v : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹*
    (∫ y,-G.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)/
      (G.path y-v)^2*(rationalArmLogCut (G.path y) v (U.path u)-rationalArmLogCut (G.path y) v (U.path l)))

def nativePrincipalExponentialGraphArm {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G : VerticalGraph) {l u : ℝ} (U : DysonContourArc l u) (v : ℂ) : ℂ :=
  let δ := (a-b)/t
  Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
      (∫ y,-G.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G.path y)/
        (G.path y-v)^2*(exponentialArmLogCut δ (G.path y) v (U.path u)-
          exponentialArmLogCut δ (G.path y) v (U.path l)))

theorem native_colored_rational_graph_arm_eq_principal_add_correction {n : ℕ}
    (x : Fin n → ℝ) {t l u B M : ℝ} (ht : 0 < t) (a : ℝ) (hlu : l ≤ u)
    (G : VerticalGraph) (U : DysonContourArc l u)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (v : ℂ) (hVG : (G.path v.im).re ≠ v.re)
    (hCut : ∀ r ∈ Icc l u,(U.path r).re < (G.path (U.path r).im).re)
    (hV : v ∉ U.path '' Icc l u) (hVStar : v ∉ U.conjugate.path '' Icc l u) :
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹*
      (U.integral (fun z => (1/(z-v))*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v)-
        U.conjugate.integral (fun z => (1/(z-v))*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v))=
      nativePrincipalRationalGraphArm x t a G U v+normalizedRationalGraphBranchCorrection x t a G U v := by
  have h := (G.reflected_graph_twoPole_eq_log_cut_add_branch_correction hlu U hB hVel hM hReflection
    (dysonStartingPolynomial x) ht a v hVG hCut hV hVStar).2
  rw [h]
  unfold nativePrincipalRationalGraphArm normalizedRationalGraphBranchCorrection
  ring

theorem native_colored_exponential_graph_arm_eq_principal_add_correction {n : ℕ}
    (x : Fin n → ℝ) {t l u B M : ℝ} (ht : 0 < t) (a b : ℝ) (hab : b < a) (hlu : l ≤ u)
    (G : VerticalGraph) (U : DysonContourArc l u)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (v : ℂ) (hVG : (G.path v.im).re ≠ v.re)
    (hCut : ∀ r ∈ Icc l u,(U.path r).re < (G.path (U.path r).im).re)
    (hV : v ∉ U.path '' Icc l u) (hVStar : v ∉ U.conjugate.path '' Icc l u) :
    let δ := (a-b)/t
    Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹*
        (U.integral (fun z => (Complex.exp ((δ:ℂ)*z)/(z-v))*
          gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v)-
          U.conjugate.integral (fun z => (Complex.exp ((δ:ℂ)*z)/(z-v))*
            gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v))=
      nativePrincipalExponentialGraphArm x t a b G U v+
        normalizedExponentialGraphBranchCorrection x t a b G U v := by
  intro δ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) ht
  have h := (G.reflected_graph_exp_twoPole_eq_log_cut_add_branch_correction hlu hδ U hB hVel hM hReflection
    (dysonStartingPolynomial x) ht a v hVG hCut hV hVStar).2
  rw [h]
  unfold nativePrincipalExponentialGraphArm normalizedExponentialGraphBranchCorrection
  ring


theorem DysonContourArc.integral_const_mul_complex {l u : ℝ}
    (U : DysonContourArc l u) (c : ℂ) (F : ℂ → ℂ) :
    U.integral (fun z => c*F z)=c*U.integral F := by
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  ring

theorem native_rational_graph_cross_slice_eq_principal_add_correction {n : ℕ}
    (x : Fin n → ℝ) {t l u B M : ℝ} (ht : 0 < t) (a : ℝ) (hlu : l ≤ u)
    (G : VerticalGraph) (U : DysonContourArc l u)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (v : ℂ) (hVG : (G.path v.im).re ≠ v.re)
    (hCut : ∀ r ∈ Icc l u,(U.path r).re < (G.path (U.path r).im).re)
    (hV : v ∉ U.path '' Icc l u) (hVStar : v ∉ U.conjugate.path '' Icc l u) :
    U.integral (fun z => dysonRationalGraphCrossKernel x t a G z v)-
      U.conjugate.integral (fun z => dysonRationalGraphCrossKernel x t a G z v)=
      nativePrincipalRationalGraphArm x t a G U v+normalizedRationalGraphBranchCorrection x t a G U v := by
  have hFun : (fun z => dysonRationalGraphCrossKernel x t a G z v)=
      (fun z => (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a v)⁻¹*
        ((1/(z-v))*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v)) := by
    funext z
    unfold dysonRationalGraphCrossKernel
    ring
  rw [hFun,U.integral_const_mul_complex,U.conjugate.integral_const_mul_complex,←mul_sub]
  exact native_colored_rational_graph_arm_eq_principal_add_correction x ht a hlu G U hB hVel hM hReflection v hVG hCut hV hVStar

theorem native_exponential_graph_cross_slice_eq_principal_add_correction {n : ℕ}
    (x : Fin n → ℝ) {t l u B M : ℝ} (ht : 0 < t) (a b : ℝ) (hab : b < a) (hlu : l ≤ u)
    (G : VerticalGraph) (U : DysonContourArc l u)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (v : ℂ) (hVG : (G.path v.im).re ≠ v.re)
    (hCut : ∀ r ∈ Icc l u,(U.path r).re < (G.path (U.path r).im).re)
    (hV : v ∉ U.path '' Icc l u) (hVStar : v ∉ U.conjugate.path '' Icc l u) :
    U.integral (fun z => dysonExponentialGraphCrossKernel x t a b G z v)-
      U.conjugate.integral (fun z => dysonExponentialGraphCrossKernel x t a b G z v)=
      nativePrincipalExponentialGraphArm x t a b G U v+
        normalizedExponentialGraphBranchCorrection x t a b G U v := by
  let δ := (a-b)/t
  have hFun : (fun z => dysonExponentialGraphCrossKernel x t a b G z v)=
      (fun z => (Complex.exp (-((δ*(a+b)/2:ℝ):ℂ))*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹)*
          ((Complex.exp ((δ:ℂ)*z)/(z-v))*gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t a z v)) := by
    funext z
    unfold dysonExponentialGraphCrossKernel
    ring
  rw [hFun,U.integral_const_mul_complex,U.conjugate.integral_const_mul_complex,←mul_sub]
  exact native_colored_exponential_graph_arm_eq_principal_add_correction x ht a b hab hlu G U hB hVel hM hReflection v hVG hCut hV hVStar

end
end AggarwalHuang
