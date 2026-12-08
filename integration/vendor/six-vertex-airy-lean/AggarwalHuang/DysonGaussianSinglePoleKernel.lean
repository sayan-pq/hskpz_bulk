import AggarwalHuang.DysonBareGaussianPairKernel
import AggarwalHuang.ReflectedEndpointComplexLogBound
import AggarwalHuang.DysonSteepPhaseCycle

/-! # The original colored Gaussian phase pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonColoredGaussianSinglePolePairPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b E : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  let w := positiveCurveExtension W s₁ p.1
  let z := positiveCurveExtension Z s₂ p.2
  let d₁ := (deriv (finiteDysonPhase t a x) w)⁻¹
  let d₂ := (deriv (finiteDysonPhase t b x) z)⁻¹
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  dysonConjugateIf e d₁*dysonConjugateIf f d₂*
    (F (dysonConjugateIf e w)/F (dysonConjugateIf f z))/
    (dysonConjugateIf e w-dysonConjugateIf f z)

theorem measurable_dysonColoredGaussianSinglePolePairPhaseKernel {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ))
    (s₁ s₂ : ℂ) (e f : Bool) :
    Measurable (dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z s₁ s₂ e f) := by
  have hW := measurable_positiveComplexCurveExtension W s₁
  have hZ := measurable_positiveComplexCurveExtension Z s₂
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hF : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) := by
    unfold gaussianInverseHeatIntegrand
    fun_prop
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  unfold dysonColoredGaussianSinglePolePairPhaseKernel
  fun_prop

def morseColoredGaussianSinglePolePairKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t b E : ℝ) (f : ℝ → ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ)
    (e f₂ : Bool) (p : ℝ×ℝ) : ℂ :=
  let w := f p.1
  let z := positiveCurveExtension Z s₂ p.2
  let d₁ := deriv f p.1
  let d₂ := (deriv (finiteDysonPhase t b x) z)⁻¹
  (dysonConjugateIf e d₁*dysonConjugateIf f₂ d₂*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e w)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f₂ z))/
    (dysonConjugateIf e w-dysonConjugateIf f₂ z))

theorem aestronglyMeasurable_morseColoredGaussianSinglePolePairKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    (t b E R Q : ℝ) (f : ℝ → ℂ) (hCont : ContinuousOn f (Icc (-R) R))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (e f₂ : Bool) :
    AEStronglyMeasurable (morseColoredGaussianSinglePolePairKernel x t b E f Z s₂ e f₂)
      (((volume : Measure ℝ).prod volume).restrict (Icc (-R) R ×ˢ Ioi Q)) := by
  let f₀ := (Icc (-R) R).piecewise f (fun _ => (0:ℂ))
  have hFM : Measurable f₀ := hCont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hDM : Measurable (deriv f) := measurable_deriv f
  have hZM := measurable_positiveComplexCurveExtension Z s₂
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  let K := fun p : ℝ×ℝ =>
    (dysonConjugateIf e (deriv f p.1)*
      dysonConjugateIf f₂ ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s₂ p.2))⁻¹)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e (f₀ p.1))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
          (dysonConjugateIf f₂ (positiveCurveExtension Z s₂ p.2)))/
      (dysonConjugateIf e (f₀ p.1)-dysonConjugateIf f₂ (positiveCurveExtension Z s₂ p.2)))
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f₂).measurable
  have hGaussian : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) := by
    unfold gaussianInverseHeatIntegrand
    fun_prop
  have hK : Measurable K := by dsimp only [K];fun_prop
  apply hK.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with p hp
  simp only [K,morseColoredGaussianSinglePolePairKernel,f₀,Set.piecewise,if_pos hp.1]

theorem norm_complex_singlePole_eq_doublePole_mul_distance (A D : ℂ) :
    ‖A/D‖=‖A/D^2‖*‖D‖ := by
  by_cases hD : D=0
  · simp only [hD,zero_pow (by norm_num : (2:ℕ) ≠ 0),div_zero,norm_zero,zero_mul]
  · rw [norm_div,norm_div,norm_pow]
    have hNorm : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hD
    field_simp

theorem norm_dysonColoredGaussianSinglePolePairPhaseKernel {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ)
    (e f : Bool) (p : ℝ×ℝ) :
    ‖dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z s₁ s₂ e f p‖=
      ‖dysonColoredGaussianPairPhaseKernel x t a b E W Z s₁ s₂ e f p‖*
        ‖dysonConjugateIf e (positiveCurveExtension W s₁ p.1)-
          dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)‖ := by
  exact norm_complex_singlePole_eq_doublePole_mul_distance _ _

theorem norm_morseColoredGaussianSinglePolePairKernel {m : ℕ}
    (x : Fin (m+1) → ℝ) (t b E : ℝ) (ray : ℝ → ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ)
    (e f : Bool) (p : ℝ×ℝ) :
    ‖morseColoredGaussianSinglePolePairKernel x t b E ray Z s₂ e f p‖=
      ‖morseColoredGaussianPairKernel x t b E ray Z s₂ e f p‖*
        ‖dysonConjugateIf e (ray p.1)-dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)‖ := by
  exact norm_complex_singlePole_eq_doublePole_mul_distance _ _

end
end AggarwalHuang
