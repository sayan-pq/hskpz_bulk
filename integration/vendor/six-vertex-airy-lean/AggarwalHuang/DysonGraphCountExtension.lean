import AggarwalHuang.VerticalGaussianDoublePoleContinuity
import AggarwalHuang.DysonGraphCutContinuity
import AggarwalHuang.DeformedDysonGraphCountContour
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A continuous extension of the graph count integrand through the saddle
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

def dysonVerticalCountKernel {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (z : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  (F z)⁻¹*∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2

def dysonGraphCountIntegrand {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (γ : VerticalGraph) (z : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  (F z)⁻¹*∫ y : ℝ,γ.velocity y*(deriv F (γ.path y)/(γ.path y-z))

def dysonGraphCountExtension {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ)
    (γ : VerticalGraph) (z : ℂ) : ℂ :=
  I*dysonVerticalCountKernel x t E c z-(2*Real.pi*I:ℂ)*dysonGraphCutLogDerivative x t E γ z

theorem dysonGraphCountIntegrand_eq_extension_of_separated {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E c : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) {z : ℂ}
    (hSeparate : (γ.path z.im).re ≠ z.re) (hz : z.re < c) :
    dysonGraphCountIntegrand x t E γ z=dysonGraphCountExtension x t E c γ z := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have h := integral_gaussian_verticalGraph_doublePole_sub_eq γ hBound hVel hVelocity
    (dysonStartingPolynomial x) ht E c z hSeparate hz
  rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole γ hBound hVel hVelocity
    (dysonStartingPolynomial x) ht E z hSeparate] at h
  change I*(∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2)-
    (∫ y : ℝ,γ.velocity y*(deriv F (γ.path y)/(γ.path y-z)))=
      if (γ.path z.im).re < z.re then (2*Real.pi*I:ℂ)*deriv F z else 0 at h
  unfold dysonGraphCountIntegrand dysonGraphCountExtension dysonVerticalCountKernel dysonGraphCutLogDerivative
  by_cases hCut : (γ.path z.im).re < z.re
  · rw [if_pos hCut] at h ⊢
    linear_combination -(F z)⁻¹*h
  · rw [if_neg hCut] at h ⊢
    linear_combination -(F z)⁻¹*h

theorem continuousAt_dysonGraphCountExtension {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (γ : VerticalGraph) {z : ℂ} (hz : z.re < c)
    (hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0)
    (hCut : ContinuousAt (dysonGraphCutLogDerivative x t E γ) z) :
    ContinuousAt (dysonGraphCountExtension x t E c γ) z := by
  have hKernel : ContinuousAt (dysonVerticalCountKernel x t E c) z :=
    (((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.continuousAt).inv₀ hF).mul
      (continuousAt_integral_gaussian_vertical_doublePole (dysonStartingPolynomial x) ht E c hz)
  exact (continuousAt_const.mul hKernel).sub (continuousAt_const.mul hCut)

theorem continuousOn_dysonGraphCountExtension {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (γ : VerticalGraph) (K : Set ℂ)
    (hRe : ∀ z ∈ K,z.re < c)
    (hF : ∀ z ∈ K,gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0)
    (hCut : ContinuousOn (dysonGraphCutLogDerivative x t E γ) K) :
    ContinuousOn (dysonGraphCountExtension x t E c γ) K := by
  have hVertical : ContinuousOn (fun z : ℂ => ∫ y : ℝ,
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint c y)/
        (verticalLinePoint c y-z)^2) K := fun z hz =>
    (continuousAt_integral_gaussian_vertical_doublePole (dysonStartingPolynomial x) ht E c (hRe z hz)).continuousWithinAt
  have hKernel : ContinuousOn (dysonVerticalCountKernel x t E c) K :=
    (((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.continuousOn).inv₀ hF).mul hVertical
  exact (continuousOn_const.mul hKernel).sub (continuousOn_const.mul hCut)

theorem dysonVerticalCountKernel_conj {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (z : ℂ) :
    dysonVerticalCountKernel x t E c (conj z)=conj (dysonVerticalCountKernel x t E c z) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hFConj (w : ℂ) : F (conj w)=conj (F w) := gaussianInverseHeatIntegrand_dyson_conj x t E w
  have hPath (y : ℝ) : verticalLinePoint c (-y)=conj (verticalLinePoint c y) := by
    simp only [verticalLinePoint,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  let G (w : ℂ) (y : ℝ) : ℂ := F (verticalLinePoint c y)/(verticalLinePoint c y-w)^2
  have hNeg : (∫ y : ℝ, G (conj z) y) = ∫ y : ℝ, G (conj z) (-y) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (G (conj z))).symm
  have hInt : (∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-conj z)^2)=
      conj (∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2) := by
    calc
      _ = ∫ y : ℝ,F (verticalLinePoint c (-y))/(verticalLinePoint c (-y)-conj z)^2 :=
        hNeg
      _ = ∫ y : ℝ,conj (F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change F (verticalLinePoint c (-y))/(verticalLinePoint c (-y)-conj z)^2=
            conj (F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2)
          rw [hPath,hFConj]
          simp only [map_div₀,map_pow,map_sub]
      _ = _ := integral_conj
  change (F (conj z))⁻¹*(∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-conj z)^2)=
    conj ((F z)⁻¹*(∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2))
  rw [hFConj,hInt]
  rw [← map_inv₀ conj]
  exact (map_mul conj _ _).symm

theorem dysonGraphCountExtension_conj {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ)
    (γ : VerticalGraph) (hEven : ∀ y : ℝ,(γ.path (-y)).re=(γ.path y).re) (z : ℂ) :
    dysonGraphCountExtension x t E c γ (conj z)= -conj (dysonGraphCountExtension x t E c γ z) := by
  unfold dysonGraphCountExtension
  rw [dysonVerticalCountKernel_conj,dysonGraphCutLogDerivative_conj x t E γ hEven]
  simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring

end

end AggarwalHuang
