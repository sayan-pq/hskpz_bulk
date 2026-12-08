import AggarwalHuang.VerticalGraphCompactArcFubini
import AggarwalHuang.DysonArcCountIntegrability

/-! # Passing the genuine finite-height count integral to the whole graph -/

namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 700000

theorem VerticalGraph.tendsto_arc_dyson_count_truncation {a b : ℝ} (hab : a ≤ b)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (U : DysonContourArc a b) {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hNodes : ∀ r ∈ Icc a b,∀ i,U.path r ≠ (x i:ℂ))
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun R : ℝ => U.integral (fun z => (G.arc (-R) R).integral
      (fun w => (F z)⁻¹*deriv F w/(w-z)))) atTop
      (𝓝 (U.integral (fun z => (F z)⁻¹*∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z))))) := by
  intro F
  let N (y : ℝ) := G.velocity y*deriv F (G.path y)
  have hNI : Integrable N := G.integrable_gaussian_deriv hB hVel hM _ ht E
  have hF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hQ : ContinuousOn (fun z => (F z)⁻¹) (U.path '' Icc a b) := by
    apply hF.continuousOn.inv₀
    rintro z ⟨r,hr,rfl⟩
    exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E (U.path r) (hNodes r hr)
  have hLimit := G.tendsto_arc_simplePole_truncation hab U hAvoid N hNI (fun z => (F z)⁻¹) hQ
  have hFull : (fun z => (F z)⁻¹*∫ y,N y/(G.path y-z))=
      (fun z => (F z)⁻¹*∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z))) := by
    funext z
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [N];ring)
  rw [hFull] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have hRR : -R ≤ R := by linarith only [hR]
  apply congrArg U.integral
  funext z
  rw [←integral_const_mul]
  change (∫ y in Ioc (-R) R,(F z)⁻¹*(N y/(G.path y-z)))=
    ∫ y in -R..R,G.velocity y*((F z)⁻¹*deriv F (G.path y)/(G.path y-z))
  rw [intervalIntegral.integral_of_le hRR]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [N];ring)

theorem VerticalGraph.abs_re_arc_dyson_count_le_of_truncations {a b : ℝ} (hab : a ≤ b)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (U : DysonContourArc a b) {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hNodes : ∀ r ∈ Icc a b,∀ i,U.path r ≠ (x i:ℂ))
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r)
    {R₀ C : ℝ}
    (hBound : ∀ R : ℝ,R₀ < R →
      |(U.integral (fun z => (G.arc (-R) R).integral
        (fun w => (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
          deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w/(w-z)))).re| ≤ C) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    |(U.integral (fun z => (F z)⁻¹*∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z)))).re| ≤ C := by
  intro F
  have hLimit := G.tendsto_arc_dyson_count_truncation hab hB hVel hM U x ht E hNodes hAvoid
  have hAbs := (continuous_abs.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp hLimit))
  exact le_of_tendsto hAbs ((eventually_gt_atTop R₀).mono fun R hR => hBound R hR)

end
end AggarwalHuang
