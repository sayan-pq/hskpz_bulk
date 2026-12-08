import SixVertexJams.ContinuumProbe
import SixVertexJams.Shift
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Identification of the vertical shift from probe expectations

Independence is expressed by a product law. The two normalized probe
expectations at `r = 1, 2` identify a zero shift.
-/

namespace SixVertexJams.Probe

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

def shiftedPath (z : ContinuousPath × ℝ) : ContinuousPath := z.1 + ContinuousMap.const ℝ z.2

theorem measurable_shiftedPath : Measurable shiftedPath := by
  have h : Continuous shiftedPath := continuous_fst.add (ContinuousMap.continuous_const'.comp continuous_snd)
  exact h.measurable

/-- The probe expectation of an independent vertical shift factors exactly. -/
theorem lintegral_continuumProbe_shiftedPath (noise : Measure ContinuousPath) [SFinite noise]
    (μ : Measure ContinuousPath) (ν : Measure ℝ) [SFinite ν] (r : ℝ) :
    (∫⁻ f, continuumProbe noise r f ∂((μ.prod ν).map shiftedPath)) =
      (∫⁻ f, continuumProbe noise r f ∂μ) * ∫⁻ u, ENNReal.ofReal (Real.exp (r * u)) ∂ν := by
  have hF := measurable_continuumProbe noise r
  have hJoint : Measurable (fun z : ContinuousPath × ℝ => continuumProbe noise r (shiftedPath z)) :=
    hF.comp measurable_shiftedPath
  rw [lintegral_map hF measurable_shiftedPath,
    lintegral_prod _ hJoint.aemeasurable]
  have hm : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (r * u))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id).exp
  simp only [shiftedPath, continuumProbe_shift, lintegral_mul_const _ hm]
  rw [lintegral_const_mul _ hF, mul_comm]

/-- The shift-elimination step of §6.4 once the two expectations have been
proved for the limiting law and the unshifted Airy law. -/
theorem independent_shift_eq_dirac_of_probe_expectations (noise : Measure ContinuousPath) [SFinite noise]
    (μ : Measure ContinuousPath) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAiry₁ : (∫⁻ f, continuumProbe noise 1 f ∂μ) = 1)
    (hAiry₂ : (∫⁻ f, continuumProbe noise 2 f ∂μ) = 1)
    (hLimit₁ : (∫⁻ f, continuumProbe noise 1 f ∂((μ.prod ν).map shiftedPath)) = 1)
    (hLimit₂ : (∫⁻ f, continuumProbe noise 2 f ∂((μ.prod ν).map shiftedPath)) = 1) :
    ν = Measure.dirac 0 := by
  rw [lintegral_continuumProbe_shiftedPath, hAiry₁, one_mul] at hLimit₁
  rw [lintegral_continuumProbe_shiftedPath, hAiry₂, one_mul] at hLimit₂
  have hI (r : ℝ) (h : (∫⁻ u, ENNReal.ofReal (Real.exp (r * u)) ∂ν) = 1) :
      Integrable (fun u : ℝ => Real.exp (r * u)) ν ∧ (∫ u, Real.exp (r * u) ∂ν) = 1 := by
    have hpos : 0 ≤ᵐ[ν] fun u : ℝ => Real.exp (r * u) := Eventually.of_forall fun _ => Real.exp_nonneg _
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (r * u)) ν :=
      (measurable_const.mul measurable_id).exp.aestronglyMeasurable
    have hint : Integrable (fun u : ℝ => Real.exp (r * u)) ν := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hpos, h]
      exact ENNReal.one_lt_top
    exact ⟨hint, by rw [integral_eq_lintegral_of_nonneg_ae hpos hmeas, h, ENNReal.toReal_one]⟩
  obtain ⟨h₁i, h₁⟩ := hI 1 hLimit₁
  obtain ⟨h₂i, h₂⟩ := hI 2 hLimit₂
  have h0 := Shift.ae_eq_zero_of_exp_moments ν (fun x => x) (by simpa only [one_mul] using h₁i)
    h₂i (by simpa only [one_mul] using h₁) h₂
  have hEq : (id : ℝ → ℝ) =ᵐ[ν] (fun _ => (0 : ℝ)) := h0
  calc
    ν = ν.map id := Measure.map_id.symm
    _ = ν.map (fun _ => 0) := Measure.map_congr hEq
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

end

end SixVertexJams.Probe
