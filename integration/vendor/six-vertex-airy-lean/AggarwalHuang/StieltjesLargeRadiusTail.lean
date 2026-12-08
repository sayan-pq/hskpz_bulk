import AggarwalHuang.StieltjesTailMass
import AggarwalHuang.StieltjesVerticalRoot

/-!
# Weighted Stieltjes tails from large-radius mass bounds
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- The dyadic weighted-tail estimate only needs the population envelope
at radii at least the cutoff. -/
theorem integral_stieltjes_denominator_outside_le_of_large_radius_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B D : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hMass : ∀ R ≥ D,μ.real (Icc (-R) R) ≤ B*R^(3/2:ℝ))
    {w : ℂ} (hw : 0 < w.im) (hW : 2*|w.re| ≤ D) :
    (∫ x in {x : ℝ | D ≤ |x|},(stieltjesQuadraticDenominator w x)⁻¹ ∂μ) ≤
      64*B*D^(-(1/2:ℝ)) := by
  let S := {x : ℝ | D ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  let σ := μ.restrict S
  have hSigmaMass (R : ℝ) (hR : 1 ≤ R) : σ.real (Icc (-R) R) ≤ B*R^(3/2:ℝ) := by
    rw [show σ=μ.restrict S from rfl,measureReal_restrict_apply measurableSet_Icc]
    by_cases hRD : D ≤ R
    · exact (measureReal_mono (μ := μ) inter_subset_left).trans (hMass R hRD)
    · have hEmpty : Icc (-R) R ∩ S=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hAbs : |x| ≤ R := abs_le.mpr hx.1
        have hIn : D ≤ |x| := hx.2
        exact (not_le_of_gt (lt_of_not_ge hRD)) (hIn.trans hAbs)
      rw [hEmpty,measureReal_empty]
      exact mul_nonneg hB (Real.rpow_nonneg (zero_le_one.trans hR) _)
  have h := integral_stieltjes_denominator_outside_le σ hD hSigmaMass hw hW
  change (∫ x,(stieltjesQuadraticDenominator w x)⁻¹ ∂(μ.restrict S).restrict S) ≤ _ at h
  rw [Measure.restrict_restrict hS,inter_self] at h
  exact h

/-- The same estimate about an arbitrary real center, with the
spectral parameter on its positive vertical line. -/
theorem integral_stieltjes_denominator_centered_outside_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B D E v : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) (hv : 0 < v)
    (hMass : ∀ R ≥ D,μ.real (Icc (E-R) (E+R)) ≤ B*R^(3/2:ℝ)) :
    (∫ x in {x : ℝ | D ≤ |x-E|},
      (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹ ∂μ) ≤
      64*B*D^(-(1/2:ℝ)) := by
  let shift := fun x : ℝ => x-E
  have hShift : Measurable shift := measurable_id.sub_const E
  let σ := μ.map shift
  haveI : IsFiniteMeasure σ := Measure.isFiniteMeasure_map _ _
  have hMassShift (R : ℝ) (hR : D ≤ R) : σ.real (Icc (-R) R) ≤ B*R^(3/2:ℝ) := by
    have hSet : shift ⁻¹' Icc (-R) R=Icc (E-R) (E+R) := by
      ext x
      simp only [mem_preimage,mem_Icc,shift]
      constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
    rw [measureReal_def,show σ=μ.map shift from rfl,Measure.map_apply hShift measurableSet_Icc,hSet]
    exact hMass R hR
  have h := integral_stieltjes_denominator_outside_le_of_large_radius_mass σ hB hD hMassShift
    (w := stieltjesSpectralPoint 0 v) (by simpa using hv) (by simpa using (zero_le_one.trans hD))
  let S := {x : ℝ | D ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hKernel : Measurable (fun x : ℝ => (stieltjesQuadraticDenominator (stieltjesSpectralPoint 0 v) x)⁻¹) := by
    unfold stieltjesQuadraticDenominator
    fun_prop
  rw [← integral_indicator hS] at h
  rw [show σ=μ.map shift from rfl,integral_map hShift.aemeasurable (hKernel.indicator hS).aestronglyMeasurable] at h
  have hFunction : (fun x => S.indicator
      (fun u => (stieltjesQuadraticDenominator (stieltjesSpectralPoint 0 v) u)⁻¹) (shift x))=
      {x : ℝ | D ≤ |x-E|}.indicator
        (fun x => (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹) := by
    funext x
    by_cases hx : D ≤ |x-E|
    · rw [indicator_of_mem (show shift x ∈ S from hx),
        indicator_of_mem (show x ∈ {x : ℝ | D ≤ |x-E|} from hx)]
      simp only [shift,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im,sub_zero]
    · rw [indicator_of_notMem (show shift x ∉ S from hx),
        indicator_of_notMem (show x ∉ {x : ℝ | D ≤ |x-E|} from hx)]
  have hAbs : Measurable (fun x : ℝ => |x-E|) := by fun_prop
  have hTarget : MeasurableSet {x : ℝ | D ≤ |x-E|} :=
    measurableSet_le measurable_const hAbs
  rw [hFunction,integral_indicator hTarget] at h
  exact h

end
end AggarwalHuang
