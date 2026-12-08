import AggarwalHuang.OrderedMidpointKernel

/-!
# Positive section mass under the first conditional marginal
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Conditioning a product discards all first coordinates whose section
has zero probability under the second factor. -/
theorem ae_nonzero_section_of_conditioned_prod_fst {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    {W : Set (X × Y)} (hW : MeasurableSet W) :
    ∀ᵐ x ∂(((μ.prod ν)[|W]).fst), ν (Prod.mk x ⁻¹' W) ≠ 0 := by
  let w (x : X) := ν (Prod.mk x ⁻¹' W)
  let A : Set X := {x | w x=0}
  have hw : Measurable w := measurable_measure_prodMk_left hW
  have hA : MeasurableSet A := hw (measurableSet_singleton 0)
  have hfst : ((μ.prod ν)[|W]).fst =
      ((μ.prod ν) W)⁻¹ • (μ.withDensity w) := by
    change ((((μ.prod ν) W)⁻¹ • (μ.prod ν).restrict W)).map Prod.fst = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
    exact congrArg (fun ρ : Measure X => ((μ.prod ν) W)⁻¹ • ρ)
      (fst_restrict_prod_eq_sectionMass hW)
  rw [ae_iff,hfst]
  simp only [not_ne_iff]
  change (((μ.prod ν) W)⁻¹ • (μ.withDensity w)) A = 0
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
  have hInt : (∫⁻ x in A, w x ∂μ) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_mem hA).mono (fun _ hx => hx))
  rw [hInt,mul_zero]

end
end AggarwalHuang
