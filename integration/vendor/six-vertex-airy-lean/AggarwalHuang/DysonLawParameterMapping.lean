import SixVertexJams.DysonZeroBridgeDensity
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Continuous observations depending on the finite Dyson starting vector
-/

namespace AggarwalHuang

open MeasureTheory
open SixVertexJams.Dyson

noncomputable section

/-- Joint continuity of an observation in the initial and terminal vectors is enough to
preserve continuity of the observed Dyson transition law. -/
theorem continuous_dysonMotionLaw_map_parameter {n : ℕ} {t : ℝ} (ht : 0 < t)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (F : closedChamber n → (Fin n → ℝ) → Ω)
    (hF : Continuous (fun p : closedChamber n × (Fin n → ℝ) => F p.1 p.2)) :
    Continuous (fun X : closedChamber n => (dysonMotionLaw ht X).map
      (f := F X) (hF.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable) := by
  let G (X : closedChamber n) := (diracProba X).prod (dysonMotionLaw ht X)
  have hG : Continuous G := ProbabilityMeasure.continuous_prod.comp
    (continuous_diracProba.prodMk (continuous_dysonMotionLaw ht))
  have he (X : closedChamber n) : (G X).map hF.measurable.aemeasurable =
      (dysonMotionLaw ht X).map
        (f := F X) (hF.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable := by
    letI := dysonMotionMeasure_isProbability ht X
    have hX : Measurable (Prod.mk X : (Fin n → ℝ) → closedChamber n × (Fin n → ℝ)) :=
      measurable_const.prodMk measurable_id
    apply Subtype.ext
    change ((Measure.dirac X).prod (dysonMotionMeasure t X)).map
      (fun p : closedChamber n × (Fin n → ℝ) => F p.1 p.2) = _
    rw [Measure.dirac_prod,Measure.map_map hF.measurable hX]
    rfl
  exact ((ProbabilityMeasure.continuous_map hF).comp hG).congr he

end
end AggarwalHuang
