import AggarwalHuang.CompactSourceMixtureLimit
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Mixing at a point source recovers the actual transition law
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem continuousProbabilityMixture_dirac {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [HasOuterApproxClosed Y]
    (K : X → ProbabilityMeasure Y) (hK : Continuous K) (x : X) :
    continuousProbabilityMixture K hK (diracProba x)=K x := by
  apply Subtype.ext
  apply Measure.ext
  intro E hE
  change (continuousProbabilityMixture K hK (diracProba x) : Measure Y) E=(K x : Measure Y) E
  rw [continuousProbabilityMixture_apply K hK (diracProba x) hE]
  simp only [diracProba,ProbabilityMeasure.coe_mk,lintegral_dirac]

theorem dysonSourceMixture_dirac {n : ℕ} {t : ℝ} (ht : 0 < t) (x : closedChamber n) :
    dysonSourceMixture ht (diracProba x)=dysonMotionLaw ht x :=
  continuousProbabilityMixture_dirac (dysonMotionLaw ht) (continuous_dysonMotionLaw ht) x

end
end AggarwalHuang
