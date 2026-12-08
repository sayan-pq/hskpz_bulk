import AHPortCompat
import AggarwalHuang.CriticalDysonUniversality
import AggarwalHuang.CriticalLowerReference
import AggarwalHuang.CriticalSemicircle

/-!
# The lower critical gap limit from the semicircle reference laws
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The strict, lowered-wall form of the reference approximation in
Lemma 19.1 that is used by Proposition 19.2. -/
def HasCriticalSemicircleReferenceLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (δ : ℕ → ℝ), Antitone δ → (∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) →
    Tendsto δ atTop (𝓝 0) →
    (∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) →
    ∀ (t : ℝ) (k : ℕ) (r : Fin k → ℝ), ∀ q < airyGapLaw A k (Ici r),
      ∀ᶠ m in atTop, ∀ hk : k ≤ m,
        HasLowerSemicircleReference m (criticalRadius m (δ m))
          (criticalSemicircleCoefficient m (δ m)) (δ m) t hk r q

theorem hasCriticalGapLowerLimit_of_semicircleReference
    {A : ProbabilityMeasure Ensemble} (hRef : HasCriticalSemicircleReferenceLimit A) :
    HasCriticalGapLowerLimit A := by
  intro δ hAnti hδ hδ₀ hMin L hG t k r
  apply le_of_forall_lt_imp_le_of_dense
  intro q hq
  have hProb : IsProbabilityMeasure (airyGapLaw A k) :=
    Measure.isProbabilityMeasure_map (measurable_gapObservation 1 0 k).aemeasurable
  letI := hProb
  have hq' : q ≤ 1 := hq.le.trans (prob_le_one (μ := airyGapLaw A k))
  have hEventually : ∀ᶠ m in atTop, q ≤ criticalGapTail m (δ m) t (L m) r := by
    filter_upwards [hG,eventually_criticalLowerWindow hδ hMin t,
      eventually_criticalSemicircleCoefficient hδ hδ₀,
      hRef δ hAnti hδ hδ₀ hMin t k r q hq,eventually_ge_atTop k] with m hData hW hC hR hk
    exact criticalGapTail_ge_of_semicircleReference hk (hδ m).1 hData hW.1 hW.2
      hC r hq' (hR hk)
  exact le_liminf_of_le (h := hEventually)

theorem hasCriticalAiryGapLimit_of_semicircle_and_dyson
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hRef : HasCriticalSemicircleReferenceLimit A) (hDyson : HasSquareRootDysonUpperLimit A) :
    HasCriticalAiryGapLimit A :=
  hasCriticalAiryGapLimit_of_lower_and_dyson hA
    (hasCriticalGapLowerLimit_of_semicircleReference hRef) hDyson

end

end AggarwalHuang
