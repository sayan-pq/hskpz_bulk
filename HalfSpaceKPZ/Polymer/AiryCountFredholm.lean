module

public import HalfSpaceKPZ.Polymer.AiryOrderedCountLaw
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Fredholm generators for the upper-ray counts at the Airy edge -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The Fredholm generating function on finitely many Airy time labels.
The argument `d` deletes each point with probability `d`; cell PGFs
use `d=1-z` on each observation cell. -/
@[expose] def extendedAiryCountFredholm {k : ℕ} (t b : Fin k → ℝ) (d : Fin k × ℝ → ℝ) : ℝ :=
  gramFredholmDet ((extendedAiryGapRegion b).withDensity (fun x ↦ ENNReal.ofReal (d x)))
    (fun p q ↦ extendedAiryKernel (t p.1) p.2 (t q.1) q.2)

private theorem airyCountMeasure_le {k : ℕ} (b : Fin k → ℝ) (d : Fin k × ℝ → ℝ)
    (hd : ∀ x, d x ≤ 1) :
    (extendedAiryGapRegion b).withDensity (fun x ↦ ENNReal.ofReal (d x)) ≤ extendedAiryGapRegion b := by
  calc
    _ ≤ (extendedAiryGapRegion b).withDensity 1 := withDensity_mono
      (Filter.Eventually.of_forall fun x ↦ by simpa using ENNReal.ofReal_le_ofReal (hd x))
    _ = _ := withDensity_one

/-- The same soft-edge kernel estimates used for a gap pass the entire
bounded weighted Fredholm functional through the edge limit. -/
theorem tendsto_hermiteSoftEdgeCountFredholm {k : ℕ} (t b : Fin k → ℝ)
    (d : Fin k × ℝ → ℝ) (hd : ∀ x, d x ≤ 1) (hE : HermiteSoftEdgeConvergence t) :
    Tendsto (fun n ↦ gramFredholmDet ((extendedAiryGapRegion b).withDensity
      (fun p ↦ ENNReal.ofReal (d p))) (hermiteSoftEdgeKernel n t))
      atTop (𝓝 (extendedAiryCountFredholm t b d)) := by
  let μ := extendedAiryGapRegion b
  let ν := μ.withDensity (fun p ↦ ENNReal.ofReal (d p))
  let S : Set (Fin k × ℝ) := {x | b x.1 < x.2}
  have hle : ν ≤ μ := airyCountMeasure_le b d hd
  let _ : SigmaFinite μ := by unfold μ extendedAiryGapRegion; infer_instance
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  have mS : MeasurableSet S := measurableSet_lt
    ((measurable_of_countable b).comp measurable_fst) measurable_snd
  have hS : ∀ᵐ x ∂ν, x ∈ S := (ae_mono hle) (ae_restrict_mem mS)
  obtain ⟨g,hi,hg,hK⟩ := hE.2 b
  exact tendsto_fredholmDet_of_rowEnvelope ν (fun n ↦ hermiteSoftEdgeKernel n t) _
    (Filter.Eventually.of_forall fun n ↦ measurable_hermiteSoftEdgeKernel n t)
    (hi.mono_measure hle) hg hS hK (fun x _ y _ ↦ hE.1 x y)

/-- The labelled finite OU configuration in the rescaled Hermite edge
coordinates. The same map is used for every rank at each time. -/
@[expose] def hermiteSoftEdgeConfiguration {k : ℕ} (n : ℕ)
    (ω : ℕ → Fin (n+1) → ℝ) (j : Fin k) (i : Fin (n+1)) : ℝ :=
  (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ * (ω j.val i - 2*Real.sqrt ((n+1:ℕ):ℝ))

/-- The finite path's product of retention weights, with no deletion
below the common lower thresholds. -/
@[expose] def hermiteSoftEdgeCountWeight {k : ℕ} (n : ℕ) (b : Fin k → ℝ)
    (d : Fin k × ℝ → ℝ) (ω : ℕ → Fin (n+1) → ℝ) : ℝ :=
  ∏ p : Fin k × Fin (n+1),
    let x := hermiteSoftEdgeConfiguration n ω p.1 p.2
    if b p.1 < x then 1-d (p.1,x) else 1

/-- The full finite-dimensional transfer required beyond the Hermite
top-gap identity. Each bounded measurable weight gives the exact
multitime PGF before the soft-edge limit. -/
@[expose] def HermiteMultitimeCountGeneratingIdentity {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) : Prop :=
  ∀ (b : Fin (k+1) → ℝ) (d : Fin (k+1) × ℝ → ℝ), Measurable d → (∀ p, 0 ≤ d p) →
    (∀ p, d p ≤ 1) → ∀ᶠ n in atTop,
      (∫ ω, hermiteSoftEdgeCountWeight n b d ω
        ∂noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)) =
      gramFredholmDet ((extendedAiryGapRegion b).withDensity (fun p ↦ ENNReal.ofReal (d p)))
        (hermiteSoftEdgeKernel n t)

theorem tendsto_hermiteSoftEdgeCountWeight_of_generatingIdentity {k : ℕ} (t b : Fin (k+1) → ℝ)
    (ht : StrictMono t) (hF : HermiteMultitimeCountGeneratingIdentity t ht)
    (hE : HermiteSoftEdgeConvergence t) (d : Fin (k+1) × ℝ → ℝ) (md : Measurable d)
    (hd₀ : ∀ p, 0 ≤ d p) (hd₁ : ∀ p, d p ≤ 1) :
    Tendsto (fun n ↦ ∫ ω, hermiteSoftEdgeCountWeight n b d ω
      ∂noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht))
      atTop (𝓝 (extendedAiryCountFredholm t b d)) :=
  (tendsto_hermiteSoftEdgeCountFredholm t b d hd₁ hE).congr' ((hF b d md hd₀ hd₁).mono fun _ h ↦ h.symm)

end HalfSpaceKPZ.Polymer
