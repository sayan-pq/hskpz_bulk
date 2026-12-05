module

public import HalfSpaceKPZ.Polymer.HermiteTopBlockPhysicalGibbs
public import HalfSpaceKPZ.Polymer.HermitePhysicalToEdgePaths
public import HalfSpaceKPZ.Polymer.HermitePhysicalWindowGridLaw

/-! # The parabolic Gibbs law of the actual finite Hermite ensemble -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem hermitePhysicalPrefixParabolic_eq_hermiteParabolicPrefixFromPhysical {d n : ℕ} (hd : d ≤ n) :
    hermitePhysicalPrefixParabolic d n hd = hermiteParabolicPrefixFromPhysical hd := by
  funext f
  ext ⟨i,t⟩
  exact (hermiteParabolicPrefixFromPhysical_apply hd f i t).symm

private theorem ae_hermitePhysicalPathLaw_windowEndpoints (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ v ∂(hermitePhysicalPathLaw n).toMeasure.map (finiteRankOutside (n+1) a T),
      StrictAnti (ouWindowEndpoints (n+1) a T v).1 ∧ StrictAnti (ouWindowEndpoints (n+1) a T v).2 := by
  have mStrict : MeasurableSet {x : Fin (n+1) → ℝ | StrictAnti x} := by
    rw [show {x : Fin (n+1) → ℝ | StrictAnti x} =
        ⋂ i : {q : Fin (n+1) × Fin (n+1) // q.1 < q.2}, {x | x i.val.2 < x i.val.1} by
      ext x
      simp only [StrictAnti,mem_iInter,Subtype.forall,Prod.forall,mem_ofPred_eq]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply i.val.2) (measurable_pi_apply i.val.1)
  let P := ouWindowEndpoints (n+1) a T
  have mP := measurable_ouWindowEndpoints (n+1) a T
  have mEnds : MeasurableSet {p | StrictAnti (P p).1 ∧ StrictAnti (P p).2} :=
    (mStrict.preimage (measurable_fst.comp mP)).inter (mStrict.preimage (measurable_snd.comp mP))
  apply (ae_map_iff (measurable_finiteRankOutside (n+1) a T).aemeasurable mEnds).mpr
  filter_upwards [ae_hermitePhysicalPathLaw_strictAnti_at n a,
    ae_hermitePhysicalPathLaw_strictAnti_at n (a+(T:ℝ))] with f hf hg
  exact ⟨hf,hg⟩

/-- Every available top block under the exact finite Hermite law obeys
the hard-avoiding OU resampling identity in parabolic edge coordinates. -/
theorem parabolicHermiteTopBlockPrefixGibbs : ParabolicHermiteTopBlockPrefixGibbs := by
  intro m k a T hT
  filter_upwards [eventually_ge_atTop (m+1+k)] with n hn
  let A := hermiteEdgePhysicalLeft n a
  let S := hermiteEdgePhysicalDuration n T
  have h := map_hermitePhysicalPrefixParabolic_topBlockGibbs m k n hn a hT (hermitePhysicalPathLaw n).toMeasure
    (ae_hermitePhysicalPathLaw_windowEndpoints n A S)
    (hermitePhysicalPathLaw_window_eq_orderedOU n A (hermiteEdgePhysicalDuration_pos hT n))
  have hm : (hermitePhysicalPathLaw n).toMeasure.map (hermitePhysicalPrefixParabolic (m+1+k) n hn) =
      (parabolicHermiteFiniteRankPathLaw (m+1+k) n).toMeasure := by
    rw [hermitePhysicalPrefixParabolic_eq_hermiteParabolicPrefixFromPhysical,
      ← ProbabilityMeasure.toMeasure_map,map_hermitePhysicalPathLaw_parabolicPrefix_eq]
  rw [hm] at h
  exact h

/-- The canonical continuous parabolic Airy ensemble has the variance-two
Brownian Gibbs conditional law for each deterministic top-block window. -/
theorem parabolicAiryTopBlockBrownianGibbs : ParabolicAiryTopBlockBrownianGibbs :=
  parabolicAiryTopBlockBrownianGibbs_of_hermiteTopBlockPrefixGibbs parabolicHermiteTopBlockPrefixGibbs

end HalfSpaceKPZ.Polymer
