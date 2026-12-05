module

public import HalfSpaceKPZ.Polymer.HermitePhysicalPathLaw
public import HalfSpaceKPZ.Polymer.ParabolicHermitePathLimit
public import HalfSpaceKPZ.Polymer.HermiteEdgeBridgeTransport

/-! # The actual parabolic Hermite prefix in physical OU coordinates -/

noncomputable section

public section

open MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private def physicalHermiteEdgeSample {d n : ℕ} (hd : d ≤ n) : C(Fin (d+1) × ℝ,Fin (n+1) × ℝ) :=
  ⟨fun p ↦ (Fin.castLE (Nat.succ_le_succ hd) p.1,hermiteSoftEdgeTimeMesh (n+1)*p.2),by
    have hi : Continuous (Fin.castLE (Nat.succ_le_succ hd)) := continuous_of_discreteTopology
    exact (hi.comp continuous_fst).prodMk (continuous_snd.const_mul (hermiteSoftEdgeTimeMesh (n+1)))⟩

/-- Rescale space and time, truncate ranks, and subtract the parabola. -/
def hermiteParabolicPrefixFromPhysical {d n : ℕ} (hd : d ≤ n) (f : C(Fin (n+1) × ℝ,ℝ)) :
    C(Fin (d+1) × ℝ,ℝ) :=
  rankedParabolicShift ((hermiteSoftEdgeSpatialMesh (n+1))⁻¹ •
    (f.comp (physicalHermiteEdgeSample hd)-ContinuousMap.const _ (2*√((n+1:ℕ):ℝ))))

theorem continuous_hermiteParabolicPrefixFromPhysical {d n : ℕ} (hd : d ≤ n) :
    Continuous (hermiteParabolicPrefixFromPhysical hd) := by
  unfold hermiteParabolicPrefixFromPhysical
  have hComp : Continuous (fun f : C(Fin (n+1) × ℝ,ℝ) ↦ f.comp (physicalHermiteEdgeSample hd)) :=
    ContinuousMap.continuous_precomp _
  have hScale : Continuous (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ • f) :=
    continuous_const_smul _
  exact (continuous_rankedParabolicShift d).comp (hScale.comp (hComp.sub continuous_const))

theorem hermiteParabolicPrefixFromPhysical_apply {d n : ℕ} (hd : d ≤ n)
    (f : C(Fin (n+1) × ℝ,ℝ)) (i : Fin (d+1)) (t : ℝ) :
    hermiteParabolicPrefixFromPhysical hd f (i,t) =
      hermiteEdgeParabolicValue 0 n t (f (Fin.castLE (Nat.succ_le_succ hd) i,hermiteSoftEdgeTimeMesh (n+1)*t)) := by
  unfold hermiteParabolicPrefixFromPhysical hermiteEdgeParabolicValue
  rw [rankedParabolicShift_apply]
  simp only [smul_apply,smul_eq_mul,sub_apply,ContinuousMap.const_apply,ContinuousMap.comp_apply,
    physicalHermiteEdgeSample,ContinuousMap.coe_mk,zero_add,div_eq_mul_inv]
  rw [mul_comm (hermiteSoftEdgeSpatialMesh (n+1))⁻¹]

/-- The recentered and rank-truncated physical OU law is exactly the
finite parabolic Hermite prefix used in the compact-open edge limit. -/
theorem map_hermitePhysicalPathLaw_parabolicPrefix_eq {d n : ℕ} (hd : d ≤ n) :
    (hermitePhysicalPathLaw n).map (hermiteParabolicPrefixFromPhysical hd) =
      parabolicHermiteFiniteRankPathLaw d n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [hermitePhysicalPathLaw,parabolicHermiteFiniteRankPathLaw,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,hermiteFiniteRankPathLaw,
    ProbabilityMeasure.toMeasure_map,hermiteFiniteRankPathLaw,ProbabilityMeasure.toMeasure_map]
  have mEdge := (continuous_hermiteParabolicPrefixFromPhysical hd).measurable
  have mPhys := (continuous_hermitePhysicalPaths n).measurable
  rw [Measure.map_map mPhys (measurable_restrictRankedPaths n),
    Measure.map_map mEdge (mPhys.comp (measurable_restrictRankedPaths n)),
    Measure.map_map (continuous_rankedParabolicShift d).measurable (measurable_restrictRankedPaths d)]
  congr 1
  funext f
  ext ⟨i,t⟩
  simp only [Function.comp_apply,hermiteParabolicPrefixFromPhysical_apply,hermiteEdgeParabolicValue,
    rankedParabolicShift_apply,zero_add]
  have hc : 0 < hermiteSoftEdgeSpatialMesh (n+1) := by unfold hermiteSoftEdgeSpatialMesh; positivity
  have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := hermitePhysicalTimeMesh_pos n
  change (hermiteSoftEdgeSpatialMesh (n+1)*f i.val (hermiteSoftEdgeTimeMesh (n+1)*t/hermiteSoftEdgeTimeMesh (n+1)) +
    2*√((n+1:ℕ):ℝ) - 2*√((n+1:ℕ):ℝ))/hermiteSoftEdgeSpatialMesh (n+1)-t^2 = f i.val t-t^2
  rw [mul_div_cancel_left₀ _ hb.ne',add_sub_cancel_right,mul_div_cancel_left₀ _ hc.ne']

end HalfSpaceKPZ.Polymer
