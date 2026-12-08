import AggarwalHuang.HermiteEdgeIncrement
import AggarwalHuang.HermiteRankTightness

/-!
# The finite edge observations as continuous paths
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Filter
open SixVertexJams Brownian Dyson LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem continuous_bridgeUnitTimeOfStationary : Continuous bridgeUnitTimeOfStationary := by
  have hE : Continuous (fun s : ℝ => Real.exp (2*s)) := by fun_prop
  have hD : Continuous (fun s : ℝ => Real.exp (2*s)/(1+Real.exp (2*s))) :=
    hE.div (continuous_const.add hE) (fun s => by positivity)
  exact hD.subtype_mk _

theorem continuous_bridgeStationaryScale : Continuous bridgeStationaryScale := by
  unfold bridgeStationaryScale
  fun_prop

theorem continuous_softEdgeTopRankObservation_uncurry (n k : ℕ) (j : Fin k) :
    Continuous (fun z : BridgeFamily n × ℝ => softEdgeTopRankObservation n z.2 k z.1 j) := by
  by_cases hj : j.val < n
  swap
  · simpa only [softEdgeTopRankObservation,dif_neg hj] using
      (continuous_const : Continuous (fun _ : BridgeFamily n × ℝ => (0:ℝ)))
  let a (s : ℝ) := bridgeUnitTimeOfStationary (s*hermiteEdgeStep n)
  let i : Fin n := Fin.rev ⟨j.val,hj⟩
  have hA : Continuous a := continuous_bridgeUnitTimeOfStationary.comp (continuous_id.mul continuous_const)
  have hScale : Continuous (fun s => (bridgeStationaryScale (a s))⁻¹) :=
    (continuous_bridgeStationaryScale.comp hA).inv₀
      (fun s => (bridgeStationaryScale_pos (bridgeUnitTimeOfStationary_interior _)).ne')
  have hEval : Continuous (fun z : BridgeFamily n × ℝ => z.1 i (a z.2)) :=
    continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk (hA.comp continuous_snd))
  have hObs : Continuous (fun z : BridgeFamily n × ℝ =>
      (bridgeStationaryScale (a z.2))⁻¹*z.1 i (a z.2)) := (hScale.comp continuous_snd).mul hEval
  simp only [softEdgeTopRankObservation,dif_pos hj]
  change Continuous (fun z : BridgeFamily n × ℝ =>
    hermiteEdgeUnspace n ((bridgeStationaryScale (a z.2))⁻¹*z.1 i (a z.2)))
  unfold hermiteEdgeUnspace
  exact continuous_const.mul (hObs.sub continuous_const)

def softEdgeCurve (n j : ℕ) (p : BridgeFamily n) : Probe.ContinuousPath := by
  let i : Fin (j+1) := ⟨j,Nat.lt_succ_self j⟩
  let F (z : BridgeFamily n × ℝ) := softEdgeTopRankObservation n z.2 (j+1) z.1 i
  have hF : Continuous F := continuous_softEdgeTopRankObservation_uncurry n (j+1) i
  exact ⟨F ∘ fun t => (p,t), hF.comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_softEdgeCurve (n j : ℕ) : Continuous (softEdgeCurve n j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_softEdgeTopRankObservation_uncurry n (j+1) ⟨j,Nat.lt_succ_self j⟩

def softEdgeEnsemble (n : ℕ) (p : BridgeFamily n) : Ensemble :=
  fun j => softEdgeCurve n j p

theorem continuous_softEdgeEnsemble (n : ℕ) : Continuous (softEdgeEnsemble n) :=
  continuous_pi fun j => continuous_softEdgeCurve n j

def softEdgeEnsembleLaw (n : ℕ) : ProbabilityMeasure Ensemble :=
  (hermitianBridgeFamilyLaw n).map (softEdgeEnsemble n)

def softEdgeCurveLaw (n j : ℕ) : ProbabilityMeasure Probe.ContinuousPath :=
  (hermitianBridgeFamilyLaw n).map (softEdgeCurve n j)

theorem map_softEdgeEnsembleLaw_curve (n j : ℕ) :
    (softEdgeEnsembleLaw n : Measure Ensemble).map (fun L => L j) =
      (softEdgeCurveLaw n j : Measure Probe.ContinuousPath) := by
  change ((hermitianBridgeFamilyMeasure n).map (softEdgeEnsemble n)).map (fun (L : Ensemble) => L j) = _
  rw [Measure.map_map (measurable_pi_apply j) (continuous_softEdgeEnsemble n).measurable]
  rfl

theorem map_softEdgeCurveLaw_eval (n j : ℕ) (t : ℝ) :
    (softEdgeCurveLaw n j : Measure Probe.ContinuousPath).map (fun f => f t) =
      (softEdgeTopRankLaw n t (j+1) : Measure (Fin (j+1) → ℝ)).map
        (fun z => z ⟨j,Nat.lt_succ_self j⟩) := by
  change ((hermitianBridgeFamilyMeasure n).map (softEdgeCurve n j)).map (fun (f : Probe.ContinuousPath) => f t) =
    ((hermitianBridgeFamilyMeasure n).map (softEdgeTopRankObservation n t (j+1))).map
      (fun z => z ⟨j,Nat.lt_succ_self j⟩)
  rw [Measure.map_map (continuous_eval_const t).measurable (continuous_softEdgeCurve n j).measurable,
    Measure.map_map (measurable_pi_apply _) (measurable_softEdgeTopRankObservation _ _ _)]
  rfl

end

end AggarwalHuang
