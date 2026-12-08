import AHPortCompat
import AggarwalHuang.AiryTopRankConvergence
import AggarwalHuang.WatermelonGapFromGUE

/-!
# GUE soft-edge gaps and the critical watermelon limit

Adjacent top gaps are continuous functions of the finite ordered top
ranks. The standardized Hermitian bridge snapshot has the time-one
Dyson law, so the centering drops from its gap observation.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams Brownian Dyson LineEnsemble Airy
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

def topRankGaps (k : ℕ) (x : Fin (k+1) → ℝ) : Fin k → ℝ :=
  fun j => x j.castSucc - x j.succ

theorem continuous_topRankGaps (k : ℕ) :
    Continuous (topRankGaps k) :=
  continuous_pi fun j => (continuous_apply j.castSucc).sub (continuous_apply j.succ)

theorem map_hermitianBridge_eq_dysonStationarySnapshot {n : ℕ} {u : UnitTime}
    (hu : (u:ℝ) ∈ Ioo (0:ℝ) 1) :
    (hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridge u) =
      dysonMotionMeasure 1 (zeroChamberPoint n) := by
  have hM := (continuous_observeStationaryDysonBridge (n := n) u).measurable
  letI : IsProbabilityMeasure ((hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridge u)) :=
    Measure.isProbabilityMeasure_map hM.aemeasurable
  letI : IsProbabilityMeasure (dysonMotionMeasure 1 (zeroChamberPoint n)) :=
    (dysonMotionLaw zero_lt_one (zeroChamberPoint n)).prop
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hM.aemeasurable f.continuous.aestronglyMeasurable]
  exact integral_hermitianBridge_stationary_snapshot hu f

private theorem softEdgeDysonAt_eq_stationarySnapshot (n : ℕ) (t : ℝ) (p : BridgeFamily n) :
    observeSoftEdgeDysonAt n t p =
      fun j => hermiteEdgeUnspace n
        (observeStationaryDysonBridge (bridgeUnitTimeOfStationary (t*hermiteEdgeStep n)) p j) := rfl

private theorem map_softEdgeTopRankLaw_eq_standardGUEGapLaw {m k : ℕ} (hk : k ≤ m) (t : ℝ) :
    (softEdgeTopRankLaw (m+1) t (k+1)).map (topRankGaps k) =
      standardGUEGapLaw m k := by
  let u := bridgeUnitTimeOfStationary (t*hermiteEdgeStep (m+1))
  let O := observeStationaryDysonBridge (n := m+1) u
  let D := dysonGapObservation (gueGapScale m) hk
  have hO := (continuous_observeStationaryDysonBridge (n := m+1) u).measurable
  have hD : Measurable D := measurable_dysonGapObservation (gueGapScale m) hk
  apply Subtype.ext
  rw [softEdgeTopRankLaw,standardGUEGapLaw,dif_pos hk]
  change (((hermitianBridgeFamilyMeasure (m+1)).map (softEdgeTopRankObservation (m+1) t (k+1))).map
      (topRankGaps k)) = (dysonMotionMeasure 1 (zeroChamberPoint (m+1))).map D
  rw [Measure.map_map (continuous_topRankGaps k).measurable (measurable_softEdgeTopRankObservation _ _ _),
    ← map_hermitianBridge_eq_dysonStationarySnapshot (bridgeUnitTimeOfStationary_interior (t*hermiteEdgeStep (m+1))),
    Measure.map_map hD hO]
  congr 1
  funext p j
  have hj₁ : j.castSucc.val < m+1 := j.isLt.trans (Nat.lt_succ_of_le hk)
  have hj₂ : j.succ.val < m+1 := Nat.succ_lt_succ (j.isLt.trans_le hk)
  simp only [Function.comp_apply,topRankGaps,softEdgeTopRankObservation,dif_pos hj₁,dif_pos hj₂,
    softEdgeDysonAt_eq_stationarySnapshot, D,dysonGapObservation]
  have hScale : (((m+1:ℕ):ℝ)^(-(1/6:ℝ)))⁻¹ = gueGapScale m := by
    rw [Real.rpow_neg (by positivity),inv_inv]
    simp [gueGapScale,criticalCount]
  unfold hermiteEdgeUnspace
  rw [hScale]
  change gueGapScale m*(O p (Fin.castLE hk j).castSucc.rev - 2*Real.sqrt ((m+1:ℕ):ℝ)) -
      gueGapScale m*(O p (Fin.castLE hk j).succ.rev - 2*Real.sqrt ((m+1:ℕ):ℝ)) =
    gueGapScale m*(O p (Fin.castLE hk j).castSucc.rev-O p (Fin.castLE hk j).succ.rev)
  ring

theorem map_airyTopRankLaw_eq_airyGapLaw (A : ProbabilityMeasure Ensemble) (k : ℕ) :
    (airyTopRankLaw A 0 (k+1)).map (topRankGaps k) =
      ⟨airyGapLaw A k,Measure.isProbabilityMeasure_map
        (measurable_gapObservation 1 0 k).aemeasurable⟩ := by
  apply Subtype.ext
  change (((A : Measure Ensemble).map (fun (L : Ensemble) (j : Fin (k+1)) => L j.val 0)).map
    (topRankGaps k)) = (A : Measure Ensemble).map (gapObservation 1 0 k)
  rw [Measure.map_map (continuous_topRankGaps k).measurable (measurable_airyTopRankObservation 0 (k+1))]
  congr 1
  funext L j
  simp [topRankGaps,gapObservation,adjacentGap]

/-- The standard GUE gap limit follows from the stationary Airy determinantal law. -/
theorem hasStandardGUEGapLimit_of_stationaryAiryLaw (A : ProbabilityMeasure Ensemble)
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) : HasStandardGUEGapLimit A := by
  intro k
  have hRank : Tendsto (fun m : ℕ => softEdgeTopRankLaw (m+1) 0 (k+1)) atTop
      (𝓝 (airyTopRankLaw A 0 (k+1))) :=
    (tendsto_add_atTop_iff_nat (f := fun n => softEdgeTopRankLaw n 0 (k+1)) 1).mpr
      (tendsto_softEdgeTopRankLaw A hA 0 (k+1))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hRank (continuous_topRankGaps k)
  rw [map_airyTopRankLaw_eq_airyGapLaw] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  exact map_softEdgeTopRankLaw_eq_standardGUEGapLaw hm 0

end

end AggarwalHuang
