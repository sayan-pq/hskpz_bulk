import AggarwalHuang.CriticalEndpointPadding
import AggarwalHuang.DysonWallUpper

/-!
# The conditional comparison with the square-root Dyson initial profile
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem criticalDysonScale_pos {ε : ℝ} (hε : 0 < ε) : 0 < criticalDysonScale ε := by
  obtain ⟨z,hz,hEdge⟩ := (exists_unique_dysonSquareRootEdge hε).exists
  rw [criticalDysonScale_eq hε hz hEdge,dysonSquareRootScale]
  apply Real.rpow_pos_of_pos
  have hC := dysonSquareRootCutoff_pos
  have hRad : 0 < dysonEdgeRadius dysonSquareRootCutoff z :=
    Real.sqrt_pos.mpr (div_pos hC hz)
  have hInt := squareRootEdgeIntegral_three hC.le hz
  have h3 : 0 < squareRootEdgeIntegral dysonSquareRootCutoff z 3 :=
    (mul_pos_iff_of_pos_left (mul_pos hz (Real.sqrt_pos.mpr hz))).mp
      (hInt.symm ▸ (rationalEdgePrimitive3_bounds hRad).1)
  exact mul_pos (mul_pos (pow_pos hε _) dysonSquareRootPrefactor_pos) h3

theorem criticalCut_gapTail_le_dyson {m k : ℕ} (hk : k ≤ m)
    {δ ε s t : ℝ} (hε : 0 < ε) {L : Ensemble} (hData : HasCriticalBridgeGeometry m δ L)
    (hs : -criticalRadius m δ < s) (hst : s < t) (ht : t < criticalRight m)
    (hST : t-s = ε*criticalTimeScale m) (r : Fin k → ℝ) :
    let a := -criticalRadius m δ
    let b := criticalRight m
    let c := criticalUnitTime a b s
    let u := criticalUnitTime s b t
    let N := criticalCount m
    ∀ o ∈ bridgeExteriorAvoidance c unitTimeOne (normalizedFloor a b 0 m L),
      exteriorRightEndpoint o = normalizedEndpoint a b 0 b m L →
      let μ := segmentIndependentBridgeMeasure (1-(c:ℝ)) o
      let I := unitBridgeAvoidanceEvent (n := m+1)
        (bridgeCutWall c unitTimeOne c.property.2 (normalizedFloor a b 0 m L)) (fun _ => ⊤)
      0 < μ I →
      ∃ X : closedChamber (m+1), X.val = criticalDysonInitial (physicalCutProfile a b o) ∧
        normalizedRestriction μ I (blockGapObservation (Real.sqrt 2*Real.sqrt (b-a)) u hk ⁻¹' Ici r) ≤
          dysonMotionMeasure (ε*N) X (dysonGapObservation
            (criticalDysonScale ε/criticalTimeScale m) hk ⁻¹'
              Ici (fun j => (criticalDysonScale ε/Real.sqrt 2)*r j-2*criticalDysonScale ε/N^2)) +
          ENNReal.ofReal (N^5*(u:ℝ)) := by
  intro a b c u N o ho hRight μ I hP
  have hsb : s < b := hst.trans ht
  have hab : a < b := hs.trans hsb
  let D := Real.sqrt (b-a)
  let d := Real.sqrt (b-s)
  let x₀ := physicalCutProfile a b o
  let x (i : Fin (m+1)) := x₀ i/d
  let y (i : Fin (m+1)) := D*exteriorRightEndpoint o i/d
  let f := d⁻¹ • cutPhysicalFloor s b m L
  let P := independentUnitBridges x y
  have hD : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hsb)
  have hN := criticalCount_pos m
  have hx₀ : StrictAnti x₀ := by
    intro i j hij
    change D*((o j).1 unitTimeOne) < D*((o i).1 unitTimeOne)
    exact mul_lt_mul_of_pos_left ((ho.1 unitTimeOne).1 i j hij) hD
  have hx : StrictAnti x := fun _ _ h => div_lt_div_of_pos_right (hx₀ h) hd
  have hy : StrictAnti y := by
    intro i j hij
    change D*((o j).2 unitTimeZero)/d < D*((o i).2 unitTimeZero)/d
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ((ho.2 unitTimeZero).1 i j hij) hD) hd
  have hY (i : Fin m) : endpointGap y i ≤ N/d := by
    have hyEq (j : Fin (m+1)) : y j = L j.val b/d := by
      change (D*exteriorRightEndpoint o j)/d = _
      rw [hRight]
      simp only [normalizedEndpoint,sub_zero]
      congr 1
      exact mul_div_cancel₀ _ hD.ne'
    change y i.castSucc-y i.succ ≤ N/d
    rw [hyEq,hyEq,← sub_div]
    exact div_le_div_of_nonneg_right
      (criticalRight_gap_le_count hData (Fin.castSucc_lt_succ (i := i))) hd.le
  have huEq : (u:ℝ) = (t-s)/(b-s) := criticalUnitTime_coe_of_mem hsb ⟨hst.le,ht.le⟩
  have hu : 0 < (u:ℝ) := by rw [huEq]; exact div_pos (sub_pos.mpr hst) (sub_pos.mpr hsb)
  have hu' : (u:ℝ) < 1 := by
    rw [huEq]
    exact (div_lt_one (sub_pos.mpr hsb)).mpr (sub_lt_sub_right ht _)
  let σ := criticalDysonScale ε
  let e := (N^2*d)⁻¹
  have hσ : 0 < σ := criticalDysonScale_pos hε
  have he : 0 < e := inv_pos.mpr (mul_pos (pow_pos hN _) hd)
  have hNorm := criticalNormalizedCut hk hs hsb L o u (Real.sqrt 2) r
  have hPos : 0 < P (cutFloorEvent f) := hNorm.1 ▸ hP
  have hDyson := unitWallGapTail_le_dysonMotion hk x y hx hy f hPos hd hY u hu hu'
    (mul_pos hσ hd) (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hd) he r
  let X : closedChamber (m+1) := ⟨criticalDysonInitial x₀, fun _ _ hij =>
    add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (hx₀.antitone (Fin.rev_le_rev.mpr hij)) _) (criticalTimeScale_pos m).le) _⟩
  use X,rfl
  have hThresh : (fun j : Fin k => (σ*d/(Real.sqrt 2*d))*r j-σ*d*(2*e)) =
      fun j => (σ/Real.sqrt 2)*r j-2*σ/N^2 := by
    funext j
    dsimp only [e]
    field_simp [hd.ne',hN.ne']
  have hError : ((m:ℝ)+1)*(u:ℝ)*(criticalCount m^2/d)/e = N^5*(u:ℝ) := by
    change N*(u:ℝ)*(N^2/d)/(N^2*d)⁻¹ = _
    field_simp [hd.ne',hN.ne']
  rw [hThresh,hError] at hDyson
  refine hNorm.2.le.trans (hDyson.trans_eq ?_)
  congr 1
  exact dysonCut_gapTail_eq_criticalInitial hk hst ht hST x₀ hx₀ σ _

end

end AggarwalHuang
