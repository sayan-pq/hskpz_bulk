import AggarwalHuang.TallReferencePathComparison
import AggarwalHuang.TallRectangleCouplingConditional
import AggarwalHuang.TallPreliminaryICECoupling
import AggarwalHuang.TopBridgeCouplingLift

/-!
# The exact unit law and initial coupling event for a physical resampling block
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

theorem tallAvoidanceBlockMeasure_eq_scaled_unitLaw {k : ℕ} (hk : 0 < k) (m : ℕ) (X : Ensemble) :
    let a := -2*onScaleTime k
    let b := 2*onScaleTime k
    let d := tallBridgeUnitScale k
    let f : UnitPath := d⁻¹ • (X (m+1)).comp (physicalTime a b)
    let x (i : Fin (m+1)) := X i.val a/d
    let y (i : Fin (m+1)) := X i.val b/d
    let P := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    P.map (scaleBridgeFamily d)=avoidanceBlockMeasure 1 a b 0 m X := by
  intro a b d f x y P
  have hab : a < b := by dsimp only [a,b]; linarith only [onScaleTime_pos hk]
  have hd : 0 < d := tallBridgeUnitScale_pos hk
  have hD : Real.sqrt (b-a)=d := by unfold d tallBridgeUnitScale; congr 1; dsimp only [a,b]; ring
  let I := normalizeTopBlock (m := m) a b 0
  let S := scaleBridgeFamily (n := m+1) d
  have hI : Measurable I := (continuous_normalizeTopBlock a b 0 m).measurable
  have hS : Measurable S := (continuous_scaleBridgeFamily d).measurable
  have hFloor : normalizedFloor a b 0 m X=fun t => (f t : EReal) := by
    funext t
    simp only [normalizedFloor,sub_zero,hD,f,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.comp_apply,div_eq_inv_mul]
  have hEnds (s : ℝ) : normalizedEndpoint a b 0 s m X=fun i => X i.val s/d := by
    funext i
    simp only [normalizedEndpoint,sub_zero,hD]
  have hMap : (avoidanceBlockMeasure 1 a b 0 m X).map I=P := by
    rw [avoidanceBlockMeasure_map_normalizeTopBlock hab]
    rw [hFloor,hEnds a,hEnds b]
  have hInv : S ∘ I=id := by
    funext p i
    ext t
    simp only [Function.comp_apply,id_eq,S,scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul,
      I,normalizeTopBlock_apply,sub_zero,hD]
    exact mul_div_cancel₀ _ hd.ne'
  rw [← hMap,Measure.map_map hS hI,hInv,Measure.map_id]

/-- The same change of coordinates preserves the entire physical ICE
failure probability. -/
theorem tallInitialCouplingBlockEvent_unit_failure {k : ℕ} (hk : 0 < k)
    (m : ℕ) (X : Ensemble) (L D B β R S : ℝ) :
    let a := -2*onScaleTime k
    let b := 2*onScaleTime k
    let d := tallBridgeUnitScale k
    let f : UnitPath := d⁻¹ • (X (m+1)).comp (physicalTime a b)
    let x (i : Fin (m+1)) := X i.val a/d
    let y (i : Fin (m+1)) := X i.val b/d
    let P := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    P (tallUnitInitialCouplingEvent k m L D B β R S d)ᶜ =
      avoidanceBlockMeasure 1 a b 0 m X (tallInitialCouplingBlockEvent k m L D B β R S)ᶜ := by
  intro a b d f x y P
  have hLaw := tallAvoidanceBlockMeasure_eq_scaled_unitLaw hk m X
  change P.map (scaleBridgeFamily d)=_ at hLaw
  rw [← hLaw,Measure.map_apply (continuous_scaleBridgeFamily d).measurable
    (measurableSet_tallInitialCouplingBlockEvent ..).compl]
  rfl

/-- Swapping the two blocks and restoring the physical height scale
turns the unit discrepancy relation into the one in Theorem 12.4. -/
theorem tallBlockUpperRelation_unit_preimage {k m n : ℕ} (hk : 0 < k) (e : ℝ) :
    (fun p : Block m × Block m => (p.2,scaleBridgeFamily (tallBridgeUnitScale k) p.1)) ⁻¹'
      {p | tallBlockUpperRelation k n e p} =
      finiteBridgeNearOrder (m+1) n ((onScaleTime k^2/tallBridgeUnitScale k)*e) := by
  ext p
  change (∀ i : Fin (m+1), i.val < n → ∀ t : UnitTime,
    tallBridgeUnitScale k*p.1 i t ≤ tallBridgeUnitScale k*p.2 i t+e*onScaleTime k^2) ↔ _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro t
  have hd := tallBridgeUnitScale_pos hk
  have hC : tallBridgeUnitScale k*((onScaleTime k^2/tallBridgeUnitScale k)*e)=e*onScaleTime k^2 := by
    field_simp [hd.ne']
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hd
    rw [mul_sub,hC]
    linarith only [h]
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_sub,hC] at hh
    linarith only [hh]

end
end AggarwalHuang
