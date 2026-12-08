import AggarwalHuang.NoWallBridgeMarginal
import AggarwalHuang.DysonBridgeTimeSymmetry
import AggarwalHuang.CriticalNormalizedCut
import AggarwalHuang.BridgeSectionBottomTail
import AggarwalHuang.TallReferencePathComparison
import SixVertexJams.DysonMotionScaling

/-!
# The bottom curve comparison with a bridge pinned at zero

The replacement end heights approach zero through strict chambers.
The closed lower-tail event survives this limit. The exact marginal
at a bridge pinned to zero is a dilate of Dyson motion.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def negativeEndApproach (m j : ℕ) (i : Fin (m+1)) : ℝ :=
  -((i:ℝ)+1)/((j:ℝ)+1)

private theorem negativeEndApproach_strictAnti (m j : ℕ) : StrictAnti (negativeEndApproach m j) := by
  intro i l hil
  apply div_lt_div_of_pos_right _ (by positivity)
  exact neg_lt_neg (add_lt_add_left (by exact_mod_cast hil : (i:ℝ) < l) 1)

private theorem negativeEndApproach_tendsto (m : ℕ) :
    Tendsto (fun j => blockReversedEndpoint (negativeEndApproach m j) (negativeEndApproach_strictAnti m j))
      atTop (𝓝 (zeroChamberPoint (m+1))) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun j : ℕ => -((i.rev:ℝ)+1)/((j:ℝ)+1)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

set_option maxHeartbeats 1000000 in
private theorem unitAvoidance_bottomTail_le_referenceLimit {m : ℕ} {x y : Fin (m+1) → ℝ}
    (f : UnitPath) (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    (x' y' : ℕ → Fin (m+1) → ℝ)
    (hx' : ∀ j, StrictAnti (x' j)) (hy' : ∀ j, StrictAnti (y' j))
    (hxle : ∀ j, x' j ≤ x) (hyle : ∀ j, y' j ≤ y)
    {X Y : closedChamber (m+1)}
    (hX : Tendsto (fun j => blockReversedEndpoint (x' j) (hx' j)) atTop (𝓝 X))
    (hY : Tendsto (fun j => blockReversedEndpoint (y' j) (hy' j)) atTop (𝓝 Y))
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      {p | p (Fin.last m) u < z} ≤
      dysonBridgeMarginalMeasure u (1-(u:ℝ)) X Y {a | a 0 ≤ z} := by
  let ν := normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
  let H : Set (Block m) := {p | z ≤ p (Fin.last m) u}
  let F : Set (Fin (m+1) → ℝ) := {a | a 0 ≤ z}
  let V (p : closedChamber (m+1) × closedChamber (m+1)) : ProbabilityMeasure (Fin (m+1) → ℝ) :=
    dysonBridgeMarginalLaw hu (sub_pos.mpr hu') p.1 p.2
  have hV : Continuous V := continuous_dysonBridgeMarginalLaw (n := m+1) hu (sub_pos.mpr hu')
  let G (j : ℕ) := (blockReversedEndpoint (x' j) (hx' j),blockReversedEndpoint (y' j) (hy' j))
  let law := V ∘ G
  let limit := V (X,Y)
  have hBC' : Tendsto G atTop (𝓝 (X,Y)) := hX.prodMk_nhds hY
  have hAt : Tendsto V (𝓝 (X,Y)) (𝓝 (V (X,Y))) := hV.continuousAt
  have hLim : Tendsto law atTop (𝓝 limit) := hAt.comp hBC'
  have hHm : MeasurableSet H := measurableSet_le measurable_const
    ((continuous_eval_const u).comp (continuous_apply (Fin.last m))).measurable
  have hFm : IsClosed F := isClosed_le (continuous_apply _) continuous_const
  letI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hP
  have hEach (j : ℕ) : ν Hᶜ ≤ (law j : Measure (Fin (m+1) → ℝ)) F := by
    let μ := (freeBrownianBlockLaw (x' j) (y' j) (hx' j) (hy' j) : Measure (Block m))
    have hQ : 0 < independentUnitBridges (x' j) (y' j)
        (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
      rw [unitBridgeAvoidance_noWalls_eq]
      exact independentUnitBridges_freeBlockOrdered_pos (hx' j) (hy' j)
    have hCmp := unitBridgeAvoidance_upperTail_compare (hxle j) (hyle j)
      (l := fun _ => ⊥) (l' := fun t => (f t:EReal)) (u := fun _ => ⊤) (u' := fun _ => ⊤)
      continuous_const (continuous_coe_real_ereal.comp f.continuous) continuous_const continuous_const
      (fun _ => bot_le) le_rfl (Fin.last m) u z hQ hP
    have hLe : μ H ≤ ν H := by
      rw [freeBrownianBlockLaw_apply_ratio (hx' j) (hy' j) hHm, normalizedRestriction_apply_ratio _ _ hHm,
        ← unitBridgeAvoidance_noWalls_eq]
      exact hCmp
    have hC : ν Hᶜ ≤ μ Hᶜ := by
      rw [prob_compl_eq_one_sub hHm,prob_compl_eq_one_sub hHm]
      exact tsub_le_tsub_left hLe 1
    have hLaw : μ.map (bridgeIncreasingSnapshot u) = (law j : Measure (Fin (m+1) → ℝ)) :=
      freeBrownianBlockLaw_map_increasingSnapshot (hx' j) (hy' j) hu hu'
    refine hC.trans ?_
    rw [← hLaw,Measure.map_apply (continuous_bridgeIncreasingSnapshot _).measurable hFm.measurableSet]
    apply measure_mono
    intro p hp
    change bridgeIncreasingSnapshot u p 0 ≤ z
    simpa only [bridgeIncreasingSnapshot,Fin.rev_zero] using
      (lt_of_not_ge hp : p (Fin.last m) u < z).le
  have hUpper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hLim hFm
  have hEq : {p : Block m | p (Fin.last m) u < z} = Hᶜ := by
    ext p
    change p (Fin.last m) u < z ↔ ¬ z ≤ p (Fin.last m) u
    exact not_le.symm
  rw [hEq]
  exact (le_limsup_of_frequently_le' (Eventually.of_forall hEach).frequently).trans hUpper

/-- Lowering the right endpoint to a pin at zero and removing the floor
bounds the original bottom snapshot from below. -/
theorem unitAvoidance_bottomTail_le_zeroPinned {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy₀ : ∀ i, 0 ≤ y i) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      {p | p (Fin.last m) u < z} ≤
      dysonBridgeMarginalMeasure u (1-(u:ℝ)) (blockReversedEndpoint x hx)
        (zeroChamberPoint (m+1)) {a | a 0 ≤ z} := by
  apply unitAvoidance_bottomTail_le_referenceLimit f hP (fun _ => x) (negativeEndApproach m)
    (fun _ => hx) (negativeEndApproach_strictAnti m) (fun _ => le_rfl) _
    tendsto_const_nhds (negativeEndApproach_tendsto m) hu hu' z
  intro j i
  exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by positivity)).trans (hy₀ i)

/-- If the left endpoint is lowered to zero, the remaining duration
is the first time parameter of the swapped bridge. -/
theorem unitAvoidance_bottomTail_le_zeroPinnedLeft {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hy : StrictAnti y) (hx₀ : ∀ i, 0 ≤ x i) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      {p | p (Fin.last m) u < z} ≤
      dysonBridgeMarginalMeasure (1-(u:ℝ)) u (blockReversedEndpoint y hy)
        (zeroChamberPoint (m+1)) {a | a 0 ≤ z} := by
  rw [dysonBridgeMarginalMeasure_swap (sub_pos.mpr hu') hu]
  apply unitAvoidance_bottomTail_le_referenceLimit f hP (negativeEndApproach m) (fun _ => y)
    (negativeEndApproach_strictAnti m) (fun _ => hy) _ (fun _ => le_rfl)
    (negativeEndApproach_tendsto m) tendsto_const_nhds hu hu' z
  intro j i
  exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by positivity)).trans (hx₀ i)

private theorem zeroPinnedBridge_bottomTail_eq_dysonMotion {n : ℕ} (X : closedChamber (n+1))
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (z : ℝ) :
    dysonBridgeMarginalMeasure u (1-u) X (zeroChamberPoint (n+1)) {a | a 0 ≤ (1-u)*z} =
    dysonMotionMeasure (u/(1-u)) X {a | a 0 ≤ z} := by
  have hW : 0 < 1-u := sub_pos.mpr hu'
  let F : Set (Fin (n+1) → ℝ) := {a | a 0 ≤ z}
  let S (a : Fin (n+1) → ℝ) (i : Fin (n+1)) := (1-u)⁻¹*a i
  have hS : Measurable S := (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hF : MeasurableSet F := measurableSet_le (measurable_pi_apply _) measurable_const
  have hE : S ⁻¹' F = {a | a 0 ≤ (1-u)*z} := by
    ext a
    change (1-u)⁻¹*a 0 ≤ z ↔ a 0 ≤ (1-u)*z
    rw [← div_eq_inv_mul,div_le_iff₀ hW,mul_comm z]
  rw [← hE,← Measure.map_apply hS hF,dysonBridgeMarginalMeasure_zero_eq_motion hu hW]
  have hEq : u+(1-u) = 1 := by ring
  simp only [hEq,div_one]
  rw [dysonMotionMeasure_map_mul (inv_pos.mpr hW) (mul_pos hu hW)]
  congr 2
  · field_simp [hW.ne']
  · apply Subtype.ext
    funext i
    change (1-u)⁻¹*((1-u)*X.val i) = X.val i
    rw [← mul_assoc,inv_mul_cancel₀ hW.ne',one_mul]

/-- The bridge's closed lower tail after undoing the linear pinning
factor, in the exact time and height normalization of (11.30). -/
theorem unitAvoidance_bottomTail_le_dysonMotion {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy₀ : ∀ i, 0 ≤ y i) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      {p | p (Fin.last m) u < (1-(u:ℝ))*z} ≤
      dysonMotionMeasure ((u:ℝ)/(1-(u:ℝ))) (blockReversedEndpoint x hx) {a | a 0 ≤ z} := by
  exact (unitAvoidance_bottomTail_le_zeroPinned hx hy₀ f hP hu hu' _).trans_eq
    (zeroPinnedBridge_bottomTail_eq_dysonMotion (blockReversedEndpoint x hx) hu hu' z)

/-- The same pinning comparison from the right endpoint. -/
theorem unitAvoidance_bottomTail_le_dysonMotionRight {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hy : StrictAnti y) (hx₀ : ∀ i, 0 ≤ x i) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y (cutFloorEvent f))
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
      {p | p (Fin.last m) u < (u:ℝ)*z} ≤
      dysonMotionMeasure ((1-(u:ℝ))/(u:ℝ)) (blockReversedEndpoint y hy) {a | a 0 ≤ z} := by
  apply (unitAvoidance_bottomTail_le_zeroPinnedLeft hy hx₀ f hP hu hu' _).trans_eq
  have h := zeroPinnedBridge_bottomTail_eq_dysonMotion (blockReversedEndpoint y hy)
    (sub_pos.mpr hu') (show 1-(u:ℝ)<1 by linarith only [hu]) z
  rwa [show (1:ℝ)-(1-(u:ℝ))=(u:ℝ) by ring] at h

/-- Increasing physical starting heights relative to the reference pin. -/
def physicalDysonBottomStart {m : ℕ} (L : Ensemble) (a c : ℝ)
    (hO : StrictlyOrdered L) : closedChamber (m+1) := by
  let hAnti : StrictAnti (fun j : ℕ => L j a) := strictAnti_nat_of_succ_lt fun j => hO j a
  exact ⟨fun i => L i.rev.val a-c,fun i j hij => sub_le_sub_right
    (hAnti.antitone (Fin.rev_le_rev.mpr hij)) c⟩

/-- The Brownian normalization of the comparison on a physical
interval. The constant `c` can be the smallest right endpoint. -/
theorem avoidanceBlockMeasure_bottomTail_le_dysonMotion_direction {m : ℕ} {a b : ℝ}
    (hab : a < b) {L : Ensemble} (hO : StrictlyOrdered L) (c : ℝ) (right : Bool)
    (hc : ∀ i : Fin (m+1), c ≤ L i.val (if right then a else b))
    (hP : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    let u₀ := if right then 1-(u:ℝ) else (u:ℝ)
    let x := physicalDysonBottomStart (m := m) L (if right then b else a) c hO
    avoidanceBlockMeasure 1 a b 0 m L {p | p (Fin.last m) u < c+(1-u₀)*z} ≤
      dysonMotionMeasure ((b-a)*(u₀/(1-u₀))) x {v | v 0 ≤ z} := by
  let u₀ := if right then 1-(u:ℝ) else (u:ℝ)
  let s := if right then b else a
  let r := if right then a else b
  have hu₀ : 0 < u₀ := by cases right <;> simp [u₀,hu,sub_pos.mpr hu']
  have hu₁ : u₀ < 1 := by cases right <;> simp [u₀,hu',hu]
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  let f : UnitPath := d⁻¹ • ((L (m+1)).comp (physicalTime a b)-ContinuousMap.const UnitTime c)
  have hf : normalizedFloor a b c m L = fun t => (f t:EReal) := by
    funext t
    simp only [normalizedFloor,f,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.comp_apply,
      ContinuousMap.sub_apply,ContinuousMap.const_apply,div_eq_inv_mul,d]
  have hA (s : ℝ) : StrictAnti (normalizedEndpoint a b c s m L) :=
    Fin.strictAnti_iff_succ_lt.mpr fun i => div_lt_div_of_pos_right (sub_lt_sub_right (hO i.val s) c) hd
  have hY : ∀ i, 0 ≤ normalizedEndpoint a b c r m L i :=
    fun i => div_nonneg (sub_nonneg.mpr (hc i)) hd.le
  have hP' := normalizedTopBridge_pos hab c m L hP
  rw [hf] at hP'
  let K : Set (Block m) := {p | p (Fin.last m) u < (1-u₀)*(z/d)}
  have hK : MeasurableSet K :=
    measurableSet_lt ((continuous_eval_const u).comp (continuous_apply _)).measurable measurable_const
  have hPre : normalizeTopBlock a b c ⁻¹' K = {p | p (Fin.last m) u < c+(1-u₀)*z} := by
    ext p
    change normalizeTopBlock a b c p (Fin.last m) u < (1-u₀)*(z/d) ↔ _
    rw [normalizeTopBlock_apply,mem_setOf_eq,← mul_div_assoc,div_lt_div_iff_of_pos_right hd,sub_lt_iff_lt_add,
      add_comm ((1-u₀)*z) c]
  change avoidanceBlockMeasure 1 a b 0 m L {p | p (Fin.last m) u < c+(1-u₀)*z} ≤
    dysonMotionMeasure ((b-a)*(u₀/(1-u₀))) (physicalDysonBottomStart L s c hO) {v | v 0 ≤ z}
  rw [← hPre,← Measure.map_apply (continuous_normalizeTopBlock a b c m).measurable hK,
    avoidanceBlockMeasure_map_normalizeTopBlock hab,hf]
  have h : normalizedRestriction
      (independentUnitBridges (normalizedEndpoint a b c a m L) (normalizedEndpoint a b c b m L))
      (cutFloorEvent f) K ≤
        dysonMotionMeasure (u₀/(1-u₀)) (blockReversedEndpoint (normalizedEndpoint a b c s m L) (hA s))
          {v | v 0 ≤ z/d} := by
    cases right
    · exact unitAvoidance_bottomTail_le_dysonMotion (hA a) hY f hP' hu hu' (z/d)
    · have hLeft : ∀ i, 0 ≤ normalizedEndpoint a b c a m L i := by
        simpa only [r, Bool.true_eq, ite_true] using hY
      have h' := unitAvoidance_bottomTail_le_dysonMotionRight (hA b) hLeft f hP' hu hu' (z/d)
      simpa only [K,u₀,s,Bool.true_eq,if_true,show (1:ℝ)-(1-(u:ℝ))=(u:ℝ) by ring] using h'
  refine h.trans_eq ?_
  let F : Set (Fin (m+1) → ℝ) := {v | v 0 ≤ z}
  let S (v : Fin (m+1) → ℝ) (i : Fin (m+1)) := d*v i
  have hS : Measurable S := (continuous_pi fun _ => continuous_const.mul (continuous_apply _)).measurable
  have hF : MeasurableSet F := measurableSet_le (measurable_pi_apply _) measurable_const
  have hE : S ⁻¹' F = {v | v 0 ≤ z/d} := by
    ext v
    change d*v 0 ≤ z ↔ v 0 ≤ z/d
    rw [le_div_iff₀ hd,mul_comm (v 0)]
  rw [← hE,← Measure.map_apply hS hF,dysonMotionMeasure_map_mul hd (div_pos hu₀ (sub_pos.mpr hu₁)),
    show d^2=b-a from Real.sq_sqrt (sub_pos.mpr hab).le]
  congr 2
  apply Subtype.ext
  funext i
  change d*((L i.rev.val s-c)/d)=L i.rev.val s-c
  exact mul_div_cancel₀ _ hd.ne'

/-- The Brownian normalization of the comparison on a physical
interval. The constant `c` can be the smallest right endpoint. -/
theorem avoidanceBlockMeasure_bottomTail_le_dysonMotion {m : ℕ} {a b : ℝ}
    (hab : a < b) {L : Ensemble} (hO : StrictlyOrdered L) (c : ℝ)
    (hc : ∀ i : Fin (m+1), c ≤ L i.val b)
    (hP : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (z : ℝ) :
    let x := physicalDysonBottomStart (m := m) L a c hO
    avoidanceBlockMeasure 1 a b 0 m L {p | p (Fin.last m) u < c+(1-(u:ℝ))*z} ≤
      dysonMotionMeasure ((b-a)*((u:ℝ)/(1-(u:ℝ)))) x {v | v 0 ≤ z} := by
  exact avoidanceBlockMeasure_bottomTail_le_dysonMotion_direction hab hO c false hc hP hu hu' z

end
end AggarwalHuang
