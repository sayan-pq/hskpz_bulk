import AggarwalHuang.BridgeUnitTransforms
import AggarwalHuang.DysonBridgeScaling
import AggarwalHuang.DysonGapComparison
import AggarwalHuang.GaussianMeshGapReduction
import AggarwalHuang.LongBridgeFixedTimeGaps
import AggarwalHuang.ReferenceBridgeTail

/-!
# Exact one-time laws for the unbounded-wall Gibbs block
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def bridgeIncreasingSnapshot {m : ℕ} (u : UnitTime) (p : Block m) : Fin (m+1) → ℝ :=
  fun i => p i.rev u

theorem continuous_bridgeIncreasingSnapshot {m : ℕ} (u : UnitTime) :
    Continuous (bridgeIncreasingSnapshot (m := m) u) :=
  continuous_pi fun i => (continuous_eval_const u).comp (continuous_apply i.rev)

def blockReversedEndpoint {m : ℕ} (a : Fin (m+1) → ℝ) (ha : StrictAnti a) : closedChamber (m+1) := by
  have h : StrictMono (a ∘ Fin.rev) := fun _ _ h => ha (Fin.rev_lt_rev.mpr h)
  exact ⟨a ∘ Fin.rev,h.monotone⟩

theorem freeBrownianBlockLaw_map_increasingSnapshot {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) :
    ((freeBrownianBlockLaw x y hx hy : Measure (Block m)).map (bridgeIncreasingSnapshot u)) =
      dysonBridgeMarginalMeasure u (1-(u:ℝ)) (blockReversedEndpoint x hx) (blockReversedEndpoint y hy) := by
  let X := blockReversedEndpoint x hx
  let Y := blockReversedEndpoint y hy
  rw [freeBrownianBlockLaw_eq_reverse,
    Measure.map_map (continuous_bridgeIncreasingSnapshot u).measurable
      (continuous_reverseBlock m).measurable]
  have hEq : bridgeIncreasingSnapshot u ∘ (reverseBlock (m := m)) = observeBridgeFamily u := by
    funext p i
    simp only [Function.comp_apply,bridgeIncreasingSnapshot,reverseBlock,Fin.rev_rev,observeBridgeFamily]
  rw [hEq]
  have h := closedBridge_map_interiorTime X Y u hu hu'
  let xs : strictChamber (m+1) := ⟨x ∘ Fin.rev,fun _ _ h => hx (Fin.rev_lt_rev.mpr h)⟩
  let ys : strictChamber (m+1) := ⟨y ∘ Fin.rev,fun _ _ h => hy (Fin.rev_lt_rev.mpr h)⟩
  have hLaw : closedNonintersectingUnitBridgeLaw X Y = nonintersectingUnitBridgeLaw xs ys :=
    closedNonintersectingUnitBridgeLaw_eq_of_strict xs ys
  rw [hLaw] at h
  exact h

theorem noWallBlockMeasure_eq_map_freeBrownianBlockLaw {m : ℕ} {a b : ℝ}
    (hab : a < b) (L : Ensemble)
    (hx : StrictAnti (normalizedEndpoint a b 0 a m L))
    (hy : StrictAnti (normalizedEndpoint a b 0 b m L)) :
    noWallBlockMeasure a b m L =
      ((freeBrownianBlockLaw _ _ hx hy : Measure (Block m))).map
        (fun p : Block m => Real.sqrt (b-a) • p) := by
  let d := Real.sqrt (b-a)
  let S (p : Block m) := d • p
  let E : Set (Block m) := freeBlockOrdered m
  let x := normalizedEndpoint a b 0 a m L
  let y := normalizedEndpoint a b 0 b m L
  have hd := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hS : Measurable S := (continuous_id.const_smul d).measurable
  have hE : MeasurableSet E := (isOpen_freeBlockOrdered m).measurableSet
  have hPre : S ⁻¹' E = E := by
    ext p
    simp only [mem_preimage,E,mem_freeBlockOrdered,S,Pi.smul_apply,
      ContinuousMap.smul_apply,smul_eq_mul]
    exact ⟨fun h j t => (mul_lt_mul_iff_of_pos_left hd).mp (h j t),
      fun h j t => mul_lt_mul_of_pos_left (h j t) hd⟩
  have hMap : (independentUnitBridges x y).map S = blockBridgeMeasure 1 a b 0 m L := by
    have hxEq : x = fun i => L i.val a/d := by
      funext i
      simp [x,normalizedEndpoint,d]
    have hyEq : y = fun i => L i.val b/d := by
      funext i
      simp [y,normalizedEndpoint,d]
    rw [hxEq,hyEq]
    exact blockBridgeMeasure_eq_scaledIndependent (m := m) hab L
  rw [freeBrownianBlockLaw_eq_cond hx hy]
  change _ = (normalizedRestriction (independentUnitBridges x y) E).map S
  rw [← hPre,normalizedRestriction_map hS _ hE,hMap]
  rfl

theorem noWallBlockMeasure_map_increasingSnapshot {m : ℕ} {a b : ℝ} (hab : a < b)
    (L : Ensemble) (hx : StrictAnti (normalizedEndpoint a b 0 a m L))
    (hy : StrictAnti (normalizedEndpoint a b 0 b m L)) {u : UnitTime}
    (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) :
    (noWallBlockMeasure a b m L).map (bridgeIncreasingSnapshot u) =
      let d := Real.sqrt (b-a)
      let x := blockReversedEndpoint (normalizedEndpoint a b 0 a m L) hx
      let y := blockReversedEndpoint (normalizedEndpoint a b 0 b m L) hy
      dysonBridgeMarginalMeasure ((u:ℝ)*(b-a)) ((1-(u:ℝ))*(b-a))
        (scaleChamberPoint d (Real.sqrt_nonneg _) x) (scaleChamberPoint d (Real.sqrt_nonneg _) y) := by
  let d := Real.sqrt (b-a)
  let S (p : Block m) := d • p
  let v (z : Fin (m+1) → ℝ) := fun i => d*z i
  let X := blockReversedEndpoint (normalizedEndpoint a b 0 a m L) hx
  let Y := blockReversedEndpoint (normalizedEndpoint a b 0 b m L) hy
  have hS : Measurable S := (continuous_id.const_smul d).measurable
  have hv : Measurable v := (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hObs := (continuous_bridgeIncreasingSnapshot (m := m) u).measurable
  have hEq : bridgeIncreasingSnapshot u ∘ S = v ∘ bridgeIncreasingSnapshot u := by
    funext p i
    rfl
  have hd := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hY : StrictMono Y.val := fun _ _ h => hy (Fin.rev_lt_rev.mpr h)
  rw [noWallBlockMeasure_eq_map_freeBrownianBlockLaw hab L hx hy,
    Measure.map_map hObs hS,hEq,← Measure.map_map hv hObs,
    freeBrownianBlockLaw_map_increasingSnapshot hx hy hu hu']
  change (dysonBridgeMarginalMeasure u (1-(u:ℝ)) X Y).map v = _
  rw [dysonBridgeMarginalMeasure_map_mul hd hu (sub_pos.mpr hu') X Y hY,
    show d^2 = b-a from Real.sq_sqrt (sub_nonneg.mpr hab.le),mul_comm (b-a) (u:ℝ),
    mul_comm (b-a) (1-(u:ℝ))]

theorem noWallBlockMeasure_fixedTime_gap_le {m : ℕ} {a b A B c C₁ C₂ T : ℝ}
    (hab : a < b) (L : Ensemble) (hOrder : StrictlyOrdered L)
    (hLen : b-a = T*onScaleTime (m+1))
    (hX : ∀ j ≤ m, |L j a| ≤ B*onScaleTime (m+1)^2 ∧ |L j b| ≤ B*onScaleTime (m+1)^2)
    (hT : T ∈ Icc C₁ (A*C₁))
    (hBound : ∀ T ∈ Icc C₁ (A*C₁), ∀ x y : closedChamber (m+1),
       (∀ i, |x.val i| ≤ B*onScaleTime (m+1)^2) →
       (∀ i, |y.val i| ≤ B*onScaleTime (m+1)^2) →
       ∀ u : UnitTime, (u:ℝ) ∈ Icc (1/4:ℝ) (3/4) →
         dysonBridgeMarginalMeasure ((u:ℝ)*(T*onScaleTime (m+1)))
           ((1-(u:ℝ))*(T*onScaleTime (m+1))) x y
           (spectralGapFailure (m+1) C₂ (Real.log ((m+1:ℕ):ℝ)^24)) ≤
           ENNReal.ofReal (c⁻¹*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2)))
    {u : UnitTime} (hu : (u:ℝ) ∈ Icc (1/4:ℝ) (3/4)) :
    noWallBlockMeasure a b m L
      (blockFixedTimeGapFailure m ((m+1)/2) u C₂ (Real.log ((m+1:ℕ):ℝ)^24)) ≤
      ENNReal.ofReal (c⁻¹*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2)) := by
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hA (r : ℝ) : StrictAnti (normalizedEndpoint a b 0 r m L) := by
    intro i j hij
    apply (div_lt_div_iff_of_pos_right hd).mpr
    have h : StrictAnti (fun i : Fin (m+1) => L i r) :=
      Fin.strictAnti_iff_succ_lt.mpr (fun i => hOrder i r)
    exact sub_lt_sub_right (h hij) _
  let x := blockReversedEndpoint (normalizedEndpoint a b 0 a m L) (hA a)
  let y := blockReversedEndpoint (normalizedEndpoint a b 0 b m L) (hA b)
  let G := spectralGapFailure (m+1) C₂ (Real.log ((m+1:ℕ):ℝ)^24)
  have hPre : bridgeIncreasingSnapshot u ⁻¹' G =
      blockFixedTimeGapFailure m ((m+1)/2) u C₂ (Real.log ((m+1:ℕ):ℝ)^24) := by
    ext p
    simp [G,spectralGapFailure,bridgeIncreasingSnapshot,blockFixedTimeGapFailure]
  have hU := noWallBlockMeasure_map_increasingSnapshot hab L (hA a) (hA b)
    ((by norm_num : (0:ℝ)<1/4).trans_le hu.1) (hu.2.trans_lt (by norm_num))
  rw [← hPre,← Measure.map_apply (continuous_bridgeIncreasingSnapshot u).measurable
    (isOpen_spectralGapFailure _ _ _).measurableSet,hU]
  change dysonBridgeMarginalMeasure ((u:ℝ)*(b-a)) ((1-(u:ℝ))*(b-a))
    (scaleChamberPoint d hd.le x) (scaleChamberPoint d hd.le y) G ≤ _
  rw [hLen]
  apply hBound T hT _ _ _ _ u hu
  · intro i
    change |d*((L i.rev a-0)/d)| ≤ _
    rw [sub_zero,mul_div_cancel₀ _ hd.ne']
    exact (hX _ (Nat.le_of_lt_succ i.rev.isLt)).1
  · intro i
    change |d*((L i.rev b-0)/d)| ≤ _
    rw [sub_zero,mul_div_cancel₀ _ hd.ne']
    exact (hX _ (Nat.le_of_lt_succ i.rev.isLt)).2

end

end AggarwalHuang
