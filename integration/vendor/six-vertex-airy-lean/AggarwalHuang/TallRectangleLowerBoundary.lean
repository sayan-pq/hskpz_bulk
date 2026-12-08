import AggarwalHuang.FreeBridgeHeightComparison
import AggarwalHuang.TallRectangleInnerExterior
import AggarwalHuang.TopBridgeNormalization
import SixVertexJams.BrownianBlockAcceptance

/-!
# The exact lower boundary comparison in Theorem 12.4

Identical endpoints and deletion of the lower wall give a free block
below the original block at every rank and every time.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

/-- The free law in unit coordinates lies below the physical resampling
block after multiplication by the Brownian standard deviation. -/
theorem exists_tallBlockLowerCoupling {k : ℕ} (hk : 0 < k) (m : ℕ)
    {X : Ensemble} (hX : StrictlyOrdered X) :
    let a := -2*onScaleTime k
    let b := 2*onScaleTime k
    ∃ η : ProbabilityMeasure (Block m × BridgeFamily (m+1)),
      η.toMeasure.fst = avoidanceBlockMeasure 1 a b 0 m X ∧
      η.toMeasure.snd = freeOrderedBridgeMeasure (fun i => X i.val a/tallBridgeUnitScale k)
        (fun i => X i.val b/tallBridgeUnitScale k) ∧
      ∀ᵐ p ∂η.toMeasure, tallBlockLowerRelation k p := by
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  let d := tallBridgeUnitScale k
  have hab : a < b := by
    dsimp only [a,b]
    linarith only [onScaleTime_pos hk]
  have hd : 0 < d := tallBridgeUnitScale_pos hk
  have hD : Real.sqrt (b-a) = d := by
    unfold d tallBridgeUnitScale
    congr 1
    dsimp only [a,b]
    ring
  let x := normalizedEndpoint a b 0 a m X
  let y := normalizedEndpoint a b 0 b m X
  let f : UnitPath := d⁻¹ • (X (m+1)).comp (physicalTime a b)
  let I := normalizeTopBlock (m := m) a b 0
  let S := scaleBridgeFamily (n := m+1) d
  have hx : StrictAnti x := Fin.strictAnti_iff_succ_lt.mpr fun i => by
    simpa only [x,normalizedEndpoint,sub_zero,div_lt_div_iff_of_pos_right (Real.sqrt_pos_of_pos
      (sub_pos.mpr hab)),Fin.val_succ,Fin.coe_castSucc] using hX i.val a
  have hy : StrictAnti y := Fin.strictAnti_iff_succ_lt.mpr fun i => by
    simpa only [y,normalizedEndpoint,sub_zero,div_lt_div_iff_of_pos_right (Real.sqrt_pos_of_pos
      (sub_pos.mpr hab)),Fin.val_succ,Fin.coe_castSucc] using hX i.val b
  have hf : normalizedFloor a b 0 m X = fun t => (f t : EReal) := by
    funext t
    simp only [normalizedFloor,sub_zero,hD,f,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.comp_apply,div_eq_inv_mul]
  have hP := normalizedTopBridge_pos hab 0 m X
    (blockBridgeMeasure_acceptance_pos zero_lt_one hab 0 m X hX)
  rw [hf] at hP
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_freeBridge_below_wall hx hy f hP
  let κ := avoidanceBlockMeasure 1 a b 0 m X
  let P := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
  have hI : Measurable I := (continuous_normalizeTopBlock a b 0 m).measurable
  have hS : Measurable S := (continuous_scaleBridgeFamily d).measurable
  have hInv : S ∘ I = id := by
    funext p i
    ext t
    simp only [Function.comp_apply,id_eq,S,scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul,
      I,normalizeTopBlock_apply,sub_zero,hD]
    exact mul_div_cancel₀ _ hd.ne'
  have hκI : κ.map I = P := by
    ext F hF
    rw [Measure.map_apply hI hF]
    rw [show κ (I ⁻¹' F) = avoidanceBlockMeasure 1 a b 0 m X (normalizeTopBlock a b 0 ⁻¹' F)
      from rfl,avoidanceBlockMeasure_normalized_preimage hab 0 m X hF]
    simp only [hf]
    rw [show P F = (independentUnitBridges x y
      (F ∩ unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))) /
      (independentUnitBridges x y (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
        by dsimp only [P]
           rw [normalizedRestriction,Measure.smul_apply,Measure.restrict_apply hF,smul_eq_mul,
             div_eq_mul_inv,mul_comm]]
  have hκS : P.map S = κ := by
    rw [← hκI,Measure.map_map hS hI,hInv,Measure.map_id]
  let H (p : Block m × Block m) : Block m × BridgeFamily (m+1) := (S p.2,p.1)
  have hH : Measurable H := (hS.comp measurable_snd).prodMk measurable_fst
  let η := π.map H
  refine ⟨η,?_,?_,?_⟩
  · change (π.toMeasure.map H).map Prod.fst = κ
    rw [Measure.map_map measurable_fst hH,show Prod.fst ∘ H = S ∘ Prod.snd from rfl,
      ← Measure.map_map hS measurable_snd,← Measure.snd,hπR]
    exact hκS
  · change (π.toMeasure.map H).map Prod.snd = _
    rw [Measure.map_map measurable_snd hH,show Prod.snd ∘ H = Prod.fst from rfl,← Measure.fst,hπL]
    change freeOrderedBridgeMeasure x y = freeOrderedBridgeMeasure
      (fun i => X i.val a/d) (fun i => X i.val b/d)
    have he (s : ℝ) : normalizedEndpoint a b 0 s m X = fun i => X i.val s/d := by
      funext i
      change (X i.val s-0)/Real.sqrt (b-a) = _
      rw [sub_zero,hD]
    change freeOrderedBridgeMeasure (normalizedEndpoint a b 0 a m X)
      (normalizedEndpoint a b 0 b m X) = _
    rw [he a,he b]
  · change ∀ᵐ p ∂π.toMeasure.map H, p ∈ {p | tallBlockLowerRelation k p}
    apply (ae_map_iff hH.aemeasurable (isClosed_tallBlockLowerRelation k).measurableSet).mpr
    filter_upwards [hπ] with p hp i t
    change d*p.1 i t ≤ S p.2 i t
    simp only [S,scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hp i t) hd.le

/-- The remaining upper comparison in the application of Theorem 12.4.
This is the coupling that controls the discrepancy after the wall is
removed. -/
def HasTallUpperBoundaryRemovalEstimate (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∃ C > 1, ∀ δ > 0, ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q →
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, m+1 = q^((2:ℕ)^1001)*k →
      let N := (tallExactAspectRoot q)^3*k
      let E := boundaryTallRectangleEvent N k 4 B (tallExactAspect q)
      let a := -2*onScaleTime k
      let b := 2*onScaleTime k
      0 < μ E →
      ∃ A : Set Ensemble, A ⊆ E ∧ MeasurableSet[exteriorSigma 0 m a b] A ∧
        μ (E \ A) ≤ ENNReal.ofReal δ ∧
        ∀ᵐ X ∂μ.restrict A,
          ∃ γ : ProbabilityMeasure (BridgeFamily (m+1) × Block m),
            γ.toMeasure.fst = freeOrderedBridgeMeasure (fun i => X i.val a/tallBridgeUnitScale k)
              (fun i => X i.val b/tallBridgeUnitScale k) ∧
            γ.toMeasure.snd = avoidanceBlockMeasure 1 a b 0 m X ∧
            γ.toMeasure.real {p | tallBlockUpperRelation k (q^2*k)
              (tallRectangleCouplingError (tallExactAspect q)) p}ᶜ ≤ δ

/-- The lower coupling in Theorem 12.4 needs no quantitative estimate. -/
theorem hasTallBoundaryRemovalEstimate_of_upper {μ : Measure Ensemble}
    (hO : ∀ᵐ X ∂μ, StrictlyOrdered X) (h : HasTallUpperBoundaryRemovalEstimate μ) :
    HasTallBoundaryRemovalEstimate μ := by
  intro B hB
  obtain ⟨C,hC,h⟩ := h B hB
  refine ⟨C,hC,fun δ hδ q hq hqC => ?_⟩
  filter_upwards [h δ hδ q hq hqC,eventually_ge_atTop 1] with k hK hk
  intro m hm
  dsimp only
  intro hE
  obtain ⟨A,hA,hAm,hδA,hγ⟩ := hK m hm hE
  refine ⟨A,hA,hAm,hδA,?_⟩
  filter_upwards [hγ,ae_mono Measure.restrict_le_self hO] with X hγ hX
  exact ⟨hγ,exists_tallBlockLowerCoupling (Nat.succ_le_iff.mp hk) m hX⟩

end
end AggarwalHuang
