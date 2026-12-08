import AHPortCompat
import AggarwalHuang.FiniteBridgeOrderSection
import AggarwalHuang.ClosedBridgeCutKernel
import AggarwalHuang.AffineUnitBridgeTransform
import SixVertexJams.BrownianBlockWall

/-!
# Brownian block resampling within a finite ordered segment
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped ENNReal

noncomputable section

private theorem segmentIndependentBridgeMeasure_eq_pi {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    segmentIndependentBridgeMeasure d o =
      Measure.pi (fun i => affineUnitBridgeMeasure (Real.sqrt d)
        (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i)) := by
  let σ := brownianUnitBridgeMeasure.map (fun p : UnitPath => Real.sqrt d • p)
  have hS : Measurable (fun p : UnitPath => Real.sqrt d • p) :=
    (show Continuous (fun p : UnitPath => Real.sqrt d • p) from
      continuous_id.const_smul (Real.sqrt d)).measurable
  letI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hS.aemeasurable
  let f (i : Fin n) (p : UnitPath) := unitChord (exteriorLeftEndpoint o i)
    (exteriorRightEndpoint o i)+p
  have hf (i : Fin n) : Measurable (f i) := continuous_const.add continuous_id |>.measurable
  unfold segmentIndependentBridgeMeasure
  change (Measure.pi fun _ : Fin n => σ).map (fun p i => f i (p i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  unfold σ
  rw [Measure.map_map (hf i) hS]
  rfl

private theorem ae_endpoints_strictSegmentKernel {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    ∀ᵐ p ∂strictSegmentKernel d o, ∀ i,
      p i unitTimeZero = exteriorLeftEndpoint o i ∧ p i unitTimeOne = exteriorRightEndpoint o i := by
  let W (i : Fin n) := affineUnitBridgeMeasure (Real.sqrt d) (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i)
  have hP : ∀ᵐ p ∂(Measure.pi W), ∀ i,
      p i unitTimeZero = exteriorLeftEndpoint o i ∧ p i unitTimeOne = exteriorRightEndpoint o i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval W i).quasiMeasurePreserving.ae
      (affineUnitBridgeMeasure_endpoints_ae _ _ _)
  change ∀ᵐ p ∂((segmentIndependentBridgeMeasure d o (strictlyOrderedBridges n))⁻¹ •
    (segmentIndependentBridgeMeasure d o).restrict (strictlyOrderedBridges n)), _
  apply Measure.ae_smul_measure _ _
  apply ae_restrict_of_ae
  rw [segmentIndependentBridgeMeasure_eq_pi]
  exact hP

theorem ae_ordered_strictSegmentKernel {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    ∀ᵐ p ∂strictSegmentKernel d o, p ∈ strictlyOrderedBridges n :=
  Measure.ae_smul_measure (ae_restrict_mem (isOpen_strictlyOrderedBridges n).measurableSet) _

private theorem normalizedRestriction_map_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {F : X → Y} (hF : Measurable F) {B : Set Y} (hB : MeasurableSet B) :
    (normalizedRestriction μ (F ⁻¹' B)).map F = normalizedRestriction (μ.map F) B := by
  rw [normalizedRestriction,normalizedRestriction,Measure.map_apply hF hB,Measure.restrict_map hF hB,
    Measure.map_smul _ hF.aemeasurable]

/-- On the normalized time interval, arbitrary tests of an exterior
statistic and a consecutive block can be computed by resampling that
block between its neighboring paths. -/
theorem integral_strictSegmentKernel_resampleBlock
    {X : Type*} [MeasurableSpace X] {n m k : ℕ} (hk : k+m+1 < n)
    {a b d c v : ℝ} (hab : a < b) (hc : 0 < c) (hdiff : c*Real.sqrt d = Real.sqrt (b-a))
    (o : ExteriorBridgeFamily n)
    {E : BridgeFamily n → X} (hE : Measurable E)
    (hExt : ∀ p : BridgeFamily n, ∀ z : Block m,
      E (replaceBridgeSubset (consecutiveRankEmbedding k (by omega : k+m < n)) p z) = E p)
    {Ψ : X × Block m → ℝ} (hΨ : Measurable Ψ) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ q, ‖Ψ q‖ ≤ C) :
    let pick := consecutiveRankEmbedding k (by omega : k+m < n)
    let own (p : BridgeFamily n) : Block m := fun i => p (pick i)
    (∫ p, Ψ (E p,affineResampledBlock c v (own p)) ∂strictSegmentKernel d o) =
      ∫ p, (∫ z, Ψ (E p,z) ∂avoidanceBlockMeasure 1 a b k m
        (affineSegmentEnsemble a b c v p)) ∂strictSegmentKernel d o := by
  let pick := consecutiveRankEmbedding k (by omega : k+m < n)
  let own (p : BridgeFamily n) : Block m := fun i => p (pick i)
  let F (p : BridgeFamily n) := Ψ (E p,affineResampledBlock c v (own p))
  let W (i : Fin n) := affineUnitBridgeMeasure (Real.sqrt d) (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i)
  let μ := Measure.pi W
  change (∫ p,F p ∂strictSegmentKernel d o) = _
  have hOwn : Measurable own := Measurable.of_eval fun i => measurable_pi_apply (pick i)
  have hF : Measurable F := hΨ.comp (hE.prodMk ((measurable_affineResampledBlock m c v).comp hOwn))
  have hKernel : strictSegmentKernel d o = normalizedRestriction μ (strictlyOrderedBridges n) := by
    change normalizedRestriction (segmentIndependentBridgeMeasure d o) _ = _
    rw [segmentIndependentBridgeMeasure_eq_pi]
  letI (i : Fin n) : IsProbabilityMeasure (W i) := inferInstanceAs (IsProbabilityMeasure
    (affineUnitBridgeMeasure (Real.sqrt d) (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i)))
  rw [hKernel]
  refine (integral_normalizedPi_replaceBridgeSubset pick W
    (isOpen_strictlyOrderedBridges n).measurableSet hF hC (fun p => hB _)).trans ?_
  apply integral_congr_ae
  rw [← hKernel]
  filter_upwards [ae_ordered_strictSegmentKernel d o,ae_endpoints_strictSegmentKernel d o] with p hp hEnds
  let L := affineSegmentEnsemble a b c v p
  let H := affineResampledBlock (m := m) c v
  let ν := Measure.pi fun i => W (pick i)
  let A := {z | AcceptsBlock a b k m L z}
  have hA : MeasurableSet A := (isOpen_acceptsBlock a b k m L).measurableSet
  have hS : (replaceBridgeSubset pick p) ⁻¹' strictlyOrderedBridges n = H ⁻¹' A :=
    Set.ext (ordered_replacedBridgeSubset_iff_acceptsBlock hk hab hc p hp)
  have hH : Measurable H := measurable_affineResampledBlock m c v
  have hM : ν.map H = blockBridgeMeasure 1 a b k m L := by
    rw [blockBridgeMeasure_eq_pi]
    change (Measure.pi fun i => W (pick i)).map
      (fun z i => c • z i+ContinuousMap.const _ v) = _
    have hφ : Measurable (fun z : UnitPath => c • z+ContinuousMap.const _ v) :=
      ((continuous_id.const_smul c).add continuous_const).measurable
    rw [Measure.pi_map_pi (f := fun _ (z : UnitPath) => c • z+ContinuousMap.const _ v)
      (fun _ => hφ.aemeasurable)]
    congr 1
    funext i
    unfold W
    rw [affineUnitBridgeMeasure_map_affine,hdiff,one_mul]
    have hi : k+i.val < n := (Nat.add_le_add_left (Nat.lt_succ_iff.mp i.isLt) k).trans_lt (by omega)
    have h0 : physicalTime a b unitTimeZero = a := by simp [physicalTime_apply,unitTimeZero]
    have h1 : physicalTime a b unitTimeOne = b := by
      simp [physicalTime_apply,unitTimeOne]
    have hL := affineSegmentEnsemble_apply_physical hab c v p hi unitTimeZero
    have hR := affineSegmentEnsemble_apply_physical hab c v p hi unitTimeOne
    rw [h0] at hL
    rw [h1] at hR
    change L (k+i.val) a = c*p (pick i) unitTimeZero+v at hL
    change L (k+i.val) b = c*p (pick i) unitTimeOne+v at hR
    rw [hEnds (pick i) |>.1] at hL
    rw [hEnds (pick i) |>.2] at hR
    rw [hL,hR]
  have hReplace (z : Block m) : F (replaceBridgeSubset pick p z) = Ψ (E p,H z) := by
    have he : own (replaceBridgeSubset pick p z) = z :=
      funext fun i => replaceBridgeSubset_at_pick pick p z i
    unfold F
    rw [hExt,he]
  have hP : Measurable (fun z : Block m => Ψ (E p,z)) :=
    hΨ.comp (measurable_const.prodMk measurable_id)
  change (∫ z,F (replaceBridgeSubset pick p z) ∂normalizedRestriction ν
    ((replaceBridgeSubset pick p) ⁻¹' strictlyOrderedBridges n)) =
      ∫ z, Ψ (E p,z) ∂avoidanceBlockMeasure 1 a b k m L
  simp_rw [hReplace]
  rw [hS,← integral_map hH.aemeasurable hP.aestronglyMeasurable,
    normalizedRestriction_map_preimage ν hH hA,hM]
  rfl

end

end AggarwalHuang
