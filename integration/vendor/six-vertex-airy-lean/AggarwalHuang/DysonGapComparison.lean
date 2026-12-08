import AggarwalHuang.BridgeGapComparison
import AggarwalHuang.BridgeSnapshotContinuous
import AggarwalHuang.DysonBridgeMixture
import AggarwalHuang.DysonTranslation

/-!
# The mixture comparison for an upper gap bound

Compare the original bridge to a padded free bridge at each Dyson
terminal vector. Integration over the terminal vector recovers the
unconditioned Dyson gap law at the observation time.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Adjacent gaps in an ascending Weyl chamber vector, read from the top. -/
def dysonGapObservation {m k : ℕ} (scale : ℝ) (hk : k ≤ m)
    (z : Fin (m+1) → ℝ) : Fin k → ℝ :=
  fun j => scale*(z (Fin.castLE hk j).castSucc.rev-z (Fin.castLE hk j).succ.rev)

theorem measurable_dysonGapObservation {m k : ℕ} (scale : ℝ) (hk : k ≤ m) :
    Measurable (dysonGapObservation scale hk) :=
  Measurable.of_eval fun _ => measurable_const.mul
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

theorem dysonGapObservation_shift {m k : ℕ} (scale b : ℝ) (hk : k ≤ m)
    (z : Fin (m+1) → ℝ) :
    dysonGapObservation scale hk (shiftDysonCoordinates b z) = dysonGapObservation scale hk z := by
  funext j
  simp only [dysonGapObservation, shiftDysonCoordinates, add_sub_add_right_eq_sub]

theorem dysonGapObservation_mul {m k : ℕ} (scale b : ℝ) (hk : k ≤ m)
    (z : Fin (m+1) → ℝ) :
    dysonGapObservation scale hk (fun i => b*z i) = dysonGapObservation (scale*b) hk z := by
  funext j
  simp only [dysonGapObservation, ← mul_sub, mul_assoc]

theorem freeBlock_gapTail_eq_marginal {m k : ℕ} (hk : k ≤ m)
    (x z : strictChamber (m+1)) (u : UnitTime) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1)
    (scale : ℝ) (r : Fin k → ℝ) :
    (freeBrownianBlockLaw (x.val ∘ Fin.rev) (z.val ∘ Fin.rev)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z.prop) :
      Measure (Block m)) (blockGapObservation scale u hk ⁻¹' Ici r) =
    dysonBridgeMarginalMeasure u (1-(u:ℝ)) ⟨x.val,x.prop.monotone⟩ ⟨z.val,z.prop.monotone⟩
      (dysonGapObservation scale hk ⁻¹' Ici r) := by
  let X : closedChamber (m+1) := ⟨x.val,x.prop.monotone⟩
  let Z : closedChamber (m+1) := ⟨z.val,z.prop.monotone⟩
  have hX : (x.val ∘ Fin.rev) ∘ Fin.rev = x.val := by funext i; simp
  have hZ : (z.val ∘ Fin.rev) ∘ Fin.rev = z.val := by funext i; simp
  have hE : MeasurableSet (dysonGapObservation scale hk ⁻¹' Ici r) :=
    measurable_dysonGapObservation _ _ measurableSet_Ici
  rw [freeBrownianBlockLaw_eq_reverse, hX,hZ]
  rw [← closedBridge_map_interiorTime X Z u hu hu',
    closedNonintersectingUnitBridgeLaw_eq_of_strict,
    Measure.map_apply (continuous_reverseBlock m).measurable
      (measurable_blockGapObservation _ _ hk measurableSet_Ici),
    Measure.map_apply (continuous_observeBridgeFamily u).measurable hE]
  rfl

/-- The smoothing and gap-order couplings may depend arbitrarily on the
terminal vector. The probability inequality is integrated pointwise. -/
theorem blockGapTail_le_dysonMotion_of_endpointCouplings {m k : ℕ} (hk : k ≤ m)
    (x : strictChamber (m+1)) (u : UnitTime) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1)
    (original : Measure (Block m)) {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (r : Fin k → ℝ) {error : ℝ≥0∞}
    (hCouple : ∀ z : strictChamber (m+1),
      ∃ (ξ ζ : Measure (Block m × Block m)) (smoothed : Measure (Block m)),
        ξ.fst = original ∧ ξ.snd = smoothed ∧ ζ.fst = smoothed ∧
        ζ.snd = (freeBrownianBlockLaw (x.val ∘ Fin.rev) (z.val ∘ Fin.rev)
          (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z.prop) :
          Measure (Block m)) ∧
        (∀ᵐ p ∂ξ, ∀ j, blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j) ∧
        ζ {p | ¬ ∀ i, |p.1 i u-p.2 i u| ≤ e} ≤ error) :
    original (blockGapObservation b u hk ⁻¹' Ici r) ≤
      dysonMotionMeasure u ⟨x.val,x.prop.monotone⟩
        (dysonGapObservation a hk ⁻¹' Ici (fun j => (a/b)*r j-a*(2*e))) + error := by
  let r' : Fin k → ℝ := fun j => (a/b)*r j-a*(2*e)
  let E := dysonGapObservation a hk ⁻¹' Ici r'
  let t := 1-(u:ℝ)
  let X : closedChamber (m+1) := ⟨x.val,x.prop.monotone⟩
  let M := dysonMotionMeasure ((u:ℝ)+t) X
  let p := original (blockGapObservation b u hk ⁻¹' Ici r)
  have ht : 0 < t := sub_pos.mpr hu'
  have hE : MeasurableSet E := measurable_dysonGapObservation _ _ measurableSet_Ici
  haveI : IsProbabilityMeasure M := dysonMotionMeasure_isProbability (add_pos hu ht) X
  change p ≤ dysonMotionMeasure u X E + error
  rw [← dysonMotion_bridgeMarginal_mixture hu ht X hE]
  let G (z : Fin (m+1) → ℝ) := ∫⁻ y in E, ENNReal.ofReal
    (dysonBridgeDensity u t X.val y z) ∂((volume : Measure (Fin (m+1) → ℝ)).restrict (strictChamber _))
  change p ≤ (∫⁻ z, G z ∂M)+error
  rw [← show (∫⁻ _, p ∂M) = p by simp, ← show (∫⁻ _, error ∂M) = error by simp,
    ← lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_mem_strictChamber_dysonMotionMeasure ((u:ℝ)+t) X] with z hz
  let Z : strictChamber (m+1) := ⟨z,hz⟩
  obtain ⟨ξ,ζ,sm,h₁,h₂,h₃,h₄,hO,hN⟩ := hCouple Z
  have h := upper_blockGapTail_le_of_smoothing_with_error hk h₁ h₂ h₃ h₄ u ha hb hO hN r
  rw [freeBlock_gapTail_eq_marginal hk x Z u hu hu', dysonBridgeDensity_apply X ⟨z,Z.prop.monotone⟩ hE] at h
  exact h

end

end AggarwalHuang
