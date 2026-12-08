import AggarwalHuang.BridgeUnitTransforms
import AggarwalHuang.CenteredBottomUpperTail

/-!
# Bottom-curve deviations in a cut section

Center the normalized section by the chord of its bottom curve.
Comparison with the zero-endpoint Hermitian bridge then transfers
a one-time Gaussian spectral-radius estimate.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem normalizedRestriction_apply_ratio {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) {H : Set X} (hH : MeasurableSet H) :
    normalizedRestriction μ E H = μ (H ∩ E) / μ E := by
  rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hH,
    div_eq_mul_inv, mul_comm]

theorem normalizedRestriction_isProbability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {E : Set X} (hE : 0 < μ E) :
    IsProbabilityMeasure (normalizedRestriction μ E) := ⟨by
  rw [normalizedRestriction_apply_ratio μ E MeasurableSet.univ, univ_inter,
    ENNReal.div_self hE.ne' (measure_ne_top _ _)]⟩

theorem normalizedRestriction_acceptance_pos_of_map {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} {E : Set X} {F : Set Y} {S : X → Y} (hS : Measurable S)
    (hMap : (normalizedRestriction μ E).map S = normalizedRestriction ν F)
    (hE : 0 < μ E) : 0 < ν F := by
  letI := normalizedRestriction_isProbability μ hE
  have hP : normalizedRestriction ν F univ = 1 := by rw [← hMap, Measure.map_apply hS MeasurableSet.univ,
    preimage_univ, measure_univ]
  by_contra! h
  have hZero : ν F = 0 := le_antisymm h bot_le
  rw [normalizedRestriction, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    hZero, mul_zero] at hP
  exact zero_ne_one hP

theorem bridgeBottom_eval_measurable (m : ℕ) (t : UnitTime) :
    Measurable (fun p : Block m => p (Fin.last m) t) :=
  (continuous_eval_const t).measurable.comp (measurable_pi_apply (Fin.last m))

/-- Under any continuous lower wall a centered bottom curve inherits
the Hermitian lower snapshot tail, with an arbitrarily small
positive height margin. -/
theorem avoidingUnitBridge_bottom_centered_tail {m : ℕ}
    {x y : Fin (m+1) → ℝ} {f : UnitPath}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hAcc : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (t : UnitTime) {r R δ : ℝ} (hGap : bridgePointDeviation t*R < r) (hδ : 0 < δ)
    (hTail : hermitianBridgeEigenMeasure (m+1)
      {p | bridgePointDeviation t*R < ‖p t‖} ≤ ENNReal.ofReal δ) :
    normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      {p | p (Fin.last m) t < -r} ≤ ENNReal.ofReal (2*δ) := by
  let E (g : UnitPath) := unitBridgeAvoidanceEvent (n := m+1) (fun t => (g t : EReal)) (fun _ => ⊤)
  let μ := normalizedRestriction (independentUnitBridges x y) (E f)
  let V : Set (Block m) := {p | p (Fin.last m) t < -r}
  letI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hAcc
  change μ V ≤ _
  by_cases hSmall : δ < 1/2
  · let η := (r-bridgePointDeviation t*R)/2
    let g := -r+η
    let x' := fun i => x i+η
    let y' := fun i => y i+η
    let f' := f+unitChord η η
    let S := unitBlockChordShift (n := m+1) (unitChord η η)
    let ν := normalizedRestriction (independentUnitBridges x' y') (E f')
    let H : Set (Block m) := {p | g ≤ p (Fin.last m) t}
    have hS : Measurable S := (continuous_unitBlockChordShift _).measurable
    have hH : MeasurableSet H := measurableSet_le measurable_const (bridgeBottom_eval_measurable _ _)
    have hMap : μ.map S = ν := avoidingUnitBridge_map_chordShift x y f η η
    have hAPos : 0 < independentUnitBridges x' y' (E f') :=
      normalizedRestriction_acceptance_pos_of_map hS hMap hAcc
    have hη : 0 < η := div_pos (sub_pos.mpr hGap) (by norm_num)
    have hG : g < -bridgePointDeviation t*R := by dsimp only [g,η]; linarith only [hGap]
    obtain ⟨v,hv,hvS,hRef⟩ := exists_referenceSnapshot t hG hη hδ hSmall hTail
    have hRefPos : 0 < independentUnitBridges v v
        (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
      rw [unitBridgeAvoidance_noWalls_eq]
      exact independentUnitBridges_freeBlockOrdered_pos hv hv
    have hComp := unitBridgeAvoidance_upperTail_compare
      (fun i => (hvS i).2.le.trans (le_add_of_nonneg_left (hx i)))
      (fun i => (hvS i).2.le.trans (le_add_of_nonneg_left (hy i)))
      (l := fun _ => ⊥) (l' := fun u => (f' u:EReal))
      continuous_const (continuous_coe_real_ereal.comp f'.continuous)
      (continuous_const (y := (⊤ : EReal))) (continuous_const (y := (⊤ : EReal)))
      (fun _ => bot_le) le_rfl (Fin.last m) t g hRefPos hAPos
    have hLe : (freeBrownianBlockLaw v v hv hv : Measure (Block m)) H ≤ ν H := by
      rw [freeBrownianBlockLaw_apply_ratio hv hv hH, normalizedRestriction_apply_ratio _ _ hH,
        ← unitBridgeAvoidance_noWalls_eq]
      exact hComp
    have hRefGood : ENNReal.ofReal (1-2*δ) ≤ μ (S ⁻¹' H) := by
      rw [← Measure.map_apply hS hH, hMap]
      exact hRef.le.trans ((measure_mono (show
        {p : Block m | g < p (Fin.last m) t} ⊆ H from
        fun _ (hp : g < _) => show g ≤ _ from hp.le)).trans hLe)
    have hEq : V = (S ⁻¹' H)ᶜ := by
      ext p
      simp only [V,H,S,unitBlockChordShift,mem_setOf_eq,mem_compl_iff,mem_preimage,
        ContinuousMap.add_apply,unitChord_apply,sub_self,zero_mul,add_zero,not_le]
      dsimp only [g]
      constructor <;> intro h <;> linarith only [h]
    rw [hEq, prob_compl_eq_one_sub (hS hH)]
    refine (tsub_le_tsub_left hRefGood 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith only [hSmall])]
    congr 1
    ring
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [le_of_not_gt hSmall])

/-- A Gaussian spectral tail bounds the bottom displacement from the
chord of a cut bridge segment, at its physical bridge variance. -/
theorem avoidingSegmentBridge_bottom_chord_tail {m : ℕ} {d : ℝ} (hd : 0 < d)
    (o : ExteriorBridgeFamily (m+1)) (f : UnitPath)
    (hx : Antitone (exteriorLeftEndpoint o)) (hy : Antitone (exteriorRightEndpoint o))
    (hAcc : 0 < segmentIndependentBridgeMeasure d o
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤)))
    (t : UnitTime) {r R δ : ℝ} (hGap : bridgePointDeviation t*R < r) (hδ : 0 < δ)
    (hTail : hermitianBridgeEigenMeasure (m+1)
      {p | bridgePointDeviation t*R < ‖p t‖} ≤ ENNReal.ofReal δ) :
    let i := Fin.last m
    normalizedRestriction (segmentIndependentBridgeMeasure d o)
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
      {p | p i t - unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) t <
        -Real.sqrt d*r} ≤ ENNReal.ofReal (2*δ) := by
  intro i
  let c := Real.sqrt d
  let x := segmentEndpointNormalizer c o
  let y := segmentRightEndpointNormalizer c o
  let f₀ := c⁻¹ • f
  let x' := fun j => x j-x i
  let y' := fun j => y j-y i
  let f' := f₀+unitChord (-x i) (-y i)
  let E (g : UnitPath) := unitBridgeAvoidanceEvent (n := m+1) (fun t => (g t:EReal)) (fun _ => ⊤)
  let μ := normalizedRestriction (segmentIndependentBridgeMeasure d o) (E f)
  let ν := normalizedRestriction (independentUnitBridges x y) (E f₀)
  let ν' := normalizedRestriction (independentUnitBridges x' y') (E f')
  let S := scaleBridgeFamily (n := m+1) c
  let T := unitBlockChordShift (n := m+1) (unitChord (-x i) (-y i))
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  have hS := (continuous_scaleBridgeFamily (n := m+1) c).measurable
  have hT := (continuous_unitBlockChordShift (n := m+1) (unitChord (-x i) (-y i))).measurable
  have hμ : ν.map S = μ := (avoidingSegmentBridge_map_scale hd o f).symm
  have hν : ν.map T = ν' := by simpa only [ν, ν', T, E, f', x', y', sub_eq_add_neg] using
    avoidingUnitBridge_map_chordShift x y f₀ (-x i) (-y i)
  have hAP : 0 < independentUnitBridges x y (E f₀) := by
    by_contra! hh
    have hZ : independentUnitBridges x y (E f₀) = 0 := le_antisymm hh bot_le
    have hv : ν = 0 := by
      change normalizedRestriction (independentUnitBridges x y) (E f₀) = 0
      rw [normalizedRestriction, Measure.restrict_eq_zero.mpr hZ, smul_zero]
    have hP : μ univ = 1 := (normalizedRestriction_isProbability _ hAcc).measure_univ
    simp only [← hμ, hv, Measure.map_zero, Measure.coe_zero, Pi.zero_apply] at hP
    exact zero_ne_one hP
  have hAP' : 0 < independentUnitBridges x' y' (E f') :=
    normalizedRestriction_acceptance_pos_of_map hT hν hAP
  have hx' (j : Fin (m+1)) : 0 ≤ x' j := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (hx (Fin.le_last j)) hc.le)
  have hy' (j : Fin (m+1)) : 0 ≤ y' j := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (hy (Fin.le_last j)) hc.le)
  let V : Set (Block m) :=
    {p | p i t - unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) t < -c*r}
  let H : Set (Block m) := {p | p i t < -r}
  have hV : MeasurableSet V :=
    measurableSet_lt ((bridgeBottom_eval_measurable m t).sub measurable_const) measurable_const
  have hH : MeasurableSet H :=
    measurableSet_lt (bridgeBottom_eval_measurable m t) measurable_const
  have hPre : S ⁻¹' V = T ⁻¹' H := by
    ext p
    simp only [V,H,S,T,mem_preimage,mem_setOf_eq,scaleBridgeFamily,unitBlockChordShift,
      ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
    have hC : c * unitChord (-(x i)) (-(y i)) t =
        -unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) t := by
      simp only [unitChord_apply,x,y,segmentEndpointNormalizer,segmentRightEndpointNormalizer]
      field_simp [hc.ne']
      ring
    have hEq : c * (p i t + unitChord (-(x i)) (-(y i)) t) =
        c * p i t - unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) t := by
      rw [mul_add,hC,sub_eq_add_neg]
    rw [← hEq, show -c*r = c*(-r) by ring, mul_lt_mul_iff_right₀ hc]
  change μ V ≤ _
  rw [← hμ, Measure.map_apply hS hV, hPre, ← Measure.map_apply hT hH, hν]
  exact avoidingUnitBridge_bottom_centered_tail hx' hy' hAP' t hGap hδ hTail

end

end AggarwalHuang
