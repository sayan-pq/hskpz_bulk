import AggarwalHuang.BridgeAssociation
import AggarwalHuang.BoundaryRecentering

/-!
# Downward events for a single top bridge

The scalar floor-removal bound needed in Sections 4 and 6.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Avoiding a continuous lower boundary decreases the probability of any
downward event given by a continuous increasing score. -/
theorem bridge_restrict_bad_le (f g : UnitPath → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfm : Monotone f) (hgm : Monotone g) :
    let μ := brownianUnitBridgeMeasure
    let E := {p | 0 < f p}
    (μ E)⁻¹ * μ ({p | g p < 0} ∩ E) ≤ μ {p | g p < 0} := by
  dsimp only
  let μ := brownianUnitBridgeMeasure
  let E : Set UnitPath := {p | 0 < f p}
  let F : Set UnitPath := {p | 0 ≤ g p}
  have hd : {p | g p < 0} = Fᶜ := by ext p; simp [F]
  rw [hd]
  change (μ E)⁻¹ * μ (Fᶜ ∩ E) ≤ μ Fᶜ
  have hF : MeasurableSet F := (isClosed_le continuous_const hg).measurableSet
  by_cases hE : μ E = 0
  · have hzero : μ (Fᶜ ∩ E) = 0 :=
      measure_mono_null inter_subset_right hE
    rw [hzero, mul_zero]
    exact zero_le
  have hEinv := ENNReal.inv_mul_cancel hE (measure_ne_top _ _)
  have ha := bridge_measure_mul_le_inter f g hf hg hfm hgm
  have hle : μ (Fᶜ ∩ E) ≤ μ E * μ Fᶜ := by
    have h₁ := measure_inter_add_diff (μ := μ) E hF
    rw [diff_eq, inter_comm E Fᶜ] at h₁
    have h₂ := measure_inter_add_diff (μ := μ) univ hF
    rw [univ_inter, diff_eq, univ_inter, measure_univ] at h₂
    apply (ENNReal.add_le_add_iff_left (by finiteness : μ E * μ F ≠ ∞)).mp
    calc
      _ ≤ μ (E ∩ F) + μ (Fᶜ ∩ E) := add_le_add_left ha _
      _ = μ E := h₁
      _ = μ E * μ F + μ E * μ Fᶜ := by rw [← mul_add, h₂, mul_one]
  exact (mul_le_mul_right hle _).trans (by rw [← mul_assoc, hEinv, one_mul])

private def scalarAffineSample (a b : ℝ) (L : Ensemble) (p : UnitPath) : UnitPath :=
  unitChord (L 0 a) (L 0 b) + Real.sqrt (b-a) • p

private theorem continuous_scalarAffineSample (a b : ℝ) (L : Ensemble) :
    Continuous (scalarAffineSample a b L) := by
  unfold scalarAffineSample
  fun_prop

private theorem monotone_scalarAffineSample (a b : ℝ) (L : Ensemble) :
    Monotone (scalarAffineSample a b L) := by
  intro p q h t
  change unitChord (L 0 a) (L 0 b) t + Real.sqrt (b-a) * p t ≤
    unitChord (L 0 a) (L 0 b) t + Real.sqrt (b-a) * q t
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h t) (Real.sqrt_nonneg _)) _

private theorem top_block_law_map (a b : ℝ) (L : Ensemble) :
    (blockBridgeMeasure 1 a b 0 0 L).map (fun Z => Z 0) =
      brownianUnitBridgeMeasure.map (scalarAffineSample a b L) := by
  let e (Z : Block 0) := Z 0
  have he : Measurable e := measurable_pi_apply 0
  have hp := (measurePreserving_eval (fun _ : Fin 1 => brownianUnitBridgeMeasure) 0).map_eq
  have hcomp : e ∘ affineBridgeBlock 1 a b 0 0 L = scalarAffineSample a b L ∘ e := by
    funext Z
    simp [e, scalarAffineSample, affineBridgeBlock]
  rw [blockBridgeMeasure, Measure.map_map he (measurable_affineBridgeBlock ..), hcomp,
    ← Measure.map_map (continuous_scalarAffineSample a b L).measurable he]
  change ((Measure.pi fun _ : Fin 1 => brownianUnitBridgeMeasure).map e).map _ = _
  rw [show (Measure.pi fun _ : Fin 1 => brownianUnitBridgeMeasure).map e = _ from hp]

/-- The avoiding bridge in the top singleton block has a smaller probability
of a downward event than the unconditioned bridge with the same endpoints. -/
theorem singleton_avoidance_bad_le (a b : ℝ) (L : Ensemble) (g : UnitPath → ℝ)
    (hg : Continuous g) (hgm : Monotone g) :
    avoidanceBlockMeasure 1 a b 0 0 L {Z | g (Z 0) < 0} ≤
      brownianUnitBridgeMeasure {p | g (scalarAffineSample a b L p) < 0} := by
  let p := scalarAffineSample a b L
  let floor := (L 1).comp (physicalTime a b)
  let f (u : UnitPath) := pathMinimum univ (u - floor)
  have hfull : (univ : Set UnitTime).Nonempty := ⟨unitTimeZero, trivial⟩
  have hcont : Continuous f :=
    (continuous_pathMinimum isCompact_univ hfull).comp (continuous_id.sub continuous_const)
  have hmono : Monotone f :=
    fun u v h => monotone_pathMinimum isCompact_univ hfull (fun t => sub_le_sub_right (h t) _)
  have hE : {Z : Block 0 | AcceptsBlock a b 0 0 L Z} = (fun Z => Z 0) ⁻¹' {u | 0 < f u} := by
    ext Z
    change AcceptsBlock a b 0 0 L Z ↔ 0 < f (Z 0)
    simp only [AcceptsBlock, Fin.last_zero, zero_add, not_lt_zero', IsEmpty.forall_iff,
      true_and, and_true]
    constructor
    · intro h
      obtain ⟨t, _, ht⟩ := exists_pathMinimum_eq isCompact_univ hfull (Z 0 - floor)
      change 0 < pathMinimum univ (Z 0 - floor)
      rw [ht]
      exact sub_pos.mpr (h t)
    · intro h t
      exact sub_pos.mp ((show 0 < pathMinimum univ (Z 0 - floor) from h).trans_le
        (pathMinimum_le_eval isCompact_univ (Z 0 - floor) (mem_univ t)))
  have hbad : MeasurableSet {u : UnitPath | g u < 0} :=
    measurableSet_lt hg.measurable measurable_const
  have hgood : MeasurableSet {u : UnitPath | 0 < f u} :=
    measurableSet_lt measurable_const hcont.measurable
  have he : Measurable (fun Z : Block 0 => Z 0) := measurable_pi_apply 0
  have hp : Measurable p := (continuous_scalarAffineSample a b L).measurable
  have htrans (J : Set UnitPath) (hJ : MeasurableSet J) :
      blockBridgeMeasure 1 a b 0 0 L ((fun Z => Z 0) ⁻¹' J) =
        brownianUnitBridgeMeasure (p ⁻¹' J) := by
    rw [← Measure.map_apply he hJ, top_block_law_map, Measure.map_apply hp hJ]
  rw [avoidanceBlockMeasure, Measure.smul_apply]
  change _ • (blockBridgeMeasure 1 a b 0 0 L).restrict _ ((fun Z => Z 0) ⁻¹' {u | g u < 0}) ≤ _
  rw [Measure.restrict_apply (he hbad), hE, ← preimage_inter,
    htrans _ hgood, htrans _ (hbad.inter hgood), smul_eq_mul]
  exact bridge_restrict_bad_le (f ∘ p) (g ∘ p)
    (hcont.comp (continuous_scalarAffineSample a b L)) (hg.comp (continuous_scalarAffineSample a b L))
    (hmono.comp (monotone_scalarAffineSample a b L)) (hgm.comp (monotone_scalarAffineSample a b L))

/-- On an exterior event where the affine chords are separated from an interior
test profile by a uniform margin, Gibbs resampling bounds a downward crossing
by the unit bridge norm tail. -/
theorem gibbs_top_crossing_le {μ : Measure Ensemble} (hG : HasBrownianGibbs 1 μ)
    {a b : ℝ} (hab : a < b) {E : Set Ensemble} (hE : MeasurableSet[exteriorSigma 0 0 a b] E)
    {K : Set UnitTime} (hK : IsCompact K) (hK' : K.Nonempty) (w : UnitPath)
    {R : ℝ} (hChord : ∀ L ∈ E, ∀ t ∈ K,
      w t + Real.sqrt (b-a)*R ≤ unitChord (L 0 a) (L 0 b) t) :
    μ (E ∩ {L | ∃ t ∈ K, L 0 (physicalTime a b t) < w t}) ≤
      brownianUnitBridgeMeasure {p | R < ‖p‖} * μ E := by
  let g (p : UnitPath) := pathMinimum K (p - w)
  have hg : Continuous g := (continuous_pathMinimum hK hK').comp (continuous_id.sub continuous_const)
  have hgm : Monotone g := fun p q h =>
    monotone_pathMinimum hK hK' (fun t => sub_le_sub_right (h t) _)
  have hbad (p : UnitPath) : g p < 0 ↔ ∃ t ∈ K, p t < w t := by
    constructor
    · obtain ⟨t, ht, heq⟩ := exists_pathMinimum_eq hK hK' (p - w)
      intro hp
      change pathMinimum K (p - w) < 0 at hp
      rw [heq, ContinuousMap.sub_apply] at hp
      exact ⟨t, ht, sub_neg.mp hp⟩
    · rintro ⟨t, ht, hlt⟩
      exact (pathMinimum_le_eval hK (p - w) ht).trans_lt (sub_neg.mpr hlt)
  let J : Set (Block 0) := {Z | g (Z 0) < 0}
  have hJ : MeasurableSet J := measurableSet_lt (hg.measurable.comp (measurable_pi_apply 0))
    measurable_const
  have hEq : {L | ∃ t ∈ K, L 0 (physicalTime a b t) < w t} = extractBlock a b 0 0 ⁻¹' J := by
    ext L
    exact (hbad ((extractBlock a b 0 0 L) 0)).symm
  rw [hEq, (hG.2.2 a b 0 0 hab).2 J hJ |>.2 E hE, ← setLIntegral_const]
  apply setLIntegral_mono' (exteriorSigma_le 0 0 a b _ hE)
  intro L hL
  refine (singleton_avoidance_bad_le a b L g hg hgm).trans (measure_mono ?_)
  intro p hp
  obtain ⟨t, ht, hlt⟩ := (hbad _).mp hp
  have hS := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  change unitChord (L 0 a) (L 0 b) t + Real.sqrt (b-a)*p t < w t at hlt
  have h := hChord L hL t ht
  have hpR : p t < -R := by
    apply lt_of_mul_lt_mul_left (_ : Real.sqrt (b-a) * p t < Real.sqrt (b-a) * (-R)) hS.le
    rw [mul_neg]
    linarith only [hlt, h]
  exact (lt_neg.mp hpR).trans_le <| (neg_le_abs _).trans <|
    ContinuousMap.norm_coe_le_norm p t

/-- Coordinates on the unit interval for physical times in the Gibbs block. -/
def normalizedTime {a b : ℝ} (hab : a < b) (t : Icc a b) : UnitTime :=
  ⟨((t : ℝ)-a)/(b-a), div_nonneg (sub_nonneg.mpr t.property.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.property.2 a)⟩

@[simp]
theorem physicalTime_normalizedTime {a b : ℝ} (hab : a < b) (t : Icc a b) :
    physicalTime a b (normalizedTime hab t) = (t : ℝ) := by
  rw [physicalTime_apply]
  change a + (b-a)*(((t : ℝ)-a)/(b-a)) = (t : ℝ)
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

/-- The physical-time version of the downward crossing estimate. -/
theorem gibbs_top_crossing_physical_le {μ : Measure Ensemble} (hG : HasBrownianGibbs 1 μ)
    {a b : ℝ} (hab : a < b) {E : Set Ensemble} (hE : MeasurableSet[exteriorSigma 0 0 a b] E)
    {D : Set ℝ} (hD : IsClosed D) (hD' : D.Nonempty) (hsub : D ⊆ Icc a b)
    (w : SixVertexJams.Probe.ContinuousPath) {R : ℝ}
    (hChord : ∀ L ∈ E, ∀ t (ht : t ∈ D), w t + Real.sqrt (b-a)*R ≤
      unitChord (L 0 a) (L 0 b) (normalizedTime hab ⟨t,hsub ht⟩)) :
    μ (E ∩ {L | ∃ t ∈ D, L 0 t < w t}) ≤
      brownianUnitBridgeMeasure {p | R < ‖p‖} * μ E := by
  let K := physicalTime a b ⁻¹' D
  have hK : IsCompact K := (hD.preimage (physicalTime a b).continuous).isCompact
  have hK' : K.Nonempty := by
    obtain ⟨t, ht⟩ := hD'
    exact ⟨normalizedTime hab ⟨t,hsub ht⟩, by simpa only [K, mem_preimage, physicalTime_normalizedTime] using ht⟩
  apply (measure_mono ?_).trans (gibbs_top_crossing_le hG hab hE hK hK' (w.comp (physicalTime a b)) ?_)
  · rintro L ⟨hL, t, ht, hlt⟩
    refine ⟨hL, normalizedTime hab ⟨t,hsub ht⟩, ?_, ?_⟩
    · simpa only [K, mem_preimage, physicalTime_normalizedTime] using ht
    · simpa only [ContinuousMap.comp_apply, physicalTime_normalizedTime] using hlt
  · intro L hL t ht
    have htn : normalizedTime hab ⟨physicalTime a b t,hsub ht⟩ = t := by
      apply Subtype.ext
      change (physicalTime a b t - a)/(b-a) = (t : ℝ)
      rw [physicalTime_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.ne')]
    simpa only [ContinuousMap.comp_apply, htn] using hChord L hL (physicalTime a b t) ht

end

end AggarwalHuang
