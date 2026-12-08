import AggarwalHuang.BridgeHeightPathComparison
import AggarwalHuang.FreeBridgeReflection
import AggarwalHuang.HermitianBridgeSharpSpectrumTail
import AggarwalHuang.TallRectangleLimitShift
import AggarwalHuang.WatermelonBoundaryComparison

/-!
# A uniform upper envelope for ordered bridges
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem freeOrderedBridgeMeasure_map_reflect {n : ℕ} (a b : Fin n → ℝ) :
    (freeOrderedBridgeMeasure a b).map reflectBridgeGroup =
      freeOrderedBridgeMeasure (fun i => -a i.rev) (fun i => -b i.rev) := by
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let ν := (independentUnitBridges (fun i => -a i.rev) (fun i => -b i.rev)).restrict
    (freeBridgeOrdered n)
  have hMap : μ.map reflectBridgeGroup = ν := freeBridgeOrdered_measure_reflect a b
  have hMass : μ univ = ν univ := by
    rw [← hMap,Measure.map_apply (continuous_reflectBridgeGroup n).measurable
      MeasurableSet.univ,preimage_univ]
  change (((μ univ)⁻¹) • μ).map reflectBridgeGroup = ((ν univ)⁻¹) • ν
  rw [Measure.map_smul _ (continuous_reflectBridgeGroup n).measurable.aemeasurable,hMap,hMass]

theorem freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw {m : ℕ} {a b : Fin (m+1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    freeOrderedBridgeMeasure a b = (freeBrownianBlockLaw a b ha hb : Measure (Block m)) := by
  ext S hS
  rw [freeOrderedBridgeMeasure,Measure.smul_apply,Measure.restrict_apply_univ,
    Measure.restrict_apply hS,freeBrownianBlockLaw_apply_ratio ha hb hS,div_eq_mul_inv]
  unfold freeBridgeOrdered
  rw [unitBridgeAvoidance_noWalls_eq,smul_eq_mul,mul_comm]

theorem freeBridge_upperEnvelope_tail {m : ℕ} {a b : Fin (m+1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) {M r R ε : ℝ}
    (hA : ∀ i, a i ≤ M) (hB : ∀ i, b i ≤ M)
    (hr : r < R) (hε : 0 < ε) (hε' : ε < 1/4)
    (hTail : hermitianBridgeEigenMeasure (m+1) {p | r < ‖p‖} ≤ ENNReal.ofReal ε) :
    (freeBrownianBlockLaw a b ha hb : Measure (Block m))
      {p | ∃ t : UnitTime, M+1+R < p 0 t} ≤ ENNReal.ofReal (2*ε) := by
  obtain ⟨x,hx,hxRange,_,hxTail⟩ :=
    exists_smallPositiveReferenceEndpoints_tail (m := m) hr hε hε' zero_lt_one hTail
  let a' (i : Fin (m+1)) := -a i.rev+(M+1)
  let b' (i : Fin (m+1)) := -b i.rev+(M+1)
  have ha' : StrictAnti a' := fun _ _ h => add_lt_add_left
    (neg_lt_neg (ha (Fin.rev_lt_rev.mpr h))) _
  have hb' : StrictAnti b' := fun _ _ h => add_lt_add_left
    (neg_lt_neg (hb (Fin.rev_lt_rev.mpr h))) _
  have hxa : x ≤ a' := fun i => ((hxRange i).2.le).trans (by dsimp [a']; linarith [hA i.rev])
  have hxb : x ≤ b' := fun i => ((hxRange i).2.le).trans (by dsimp [b']; linarith [hB i.rev])
  let E : Set (Block m) := {p | ∀ t : UnitTime, -R ≤ p (Fin.last m) t}
  let F : Set (Block m) := {p | ‖p‖ < R}
  have hE : MeasurableSet E := by
    have h : E = ⋂ t : UnitTime, {p | -R ≤ p (Fin.last m) t} := by ext p; simp [E]
    rw [h]
    exact (isClosed_iInter fun t => isClosed_le continuous_const
      ((continuous_eval_const t).comp (continuous_apply (Fin.last m)))).measurableSet
  have hF : F ⊆ E := by
    intro p hp t
    have h₀ := norm_le_pi_norm p (Fin.last m)
    have h := (ContinuousMap.norm_coe_le_norm (p (Fin.last m)) t).trans (h₀.trans hp.le)
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hPos {u v : Fin (m+1) → ℝ} (hu : StrictAnti u) (hv : StrictAnti v) :
      0 < independentUnitBridges u v
        (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidance_noWalls_eq]
    exact independentUnitBridges_freeBlockOrdered_pos hu hv
  have hCompare := unitBridgeAvoidance_abovePath_compare hxa hxb
    (l := fun _ => ⊥) (l' := fun _ => ⊥) (u := fun _ => ⊤) (u' := fun _ => ⊤)
    continuous_const continuous_const continuous_const continuous_const
    le_rfl le_rfl (Fin.last m) (ContinuousMap.const _ (-R)) (hPos hx hx) (hPos ha' hb')
  change independentUnitBridges x x (E ∩ _) / independentUnitBridges x x _ ≤
    independentUnitBridges a' b' (E ∩ _) / independentUnitBridges a' b' _ at hCompare
  rw [unitBridgeAvoidance_noWalls_eq,← freeBrownianBlockLaw_apply_ratio hx hx hE,
    ← freeBrownianBlockLaw_apply_ratio ha' hb' hE] at hCompare
  have h' : (freeBrownianBlockLaw a' b' ha' hb' : Measure (Block m)) Eᶜ ≤ ENNReal.ofReal (2*ε) := by
    rw [prob_compl_eq_one_sub hE]
    refine (tsub_le_tsub_left hCompare 1).trans ?_
    rw [← prob_compl_eq_one_sub hE]
    exact (measure_mono (compl_subset_compl.mpr hF)).trans hxTail
  rw [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw ha' hb',
    ← freeOrderedBridgeMeasure_map_chordShift,← freeOrderedBridgeMeasure_map_reflect] at h'
  rw [Measure.map_apply (continuous_unitBlockChordShift _).measurable hE.compl,
    Measure.map_apply (continuous_reflectBridgeGroup _).measurable
      (hE.compl.preimage (continuous_unitBlockChordShift _).measurable),
    freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw ha hb] at h'
  refine (measure_mono ?_).trans h'
  intro p hp
  obtain ⟨t,ht⟩ := hp
  change ¬ ∀ s : UnitTime, -R ≤ unitBlockChordShift (unitChord (M+1) (M+1))
    (reflectBridgeGroup p) (Fin.last m) s
  intro h
  have ht' := h t
  simp only [unitBlockChordShift,ContinuousMap.add_apply,reflectBridgeGroup_apply,Fin.rev_last,
    unitChord_apply] at ht'
  linarith

end

end AggarwalHuang
