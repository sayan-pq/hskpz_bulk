import AggarwalHuang.FreeBridgeHeightComparison
import AggarwalHuang.FreeBridgeReflection
import AggarwalHuang.BridgeUnitTransforms

/-!
# A scalar Brownian bridge below a continuous roof
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def scalarBridgeRoofEvent (f : UnitPath) : Set (Block 0) :=
  {p | ∀ t : UnitTime, p 0 t < f t}

private theorem strictAnti_fin_one (a : Fin 1 → ℝ) : StrictAnti a := by
  intro i j hij
  exact (hij.ne (Subsingleton.elim i j)).elim

theorem freeOrderedBridgeMeasure_fin_one (x y : Fin 1 → ℝ) :
    freeOrderedBridgeMeasure x y = independentUnitBridges x y := by
  have hU : freeBridgeOrdered 1 = Set.univ := by
    ext p
    simp only [mem_freeBridgeOrdered,Set.mem_univ,iff_true]
    intro t
    exact strictAnti_fin_one (fun i => p i t)
  simp only [freeOrderedBridgeMeasure,hU,Measure.restrict_univ,measure_univ,inv_one,one_smul]

private theorem scalarBridgeRoof_preimage (f : UnitPath) :
    (reflectBridgeGroup (n := 1)) ⁻¹'
      (unitBridgeAvoidanceEvent (fun t => ((-f) t:EReal)) (fun _ => ⊤)) =
      scalarBridgeRoofEvent f := by
  ext p
  simp only [scalarBridgeRoofEvent,mem_preimage,unitBridgeAvoidanceEvent,mem_setOf_eq,
    ContinuousMap.neg_apply,EReal.coe_lt_coe_iff,EReal.coe_lt_top,and_true,reflectBridgeGroup_apply]
  constructor
  · intro h t
    have h₁ : Fin.last 0 = (0:Fin 1) := Fin.ext rfl
    simpa only [Fin.rev_zero,h₁,neg_lt_neg_iff] using (h t).2 0
  · intro h t
    exact ⟨strictAnti_fin_one _ ,fun i => by
      have hi : i.rev = (0:Fin 1) := Subsingleton.elim _ _
      rw [hi,neg_lt_neg_iff]
      exact h t⟩

/-- Conditioning a single bridge below a continuous roof decreases
the probability of every increasing path event. -/
theorem scalarBridgeRoof_increasing_le_free (x y : Fin 1 → ℝ) (f : UnitPath)
    {G : Set (Block 0)} (hG : MeasurableSet G)
    (hInc : ∀ ⦃p q : Block 0⦄, (∀ t : UnitTime, p 0 t ≤ q 0 t) → p ∈ G → q ∈ G) :
    normalizedRestriction (independentUnitBridges x y) (scalarBridgeRoofEvent f) G ≤
      independentUnitBridges x y G := by
  let μ := independentUnitBridges x y
  let E := scalarBridgeRoofEvent f
  by_cases hP : 0 < μ E
  · let r := reflectBridgeGroup (n := 1)
    let a (i : Fin 1) := -x i.rev
    let b (i : Fin 1) := -y i.rev
    let W := unitBridgeAvoidanceEvent (n := 1) (fun t => ((-f) t:EReal)) (fun _ => ⊤)
    have hr : Measurable r := (continuous_reflectBridgeGroup 1).measurable
    have hW : MeasurableSet W := measurableSet_unitBridgeAvoidanceEvent
      (continuous_coe_real_ereal.comp (-f).continuous) continuous_const
    have hMap : μ.map r = independentUnitBridges a b := independentUnitBridges_reflect x y
    have hPre : r ⁻¹' W = E := scalarBridgeRoof_preimage f
    have hP' : 0 < independentUnitBridges a b W := by
      rw [← hMap,Measure.map_apply hr hW,hPre]
      exact hP
    have hRef : (normalizedRestriction μ E).map r =
        normalizedRestriction (independentUnitBridges a b) W := by
      rw [← hPre,normalizedRestriction_map hr μ hW,hMap]
    obtain ⟨π,hL,hR,hOrder⟩ := exists_freeBridge_below_wall (strictAnti_fin_one a)
      (strictAnti_fin_one b) (-f) hP'
    rw [freeOrderedBridgeMeasure_fin_one,← hMap] at hL
    rw [← hRef] at hR
    let H := r ⁻¹' G
    have hH : MeasurableSet H := hr hG
    have hHH : r ⁻¹' H = G := by
      ext p
      simp only [H,mem_preimage,r,reflectBridgeGroup_involutive]
    have h₁ : normalizedRestriction μ E G = π.toMeasure (Prod.snd ⁻¹' H) := by
      rw [← Measure.map_apply measurable_snd hH,← Measure.snd,hR,Measure.map_apply hr hH,hHH]
    have h₂ : μ G = π.toMeasure (Prod.fst ⁻¹' H) := by
      rw [← Measure.map_apply measurable_fst hH,← Measure.fst,hL,Measure.map_apply hr hH,hHH]
    change normalizedRestriction μ E G ≤ μ G
    rw [h₁,h₂]
    apply measure_mono_ae
    filter_upwards [hOrder] with p hp hpG
    exact hInc (fun t => by
      change reflectBridgeGroup p.2 0 t ≤ reflectBridgeGroup p.1 0 t
      simp only [reflectBridgeGroup_apply,Fin.rev_zero,neg_le_neg_iff]
      exact hp _ t) hpG
  · have hZ : μ E = 0 := le_zero_iff.mp (le_of_not_gt hP)
    change normalizedRestriction μ E G ≤ μ G
    rw [normalizedRestriction,Measure.restrict_eq_zero.mpr hZ,smul_zero]
    simp

end
end AggarwalHuang
