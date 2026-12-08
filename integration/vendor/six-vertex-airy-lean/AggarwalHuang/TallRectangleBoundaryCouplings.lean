import AggarwalHuang.TallRectangleBlockLift

/-!
# Boundary-removal comparisons in physical and unit coordinates

The original block keeps its physical heights. The free comparison
bridges have variance one on the unit interval. The map on the entire
resampled block preserves both marginal measures.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def tallBlockUpperRelation {m : ℕ} (k M : ℕ) (e : ℝ)
    (p : BridgeFamily (m+1) × Block m) : Prop :=
  ∀ (i : Fin (m+1)), i.val < M → ∀ t : UnitTime,
    p.2 i t ≤ tallBridgeUnitScale k*p.1 i t+e*onScaleTime k^2

def tallBlockLowerRelation {m : ℕ} (k : ℕ) (p : Block m × BridgeFamily (m+1)) : Prop :=
  ∀ (i : Fin (m+1)) (t : UnitTime), tallBridgeUnitScale k*p.2 i t ≤ p.1 i t

theorem isClosed_tallBlockUpperRelation {m : ℕ} (k M : ℕ) (e : ℝ) :
    IsClosed {p : BridgeFamily (m+1) × Block m | tallBlockUpperRelation k M e p} := by
  let I := {i : Fin (m+1) // i.val < M}
  let S (i : I) (t : UnitTime) := {p : BridgeFamily (m+1) × Block m |
    p.2 i.val t ≤ tallBridgeUnitScale k*p.1 i.val t+e*onScaleTime k^2}
  have he : {p : BridgeFamily (m+1) × Block m | tallBlockUpperRelation k M e p} =
      ⋂ i : I, ⋂ t, S i t := by
    ext p
    simp only [S,mem_iInter,mem_setOf_eq,tallBlockUpperRelation]
    exact ⟨fun h i => h i.1 i.2,fun h i hi => h ⟨i,hi⟩⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    isClosed_le ((continuous_eval_const (x := t)).comp ((continuous_apply i.val).comp continuous_snd))
      ((continuous_const.mul ((continuous_eval_const (x := t)).comp
        ((continuous_apply i.val).comp continuous_fst))).add continuous_const)

theorem isClosed_tallBlockLowerRelation {m : ℕ} (k : ℕ) :
    IsClosed {p : Block m × BridgeFamily (m+1) | tallBlockLowerRelation k p} := by
  let S (i : Fin (m+1)) (t : UnitTime) := {p : Block m × BridgeFamily (m+1) |
    tallBridgeUnitScale k*p.2 i t ≤ p.1 i t}
  have he : {p : Block m × BridgeFamily (m+1) | tallBlockLowerRelation k p} =
      ⋂ i : Fin (m+1), ⋂ t, S i t := by
    ext p
    simp only [S,tallBlockLowerRelation,mem_iInter,mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    isClosed_le (continuous_const.mul ((continuous_eval_const (x := t)).comp
      ((continuous_apply i).comp continuous_snd)))
      ((continuous_eval_const (x := t)).comp ((continuous_apply i).comp continuous_fst))

/-- The two conditional comparisons in Theorem 12.4, with their
original (different) good events. -/
def TallBlockComparisons {m : ℕ} (k M : ℕ) (e δ : ℝ)
    (κ : Measure (Block m)) (Q : Measure (BridgeFamily (m+1))) : Prop :=
  (∃ γ : ProbabilityMeasure (BridgeFamily (m+1) × Block m),
    γ.toMeasure.fst = Q ∧ γ.toMeasure.snd = κ ∧
      γ.toMeasure.real {p | tallBlockUpperRelation k M e p}ᶜ ≤ δ) ∧
  (∃ η : ProbabilityMeasure (Block m × BridgeFamily (m+1)),
    η.toMeasure.fst = κ ∧ η.toMeasure.snd = Q ∧
      ∀ᵐ p ∂η.toMeasure, tallBlockLowerRelation k p)

private theorem tallBridgeUnitScale_div_time_sq {k : ℕ} (hk : 0 < k) (z : ℝ) :
    tallBridgeUnitScale k*z/onScaleTime k^2 = 2*(z/tallBridgeHeightScale k) := by
  unfold tallBridgeHeightScale
  have h1 := (tallBridgeUnitScale_pos hk).ne'
  have h2 := (onScaleTime_pos hk).ne'
  field_simp

/-- Lift the two genuine cut-block couplings to the ensemble path space
and put all heights in the dimensionless form used in Section 16.3. -/
theorem lift_tallBlockComparisons {k m M : ℕ} {e δ : ℝ}
    {κ : Measure (Block m)} {Q : Measure (BridgeFamily (m+1))}
    (hk : 0 < k) (h : TallBlockComparisons k M e δ κ Q) :
    ∃ (γ : ProbabilityMeasure (BridgeFamily (m+1) × Ensemble))
      (η : ProbabilityMeasure (Ensemble × BridgeFamily (m+1)))
      (A : Set (BridgeFamily (m+1) × Ensemble)) (F : Set (Ensemble × BridgeFamily (m+1))),
      γ.toMeasure.snd = κ.map (liftTallBlock k m) ∧ η.toMeasure.fst = κ.map (liftTallBlock k m) ∧
      γ.toMeasure.fst = Q ∧ η.toMeasure.snd = Q ∧ MeasurableSet A ∧ MeasurableSet F ∧
      γ.toMeasure.real Aᶜ+η.toMeasure.real Fᶜ ≤ δ ∧
      (∀ q ∈ A, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin (m+1)), i.val < M →
        q.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*tallNormalizedBridgeHeight k q.1 t i+e) ∧
      (∀ q ∈ F, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin (m+1)), i.val < M →
        2*tallNormalizedBridgeHeight k q.2 t i ≤ q.1 i.val (t*onScaleTime k)/onScaleTime k^2) := by
  obtain ⟨⟨γ,hγ₁,hγ₂,hγ⟩,⟨η,hη₁,hη₂,hη⟩⟩ := h
  let f (p : BridgeFamily (m+1) × Block m) := (p.1,liftTallBlock k m p.2)
  let g (p : Block m × BridgeFamily (m+1)) := (liftTallBlock k m p.1,p.2)
  have hf : Measurable f := measurable_fst.prodMk ((measurable_liftTallBlock _ _).comp measurable_snd)
  have hg : Measurable g := ((measurable_liftTallBlock _ _).comp measurable_fst).prodMk measurable_snd
  let γ' := γ.map f
  let η' := η.map g
  let A' := {q : BridgeFamily (m+1) × Ensemble | ∀ t ∈ Icc (-2:ℝ) 2,
    ∀ (i : Fin (m+1)), i.val < M →
      q.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*tallNormalizedBridgeHeight k q.1 t i+e}
  let F' := {q : Ensemble × BridgeFamily (m+1) | ∀ t ∈ Icc (-2:ℝ) 2,
    ∀ (i : Fin (m+1)), i.val < M →
      2*tallNormalizedBridgeHeight k q.2 t i ≤ q.1 i.val (t*onScaleTime k)/onScaleTime k^2}
  let I := {i : Fin (m+1) // i.val < M}
  let T := Icc (-2:ℝ) 2
  have hT := sq_pos_of_pos (onScaleTime_pos hk)
  have hA : MeasurableSet A' := by
    apply IsClosed.measurableSet
    have hEq : A' = ⋂ t : T, ⋂ i : I, {q : BridgeFamily (m+1) × Ensemble |
        q.2 i.val.val ((t:ℝ)*onScaleTime k)/onScaleTime k^2 ≤ 2*tallNormalizedBridgeHeight k q.1 t i.val+e} := by
      ext q
      simp only [A',mem_setOf_eq,mem_iInter]
      exact ⟨fun h t i => h t t.2 i i.2,fun h t ht i hi => h ⟨t,ht⟩ ⟨i,hi⟩⟩
    rw [hEq]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro i
    apply isClosed_le
    · exact ((continuous_eval_const (x := (t:ℝ)*onScaleTime k)).comp
        ((continuous_apply i.val.val).comp continuous_snd)).div_const _
    · exact (continuous_const.mul (((continuous_eval_const (x := tallBridgeUnitTime t)).comp
        ((continuous_apply i.val).comp continuous_fst)).div_const _)).add continuous_const
  have hF : MeasurableSet F' := by
    apply IsClosed.measurableSet
    have hEq : F' = ⋂ t : T, ⋂ i : I, {q : Ensemble × BridgeFamily (m+1) |
        2*tallNormalizedBridgeHeight k q.2 t i.val ≤ q.1 i.val.val ((t:ℝ)*onScaleTime k)/onScaleTime k^2} := by
      ext q
      simp only [F',mem_setOf_eq,mem_iInter]
      exact ⟨fun h t i => h t t.2 i i.2,fun h t ht i hi => h ⟨t,ht⟩ ⟨i,hi⟩⟩
    rw [hEq]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro i
    apply isClosed_le
    · exact continuous_const.mul (((continuous_eval_const (x := tallBridgeUnitTime t)).comp
        ((continuous_apply i.val).comp continuous_snd)).div_const _)
    · exact ((continuous_eval_const (x := (t:ℝ)*onScaleTime k)).comp
        ((continuous_apply i.val.val).comp continuous_fst)).div_const _
  have hAf : {p | tallBlockUpperRelation k M e p} ⊆ f ⁻¹' A' := by
    intro p hp t ht i hi
    have hP := (div_le_div_iff_of_pos_right hT).mpr (hp i hi (tallBridgeUnitTime t))
    change liftTallBlock k m p.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤
      2*tallNormalizedBridgeHeight k p.1 t i+e
    rw [liftTallBlock_eval hk]
    rw [add_div,tallBridgeUnitScale_div_time_sq hk, mul_div_cancel_right₀ _ hT.ne'] at hP
    exact hP
  have hFg : {p | tallBlockLowerRelation k p} ⊆ g ⁻¹' F' := by
    intro p hp t ht i hi
    have hP := (div_le_div_iff_of_pos_right hT).mpr (hp i (tallBridgeUnitTime t))
    change 2*tallNormalizedBridgeHeight k p.2 t i ≤
      liftTallBlock k m p.1 i.val (t*onScaleTime k)/onScaleTime k^2
    rw [liftTallBlock_eval hk]
    rw [tallBridgeUnitScale_div_time_sq hk] at hP
    exact hP
  refine ⟨γ',η',A',F',?_,?_,?_,?_,hA,hF,?_,fun _ hq => hq,fun _ hq => hq⟩
  · change (γ.toMeasure.map f).map Prod.snd = κ.map (liftTallBlock k m)
    rw [Measure.map_map measurable_snd hf,show Prod.snd ∘ f = liftTallBlock k m ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_liftTallBlock _ _) measurable_snd,← Measure.snd,hγ₂]
  · change (η.toMeasure.map g).map Prod.fst = κ.map (liftTallBlock k m)
    rw [Measure.map_map measurable_fst hg,show Prod.fst ∘ g = liftTallBlock k m ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_liftTallBlock _ _) measurable_fst,← Measure.fst,hη₁]
  · change (γ.toMeasure.map f).map Prod.fst = Q
    rw [Measure.map_map measurable_fst hf,show Prod.fst ∘ f = Prod.fst from rfl,← Measure.fst,hγ₁]
  · change (η.toMeasure.map g).map Prod.snd = Q
    rw [Measure.map_map measurable_snd hg,show Prod.snd ∘ g = Prod.snd from rfl,← Measure.snd,hη₂]
  · have hUpper : γ'.toMeasure.real A'ᶜ ≤ δ := by
      change (γ.toMeasure.map f).real A'ᶜ ≤ δ
      rw [measureReal_def,Measure.map_apply hf hA.compl]
      exact (measureReal_mono (compl_subset_compl.mpr hAf) (measure_ne_top _ _)).trans hγ
    have hLower : η'.toMeasure.real F'ᶜ = 0 := by
      change (η.toMeasure.map g).real F'ᶜ = 0
      rw [measureReal_def,Measure.map_apply hg hF.compl]
      have hQ : η.toMeasure (g ⁻¹' F'ᶜ) = 0 := by
        apply measure_mono_null (compl_subset_compl.mpr hFg)
        exact ae_iff.mp hη
      rw [hQ,ENNReal.toReal_zero]
    rwa [hLower,add_zero]

end

end AggarwalHuang
