import AggarwalHuang.WeakCouplingMass
import AggarwalHuang.FiniteMetricObservation
import AggarwalHuang.FiniteRelationMeasure
import AggarwalHuang.ObservationJointLawLift
import Mathlib.Data.Fintype.Option

/-!
# The quantitative coupling criterion for a closed relation

The rectangular Hall inequalities yield a coupling on a closed relation
with a prescribed allowed failure probability.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory SixVertexJams
open scoped ENNReal Topology FiniteObservation Classical

noncomputable section

private theorem exists_finite_observation_with_small_exception {X : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (f : X → Option (Fin n)), Measurable f ∧
      μ.toMeasure.real (f ⁻¹' {none}) ≤ δ/2 ∧
      ∀ i x y, f x=some i → f y=some i → dist x y ≤ δ := by
  have hT : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ) := tendsto_const_nhds
  have hTight : IsTightMeasureSet ({μ.toMeasure} : Set (Measure X)) := by
    simpa only [range_const] using isTightMeasureSet_of_weak hT
  obtain ⟨K,hK,hM⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal (δ/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨n,f,hf,hNone,hDiam⟩ := exists_finite_metric_observation hK (δ := δ/2) (by positivity)
  refine ⟨n,f,hf, (measureReal_mono hNone).trans ?_,?_⟩
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM μ.toMeasure (mem_singleton _))
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ/2)] at h
    exact h
  · intro i x y hx hy
    have h := hDiam i x y hx hy
    linarith only [h]

private theorem finite_observation_Hall {X Y A B : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {C : Set (X × Y)}
    (R : A → B → Prop) {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    (hR : ∀ z ∈ C, R (f z.1) (g z.2)) (ε : ℝ)
    (hHall : ∀ U : Set X, MeasurableSet U → ∀ V : Set Y, MeasurableSet V →
      Disjoint (U ×ˢ V) C → μ.toMeasure.real U + ν.toMeasure.real V ≤ 1+ε)
    (s : Finset A) :
    (μ.map f).toMeasure.real s ≤
      (ν.map g).toMeasure.real {j | ∃ i ∈ s, R i j}+ε := by
  let B' : Set B := {j | ∃ i ∈ s, R i j}
  have hB : MeasurableSet B' := B'.to_countable.measurableSet
  have hA : MeasurableSet (s : Set A) := s.measurableSet
  have hD : Disjoint ((f ⁻¹' (s : Set A)) ×ˢ (g ⁻¹' B'ᶜ)) C := by
    rw [Set.disjoint_left]
    intro z hz hzC
    exact hz.2 ⟨f z.1,hz.1,hR z hzC⟩
  have hh := hHall (f ⁻¹' (s : Set A)) (hf hA) (g ⁻¹' B'ᶜ) (hg hB.compl) hD
  have hComp := measureReal_add_measureReal_compl (μ := ν.toMeasure) (hg hB)
  rw [show (g ⁻¹' B')ᶜ = g ⁻¹' B'ᶜ from rfl] at hComp
  have hMass : ν.toMeasure.real univ = 1 := by simp [measureReal_def]
  rw [hMass] at hComp
  change (μ.map f).toMeasure.real s ≤ (ν.map g).toMeasure.real B' + ε
  rw [measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hA,
    measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply hg hB]
  change μ.toMeasure.real (f ⁻¹' (s : Set A)) ≤ ν.toMeasure.real (g ⁻¹' B')+ε
  linarith only [hh,hComp]

set_option maxHeartbeats 850000 in
/-- Rectangular inequalities (μ(U)+ν(V)≤1+ε) for rectangles
disjoint from a closed relation imply a coupling with defect at most (ε). -/
theorem exists_coupling_of_rectangular_Hall
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {C : Set (X × Y)} (hC : IsClosed C)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hHall : ∀ U : Set X, MeasurableSet U → ∀ V : Set Y, MeasurableSet V →
      Disjoint (U ×ˢ V) C → μ.toMeasure.real U + ν.toMeasure.real V ≤ 1+ε) :
    ∃ κ : ProbabilityMeasure (X × Y),
      κ.toMeasure.fst = μ.toMeasure ∧ κ.toMeasure.snd = ν.toMeasure ∧
        ENNReal.ofReal (1-ε) ≤ κ.toMeasure C := by
  apply exists_coupling_of_closedNeighborhoods μ ν hC (1-ε)
  intro δ hδ
  obtain ⟨n,f,hf,hBadF,hDiamF⟩ := exists_finite_observation_with_small_exception μ hδ
  obtain ⟨m,g,hg,hBadG,hDiamG⟩ := exists_finite_observation_with_small_exception ν hδ
  let R (i : Option (Fin n)) (j : Option (Fin m)) : Prop :=
    i=none ∨ j=none ∨ ∃ z ∈ C, f z.1=i ∧ g z.2=j
  have hR (z : X × Y) (hz : z ∈ C) : R (f z.1) (g z.2) := Or.inr (Or.inr ⟨z,hz,rfl,rfl⟩)
  obtain ⟨ξ,hξL,hξR,hξ⟩ := exists_finite_measure_coupling_of_Hall
    (μ.map f) (ν.map g) R hε
    (finite_observation_Hall μ ν R hf hg hR ε hHall)
  letI : Nonempty Y := ν.nonempty
  obtain ⟨π,hπL,hπR,hπξ⟩ := exists_coupling_map_observations hf hg hξL hξR
  haveI : IsProbabilityMeasure π := ⟨by
    change π (Prod.fst ⁻¹' (Set.univ : Set X)) = 1
    rw [← Measure.fst_apply MeasurableSet.univ,hπL,measure_univ]⟩
  let E : Set (X × Y) := {z | R (f z.1) (g z.2)}
  let N := Metric.cthickening δ C
  let F : Set (X × Y) := Prod.fst ⁻¹' (f ⁻¹' {none})
  let G : Set (X × Y) := Prod.snd ⁻¹' (g ⁻¹' {none})
  have hEnn : ENNReal.ofReal (1-ε) ≤ π E := by
    have hM : MeasurableSet {z : Option (Fin n) × Option (Fin m) | R z.1 z.2} :=
      (Set.to_countable _).measurableSet
    rw [← hπξ,Measure.map_apply (hf.prodMap hg) hM] at hξ
    exact hξ
  have hELower : 1-ε ≤ π.real E := by
    rw [measureReal_def]
    have h := ENNReal.toReal_mono (measure_ne_top π E) hEnn
    rw [ENNReal.toReal_ofReal'] at h
    exact (le_max_left _ _).trans h
  have hEFG : E ⊆ N ∪ (F ∪ G) := by
    intro z hz
    by_cases hfz : f z.1=none
    · exact Or.inr (Or.inl hfz)
    by_cases hgz : g z.2=none
    · exact Or.inr (Or.inr hgz)
    obtain ⟨q,hq,hqf,hqg⟩ := (hz.resolve_left hfz).resolve_left hgz
    have hDistF : dist z.1 q.1 ≤ δ := by
      cases he : f z.1 with
      | none => exact (hfz he).elim
      | some i => exact hDiamF i _ _ he (hqf.trans he)
    have hDistG : dist z.2 q.2 ≤ δ := by
      cases he : g z.2 with
      | none => exact (hgz he).elim
      | some i => exact hDiamG i _ _ he (hqg.trans he)
    exact Or.inl (Metric.mem_cthickening_of_dist_le z q δ C hq (max_le hDistF hDistG))
  have hFM : π.real F ≤ δ/2 := by
    change (π (Prod.fst ⁻¹' (f ⁻¹' {none}))).toReal ≤ δ/2
    rw [← Measure.fst_apply (hf (measurableSet_singleton none)),hπL]
    exact hBadF
  have hGM : π.real G ≤ δ/2 := by
    change (π (Prod.snd ⁻¹' (g ⁻¹' {none}))).toReal ≤ δ/2
    rw [← Measure.snd_apply (hg (measurableSet_singleton none)),hπR]
    exact hBadG
  have hEUpper : π.real E ≤ π.real N + δ := calc
    _ ≤ π.real (N ∪ (F ∪ G)) := measureReal_mono hEFG
    _ ≤ π.real N + π.real (F ∪ G) := measureReal_union_le _ _
    _ ≤ π.real N + (π.real F + π.real G) := add_le_add_right (measureReal_union_le _ _) _
    _ ≤ π.real N + δ := by linarith only [hFM,hGM]
  refine ⟨⟨π,inferInstance⟩,hπL,hπR,?_⟩
  change ENNReal.ofReal (1-ε-δ) ≤ π N
  rw [← ENNReal.ofReal_toReal (measure_ne_top π N)]
  apply ENNReal.ofReal_le_ofReal
  change 1-ε-δ ≤ π.real N
  linarith only [hELower,hEUpper]

end
end AggarwalHuang
