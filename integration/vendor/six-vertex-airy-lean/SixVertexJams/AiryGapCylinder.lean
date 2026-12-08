import AHPortCompat
import SixVertexJams.AiryFredholmGap
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# The law of all rational-window occupancies
-/

namespace SixVertexJams.Airy

open MeasureTheory Set LineEnsemble MeasurableSpace

noncomputable section

abbrev RationalWindow := ℚ × ℚ × ℚ

/-- Whether any labeled point lies between the two bounds at the given
rational time. -/
def windowOccupancy (L : Ensemble) (i : RationalWindow) : Bool :=
  @decide _ (Classical.propDecidable (∃ j : ℕ, (i.2.1 : ℝ) < L j i.1 ∧ L j i.1 < (i.2.2 : ℝ)))

theorem windowOccupancy_eq_true (L : Ensemble) (i : RationalWindow) :
    windowOccupancy L i = true ↔ ∃ j : ℕ, (i.2.1 : ℝ) < L j i.1 ∧ L j i.1 < (i.2.2 : ℝ) := by
  classical
  unfold windowOccupancy
  exact decide_eq_true_iff

theorem windowOccupancy_eq_false (L : Ensemble) (i : RationalWindow) :
    windowOccupancy L i = false ↔ ∀ j : ℕ, ¬ ((i.2.1 : ℝ) < L j i.1 ∧ L j i.1 < (i.2.2 : ℝ)) := by
  unfold windowOccupancy
  rw [decide_eq_false_iff_not, not_exists]

theorem measurable_windowOccupancy : Measurable windowOccupancy := by
  apply measurable_pi_lambda
  intro i
  have h : MeasurableSet {L : Ensemble | ∃ j : ℕ, (i.2.1 : ℝ) < L j i.1 ∧ L j i.1 < (i.2.2 : ℝ)} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_lt (measurable_const (a := (i.2.1 : ℝ))) (LineEnsemble.measurable_eval j i.1)).inter
        (measurableSet_lt (LineEnsemble.measurable_eval j i.1) (measurable_const (a := (i.2.2 : ℝ))))
  have he : (fun L => windowOccupancy L i) ⁻¹' {true} =
      {L : Ensemble | ∃ j : ℕ, (i.2.1 : ℝ) < L j i.1 ∧ L j i.1 < (i.2.2 : ℝ)} := by
    ext L
    exact windowOccupancy_eq_true L i
  exact measurable_to_bool (he.symm ▸ h)

private def zeroCylinder (I : Finset RationalWindow) : Set (RationalWindow → Bool) :=
  {b | ∀ i ∈ I, b i = false}

private theorem measurableSet_zeroCylinder (I : Finset RationalWindow) :
    MeasurableSet (zeroCylinder I) := by
  rw [show zeroCylinder I = {b : RationalWindow → Bool | ∀ i : I, b i.val = false} by
    ext b
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩]
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  change MeasurableSet ((fun b : RationalWindow → Bool => b i.val) ⁻¹' {false})
  exact (measurable_pi_apply i.val) (measurableSet_singleton false)

private theorem map_eq_of_zeroCylinder {μ ν : Measure (RationalWindow → Bool)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I, μ (zeroCylinder I) = ν (zeroCylinder I)) : μ = ν := by
  classical
  let S := Set.range zeroCylinder
  have hGen : (inferInstance : MeasurableSpace (RationalWindow → Bool)) = generateFrom S := by
    apply le_antisymm _ (generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply generateFrom_le
      rintro _ ⟨i, A, _, rfl⟩
      have hd : MeasurableSet[generateFrom S] (Function.eval i ⁻¹' {false}) :=
        measurableSet_generateFrom ⟨{i}, by ext b; simp [zeroCylinder, Function.eval]⟩
      have hA : A = ∅ ∨ A = {false} ∨ A = {false}ᶜ ∨ A = univ := by
        by_cases hF : false ∈ A <;> by_cases hT : true ∈ A
        all_goals solve
          | left; ext b; cases b <;> simp [hF, hT]
          | right; left; ext b; cases b <;> simp [hF, hT]
          | right; right; left; ext b; cases b <;> simp [hF, hT]
          | right; right; right; ext b; cases b <;> simp [hF, hT]
      rcases hA with rfl | rfl | rfl | rfl
      · rw [preimage_empty]
        exact @MeasurableSet.empty _ (generateFrom S)
      · exact hd
      · rw [preimage_compl]
        exact hd.compl
      · rw [preimage_univ]
        exact @MeasurableSet.univ _ (generateFrom S)
    · rintro _ ⟨I, rfl⟩
      exact measurableSet_zeroCylinder I
  apply Measure.ext_of_generateFrom_of_cover (T := {univ}) hGen (countable_singleton _)
  · rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    refine ⟨I ∪ J, ?_⟩
    ext b
    simp only [zeroCylinder, mem_setOf_eq, mem_inter_iff, Finset.mem_union]
    exact ⟨fun f => ⟨fun i hi => f i (Or.inl hi), fun i hi => f i (Or.inr hi)⟩,
      fun f i hi => hi.elim (f.1 i) (f.2 i)⟩
  · simp
  · simp
  · rintro _ rfl _ ⟨I, rfl⟩
    simpa only [inter_univ] using h I
  · rintro _ rfl
    simp

private theorem measure_noWindowHits_eq {μ ν : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (hν : IsStationaryAiryLaw ν) (I : Finset RationalWindow) :
    μ (windowOccupancy ⁻¹' zeroCylinder I) = ν (windowOccupancy ⁻¹' zeroCylinder I) := by
  classical
  let T : Finset ℝ := I.image fun i => (i.1 : ℝ)
  let A : Set (T × ℝ) := {z | ∃ i : I,
    z.1.val = (i.val.1 : ℝ) ∧ (i.val.2.1 : ℝ) < z.2 ∧ z.2 < (i.val.2.2 : ℝ)}
  let x₀ : ℝ := -(∑ i : I, |(i.val.2.1 : ℝ)|)
  have hA : MeasurableSet A := by
    unfold A
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_eq_fun (measurable_subtype_coe.comp measurable_fst)
        (measurable_const (a := (i.val.1 : ℝ)))).inter
        ((measurableSet_lt (measurable_const (a := (i.val.2.1 : ℝ))) measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_const (a := (i.val.2.2 : ℝ)))))
  have hx₀ (z : T × ℝ) (hz : z ∈ A) : x₀ ≤ z.2 := by
    obtain ⟨i, _, hi, _⟩ := hz
    have h : |(i.val.2.1 : ℝ)| ≤ ∑ j : I, |(j.val.2.1 : ℝ)| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (j.val.2.1 : ℝ)) (Finset.mem_univ i)
    exact (neg_le_neg h).trans ((neg_abs_le _).trans hi.le)
  have hE : windowOccupancy ⁻¹' zeroCylinder I = {L | regionCount T A L = 0} := by
    ext L
    change (∀ i ∈ I, windowOccupancy L i = false) ↔ regionCount T A L = 0
    rw [regionCount, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h z hz
      obtain ⟨i, hit, ha, hb⟩ := hz
      exact (windowOccupancy_eq_false L i.val).mp (h i.val i.property) z.2
        (by rw [← hit]; exact ⟨ha, hb⟩)
    · intro h i hi
      apply (windowOccupancy_eq_false L i).2
      intro j hj
      let t : T := ⟨(i.1 : ℝ), Finset.mem_image_of_mem _ hi⟩
      exact h (t, j) ⟨⟨i, hi⟩, rfl, hj⟩
  rw [hE]
  letI : IsProbabilityMeasure μ := hμ.1
  letI : IsProbabilityMeasure ν := hν.1
  have Hμ := airy_gapProbability_hasSum hμ T A hA x₀ hx₀
  have Hν := airy_gapProbability_hasSum hν T A hA x₀ hx₀
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  exact Hμ.unique Hν

/-- The gap probabilities determine the joint law of the entire countable
family of rational-window occupancy indicators. -/
theorem stationaryAiryLaw_map_windowOccupancy_eq {μ ν : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (hν : IsStationaryAiryLaw ν) :
    μ.map windowOccupancy = ν.map windowOccupancy := by
  letI : IsProbabilityMeasure μ := hμ.1
  letI : IsProbabilityMeasure ν := hν.1
  letI : IsProbabilityMeasure (μ.map windowOccupancy) :=
    Measure.isProbabilityMeasure_map measurable_windowOccupancy.aemeasurable
  letI : IsProbabilityMeasure (ν.map windowOccupancy) :=
    Measure.isProbabilityMeasure_map measurable_windowOccupancy.aemeasurable
  apply map_eq_of_zeroCylinder
  intro I
  rw [Measure.map_apply measurable_windowOccupancy (measurableSet_zeroCylinder I),
    Measure.map_apply measurable_windowOccupancy (measurableSet_zeroCylinder I)]
  exact measure_noWindowHits_eq hμ hν I

end

end SixVertexJams.Airy
