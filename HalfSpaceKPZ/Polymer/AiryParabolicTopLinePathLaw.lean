module

public import HalfSpaceKPZ.Polymer.AiryTopLineMomentScaling

/-! # The parabolic Airy top line on continuous paths -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

private theorem measure_realProcess_eq_of_eval_Iic {μ ν : Measure (ℝ → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ {k : ℕ} (t b : Fin k → ℝ), Function.Injective t →
      μ.real ((fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic b) =
        ν.real ((fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic b)) :
    μ = ν := by
  let P (s : Finset ℝ) := μ.map s.restrict
  have (s : Finset ℝ) : IsFiniteMeasure (P s) := μ.isFiniteMeasure_map _
  have hu : IsProjectiveLimit μ P := fun _ ↦ rfl
  have hv : IsProjectiveLimit ν P := by
    intro s
    apply measure_realPi_eq_of_real_Iic
    intro b
    let t (i : Fin s.card) := (s.equivFin.symm i : ℝ)
    let d := b ∘ s.equivFin.symm
    have ht : Function.Injective t := Subtype.val_injective.comp s.equivFin.symm.injective
    have he : (fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic d = s.restrict ⁻¹' Iic b := by
      ext x
      change (∀ i, x (s.equivFin.symm i) ≤ b (s.equivFin.symm i)) ↔ ∀ j : s, x j ≤ b j
      constructor
      · intro hx j
        obtain ⟨i,rfl⟩ := s.equivFin.symm.surjective j
        exact hx i
      · exact fun hx i ↦ hx (s.equivFin.symm i)
    have heq := h t d ht
    rw [he] at heq
    have ms : Measurable (s.restrict : (ℝ → ℝ) → s → ℝ) := s.measurable_restrict
    change (ν.map s.restrict).real (Iic b) = (μ.map s.restrict).real (Iic b)
    simp only [Measure.real,Measure.map_apply ms (measurableSet_realPi_Iic b)]
    exact heq.symm
  exact hu.unique hv

/-- With the fourth moment bound, the parabolically shifted Airy top line has
a unique probability law on continuous paths with its exact cylinder law. -/
theorem existsUnique_parabolicAiryTopLinePathLaw_of_fourthMomentBound
    (h : AiryTopLineFourthMomentBound) :
    ∃! μ : Measure C(ℝ,ℝ), IsProbabilityMeasure μ ∧
      μ.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = parabolicAiryTopLineProcessLaw := by
  obtain ⟨ρ,⟨hρ,hR⟩,_⟩ := existsUnique_airyTopLinePathLaw_of_fourthMomentBound h
  let p : C(ℝ,ℝ) := ⟨fun s ↦ s^2,continuous_id.pow 2⟩
  let T (f : C(ℝ,ℝ)) := f-p
  have mT : Measurable T := measurable_id.sub_const p
  let e (f : C(ℝ,ℝ)) : ℝ → ℝ := f
  have me : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  let μ := ρ.map T
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 hρ
  have hMap : μ.map e = parabolicAiryTopLineProcessLaw := by
    let v (x : ℝ → ℝ) (s : ℝ) := x s-s^2
    have mv : Measurable v := Measurable.of_eval fun s ↦ (measurable_pi_apply s).sub_const _
    have hE : e ∘ T = v ∘ e := rfl
    rw [show μ = ρ.map T from rfl, Measure.map_map me mT,hE,← Measure.map_map mv me]
    change ρ.map e = airyTopLineProcessLaw at hR
    rw [hR]
    apply measure_realProcess_eq_of_eval_Iic
    intro k t b ht
    have mEval : Measurable (fun x : ℝ → ℝ ↦ x ∘ t) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [Measure.real,Measure.map_apply mv ((measurableSet_realPi_Iic b).preimage mEval),← Measure.real]
    have he : v ⁻¹' ((fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic b) =
        (fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic (fun i ↦ b i+(t i)^2) := by
      ext x
      change (∀ i, x (t i)-(t i)^2 ≤ b i) ↔ ∀ i, x (t i) ≤ b i+(t i)^2
      simp
    rw [he,airyTopLineProcessLaw_real_eval_Iic _ _ ht,
      parabolicAiryTopLineProcessLaw_real_eval_Iic _ _ ht]
  refine ⟨μ,⟨inferInstance,hMap⟩,fun ν hν ↦ ?_⟩
  have := hν.1
  apply measure_eq_of_map_finset_eval_eq ν μ
  intro s
  change ν.map (s.restrict ∘ e) = μ.map (s.restrict ∘ e)
  rw [← Measure.map_map s.measurable_restrict me,← Measure.map_map s.measurable_restrict me]
  exact congrArg (fun q : Measure (ℝ → ℝ) ↦ q.map s.restrict) (hν.2.trans hMap.symm)

/-- The continuous parabolic top line retains the exact GUE Tracy–Widom
law at the origin. -/
theorem parabolicAiryTopLinePathLaw_map_eval_zero {μ : Measure C(ℝ,ℝ)}
    (h : μ.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = parabolicAiryTopLineProcessLaw) :
    μ.map (fun f : C(ℝ,ℝ) ↦ f 0) = gueTracyWidomMeasure := by
  let e (f : C(ℝ,ℝ)) : ℝ → ℝ := f
  have me : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  change μ.map e = parabolicAiryTopLineProcessLaw at h
  change μ.map ((fun x : ℝ → ℝ ↦ x 0) ∘ e) = gueTracyWidomMeasure
  rw [← Measure.map_map (measurable_pi_apply 0) me,h,parabolicAiryTopLineProcessLaw_map_eval_zero]

end HalfSpaceKPZ.Polymer
