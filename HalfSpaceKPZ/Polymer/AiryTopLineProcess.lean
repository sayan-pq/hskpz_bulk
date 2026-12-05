module

public import HalfSpaceKPZ.Polymer.AiryTopLineFiniteLaws
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! # The projective Airy top-line process -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def finsetAiryTimes (s : Finset ℝ) : Fin s.card → ℝ :=
  fun i ↦ (s.equivFin.symm i : ℝ)

private theorem finsetAiryTimes_injective (s : Finset ℝ) :
    Function.Injective (finsetAiryTimes s) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

private theorem airyTopLineFiniteLaw_congr {k : ℕ} {s t : Fin k → ℝ}
    {hs : Function.Injective s} {ht : Function.Injective t} (h : s = t) :
    airyTopLineFiniteLaw s hs = airyTopLineFiniteLaw t ht := by
  subst t
  rfl

/-- The Airy top-line law indexed by a finite set of observation times. -/
def airyTopLineFinsetLaw (s : Finset ℝ) : ProbabilityMeasure (s → ℝ) :=
  (airyTopLineFiniteLaw (finsetAiryTimes s) (finsetAiryTimes_injective s)).map
    (fun x i ↦ x (s.equivFin i))

/-- The Airy top-line laws on finite time sets are projective. -/
theorem isProjectiveMeasureFamily_airyTopLineFinsetLaw :
    IsProjectiveMeasureFamily (α := fun _ : ℝ ↦ ℝ)
      (fun s ↦ (airyTopLineFinsetLaw s : Measure (s → ℝ))) := by
  intro I J hJI
  let f : J ↪ I := ⟨fun i ↦ ⟨i.val,hJI i.property⟩, fun i j h ↦ Subtype.ext (congrArg (fun q : I ↦ q.val) h)⟩
  let e : Fin J.card ↪ Fin I.card := (J.equivFin.symm.toEmbedding.trans f).trans I.equivFin.toEmbedding
  have he : finsetAiryTimes I ∘ e = finsetAiryTimes J := by
    funext i
    change (I.equivFin.symm (I.equivFin (f (J.equivFin.symm i))) : ℝ) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h : ((airyTopLineFiniteLaw (finsetAiryTimes I) (finsetAiryTimes_injective I)).map
      (fun x ↦ x ∘ e)) = airyTopLineFiniteLaw (finsetAiryTimes J) (finsetAiryTimes_injective J) :=
    (airyTopLineFiniteLaw_map_embed (finsetAiryTimes I) (finsetAiryTimes_injective I) e).trans
      (airyTopLineFiniteLaw_congr he)
  have mR : Measurable (Finset.restrict₂ (π := fun _ : ℝ ↦ ℝ) hJI) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  simp only [ProbabilityMeasure.toMeasure_map,airyTopLineFinsetLaw]
  rw [Measure.map_map mR (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  have h' := congrArg (fun p : ProbabilityMeasure (Fin J.card → ℝ) ↦
    (p : Measure (Fin J.card → ℝ))) h
  have mE : Measurable (fun x : Fin I.card → ℝ ↦ x ∘ e) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [← h',ProbabilityMeasure.toMeasure_map,Measure.map_map
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _) mE]
  congr 1
  funext x i
  change x (I.equivFin (f (J.equivFin.symm (J.equivFin i)))) = x (I.equivFin (f i))
  rw [Equiv.symm_apply_apply]

/-- The joint law of the Airy top line as a process indexed by all real times. -/
def airyTopLineProcessLaw : Measure (ℝ → ℝ) :=
  projectiveLimit (α := fun _ : ℝ ↦ ℝ)
    (fun s ↦ (airyTopLineFinsetLaw s : Measure (s → ℝ))) isProjectiveMeasureFamily_airyTopLineFinsetLaw

instance : IsProbabilityMeasure airyTopLineProcessLaw := by
  unfold airyTopLineProcessLaw
  infer_instance

/-- The coordinate process has the Airy top-line finite-dimensional laws. -/
theorem airyTopLineProcessLaw_map_finset (s : Finset ℝ) :
    airyTopLineProcessLaw.map s.restrict = (airyTopLineFinsetLaw s : Measure (s → ℝ)) :=
  isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_airyTopLineFinsetLaw s

/-- Evaluating the Airy process at distinct times gives the finite-dimensional
law with the extended Airy Fredholm CDF. -/
theorem airyTopLineProcessLaw_map_eval {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) :
    airyTopLineProcessLaw.map (fun x : ℝ → ℝ ↦ x ∘ t) =
      (airyTopLineFiniteLaw t ht : Measure (Fin k → ℝ)) := by
  classical
  let s := Finset.univ.image t
  let f (i : Fin k) : s := ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  let e : Fin k ↪ Fin s.card := ⟨fun i ↦ s.equivFin (f i), fun _ _ h ↦
    ht (congrArg Subtype.val (s.equivFin.injective h))⟩
  have he : finsetAiryTimes s ∘ e = t := by
    funext i
    change (s.equivFin.symm (s.equivFin (f i)) : ℝ) = t i
    rw [Equiv.symm_apply_apply]
  let g (x : s → ℝ) : Fin k → ℝ := x ∘ f
  have mg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hE : (fun x : ℝ → ℝ ↦ x ∘ t) = g ∘ s.restrict := rfl
  rw [hE,← Measure.map_map mg s.measurable_restrict,airyTopLineProcessLaw_map_finset]
  simp only [airyTopLineFinsetLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mg (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  have h : ((airyTopLineFiniteLaw (finsetAiryTimes s) (finsetAiryTimes_injective s)).map
      (fun x ↦ x ∘ e)) = airyTopLineFiniteLaw t ht :=
    (airyTopLineFiniteLaw_map_embed (finsetAiryTimes s) (finsetAiryTimes_injective s) e).trans
      (airyTopLineFiniteLaw_congr he)
  exact congrArg (fun p : ProbabilityMeasure (Fin k → ℝ) ↦
    (p : Measure (Fin k → ℝ))) h

/-- The exact Fredholm formula for an Airy top-line cylinder CDF. -/
theorem airyTopLineProcessLaw_real_eval_Iic {k : ℕ} (t b : Fin k → ℝ) (ht : Function.Injective t) :
    airyTopLineProcessLaw.real ((fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic b) =
      extendedAiryGapFunction t b := by
  have m : Measurable (fun x : ℝ → ℝ ↦ x ∘ t) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [Measure.real,← Measure.map_apply m (measurableSet_realPi_Iic b),
    airyTopLineProcessLaw_map_eval t ht,← Measure.real,airyTopLineFiniteLaw_real_Iic]

end HalfSpaceKPZ.Polymer
