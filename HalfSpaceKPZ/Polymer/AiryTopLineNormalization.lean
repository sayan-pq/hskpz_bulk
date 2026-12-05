module

public import HalfSpaceKPZ.Polymer.AiryTopLineProcess

/-! # Stationary and parabolic normalizations of the Airy top line -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- At every fixed time, the Airy top line has the GUE Tracy–Widom CDF. -/
theorem airyTopLineProcessLaw_real_single_le (s u : ℝ) :
    airyTopLineProcessLaw.real {x | x s ≤ u} = cdf gueTracyWidomMeasure u := by
  have h := airyTopLineProcessLaw_real_eval_Iic (fun _ : Fin 1 ↦ s) (fun _ ↦ u)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [extendedAiryGapFunction_one_eq_cdf] at h
  have he : (fun x : ℝ → ℝ ↦ x ∘ (fun _ : Fin 1 ↦ s)) ⁻¹' Iic (fun _ ↦ u) =
      {x | x s ≤ u} := by
    ext x
    simp [Pi.le_def]
  rwa [he] at h

/-- Each Airy top-line evaluation has the GUE Tracy–Widom measure. -/
theorem airyTopLineProcessLaw_map_eval_single (s : ℝ) :
    airyTopLineProcessLaw.map (fun x ↦ x s) = gueTracyWidomMeasure := by
  let f (x : ℝ → ℝ) := x s
  have mf : Measurable f := measurable_pi_apply s
  have : IsProbabilityMeasure (airyTopLineProcessLaw.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf (airyTopLineProcessLaw.map f) gueTracyWidomMeasure
  apply StieltjesFunction.ext
  intro u
  rw [cdf_eq_real,Measure.real,Measure.map_apply mf measurableSet_Iic,← Measure.real]
  exact airyTopLineProcessLaw_real_single_le s u

/-- The exact two-point lower-orthant probability of the Airy top line. -/
theorem airyTopLineProcessLaw_real_pair_le {s t : ℝ} (hst : s ≠ t) (u v : ℝ) :
    airyTopLineProcessLaw.real {x | x s ≤ u ∧ x t ≤ v} =
      extendedAiryGapFunction ![s,t] ![u,v] := by
  have h : Function.Injective (![s,t] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have he : (fun x : ℝ → ℝ ↦ x ∘ (![s,t] : Fin 2 → ℝ)) ⁻¹' Iic ![u,v] =
      {x | x s ≤ u ∧ x t ≤ v} := by
    ext x
    simp [Pi.le_def,Fin.forall_fin_two]
  rw [← he]
  exact airyTopLineProcessLaw_real_eval_Iic _ _ h

/-- The extended Airy gap function is invariant under common time translation. -/
theorem extendedAiryGapFunction_shift_times {k : ℕ} (t b : Fin k → ℝ) (a : ℝ) :
    extendedAiryGapFunction (fun i ↦ t i+a) b = extendedAiryGapFunction t b := by
  have h (p q : Fin k × ℝ) :
      extendedAiryKernel (t p.1+a) p.2 (t q.1+a) q.2 =
        extendedAiryKernel (t p.1) p.2 (t q.1) q.2 := by
    simp only [extendedAiryKernel,add_le_add_iff_right,add_sub_add_right_eq_sub]
  simp only [extendedAiryGapFunction,h]

/-- The finite-dimensional Airy top-line distributions are stationary. -/
theorem airyTopLineFiniteLaw_shift_times {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (a : ℝ) :
    airyTopLineFiniteLaw (fun i ↦ t i+a) (fun _ _ h ↦ ht (add_right_cancel h)) =
      airyTopLineFiniteLaw t ht := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_realPi_eq_of_real_Iic
  intro b
  calc
    _ = extendedAiryGapFunction (fun i ↦ t i+a) b := airyTopLineFiniteLaw_real_Iic _ b _
    _ = extendedAiryGapFunction t b := extendedAiryGapFunction_shift_times t b a
    _ = _ := (airyTopLineFiniteLaw_real_Iic t b ht).symm

/-- Subtracting the parabola gives the target parabolic top-line normalization. -/
@[expose] def parabolicAiryTopLineProcessLaw : Measure (ℝ → ℝ) :=
  airyTopLineProcessLaw.map (fun x s ↦ x s-s^2)

private theorem measurable_parabolicTopLineEvaluation :
    Measurable (fun (x : ℝ → ℝ) s ↦ x s-s^2) :=
  Measurable.of_eval fun s ↦ (measurable_pi_apply s).sub_const _

instance : IsProbabilityMeasure parabolicAiryTopLineProcessLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_parabolicTopLineEvaluation.aemeasurable).mpr inferInstance

/-- The parabolic top-line cylinder CDF uses thresholds raised by the parabola. -/
theorem parabolicAiryTopLineProcessLaw_real_eval_Iic {k : ℕ} (t b : Fin k → ℝ)
    (ht : Function.Injective t) :
    parabolicAiryTopLineProcessLaw.real ((fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic b) =
      extendedAiryGapFunction t (fun i ↦ b i+(t i)^2) := by
  let f (x : ℝ → ℝ) (s : ℝ) := x s-s^2
  have mf : Measurable f := Measurable.of_eval fun _ ↦ (measurable_pi_apply _).sub_const _
  have mt : Measurable (fun x : ℝ → ℝ ↦ x ∘ t) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have he : f ⁻¹' ((fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic b) =
      (fun x : ℝ → ℝ ↦ x ∘ t) ⁻¹' Iic (fun i ↦ b i+(t i)^2) := by
    ext x
    change (∀ i, x (t i)-(t i)^2 ≤ b i) ↔ ∀ i, x (t i) ≤ b i+(t i)^2
    simp
  unfold parabolicAiryTopLineProcessLaw
  rw [Measure.real,Measure.map_apply mf ((measurableSet_realPi_Iic b).preimage mt),
    he,← Measure.real]
  exact airyTopLineProcessLaw_real_eval_Iic _ _ ht

/-- At the origin the parabolic normalization leaves the first-line marginal unchanged. -/
theorem parabolicAiryTopLineProcessLaw_map_eval_zero :
    parabolicAiryTopLineProcessLaw.map (fun x ↦ x 0) = gueTracyWidomMeasure := by
  rw [parabolicAiryTopLineProcessLaw, Measure.map_map (measurable_pi_apply 0)
    measurable_parabolicTopLineEvaluation]
  simpa only [Function.comp_def,zero_pow (Nat.succ_ne_zero 1),sub_zero] using
    airyTopLineProcessLaw_map_eval_single 0

end HalfSpaceKPZ.Polymer
