module

public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeCutoffs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Integrable one-cut and two-cut envelopes for the two half-windows -/

noncomputable section

public section

open Filter Function MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- A positive square-root gap weight cut off at the physical duration. -/
@[expose] def oyOverlapGapEnvelope (T u : ℝ) : ℝ :=
  (Ioo 0 T).indicator (fun d ↦ (√d)⁻¹) u

theorem oyOverlapGapEnvelope_nonneg (T u : ℝ) : 0 ≤ oyOverlapGapEnvelope T u := by
  unfold oyOverlapGapEnvelope
  exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sqrt_nonneg _)) u

theorem oyOverlapGapEnvelope_eq {T u : ℝ} (hu : 0 < u) (hu' : u < T) :
    oyOverlapGapEnvelope T u = (√u)⁻¹ := indicator_of_mem (show u ∈ Ioo 0 T from ⟨hu,hu'⟩) _

theorem integrable_oyOverlapGapEnvelope {T : ℝ} (hT : 0 < T) : Integrable (oyOverlapGapEnvelope T) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1/2:ℝ)) hT).mpr (by norm_num)
  unfold oyOverlapGapEnvelope
  refine (integrable_indicator_iff measurableSet_Ioo).mpr (h.congr_fun ?_ measurableSet_Ioo)
  intro u hu
  change u^(-(1/2:ℝ)) = (√u)⁻¹
  rw [Real.rpow_neg hu.1.le,Real.sqrt_eq_rpow]

/-- The one-cut envelope combines the forward and backward half-windows. -/
@[expose] def oyOverlapOneCutEnvelope (T c : ℝ) (u : ℝ) : ℝ :=
  c * (oyOverlapGapEnvelope T u+oyOverlapGapEnvelope T (T-u))

/-- The two-cut envelope combines the forward and backward half-windows. -/
@[expose] def oyOverlapTwoCutEnvelope (T c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c * (oyOverlapGapEnvelope T p.1*oyOverlapGapEnvelope T (p.2-p.1)+
    oyOverlapGapEnvelope T (T-p.2)*oyOverlapGapEnvelope T (p.2-p.1))

private theorem measurePreserving_oyOverlapReverseTime (T : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ T-u) volume volume := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) T).comp (Measure.measurePreserving_neg volume)

theorem integrable_oyOverlapOneCutEnvelope {T : ℝ} (hT : 0 < T) (c : ℝ) :
    Integrable (oyOverlapOneCutEnvelope T c) := by
  have h := integrable_oyOverlapGapEnvelope hT
  exact (h.add ((measurePreserving_oyOverlapReverseTime T).integrable_comp_of_integrable h)).const_mul c

private theorem integrable_oyOverlapForwardPair {T : ℝ} (hT : 0 < T) :
    Integrable (fun p : ℝ × ℝ ↦ oyOverlapGapEnvelope T p.1*oyOverlapGapEnvelope T (p.2-p.1)) := by
  let ν : Measure ℝ := volume
  have h := integrable_oyOverlapGapEnvelope hT
  have hMP : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1,p.2-p.1)) (ν.prod ν) (ν.prod ν) := by
    refine (MeasurePreserving.id ν).skew_product (g := fun x y : ℝ ↦ y-x)
      (measurable_snd.sub measurable_fst) (ae_of_all _ fun x ↦ ?_)
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right ν (-x)).map_eq
  exact hMP.integrable_comp_of_integrable (h.mul_prod h)

theorem integrable_oyOverlapTwoCutEnvelope {T : ℝ} (hT : 0 < T) (c : ℝ) :
    Integrable (oyOverlapTwoCutEnvelope T c) := by
  let ν : Measure ℝ := volume
  have h := integrable_oyOverlapForwardPair hT
  have hReflection : MeasurePreserving (fun p : ℝ × ℝ ↦ (T-p.2,T-p.1)) (ν.prod ν) (ν.prod ν) :=
    ((measurePreserving_oyOverlapReverseTime T).prod (measurePreserving_oyOverlapReverseTime T)).comp
      Measure.measurePreserving_swap
  have hBack := hReflection.integrable_comp_of_integrable h
  simp only [Function.comp_def,show ∀ s t : ℝ, T-s-(T-t) = t-s from fun _ _ ↦ by ring] at hBack
  exact (h.add hBack).const_mul c

theorem oyOverlapOneCutEnvelope_backward {T c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hu' : u < T) :
    c*(√(T-u))⁻¹ ≤ oyOverlapOneCutEnvelope T c u := by
  rw [oyOverlapOneCutEnvelope,oyOverlapGapEnvelope_eq (sub_pos.mpr hu') (by linarith : T-u < T)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (oyOverlapGapEnvelope_nonneg _ _)) hc

/-- A common cutoff for the explicit one- and two-cut Poisson overlap bounds. -/
theorem exists_small_oyOverlapEnvelopeCutoff {T : ℝ} (hT : 0 < T) (c₁ c₂ : ℝ)
    {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
      (∫ u in oyBadOverlapSingles T δ, oyOverlapOneCutEnvelope T c₁ u) < η ∧
      (∫ p in oyBadOverlapPairs T δ, oyOverlapTwoCutEnvelope T c₂ p) < η :=
  exists_small_oyBadOverlapCutoff T (integrable_oyOverlapOneCutEnvelope hT c₁)
    (integrable_oyOverlapTwoCutEnvelope hT c₂) hη

end HalfSpaceKPZ.Polymer
