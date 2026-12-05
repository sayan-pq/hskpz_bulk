module

public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Polymer.AiryTopLineNormalization
import HalfSpaceKPZ.Probability.ConvolutionNoInvariantShift

/-! # The origin Tracy–Widom law fixes the common vertical shift -/

noncomputable section
public section

open MeasureTheory
open scoped MeasureTheory

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

private def origin (f : Paths) : ℝ := f 0 0

private theorem measurable_origin : Measurable origin :=
  (ContinuousMap.measurable_eval 0).comp (measurable_pi_apply 0)

/-- The top line of the canonical parabolic ensemble has exactly the
GUE Tracy–Widom law at the origin. -/
theorem parabolicAiryRankedPathLaw_map_origin :
    parabolicAiryRankedPathLaw.map (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 0) = gueTracyWidomMeasure := by
  have mTop : Measurable stationaryTopLineOfParabolicEnsemble := Measurable.of_eval fun x ↦
    ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply (0:ℕ))).add_const _
  have h := congrArg (fun μ : Measure (ℝ → ℝ) ↦ μ.map (fun z ↦ z 0))
    parabolicAiryRankedPathLaw_map_stationaryTopLine
  rw [Measure.map_map (measurable_pi_apply 0) mTop] at h
  have hO : (fun z : ℝ → ℝ ↦ z 0) ∘ stationaryTopLineOfParabolicEnsemble = origin := by
    funext f
    change f 0 0+0^2 = f 0 0
    norm_num
  rw [hO] at h
  exact h.trans (airyTopLineProcessLaw_map_eval_single 0)

/-- Shift every line by the same vertical constant. -/
def airyRankedVerticalShift (p : (ℕ → C(ℝ,ℝ)) × ℝ) (i : ℕ) : C(ℝ,ℝ) :=
  p.1 i+ContinuousMap.const ℝ p.2

private theorem measurable_airyRankedVerticalShift : Measurable airyRankedVerticalShift := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have h : Measurable (fun f : Paths ↦ f i x) :=
    (ContinuousMap.measurable_eval x).comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ C(ℝ,ℝ)) i)
  exact (h.comp measurable_fst).add measurable_snd

/-- Any independent vertical-shift mixture of the canonical Airy law
whose origin retains the exact Tracy–Widom law is the canonical law. -/
theorem eq_parabolicAiryRankedPathLaw_of_shiftMixture_of_origin
    (μ : Measure (ℕ → C(ℝ,ℝ))) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hMix : μ = (parabolicAiryRankedPathLaw.prod ν).map airyRankedVerticalShift)
    (hOrigin : μ.map (fun f ↦ f 0 0) = gueTracyWidomMeasure) :
    μ = parabolicAiryRankedPathLaw := by
  let Q := parabolicAiryRankedPathLaw
  have hQ : Q.map origin = gueTracyWidomMeasure := parabolicAiryRankedPathLaw_map_origin
  let _ : IsProbabilityMeasure (Q.map origin) :=
    (Measure.isProbabilityMeasure_map_iff measurable_origin.aemeasurable).2 inferInstance
  let V (p : ℝ × ℝ) := p.1+p.2
  have mV : Measurable V := by fun_prop
  have hEval : origin ∘ airyRankedVerticalShift = V ∘ Prod.map origin id := rfl
  have hConv : (Q.map origin) ∗ ν = Q.map origin := by
    calc
      _ = ((Q.map origin).prod (ν.map id)).map V := by rw [Measure.map_id]; rfl
      _ = (Q.prod ν).map (V ∘ Prod.map origin id) := by
        rw [Measure.map_prod_map _ _ measurable_origin measurable_id,
          Measure.map_map mV (measurable_origin.prodMap measurable_id)]
      _ = μ.map origin := by rw [← hEval,← Measure.map_map measurable_origin measurable_airyRankedVerticalShift,hMix]
      _ = Q.map origin := hOrigin.trans hQ.symm
  have mPair : Measurable (fun p : Paths ↦ (p,(0:ℝ))) :=
    measurable_id.prodMk measurable_const
  rw [hMix,eq_dirac_zero_of_convolution_fix _ _ hConv,Measure.prod_dirac,
    Measure.map_map measurable_airyRankedVerticalShift mPair]
  have hShift : airyRankedVerticalShift ∘ (fun p : Paths ↦ (p,(0:ℝ))) = id := by
    funext p i
    ext x
    change p i x+0 = p i x
    exact add_zero _
  rw [hShift,Measure.map_id]

end HalfSpaceKPZ.Polymer
