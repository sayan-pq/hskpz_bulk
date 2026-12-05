module

public import HalfSpaceKPZ.Polymer.AiryTopLineNormalization
public import HalfSpaceKPZ.Probability.BrownianContinuous
public import HalfSpaceKPZ.Probability.PathLaws

import HalfSpaceKPZ.Probability.LocalHolderVersions
import HalfSpaceKPZ.Probability.LpIncrementTails

/-! # Realization of the Airy top line on continuous paths from fourth moments -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A quartic increment tail yields a measurable continuous modification on the real line. -/
theorem exists_continuousPath_of_quartic_increment_tail
    {μ : Measure (ℝ → ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (s t r : ℝ), 0 < r →
      μ {x | r ≤ |x s-x t|} ≤ ENNReal.ofReal (dist s t ^ 2 * C / r ^ 4)) :
    ∃ Q : (ℝ → ℝ) → C(ℝ,ℝ), Measurable Q ∧ ∀ s, (fun x ↦ Q x s) =ᵐ[μ] (fun x ↦ x s) := by
  let Bpos (s : ℝ≥0) (x : ℝ → ℝ) := x s
  let Bneg (s : ℝ≥0) (x : ℝ → ℝ) := x (-s.val)
  obtain ⟨U,hU,hUc⟩ := exists_continuous_modification_of_quartic_increment_tail (B := Bpos)
    hC (fun s t r hr ↦ h s t r hr)
  have hNeg (s t : ℝ≥0) (r : ℝ) (hr : 0 < r) :
      μ {x | r ≤ |Bneg s x-Bneg t x|} ≤ ENNReal.ofReal (dist (s : ℝ) t ^ 2 * C / r ^ 4) := by
    rw [← dist_neg_neg (s : ℝ) (t : ℝ)]
    exact h (-(s : ℝ)) (-(t : ℝ)) r hr
  obtain ⟨V,hV,hVc⟩ := exists_continuous_modification_of_quartic_increment_tail hC hNeg
  let Y (s : ℝ) (x : ℝ → ℝ) :=
    if s < 0 then V (-s).toNNReal x else U s.toNNReal x
  have hY (s : ℝ) : (fun x : ℝ → ℝ ↦ x s) =ᵐ[μ] Y s := by
    by_cases hs : s < 0
    · rw [show Y s = V (-s).toNNReal from funext fun _ ↦ ite_eq_left hs]
      have h := hV (-s).toNNReal
      have he : Bneg (-s).toNNReal = fun x ↦ x s := by
        funext x
        change x (-(↑((-s).toNNReal) : ℝ)) = x s
        rw [Real.coe_toNNReal _ (neg_nonneg.mpr hs.le),neg_neg]
      rwa [he] at h
    · have he : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ (le_of_not_gt hs)
      simpa only [Bpos, Y, ite_eq_right hs, he] using hU s.toNNReal
  have hYc : ∀ᵐ x ∂μ, Continuous (fun s ↦ Y s x) := by
    filter_upwards [hUc,hVc,hU 0,hV 0] with x huc hvc hu hv
    apply Continuous.if _ (hvc.comp (continuous_real_toNNReal.comp continuous_neg))
      (huc.comp continuous_real_toNNReal)
    intro s hs
    have h0 : s = 0 := by
      change s ∈ frontier (Iio (0:ℝ)) at hs
      simpa [frontier_Iio] using hs
    subst s
    have hu' : x 0 = U 0 x := by simpa [Bpos] using hu
    have hv' : x 0 = V 0 x := by simpa [Bneg] using hv
    change V (Real.toNNReal (-(0:ℝ))) x = U (Real.toNNReal 0) x
    simpa only [neg_zero,Real.toNNReal_zero] using hv'.symm.trans hu'
  obtain ⟨W,mW,cW,hWY⟩ := exists_measurable_continuous_version Y
    (fun s ↦ (measurable_pi_apply s).aemeasurable.congr (hY s)) hYc
  let Q (x : ℝ → ℝ) : C(ℝ,ℝ) := ⟨fun s ↦ W s x,cW x⟩
  have mQ : Measurable Q := ContinuousMap.measurable_iff_eval.mpr
    (fun s ↦ mW.comp (measurable_prodMk_left (x := s)))
  exact ⟨Q,mQ,fun s ↦ ((hY s).trans (hWY.mono fun x hx ↦ hx s)).symm⟩

/-- A fourth moment bound of order two in the time separation suffices for
the canonical Airy top line to have a continuous modification. -/
@[expose] def AiryTopLineFourthMomentBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
    Integrable (fun x : ℝ → ℝ ↦ (x s-x t)^4) airyTopLineProcessLaw ∧
    (∫ x : ℝ → ℝ, (x s-x t)^4 ∂airyTopLineProcessLaw) ≤ C * dist s t ^ 2

/-- The Airy process has a measurable continuous-path version with its
canonical cylinder law whenever its fourth moment bound holds. -/
theorem exists_airyTopLineContinuousPath_of_fourthMomentBound
    (hmom : AiryTopLineFourthMomentBound) :
    ∃ Q : (ℝ → ℝ) → C(ℝ,ℝ), Measurable Q ∧
      ∀ s, (fun x ↦ Q x s) =ᵐ[airyTopLineProcessLaw] (fun x ↦ x s) := by
  obtain ⟨C,hC,h⟩ := hmom
  apply exists_continuousPath_of_quartic_increment_tail (C := 16*C) (by positivity)
  intro s t r hr
  have hhalf : 0 < r/2 := by positivity
  have hm := measure_lt_dist_le_of_integrable_evenPow 2 (h s t).1 hhalf
  have hS : {x : ℝ → ℝ | r ≤ |x s-x t|} ⊆ {x | r/2 < dist (x s) (x t)} := by
    intro x hx
    change r/2 < dist (x s) (x t)
    rw [Real.dist_eq]
    exact (show r/2 < r by linarith).trans_le hx
  refine (measure_mono hS).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  norm_num only at *
  calc
    _ ≤ C * dist s t ^ 2 / (r/2)^4 :=
      div_le_div_of_nonneg_right (h s t).2 (by positivity)
    _ = _ := by ring

private theorem measure_eq_of_continuousPath_pushforward_eq
    {μ ν : Measure C(ℝ,ℝ)} [IsFiniteMeasure μ]
    (h : μ.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = ν.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ))) :
    μ = ν := by
  apply measure_eq_of_map_finset_eval_eq μ ν
  intro s
  let e (f : C(ℝ,ℝ)) : ℝ → ℝ := f
  have me : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  change μ.map (s.restrict ∘ e) = ν.map (s.restrict ∘ e)
  change μ.map e = ν.map e at h
  rw [← Measure.map_map s.measurable_restrict me,← Measure.map_map s.measurable_restrict me,h]

/-- With the fourth moment bound, the Airy top line has a unique probability
law on continuous paths with its exact cylinder law. -/
theorem existsUnique_airyTopLinePathLaw_of_fourthMomentBound
    (h : AiryTopLineFourthMomentBound) :
    ∃! μ : Measure C(ℝ,ℝ), IsProbabilityMeasure μ ∧
      μ.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = airyTopLineProcessLaw := by
  obtain ⟨Q,mQ,hQ⟩ := exists_airyTopLineContinuousPath_of_fourthMomentBound h
  let ν := airyTopLineProcessLaw.map Q
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mQ.aemeasurable).2 inferInstance
  let e (f : C(ℝ,ℝ)) : ℝ → ℝ := f
  have me : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  have hMap : ν.map e = airyTopLineProcessLaw := by
    have hProj : IsProjectiveLimit (ν.map e)
        (fun s ↦ (airyTopLineFinsetLaw s : Measure (s → ℝ))) := by
      intro s
      dsimp only [ν]
      rw [Measure.map_map s.measurable_restrict me,Measure.map_map (s.measurable_restrict.comp me) mQ,
        ← airyTopLineProcessLaw_map_finset s]
      apply Measure.map_congr
      filter_upwards [ae_all_iff.mpr (fun i : s ↦ hQ (i : ℝ))] with x hx
      funext i
      exact hx i
    exact hProj.unique airyTopLineProcessLaw_map_finset
  refine ⟨ν,⟨inferInstance,hMap⟩,fun μ hμ ↦ ?_⟩
  have := hμ.1
  apply measure_eq_of_continuousPath_pushforward_eq
  exact hμ.2.trans hMap.symm

end HalfSpaceKPZ.Polymer
