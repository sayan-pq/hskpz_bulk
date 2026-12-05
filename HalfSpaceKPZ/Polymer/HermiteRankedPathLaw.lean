module

public import HalfSpaceKPZ.Polymer.AiryRankedContinuity
public import HalfSpaceKPZ.Polymer.HermiteRankedProcessMoment

import HalfSpaceKPZ.Probability.LpIncrementTails

/-! # Continuous realizations of the exact finite Hermite edge laws -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_rankedContinuousModification (μ : Measure (ℕ × ℝ → ℝ))
    (hM : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (i,s)-x (i,t))^4) μ ∧
        (∫ x : ℕ × ℝ → ℝ, (x (i,s)-x (i,t))^4 ∂μ) ≤ C*dist s t^2) :
    ∃ Q : (ℕ × ℝ → ℝ) → ℕ → C(ℝ,ℝ), Measurable Q ∧ ∀ i s,
      (fun x ↦ Q x i s) =ᵐ[μ] (fun x ↦ x (i,s)) := by
  let R (i : ℕ) (x : ℕ × ℝ → ℝ) (s : ℝ) := x (i,s)
  let ν (i : ℕ) := μ.map (R i)
  have mR (i : ℕ) : Measurable (R i) := Measurable.of_eval fun t ↦ measurable_pi_apply (i,t)
  have hBound (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      Integrable (fun x : ℝ → ℝ ↦ (x s-x t)^4) (ν i) ∧
        (∫ x, (x s-x t)^4 ∂ν i) ≤ C * dist s t ^ 2 := by
    obtain ⟨C,hC,h⟩ := hM i
    refine ⟨C,hC,fun s t ↦ ?_⟩
    have mf : Measurable (fun x : ℝ → ℝ ↦ (x s-x t)^4) :=
      ((measurable_pi_apply s).sub (measurable_pi_apply t)).pow_const _
    refine ⟨(integrable_map_measure mf.aestronglyMeasurable (mR i).aemeasurable).2 (h s t).1,?_⟩
    rw [show ν i = μ.map (R i) from rfl,
      integral_map (mR i).aemeasurable mf.aestronglyMeasurable]
    exact (h s t).2
  have hC (i : ℕ) : ∃ U : (ℝ → ℝ) → C(ℝ,ℝ), Measurable U ∧
      ∀ s, (fun x ↦ U x s) =ᵐ[ν i] (fun x ↦ x s) := by
    obtain ⟨C,hC,h⟩ := hBound i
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
  choose U mU hU using hC
  let Q (x : ℕ × ℝ → ℝ) (i : ℕ) := U i (R i x)
  refine ⟨Q,Measurable.of_eval (fun i ↦ (mU i).comp (mR i)),fun i s ↦ ?_⟩
  exact ae_of_ae_map (mR i).aemeasurable (hU i s)

/-- A probability law on rank-time evaluations with fourth moment bounds
has a continuous realization with precisely those cylinder laws. -/
theorem exists_rankedContinuousPathLaw_of_fourthMoment
    (μ : Measure (ℕ × ℝ → ℝ)) [IsProbabilityMeasure μ]
    (hM : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (i,s)-x (i,t))^4) μ ∧
        (∫ x : ℕ × ℝ → ℝ, (x (i,s)-x (i,t))^4 ∂μ) ≤ C*dist s t^2) :
    ∃ ν : Measure (ℕ → C(ℝ,ℝ)), IsProbabilityMeasure ν ∧ ν.map airyRankedPathEvaluation = μ := by
  obtain ⟨Q,mQ,hQ⟩ := exists_rankedContinuousModification μ hM
  let ν := μ.map Q
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mQ.aemeasurable).2 inferInstance
  have hProj : IsProjectiveLimit (ν.map airyRankedPathEvaluation) (fun S ↦ μ.map S.restrict) := by
    intro S
    dsimp only [ν]
    rw [Measure.map_map S.measurable_restrict measurable_airyRankedPathEvaluation,
      Measure.map_map (S.measurable_restrict.comp measurable_airyRankedPathEvaluation) mQ]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr (fun p : S ↦ hQ p.val.1 p.val.2)] with x hx
    funext p
    exact hx p
  exact ⟨ν,hν,hProj.unique (fun _ ↦ rfl)⟩

private theorem exists_hermiteRankedContinuousPathLaw (n : ℕ) :
    ∃ ν : Measure (ℕ → C(ℝ,ℝ)), IsProbabilityMeasure ν ∧
      ν.map airyRankedPathEvaluation = hermiteRankedProcessLaw n :=
  exists_rankedContinuousPathLaw_of_fourthMoment (hermiteRankedProcessLaw n) <| fun i ↦
    ⟨2056*ouLocalMomentConstant,mul_nonneg (by norm_num) ouLocalMomentConstant_nonneg,
      hermiteRankedProcess_fourthMoment n i⟩

/-- The exact Hermite edge cylinders realized as continuous stationary paths
at rank `n+1`, with absent lines equal to zero. -/
def hermiteRankedContinuousPathLaw (n : ℕ) : Measure (ℕ → C(ℝ,ℝ)) :=
  (exists_hermiteRankedContinuousPathLaw n).choose

instance (n : ℕ) : IsProbabilityMeasure (hermiteRankedContinuousPathLaw n) :=
  (exists_hermiteRankedContinuousPathLaw n).choose_spec.1

theorem hermiteRankedContinuousPathLaw_map_eval (n : ℕ) :
    (hermiteRankedContinuousPathLaw n).map airyRankedPathEvaluation = hermiteRankedProcessLaw n :=
  (exists_hermiteRankedContinuousPathLaw n).choose_spec.2

/-- The continuous finite Hermite edge laws inherit the rank-independent
bound on eighth moments. -/
theorem hermiteRankedContinuousPathLaw_eighthMoment (n rank : ℕ) (s t : ℝ) :
    Integrable (fun f : ℕ → C(ℝ,ℝ) ↦ (f rank s-f rank t)^8) (hermiteRankedContinuousPathLaw n) ∧
    (∫ f : ℕ → C(ℝ,ℝ), (f rank s-f rank t)^8 ∂hermiteRankedContinuousPathLaw n) ≤
      (549755814016*ouLocalAbsMomentConstant 4)*dist s t^4 := by
  let F (x : ℕ × ℝ → ℝ) := (x (rank,s)-x (rank,t))^8
  have mF : Measurable F := ((measurable_pi_apply (rank,s)).sub
    (measurable_pi_apply (rank,t))).pow_const 8
  obtain ⟨hI,hB⟩ := hermiteRankedProcess_eighthMoment n rank s t
  rw [← hermiteRankedContinuousPathLaw_map_eval n] at hI hB
  refine ⟨(integrable_map_measure mF.aestronglyMeasurable
    measurable_airyRankedPathEvaluation.aemeasurable).mp hI,?_⟩
  rw [integral_map measurable_airyRankedPathEvaluation.aemeasurable mF.aestronglyMeasurable] at hB
  exact hB

end HalfSpaceKPZ.Polymer
