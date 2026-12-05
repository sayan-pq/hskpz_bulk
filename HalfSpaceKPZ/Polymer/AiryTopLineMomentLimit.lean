module

public import HalfSpaceKPZ.Polymer.AiryTopLineContinuity

import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Fourth moments pass from finite Hermite maxima to the Airy top line -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A nonnegative continuous observable retains a uniform integral bound
under weak convergence of probability measures. -/
theorem integral_nonneg_le_of_probabilityWeakLimit
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {μn : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμ : Tendsto μn atTop (𝓝 μ)) {f : E → ℝ} (hf : Continuous f) (hn : 0 ≤ f)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop, Integrable f (μn n : Measure E) ∧ ∫ x, f x ∂(μn n : Measure E) ≤ B) :
    Integrable f (μ : Measure E) ∧ ∫ x, f x ∂(μ : Measure E) ≤ B := by
  have hLL := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf hn (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  have hUpper : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (f x) ∂(μn n : Measure E)) ≤ ENNReal.ofReal B := by
    filter_upwards [h] with n hn'
    rw [← ofReal_integral_eq_lintegral_ofReal hn'.1 (ae_of_all _ hn)]
    exact ENNReal.ofReal_le_ofReal hn'.2
  have hL : (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure E)) ≤ ENNReal.ofReal B :=
    hLL.trans ((liminf_le_liminf hUpper).trans_eq (liminf_const _))
  have hI : Integrable f (μ : Measure E) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).2
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hL

/-- Uniform fourth-moment bounds for the scaled finite Hermite maxima at
two distinct ordered times imply the Airy top-line fourth-moment bound. -/
theorem airyTopLineFourthMomentBound_of_hermite (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (t : Fin 2 → ℝ) (ht : StrictMono t), ∀ᶠ n in atTop,
      Integrable (fun x ↦ (x 0-x 1)^4) (hermiteSoftEdgeMaximaLaw n t ht) ∧
      (∫ x, (x 0-x 1)^4 ∂hermiteSoftEdgeMaximaLaw n t ht) ≤ C * dist (t 0) (t 1) ^ 2) :
    AiryTopLineFourthMomentBound := by
  have hst (s t : ℝ) (h₀ : s < t) :
      Integrable (fun x : ℝ → ℝ ↦ (x s-x t)^4) airyTopLineProcessLaw ∧
      (∫ x : ℝ → ℝ, (x s-x t)^4 ∂airyTopLineProcessLaw) ≤ C * dist s t ^ 2 := by
    let τ : Fin 2 → ℝ := ![s,t]
    have ht : StrictMono τ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [τ]
    let f (x : Fin 2 → ℝ) := (x 0-x 1)^4
    have hf : Continuous f := ((continuous_apply 0).sub (continuous_apply 1)).pow 4
    have hfn : 0 ≤ f := fun x ↦ by dsimp [f]; positivity
    let e (x : ℝ → ℝ) : Fin 2 → ℝ := x ∘ τ
    have me : Measurable e := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hEq : airyTopLineProcessLaw.map e = (airyTopLineFiniteLaw τ ht.injective : Measure (Fin 2 → ℝ)) :=
      airyTopLineProcessLaw_map_eval τ ht.injective
    obtain ⟨hI,hM⟩ := integral_nonneg_le_of_probabilityWeakLimit
      (tendsto_hermiteSoftEdgeMaximaLaw_airyTopLineFiniteLaw τ ht) hf hfn
      (mul_nonneg hC (sq_nonneg (dist s t))) (h τ ht)
    rw [← hEq] at hI hM
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable me.aemeasurable).1 hI,?_⟩
    rw [integral_map me.aemeasurable hf.aestronglyMeasurable] at hM
    exact hM
  refine ⟨C,hC,fun s t ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact hst s t hlt
  · subst t
    simp
  · have he : (fun x : ℝ → ℝ ↦ (x s-x t)^4) = fun x ↦ (x t-x s)^4 := by
      funext x
      ring
    rw [he,dist_comm]
    exact hst t s hgt

end HalfSpaceKPZ.Polymer
