module

public import HalfSpaceKPZ.Probability.L2Versions
public import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.MeasureTheory.Integral.Prod

/-! # Square-integrable sections of a joint random field -/

noncomputable section

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace HalfSpaceKPZ

variable {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
  {ν : Measure D} {μ : Measure Ω}

/-- The L² class of a square-integrable section. Sections on the exceptional
set where the square integral is infinite are assigned zero. -/
@[expose] def l2Section (μ : Measure Ω) (f : D × Ω → ℝ) (d : D) : Lp ℝ 2 μ := by
  classical
  exact if h : MemLp (fun ω ↦ f (d,ω)) 2 μ then h.toLp _ else 0

omit [MeasurableSpace D] in
theorem coeFn_l2Section {f : D × Ω → ℝ} {d : D}
    (h : MemLp (fun ω ↦ f (d,ω)) 2 μ) :
    ⇑(l2Section μ f d) =ᵐ[μ] fun ω ↦ f (d,ω) := by
  rw [l2Section, dite_eq_left h]
  exact h.coeFn_toLp

private theorem measurableSet_memLp_sections [SigmaFinite μ] {f : D × Ω → ℝ} (hf : Measurable f) :
    MeasurableSet {d | MemLp (fun ω ↦ f (d,ω)) 2 μ} := by
  have h (d : D) : MemLp (fun ω ↦ f (d,ω)) 2 μ ↔ (∫⁻ ω, ENNReal.ofReal (f (d,ω)^2) ∂μ) < ∞ := by
    have hM : Measurable (fun ω ↦ f (d,ω)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [memLp_two_iff_integrable_sq hM.aestronglyMeasurable, Integrable,
      and_iff_right (hM.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm]
    simp only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  simp_rw [h]
  exact measurableSet_lt ((hf.pow_const 2).ennreal_ofReal.lintegral_prod_right') measurable_const

/-- Taking sections is strongly measurable as a map into L². -/
theorem stronglyMeasurable_l2Section [SigmaFinite μ] [IsSeparable μ] {f : D × Ω → ℝ}
    (hf : Measurable f) : StronglyMeasurable (l2Section μ f) := by
  classical
  let A := {d | MemLp (fun ω ↦ f (d,ω)) 2 μ}
  have hA : MeasurableSet A := measurableSet_memLp_sections hf
  let F (d : D) (ω : Ω) := if d ∈ A then f (d,ω) else 0
  have hm : Measurable (Function.uncurry F) :=
    hf.ite (hA.preimage measurable_fst) measurable_const
  have hF (d : D) : MemLp (F d) 2 μ := by
    by_cases h : d ∈ A
    · simpa only [F, ite_eq_left h] using (show MemLp (fun ω ↦ f (d,ω)) 2 μ from h)
    · simpa only [F, ite_eq_right h] using (MemLp.zero' : MemLp (fun _ : Ω ↦ (0:ℝ)) 2 μ)
  have he : (fun d ↦ (hF d).toLp (F d)) = l2Section μ f := by
    funext d
    apply Lp.ext
    by_cases h : d ∈ A
    · exact ((hF d).coeFn_toLp).trans
        ((coeFn_l2Section h).symm.mono fun _ h' ↦ (ite_eq_left h).trans h')
    · have hz : l2Section μ f d = 0 := by
        unfold l2Section
        exact dite_eq_right h
      rw [hz]
      exact ((hF d).coeFn_toLp).trans ((Lp.coeFn_zero ℝ 2 μ).symm.mono
        fun _ he ↦ (ite_eq_right h).trans he)
  exact he ▸ stronglyMeasurable_toLp_of_uncurry hm hF

theorem ae_memLp_sections [SigmaFinite μ] [SigmaFinite ν] {f : D × Ω → ℝ}
    (hf : Measurable f) (hi : MemLp f 2 (ν.prod μ)) :
    ∀ᵐ d ∂ν, MemLp (fun ω ↦ f (d,ω)) 2 μ := by
  refine hi.integrable_sq.prod_right_ae.mono fun d hd ↦ ?_
  exact (memLp_two_iff_integrable_sq (hf.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hd

/-- Fubini identifies the joint L² norm with the squared norms of the
sections. -/
theorem integrable_and_integral_norm_sq_l2Section [SigmaFinite μ] [SigmaFinite ν]
    {f : D × Ω → ℝ} (hf : Measurable f) (hi : MemLp f 2 (ν.prod μ)) :
    Integrable (fun d ↦ ‖l2Section μ f d‖^2) ν ∧
      (∫ d, ‖l2Section μ f d‖^2 ∂ν) = ∫ x, f x ^ 2 ∂ν.prod μ := by
  have hEq : (fun d ↦ ‖l2Section μ f d‖^2) =ᵐ[ν] fun d ↦ ∫ ω, f (d,ω)^2 ∂μ :=
    (ae_memLp_sections hf hi).mono fun d h ↦ by
      change ‖l2Section μ f d‖^2 = ∫ ω, f (d,ω)^2 ∂μ
      rw [norm_sq_L2_eq_integral_sq]
      exact integral_congr_ae ((coeFn_l2Section h).mono fun _ he ↦ congrArg (·^2) he)
  exact ⟨hi.integrable_sq.integral_prod_left.congr hEq.symm,
    (integral_congr_ae hEq).trans (integral_prod _ hi.integrable_sq).symm⟩

end HalfSpaceKPZ
