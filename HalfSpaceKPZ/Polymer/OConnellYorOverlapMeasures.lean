module

public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeTightness
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Finite products of overlap time measures -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Time weighted by a nonnegative occupation overlap density. -/
@[expose] def oyOverlapTimeMeasure {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (f : T → ℝ) : Measure T := ν.withDensity fun u ↦ ENNReal.ofReal (f u)

theorem isFiniteMeasure_oyOverlapTimeMeasure {T : Type*} [MeasurableSpace T] {ν : Measure T}
    {f : T → ℝ} (hf : Integrable f ν) (h₀ : ∀ u, 0 ≤ f u) :
    IsFiniteMeasure (oyOverlapTimeMeasure ν f) := by
  constructor
  rw [oyOverlapTimeMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ h₀)]
  exact ENNReal.ofReal_lt_top

theorem measureReal_oyOverlapTimeMeasure {T : Type*} [MeasurableSpace T] (ν : Measure T)
    {f : T → ℝ} (hf : Integrable f ν) (h₀ : ∀ u, 0 ≤ f u) {B : Set T} (hB : MeasurableSet B) :
    (oyOverlapTimeMeasure ν f).real B = ∫ u in B, f u ∂ν := by
  rw [measureReal_def,oyOverlapTimeMeasure,withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ h₀),ENNReal.toReal_ofReal]
  exact integral_nonneg h₀

/-- The product of the time-occupation measures has the product density. -/
theorem pi_oyOverlapTimeMeasure {T : Type*} [MeasurableSpace T] (ν : Measure T) [SigmaFinite ν]
    {f : T → ℝ} (hf : Integrable f ν) (h₀ : ∀ u, 0 ≤ f u) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ oyOverlapTimeMeasure ν f) =
      oyOverlapTimeMeasure (Measure.pi fun _ : Fin k ↦ ν) (fun u ↦ ∏ i, f (u i)) := by
  let := isFiniteMeasure_oyOverlapTimeMeasure hf h₀
  apply Measure.pi_eq
  intro S hS
  have hI := Integrable.fintype_prod (μ := fun i : Fin k ↦ ν.restrict (S i))
    (f := fun _ ↦ f) (fun _ ↦ hf.integrableOn)
  have hPos (u : Fin k → T) : 0 ≤ ∏ i, f (u i) := prod_nonneg fun _ _ ↦ h₀ _
  rw [oyOverlapTimeMeasure,withDensity_apply _ (MeasurableSet.univ_pi hS),Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hPos),integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg h₀)]
  apply prod_congr rfl
  intro i _
  rw [oyOverlapTimeMeasure,withDensity_apply _ (hS i),
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ h₀)]

theorem measureReal_pi_oyOverlapTimeMeasure {T : Type*} [MeasurableSpace T] (ν : Measure T) [SigmaFinite ν]
    {f : T → ℝ} (hf : Integrable f ν) (h₀ : ∀ u, 0 ≤ f u) {k : ℕ}
    {B : Set (Fin k → T)} (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin k ↦ oyOverlapTimeMeasure ν f).real B =
      ∫ u in B, (∏ i, f (u i)) ∂(Measure.pi fun _ : Fin k ↦ ν) := by
  rw [pi_oyOverlapTimeMeasure ν hf h₀ k]
  exact measureReal_oyOverlapTimeMeasure _ (Integrable.fintype_prod fun _ ↦ hf)
    (fun _ ↦ prod_nonneg fun _ _ ↦ h₀ _) hB

private theorem integrable_bounded_nonneg_pair {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ρ : Measure T) [IsFiniteMeasure ρ]
    {F : Ω × T → ℝ} (mF : Measurable F) {C : ℝ} (hF : ∀ z, 0 ≤ F z ∧ F z ≤ C) :
    Integrable F (μ.prod ρ) :=
  Integrable.of_bound mF.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (hF z).1]; exact (hF z).2)

/-- Bounded random overlap density may be integrated in either order on a
measurable subset of the time space. -/
theorem integral_measureReal_oyOverlapTimeMeasure {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure T) [IsFiniteMeasure ν]
    {F : Ω × T → ℝ} (mF : Measurable F) {C : ℝ} (hF : ∀ z, 0 ≤ F z ∧ F z ≤ C)
    {B : Set T} (hB : MeasurableSet B) :
    (∫ ω, (oyOverlapTimeMeasure ν (fun u ↦ F (ω,u))).real B ∂μ) =
      ∫ u in B, (∫ ω, F (ω,u) ∂μ) ∂ν := by
  have hI (ω : Ω) : Integrable (fun u ↦ F (ω,u)) ν :=
    Integrable.of_bound (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hF (ω,u)).1]; exact (hF (ω,u)).2)
  simp_rw [measureReal_oyOverlapTimeMeasure ν (hI _) (fun _ ↦ (hF _).1) hB]
  have hP := integrable_bounded_nonneg_pair μ (ν.restrict B) mF hF
  exact (integral_prod F hP).symm.trans (integral_prod_symm F hP)

/-- Bounded random overlap product measures have measurable real evaluation
and their expectation is the corresponding integral of the cut products. -/
theorem measurable_integral_measureReal_pi_oyOverlapTimeMeasure {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure T) [IsFiniteMeasure ν] (k : ℕ)
    {F : Ω × T → ℝ} (mF : Measurable F) {C : ℝ} (hF : ∀ z, 0 ≤ F z ∧ F z ≤ C)
    {B : Set (Fin k → T)} (hB : MeasurableSet B) :
    Measurable (fun ω ↦ (Measure.pi fun _ : Fin k ↦ oyOverlapTimeMeasure ν (fun u ↦ F (ω,u))).real B) ∧
    (∫ ω, (Measure.pi fun _ : Fin k ↦ oyOverlapTimeMeasure ν (fun u ↦ F (ω,u))).real B ∂μ) =
      ∫ q in B, (∫ ω, ∏ j : Fin k, F (ω,q j) ∂μ) ∂(Measure.pi fun _ : Fin k ↦ ν) := by
  let ρ := (Measure.pi fun _ : Fin k ↦ ν).restrict B
  let H (z : Ω × (Fin k → T)) := ∏ j : Fin k, F (z.1,z.2 j)
  have mH : Measurable H := Finset.univ.measurable_fun_prod fun j _ ↦
    mF.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hH (z : Ω × (Fin k → T)) : 0 ≤ H z ∧ H z ≤ (max C 0)^k :=
    ⟨prod_nonneg fun j _ ↦ (hF _).1,
      (prod_le_prod₀ (fun j _ ↦ (hF (z.1,z.2 j)).1)
        (fun j _ ↦ (hF (z.1,z.2 j)).2.trans (le_max_left _ _))).trans_eq (Fin.prod_const k _)⟩
  have hI (ω : Ω) : Integrable (fun u ↦ F (ω,u)) ν :=
    Integrable.of_bound (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hF (ω,u)).1]; exact (hF (ω,u)).2)
  simp_rw [measureReal_pi_oyOverlapTimeMeasure ν (hI _) (fun _ ↦ (hF _).1) hB]
  have hP := integrable_bounded_nonneg_pair μ ρ mH hH
  exact ⟨mH.stronglyMeasurable.integral_prod_right'.measurable,
    (integral_prod H hP).symm.trans (integral_prod_symm H hP)⟩

end HalfSpaceKPZ.Polymer
