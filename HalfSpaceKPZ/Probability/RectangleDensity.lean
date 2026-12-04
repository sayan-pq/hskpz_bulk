module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniqueness of integrands from their rectangle integrals -/

public section

open Function MeasureTheory Set

namespace HalfSpaceKPZ

variable {J : Type*} [Finite J] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  {μ : Measure (∀ j, X j)} [SigmaFinite μ] {f : (∀ j, X j) → ℝ}

/-- An integrable function that integrates to zero over every measurable rectangle
in a finite product is zero almost everywhere. -/
theorem ae_eq_zero_of_forall_setIntegral_pi_eq_zero (hf : Integrable f μ)
    (h : ∀ s : ∀ j, Set (X j), (∀ j, MeasurableSet (s j)) → ∫ x in univ.pi s, f x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  have hUniv : ∫ x, f x ∂μ = 0 := by
    simpa only [pi_univ, Measure.restrict_univ] using h (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
  have hall (s : Set (∀ j, X j)) (hs : MeasurableSet s) : ∫ x in s, f x ∂μ = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ ∫ x in s, f x ∂μ = 0)
      generateFrom_pi.symm isPiSystem_pi (by simp) ?_ ?_ ?_ s hs
    · intro s hs
      obtain ⟨R, hRm, rfl⟩ := hs
      exact h R (fun j ↦ hRm j (mem_univ j))
    · intro s hs ih
      have hEq := integral_add_compl hs hf
      rw [hUniv, ih, zero_add] at hEq
      exact hEq
    · intro s hdisj hmeas ih
      rw [integral_iUnion hmeas hdisj hf.integrableOn]
      simp only [ih, tsum_zero]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ ↦ hf.integrableOn)
    (fun s _ _ ↦ integrable_zero (α := ∀ j, X j) ℝ (μ.restrict s)) fun s hs _ ↦ ?_
  rw [hall s hs, Pi.zero_def, integral_zero]

/-- The same uniqueness result on a box follows by testing all subrectangles. -/
theorem ae_eq_zero_restrict_pi_of_forall_setIntegral_pi_eq_zero {R : ∀ j, Set (X j)}
    (hR : ∀ j, MeasurableSet (R j)) (hf : IntegrableOn f (univ.pi R) μ)
    (h : ∀ s : ∀ j, Set (X j), (∀ j, MeasurableSet (s j)) → (∀ j, s j ⊆ R j) →
      ∫ x in univ.pi s, f x ∂μ = 0) : f =ᵐ[μ.restrict (univ.pi R)] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_pi_eq_zero hf
  intro s hs
  rw [Measure.restrict_restrict (MeasurableSet.univ_pi hs), ← pi_inter_distrib]
  exact h (fun j ↦ s j ∩ R j) (fun j ↦ (hs j).inter (hR j)) fun _ ↦ inter_subset_right

end HalfSpaceKPZ
