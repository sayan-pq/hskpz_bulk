import Mathlib.MeasureTheory.Integral.Pi

/-!
# Densities of finite products
-/

open Set MeasureTheory
open scoped ENNReal

namespace SixVertexJams

/-- Taking a finite product of absolutely continuous measures multiplies their densities. -/
theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hnonneg : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (.univ_pi hs), Measure.restrict_pi_pi]
  have hI : ∀ i, Integrable (f i) ((μ i).restrict (s i)) := fun i => (hf i).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hI)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hnonneg i (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (hnonneg i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hI i) (ae_of_all _ (hnonneg i))]

end SixVertexJams
