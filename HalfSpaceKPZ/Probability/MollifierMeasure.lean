module

public import HalfSpaceKPZ.Probability.BridgeNoiseTests
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity

/-! # Product probability measures for spatial translations -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

namespace SpatialMollifier

/-- The uniform probability density on an interval centered at zero. -/
@[expose] def uniform (r : ℝ) (hr : 0 < r) : SpatialMollifier where
  pdf := (Ioo (-r) r).indicator (fun _ ↦ (2*r)⁻¹)
  measurable := measurable_const.indicator measurableSet_Ioo
  nonneg := indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (by positivity))
  integrable := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  integral_eq_one := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, measureReal_def,
      Real.volume_Ioo, smul_eq_mul, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  integrable_sq := by
    have he : (fun u ↦ ((Ioo (-r) r).indicator (fun _ ↦ (2*r)⁻¹) u)^2) =
        (Ioo (-r) r).indicator (fun _ ↦ ((2*r)⁻¹)^2) := by
      funext u
      by_cases hu : u ∈ Ioo (-r) r <;> simp [hu]
    rw [he]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem uniform_eq_zero_of_lt_abs {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : r < |u|) :
    (uniform r hr).pdf u = 0 := by
  apply indicator_of_notMem
  exact fun h ↦ hu.not_ge (abs_le.mpr ⟨h.1.le,h.2.le⟩)

/-- The law of a translation used in smoothing. The sign matches the test
convention in which the mollifier takes the noise location minus the path. -/
@[expose] def shiftLaw (ρ : SpatialMollifier) : Measure ℝ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (ρ.pdf (-u)))

private theorem integrable_pdf_neg (ρ : SpatialMollifier) :
    Integrable (fun x ↦ ρ.pdf (-x)) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr ρ.integrable

instance (ρ : SpatialMollifier) : IsProbabilityMeasure ρ.shiftLaw where
  measure_univ := by
    rw [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pdf_neg ρ) (ae_of_all _ fun _ ↦ ρ.nonneg _)]
    rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding ρ.pdf, ρ.integral_eq_one, ENNReal.ofReal_one]

/-- One independent spatial translation per coordinate. -/
@[expose] def shiftLawPi (ρ : SpatialMollifier) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ ρ.shiftLaw

instance (ρ : SpatialMollifier) (n : ℕ) : IsProbabilityMeasure (ρ.shiftLawPi n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ ρ.shiftLaw))

/-- The joint density of the independent spatial translations is the
product of the one-coordinate densities. -/
theorem shiftLawPi_eq_withDensity (ρ : SpatialMollifier) (n : ℕ) :
    ρ.shiftLawPi n = volume.withDensity (fun u ↦ ENNReal.ofReal (∏ j, ρ.pdf (-u j))) := by
  apply Measure.pi_eq
  intro s hs
  let f (j : Fin n) := (s j).indicator (fun u : ℝ ↦ ρ.pdf (-u))
  have hi (j : Fin n) : Integrable (f j) := (integrable_pdf_neg ρ).indicator (hs j)
  have hnn (j : Fin n) (u : ℝ) : 0 ≤ f j u := indicator_nonneg (fun _ _ ↦ ρ.nonneg _) _
  have hprod : (univ.pi s).indicator (fun u : Fin n → ℝ ↦ ENNReal.ofReal (∏ j, ρ.pdf (-u j))) =
      fun u ↦ ENNReal.ofReal (∏ j, f j (u j)) := by
    funext u
    by_cases hu : u ∈ univ.pi s
    · rw [indicator_of_mem hu]
      exact congrArg ENNReal.ofReal (Finset.prod_congr rfl fun j _ ↦
        (indicator_of_mem (hu j (mem_univ j)) (fun u : ℝ ↦ ρ.pdf (-u))).symm)
    · obtain ⟨j,hj⟩ : ∃ j, u j ∉ s j := by simpa [mem_univ_pi] using hu
      rw [indicator_of_notMem hu, Finset.prod_eq_zero (Finset.mem_univ j)
        (indicator_of_notMem hj _), ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs), hprod]
  have hI : Integrable (fun u : Fin n → ℝ ↦ ∏ j, f j (u j)) := Integrable.fintype_prod hi
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hnn _ _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg (hnn _))]
  apply Finset.prod_congr rfl
  intro j _
  rw [shiftLaw, withDensity_apply _ (hs j), ← lintegral_indicator (hs j),
    ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (hnn j))]
  exact lintegral_congr fun u ↦ by
    by_cases h : u ∈ s j <;> simp [f, h]

/-- Support control for the finite product of translation laws. -/
theorem ae_norm_le_shiftLawPi (ρ : SpatialMollifier) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ x, r < |x| → ρ.pdf x = 0) : ∀ᵐ u ∂ρ.shiftLawPi n, ‖u‖ ≤ r := by
  have h1 : ∀ᵐ u ∂ρ.shiftLaw, ‖u‖ ≤ r := by
    rw [ae_iff]
    change ρ.shiftLaw {u : ℝ | ¬‖u‖ ≤ r} = 0
    have hS : MeasurableSet {u : ℝ | ¬‖u‖ ≤ r} :=
      (measurableSet_le measurable_norm (measurable_const (a := r))).compl
    rw [shiftLaw, withDensity_apply _ hS]
    apply setLIntegral_eq_zero hS
    intro u hu
    change ENNReal.ofReal (ρ.pdf (-u)) = 0
    rw [hρ (-u) (by simpa only [mem_ofPred_eq, not_le, abs_neg, Real.norm_eq_abs] using hu),
      ENNReal.ofReal_zero]
  have h := Measure.ae_le_pi (μ := fun _ : Fin n ↦ ρ.shiftLaw)
    (f := fun _ (u : ℝ) ↦ ‖u‖) (f' := fun _ _ ↦ r) (fun _ ↦ h1)
  exact h.mono fun u hu ↦ (pi_norm_le_iff_of_nonneg hr).2 hu

end SpatialMollifier

end HalfSpaceKPZ
