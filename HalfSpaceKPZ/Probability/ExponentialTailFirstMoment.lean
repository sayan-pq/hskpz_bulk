module

public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # A first moment from a finite mass and an exponential tail -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- A nonnegative observable with exponential tails has first moment
on a set of mass at most `p` bounded by `2√p/a`. The measure may already
be restricted to that set. -/
theorem lintegral_ofReal_le_sqrt_mass_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (mf : AEMeasurable f μ) (hf : 0 ≤ᵐ[μ] f)
    {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hMass : μ univ ≤ ENNReal.ofReal p)
    (hTail : ∀ u > 0, μ {ω | u < f ω} ≤ ENNReal.ofReal (exp (-a*u))) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (2*√p/a) := by
  rw [lintegral_eq_lintegral_meas_lt μ hf mf]
  let g (u : ℝ) := √p*exp ((-a/2)*u)
  have hNeg : (-a/2:ℝ) < 0 := by linarith only [ha]
  have hG : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := ae_of_all _ fun u ↦
    mul_nonneg (sqrt_nonneg _) (exp_nonneg _)
  have iG : IntegrableOn g (Ioi (0:ℝ)) := (integrableOn_exp_mul_Ioi hNeg 0).const_mul _
  calc
    _ ≤ ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (g u) := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      refine ae_of_all _ fun u hu ↦ ?_
      have hP : μ {ω | u < f ω} ≤ ENNReal.ofReal p :=
        (measure_mono (subset_univ _)).trans hMass
      have hE := hTail u hu
      have hMin : μ {ω | u < f ω} ≤ ENNReal.ofReal (min p (exp (-a*u))) := by
        rw [ENNReal.ofReal_min]
        exact le_min hP hE
      refine hMin.trans (ENNReal.ofReal_le_ofReal ?_)
      apply (sq_le_sq₀ (le_min hp (exp_nonneg _)) (mul_nonneg (sqrt_nonneg _) (exp_nonneg _))).mp
      rw [mul_pow,sq_sqrt hp,← exp_natCast_mul]
      have he : (↑(2:ℕ):ℝ) * ((-a/2)*u) = -a*u := by push_cast; ring
      rw [he,pow_two]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hp (exp_nonneg _)) hp
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal iG hG]
      congr 1
      unfold g
      rw [integral_const_mul,integral_exp_mul_Ioi hNeg]
      simp only [mul_zero,exp_zero]
      field_simp

end HalfSpaceKPZ
