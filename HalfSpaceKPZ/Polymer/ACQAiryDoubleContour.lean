module

public import HalfSpaceKPZ.Polymer.ACQLogisticMellin
public import HalfSpaceKPZ.Polymer.AiryContour

/-! # The two-contour representation of the real Airy crossover kernel -/

noncomputable section

public section

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private def verticalPoint (a u : ℝ) : ℂ := (a:ℂ)+(u:ℂ)*I

private def cubicExponential (a x u : ℝ) : ℂ :=
  Complex.exp ((verticalPoint a u)^3/3-(x:ℂ)*verticalPoint a u)

theorem integrable_airyCrossoverWeight_mul_exp {κ d : ℝ} (hd : 0 < d) (hκ : d < κ) :
    Integrable (fun r : ℝ => airyCrossoverWeight κ r * Real.exp (-d*r)) := by
  have hc : Continuous (fun r : ℝ => airyCrossoverWeight κ r * Real.exp (-d*r)) :=
    (continuous_airyCrossoverWeight κ).mul (by fun_prop)
  have hu : IntegrableOn (fun r : ℝ => airyCrossoverWeight κ r * Real.exp (-d*r))
      (Ioi 0 ∪ Iic 0) := by
    rw [integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Ioi (a := -d) (neg_neg_of_pos hd) 0).mono'
        hc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (airyCrossoverWeight_nonneg κ r) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (airyCrossoverWeight_le_one κ r)
    · refine (integrableOn_exp_mul_Iic (a := κ-d) (sub_pos.mpr hκ) 0).mono'
        hc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (airyCrossoverWeight_nonneg κ r) (Real.exp_nonneg _))]
      calc
        _ ≤ Real.exp (κ*r)*Real.exp (-d*r) :=
          mul_le_mul_of_nonneg_right (airyCrossoverWeight_le_exp κ r) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  simpa [union_comm,Iic_union_Ioi] using hu

/-- The parametrized integrand of the two vertical Airy contours. -/
@[expose] def airyDoubleContourIntegrand (κ a b x y : ℝ) (p : ℝ × ℝ) : ℂ :=
  let z := (a:ℂ)+(p.1:ℂ)*I
  let w := (b:ℂ)+(p.2:ℂ)*I
  Complex.exp (z^3/3-(x:ℂ)*z) * Complex.exp (w^3/3-(y:ℂ)*w) *
    ((κ:ℂ)⁻¹ * ((Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ)*((z+w)/(κ:ℂ)))))

end HalfSpaceKPZ.Polymer
