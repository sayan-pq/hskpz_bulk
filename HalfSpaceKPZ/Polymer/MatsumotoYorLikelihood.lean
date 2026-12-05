module

public import HalfSpaceKPZ.Polymer.MatsumotoYorFilterReduction

/-! # The reciprocal-shift likelihood in terminal Brownian coordinates -/

noncomputable section
public section

open Real
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- The exact ratio of reciprocal weights in scalar Brownian coordinates.
The support condition is strict positivity of the inverse shift. -/
theorem matsumotoYorReciprocalWeight_div_eq {A p c : ℝ} (hA : 0 < A) :
    matsumotoYorReciprocalWeight (log A-p,A⁻¹-c) /
      matsumotoYorReciprocalWeight (log A-p,A⁻¹) =
      if 0 < 1-c*A then ENNReal.ofReal (exp (c-c*exp (2*p)/(1-c*A))/(1-c*A)) else 0 := by
  have hr : 0 < A⁻¹ := inv_pos.mpr hA
  have hCond : 0 < A⁻¹-c ↔ 0 < 1-c*A := by
    rw [inv_eq_one_div,sub_pos,sub_pos,lt_div_iff₀ hA]
  unfold matsumotoYorReciprocalWeight
  dsimp
  rw [ite_eq_left hr]
  by_cases hH : 0 < 1-c*A
  · have hr' := hCond.mpr hH
    rw [ite_eq_left hH,ite_eq_left hr',←ENNReal.ofReal_div_of_pos (div_pos (exp_pos _) hr)]
    congr 1
    let B := 1-c*A
    let E := exp (2*p)
    have hL : exp (-2*(log A-p)) = E/A^2 := by
      change exp (-2*(log A-p)) = exp (2*p)/A^2
      rw [show -2*(log A-p) = 2*p-(log A+log A) by ring,exp_sub, exp_add, exp_log hA,pow_two]
    have hR : A⁻¹-c = B/A := by
      unfold B
      field_simp
    have hExp : (-(A⁻¹-c)-(E/A^2)/(A⁻¹-c))-(-A⁻¹-(E/A^2)/A⁻¹) = c-c*E/B := by
      have hB : B ≠ 0 := hH.ne'
      rw [hR]
      field_simp
      unfold B
      ring
    rw [hL,div_div_div_comm,←exp_sub,hExp]
    change exp (c-c*E/B) / ((A⁻¹-c)/A⁻¹) = exp (c-c*E/B)/B
    rw [hR,div_inv_eq_mul,div_mul_cancel₀ _ hA.ne']
  · rw [ite_eq_right hH,ite_eq_right (hCond.not.mpr hH),ENNReal.zero_div]

/-- The likelihood used in the stopped-path change of measure agrees
with the explicit terminal expression obtained from the Gaussian grid. -/
theorem matsumotoYorShiftLikelihood_eq_terminal (c t : ℝ) (ht : 0 < t) (p : C(ℝ≥0,ℝ)) :
    let H := 1-c*matsumotoYorPrimitive p t.toNNReal
    matsumotoYorShiftLikelihood c t p =
      if 0 < H then ENNReal.ofReal (exp (c-c*exp (2*p t.toNNReal)/H)/H) else 0 := by
  exact matsumotoYorReciprocalWeight_div_eq
    (matsumotoYorPrimitive_pos p (NNReal.coe_pos.mpr (Real.toNNReal_pos.mpr ht)))

end HalfSpaceKPZ.Polymer
