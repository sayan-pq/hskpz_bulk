module

public import HalfSpaceKPZ.Polymer.ACQCircleNodeResidues
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Poles crossed when moving the Mellin–Barnes integration line -/

public section

open Filter Finset
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem logGammaMellinFactor_succ_mul {d : ℕ} (α ν : Fin d → ℝ)
    (r : ℝ) (hr : 0 < r) (z : ℂ) (hν : ∀ j, z.re+1 < ν j) :
    logGammaMellinFactor α ν r (z+1)*
      (∏ j, (z-(α j:ℂ))*((ν j:ℂ)-z-1)) = (r:ℂ)*logGammaMellinFactor α ν r z := by
  have hG (j : Fin d) : Complex.Gamma ((ν j:ℂ)-(z+1))*((ν j:ℂ)-z-1) =
      Complex.Gamma ((ν j:ℂ)-z) := by
    let a := (ν j:ℂ)-z-1
    have ha : 0 < a.re := by
      simp only [a,Complex.sub_re,Complex.ofReal_re,Complex.one_re]
      linarith [hν j]
    rw [show (ν j:ℂ)-(z+1) = a by unfold a; ring,
      show (ν j:ℂ)-z = a+1 by unfold a; ring,
      Complex.Gamma_add_one a (fun h ↦ ha.ne' (by simp [h])), add_sub_cancel_right]
    exact mul_comm _ _
  have hA (j : Fin d) : (Complex.Gamma (z+1-(α j:ℂ)))⁻¹*(z-(α j:ℂ)) =
      (Complex.Gamma (z-(α j:ℂ)))⁻¹ := by
    rw [show z+1-(α j:ℂ) = z-(α j:ℂ)+1 by ring, mul_comm]
    exact (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one _).symm
  have hE : Complex.exp ((Real.log r:ℂ)*(z+1)) =
      (r:ℂ)*Complex.exp ((Real.log r:ℂ)*z) := by
    rw [mul_add,mul_one,Complex.exp_add,mul_comm, ← Complex.ofReal_exp,Real.exp_log hr]
  unfold logGammaMellinFactor
  rw [hE,prod_mul_distrib]
  calc
    _ = (r:ℂ)*Complex.exp ((Real.log r:ℂ)*z) *
        ((∏ j, Complex.Gamma ((ν j:ℂ)-(z+1)))*∏ j, ((ν j:ℂ)-z-1)) *
        ((∏ j, (Complex.Gamma (z+1-(α j:ℂ)))⁻¹)*∏ j, (z-(α j:ℂ))) := by ring
    _ = _ := by
      rw [← prod_mul_distrib,← prod_mul_distrib]
      simp_rw [hG,hA]
      ring

/-- The exact rational factor at an integer translation of the Mellin
variable. Real parts in the upper Gamma strip justify every recurrence. -/
theorem logGammaMellinFactor_nat_add_mul {d : ℕ} (α ν : Fin d → ℝ)
    (r : ℝ) (hr : 0 < r) (z : ℂ) (k : ℕ) (hν : ∀ j, z.re+(k:ℝ) < ν j) :
    logGammaMellinFactor α ν r (z+(k:ℂ)) *
      (∏ m ∈ range k, ∏ j, (z+(m:ℂ)-(α j:ℂ))*((ν j:ℂ)-z-(m:ℂ)-1)) =
        (r:ℂ)^k*logGammaMellinFactor α ν r z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hν' (j : Fin d) : z.re+(k:ℝ) < ν j := by
      have h := hν j
      push_cast at h
      linarith
    have hν'' (j : Fin d) : (z+(k:ℂ)).re+1 < ν j := by
      simpa only [Complex.add_re,Complex.natCast_re,Nat.cast_succ,add_assoc] using hν j
    have h := logGammaMellinFactor_succ_mul α ν r hr (z+(k:ℂ)) hν''
    simp only [Nat.cast_succ,← add_assoc,prod_range_succ,pow_succ]
    calc
      _ = (logGammaMellinFactor α ν r (z+(k:ℂ)+1)*
          (∏ j, (z+(k:ℂ)-(α j:ℂ))*((ν j:ℂ)-z-(k:ℂ)-1))) *
          (∏ m ∈ range k, ∏ j, (z+(m:ℂ)-(α j:ℂ))*((ν j:ℂ)-z-(m:ℂ)-1)) := by ring
      _ = _ := by
        simp_rw [show ∀ j : Fin d, (ν j:ℂ)-z-(k:ℂ)-1 = (ν j:ℂ)-(z+(k:ℂ))-1 from
          fun j ↦ by ring, h]
        rw [mul_assoc,ih hν']
        ring

end HalfSpaceKPZ.Polymer
