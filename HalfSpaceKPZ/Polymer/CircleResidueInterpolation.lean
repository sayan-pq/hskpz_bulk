module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Lagrange

/-! # A circle integral with finitely many known simple poles -/

public section

open Finset Real Complex MeasureTheory Metric
open scoped Real

namespace HalfSpaceKPZ.Polymer

private theorem inverse_nodal_eq_sum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : Function.Injective v) (z : ℂ) (hz : ∀ i, z ≠ v i) :
    (∏ i : ι, (z-v i))⁻¹ =
      ∑ i : ι, Lagrange.nodalWeight univ v i*(z-v i)⁻¹ := by
  have h := congrArg (Polynomial.eval z)
    (Lagrange.sum_basis (s := (univ : Finset ι)) hv.injOn univ_nonempty)
  rw [Polynomial.eval_finsetSum,Polynomial.eval_one] at h
  have he (i : ι) : Polynomial.eval z (Lagrange.basis univ v i) =
      (∏ j : ι, (z-v j))*(Lagrange.nodalWeight univ v i*(z-v i)⁻¹) := by
    rw [Lagrange.eval_basis_not_at_node (mem_univ i) (hz i),Lagrange.eval_nodal]
  simp_rw [he,← mul_sum] at h
  exact (eq_inv_of_mul_eq_one_right h).symm

/-- The Cauchy integral for an analytic numerator divided by the polynomial
with the prescribed, distinct interior poles. -/
theorem circleIntegral_div_nodal {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : Function.Injective v) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hV : ∀ i, v i ∈ ball c R) {H : ℂ → ℂ} (hH : DiffContOnCl ℂ H (ball c R)) :
    (2*(π:ℂ)*I)⁻¹ * (∮ z in C(c,R), H z/(∏ i : ι, (z-v i))) =
      ∑ i : ι, H (v i)/(∏ j ∈ univ.erase i, (v i-v j)) := by
  let w (i : ι) := Lagrange.nodalWeight univ v i
  let f (i : ι) (z : ℂ) := w i*((z-v i)⁻¹*H z)
  have hNe (z : ℂ) (hz : z ∈ sphere c R) (i : ι) : z ≠ v i := by
    intro h
    have hn := mem_ball.mp (hV i)
    rw [← h,mem_sphere.mp hz] at hn
    exact (lt_irrefl _ hn)
  have hPoint : Set.EqOn (fun z ↦ H z/(∏ i : ι, (z-v i))) (fun z ↦ ∑ i, f i z) (sphere c R) := by
    intro z hz
    change H z/(∏ i : ι, (z-v i)) = _
    rw [div_eq_mul_inv,inverse_nodal_eq_sum v hv z (hNe z hz),mul_sum]
    apply sum_congr rfl
    intro i _
    unfold f w
    ring
  have hI (i : ι) : CircleIntegrable (f i) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    have hV' : ContinuousOn (fun z : ℂ ↦ (z-v i)⁻¹) (sphere c R) := by
      exact (continuous_id.sub continuous_const).continuousOn.inv₀
        (fun z hz ↦ sub_ne_zero.mpr (hNe z hz i))
    have hC : ContinuousOn H (sphere c R) := hH.continuousOn_ball.mono sphere_subset_closedBall
    exact continuousOn_const.mul (hV'.mul hC)
  have hInt (i : ι) : (∮ z in C(c,R), f i z) = w i*((2*(π:ℂ)*I)*H (v i)) := by
    unfold f
    rw [circleIntegral.integral_const_mul]
    simpa only [smul_eq_mul] using congrArg (w i * ·) (hH.circleIntegral_sub_inv_smul (hV i))
  rw [circleIntegral.integral_congr hR.le hPoint,circleIntegral.integral_fun_sum (fun i _ ↦ hI i)]
  simp_rw [hInt,mul_sum]
  apply sum_congr rfl
  intro i _
  have hπ : (2*(π:ℂ)*I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  unfold w
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,Lagrange.eval_nodal,div_eq_mul_inv]
  calc
    _ = ((2*(π:ℂ)*I)⁻¹*(2*(π:ℂ)*I)) *
          (H (v i)*(∏ j ∈ univ.erase i, (v i-v j))⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hπ,one_mul]

end HalfSpaceKPZ.Polymer
