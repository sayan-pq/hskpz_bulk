module

public import HalfSpaceKPZ.Polymer.BarraquandWangVirtualLeftBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-! # Polynomial reciprocal-energy bounds under the independent log-Gamma input law -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped ENNReal

set_option maxHeartbeats 450000

namespace HalfSpaceKPZ.Polymer

private theorem integrable_logGamma_canceled_polynomial {a c : ℝ} {r : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hr : a < r) :
    Integrable (fun y : ℝ ↦ exp (-a*y)/(1+c*exp (-y))^r) := by
  let F (y : ℝ) := exp (-a*y)/(1+c*exp (-y))^r
  have mF : Measurable F := by unfold F; fun_prop
  have hF (y : ℝ) : 0 ≤ F y := by unfold F; positivity
  rw [← integrableOn_univ,← Iio_union_Ici (a := (0:ℝ)),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  constructor
  · have hI : IntegrableOn (fun y : ℝ ↦ (c^r)⁻¹*exp (((r:ℝ)-a)*y)) (Iio (0:ℝ)) :=
      IntegrableOn.mono_set ((integrableOn_exp_mul_Iic (sub_pos.mpr hr) 0).const_mul ((c^r)⁻¹)) Iio_subset_Iic_self
    refine hI.mono' mF.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_of_nonneg (hF y)]
    unfold F
    calc
      _ ≤ exp (-a*y)/(c*exp (-y))^r :=
        div_le_div_of_nonneg_left (exp_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) r)
      _ = _ := by
        rw [mul_pow,← exp_natCast_mul,div_eq_mul_inv,mul_inv,← exp_neg]
        rw [show -((r:ℝ)*(-y)) = (r:ℝ)*y by ring]
        calc
          _ = (c^r)⁻¹ * (exp (-a*y)*exp ((r:ℝ)*y)) := by ring
          _ = _ := by rw [← exp_add]; congr 2; ring
  · refine (integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0).mono'
      mF.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_of_nonneg (hF y)]
    unfold F
    exact div_le_self (exp_nonneg _) (one_le_pow₀ (by linarith [mul_nonneg hc.le (exp_nonneg (-y))]))

/-- Replacing the exponential damping of the sum of independent reciprocal
inputs by a sufficiently high polynomial damping remains integrable. -/
theorem integrable_logGammaArrayLaw_polynomialCorrection {I : Type*} [Fintype I]
    (a c : I → ℝ) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (r : ℕ) (hr : ∀ i, a i < r) :
    Integrable (fun x : I → ℝ ↦ bwPolynomialCorrection (r*Fintype.card I)
      (∑ i, c i * exp (-x i))) (logGammaArrayLaw a c) := by
  let G (x : I → ℝ) (i : I) := c i*exp (-x i)
  let E (x : I → ℝ) := ∑ i, G x i
  let D (x : I → ℝ) := ∏ i, logInverseGammaDensity (a i) (c i) (x i)
  let C := ∏ i, (c i)^(a i)/Gamma (a i)
  let Q (x : I → ℝ) := bwPolynomialCorrection (r*Fintype.card I) (E x)
  let W (i : I) (y : ℝ) := exp (-a i*y)/(1+c i*exp (-y))^r
  have mE : Measurable E := Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).neg.exp.const_mul _
  have mD : Measurable D := Finset.measurable_prod _ fun i _ ↦
    (measurable_logInverseGammaDensity _ _).comp (measurable_pi_apply i)
  have mQ : Measurable Q := by unfold Q bwPolynomialCorrection; fun_prop
  have hC : 0 ≤ C := prod_nonneg fun i _ ↦
    div_nonneg (Real.rpow_nonneg (hc i).le _) (Real.Gamma_pos_of_pos (ha i)).le
  have hD (x : I → ℝ) : D x = ENNReal.ofReal (C*exp (∑ i, (-a i*x i-G x i))) :=
    logInverseGammaDensity_prod a c x ha hc
  have hDtop : ∀ᵐ x ∂(volume : Measure (I → ℝ)), D x < ∞ :=
    ae_of_all _ fun x ↦ hD x ▸ ENNReal.ofReal_lt_top
  unfold logGammaArrayLaw
  rw [map_log_scale_inverseGammaPi a c ha hc]
  change Integrable Q (volume.withDensity D)
  apply (integrable_withDensity_iff_integrable_smul' mD hDtop).2
  have hI : Integrable (fun x : I → ℝ ↦ ∏ i, W i (x i)) :=
    Integrable.fintype_prod (fun i ↦ integrable_logGamma_canceled_polynomial (ha i) (hc i) (hr i))
  apply (hI.const_mul C).mono' (mD.ennreal_toReal.smul mQ).aestronglyMeasurable
  refine ae_of_all _ (fun x ↦ ?_)
  have hG (i : I) : 0 ≤ G x i := mul_nonneg (hc i).le (exp_nonneg _)
  have hE : 0 ≤ E x := sum_nonneg (fun i _ ↦ hG i)
  have hEx (i : I) : G x i ≤ E x := single_le_sum (f := G x) (fun i _ ↦ hG i) (mem_univ i)
  change ‖(D x).toReal * Q x‖ ≤ C * ∏ i, W i (x i)
  rw [hD,ENNReal.toReal_ofReal (mul_nonneg hC (exp_nonneg _))]
  change ‖(C*exp (∑ i, (-a i*x i-G x i)))*bwPolynomialCorrection (r*Fintype.card I) (E x)‖ ≤ _
  rw [norm_of_nonneg (mul_nonneg (mul_nonneg hC (exp_nonneg _)) (bwPolynomialCorrection_nonneg _ hE))]
  unfold bwPolynomialCorrection
  have hSum : (∑ i, (-a i*x i-G x i)) + E x = -(∑ i, a i*x i) := by
    unfold E
    simp only [sum_sub_distrib,neg_mul,sum_neg_distrib]
    ring
  rw [mul_assoc,← mul_div_assoc,← exp_add,hSum]
  unfold W
  rw [prod_div_distrib,← exp_sum]
  simp only [neg_mul,sum_neg_distrib]
  have hd : (∏ i, (1+G x i)^r) ≤ (1+E x)^(r*Fintype.card I) := by
    rw [pow_mul,← Finset.card_univ (α := I),← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (by linarith [hG i]) _)
      (fun i _ ↦ pow_le_pow_left₀ (by linarith [hG i]) (by linarith [hEx i]) r)
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (exp_nonneg _) ?_ hd) hC
  exact prod_pos (fun i _ ↦ pow_pos (by linarith [hG i]) _)

end HalfSpaceKPZ.Polymer
