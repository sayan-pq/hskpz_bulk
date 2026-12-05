module

public import HalfSpaceKPZ.Polymer.HermiteUpperRayPGF
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeEnvelope
import HalfSpaceKPZ.Polymer.HermiteGaussianEnvelope

/-! # Gaussian control of the largest Hermite particle away from the edge -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- A fixed positive Mehler time bounds the occupied trace in a far
upper ray, with constants independent of the number of particles. -/
theorem exists_hermiteUpperRayCovariance_trace_le_bulk_gaussian :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) {b : ℝ}, 0 ≤ b →
      (hermiteUpperRayCovariance n b).trace ≤ C*exp ((n:ℝ)-c*b^2) := by
  obtain ⟨C,c,hC,hc,hM⟩ := symmetricMehlerKernel_gaussian_bound (h := 1) one_pos
  let g (x : ℝ) := exp (-c*x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq hc
  let D := ∫ x, g x
  have hD : 0 ≤ D := integral_nonneg fun x ↦ exp_nonneg _
  refine ⟨1+C*D,c,by positivity,hc,?_⟩
  intro n b hb
  let H (x : ℝ) := ∑ i : Fin n, gaussianHermiteFunction i.val x^2
  have hOcc (x : ℝ) : H x ≤ exp (n:ℝ)*symmetricMehlerKernel 1 x x := by
    have h := sum_exp_mul_gaussianHermiteFunction_sq_le_symmetricMehlerKernel n one_pos x
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ exp (-(i:ℝ)*1)*gaussianHermiteFunction i x^2)] at h
    calc
      H x ≤ ∑ i : Fin n, exp (n:ℝ)*(exp (-(i.val:ℝ)*1)*gaussianHermiteFunction i.val x^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc,← exp_add]
        have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
        have hOne : 1 ≤ exp ((n:ℝ)+ -(i.val:ℝ)*1) := by
          calc
            1 = exp 0 := exp_zero.symm
            _ ≤ _ := exp_le_exp.mpr (by linarith only [hi])
        exact le_mul_of_one_le_left (sq_nonneg _) hOne
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h (exp_nonneg _)
  have hPt (x : ℝ) (hx : x ∈ Ioi b) : H x ≤ (C*exp ((n:ℝ)-c*b^2))*g x := by
    have hM' := hM x x
    rw [Real.norm_of_nonneg (symmetricMehlerKernel_nonneg_at_pos one_pos x x)] at hM'
    have hB : b ≤ x := (mem_Ioi.mp hx).le
    have hSq : b^2 ≤ x^2 := pow_le_pow_left₀ hb hB 2
    have hDecay : exp (-c*x^2) ≤ exp (-c*b^2) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hc.le))
    refine (hOcc x).trans ((mul_le_mul_of_nonneg_left hM' (exp_nonneg _)).trans ?_)
    unfold g
    calc
      _ = (C*exp (n:ℝ))*exp (-c*x^2)*exp (-c*x^2) := by ring
      _ ≤ (C*exp (n:ℝ))*exp (-c*b^2)*exp (-c*x^2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDecay (mul_nonneg hC (exp_nonneg _))) (exp_nonneg _)
      _ = _ := by rw [show (n:ℝ)-c*b^2 = (n:ℝ)+(-c*b^2) by ring,exp_add]; ring
  have iH : Integrable H := integrable_finsetSum _ fun i _ ↦ by
    simpa only [pow_two] using integrable_gaussianHermiteFunction_mul i.val i.val
  rw [hermiteUpperRayCovariance_trace]
  change (∫ x in Ioi b, H x) ≤ _
  calc
    _ ≤ ∫ x in Ioi b, (C*exp ((n:ℝ)-c*b^2))*g x :=
      setIntegral_mono_on iH.integrableOn (hg.const_mul _).integrableOn measurableSet_Ioi hPt
    _ ≤ (C*exp ((n:ℝ)-c*b^2))*D := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (ae_of_all _ fun _ ↦ exp_nonneg _))
        (mul_nonneg hC (exp_nonneg _))
    _ ≤ _ := by rw [mul_right_comm]; gcongr; linarith

/-- The probability of any label exceeding the cutoff is controlled by
the same upper-ray trace through the exact count generating function. -/
theorem measureReal_noncollidingOUStationaryLaw_exists_above_le
    (n : ℕ) (b : ℝ) :
    (noncollidingOUStationaryLaw n).real {x | ∃ i, b < x i} ≤
      exp (hermiteUpperRayCovariance n b).trace-1 := by
  let μ := noncollidingOUStationaryLaw n
  let E : Set (Fin n → ℝ) := {x | ∃ i, b < x i}
  let N (x : Fin n → ℝ) := configurationAboveCount x b
  have mE : MeasurableSet E := by
    change MeasurableSet {x : Fin n → ℝ | ∃ i, b < x i}
    rw [show {x : Fin n → ℝ | ∃ i, b < x i} = ⋃ i : Fin n, {x : Fin n → ℝ | b < x i} by ext x; simp]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have mN : Measurable N := measurable_configurationAboveCount b
  let F (x : Fin n → ℝ) := (2:ℝ)^N x
  have mF : Measurable F := (measurable_of_countable (fun j : ℕ ↦ (2:ℝ)^j)).comp mN
  have iF : Integrable F μ := by
    apply Integrable.of_bound mF.aestronglyMeasurable (2^n)
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
      apply pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
      unfold N configurationAboveCount
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have hp (x : Fin n → ℝ) : 1+E.indicator (fun _ ↦ (1:ℝ)) x ≤ F x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,show (1:ℝ)+1 = 2^1 by norm_num]
      apply pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
      obtain ⟨i,hi⟩ := hx
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    · rw [indicator_of_notMem hx,add_zero,show (1:ℝ) = 2^0 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
  have hi := integral_mono ((integrable_const (1:ℝ)).add ((integrable_const (1:ℝ)).indicator mE)) iF hp
  change (∫ x, 1+E.indicator (fun _ ↦ (1:ℝ)) x ∂μ) ≤ _ at hi
  rw [integral_add (integrable_const (1:ℝ)) ((integrable_const (1:ℝ)).indicator mE),
    integral_indicator_const _ mE,smul_eq_mul,mul_one,integral_const,probReal_univ,one_smul] at hi
  have h := noncollidingOUStationaryLaw_upperRay_pgf_le n b 2 (by norm_num)
  rw [show (2:ℝ)-1 = 1 by norm_num,one_mul] at h
  linarith only [hi,h]

end HalfSpaceKPZ.Polymer
