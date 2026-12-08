import AggarwalHuang.ContinuumInverseHeightPDE
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Uniform Taylor control on a holomorphic coordinate disk

Cauchy's coefficient estimate gives a geometric tail on the disk of half
the radius. This supplies the quantitative derivatives and cubic
remainder used in (10.14) and (10.51).
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Complex
open scoped ENNReal NNReal Topology BigOperators Interval

noncomputable section

private theorem norm_cauchy_coeff_of_bound
    {F : ℂ → ℂ} {z : ℂ} {R : ℝ≥0} {M : ℝ}
    (hC : ContinuousOn F (Metric.closedBall z R))
    (hM : ∀ w ∈ Metric.closedBall z R, ‖F w‖ ≤ M) (n : ℕ) :
    ‖cauchyPowerSeries F z R n‖ ≤ M * ((R:ℝ)⁻¹)^n := by
  have hFn : Continuous (fun t : ℝ => ‖F (circleMap z R t)‖) :=
    (hC.comp_continuous (continuous_circleMap _ _) (circleMap_mem_closedBall _ R.coe_nonneg)).norm
  have hInt : (∫ t : ℝ in 0..2*Real.pi, ‖F (circleMap z R t)‖) ≤ (2*Real.pi)*M := by
    have he := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hFn.intervalIntegrable (μ := volume) 0 (2*Real.pi))
      (continuous_const.intervalIntegrable (μ := volume) 0 (2*Real.pi))
      (fun t _ => hM _ (circleMap_mem_closedBall _ R.coe_nonneg t))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using he
  have hBound := norm_cauchyPowerSeries_le F z R n
  rw [abs_of_nonneg R.coe_nonneg] at hBound
  refine hBound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
    (by rw [← mul_assoc,inv_mul_cancel₀ Real.two_pi_pos.ne',one_mul])

/-- Cauchy's quantitative derivative estimate on the characteristic disk. -/
theorem characteristicCauchy_iteratedDeriv_bound
    {F : ℂ → ℂ} {z : ℂ} {R : ℝ≥0} {M : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F (Metric.closedBall z R))
    (hM : ∀ w ∈ Metric.closedBall z R, ‖F w‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ (n.factorial:ℝ)*M*((R:ℝ)⁻¹)^n := by
  let p := cauchyPowerSeries F z R
  have hp : HasFPowerSeriesOnBall F p z (R:ℝ≥0∞) := hF.hasFPowerSeriesOnBall hR
  have h₁ := hp.factorial_smul (1:ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h₁
  rw [← h₁,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := (p n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at hh
  exact hh.trans (norm_cauchy_coeff_of_bound hF.continuousOn hM n)

private theorem norm_sub_partialSum_of_coefficient_bound
    {F : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {z w : ℂ} {R : ℝ≥0} {M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hp : HasFPowerSeriesOnBall F p z (R:ℝ≥0∞))
    (hCoeff : ∀ n : ℕ, ‖p n‖ ≤ M*((R:ℝ)⁻¹)^n) (hw : ‖w‖ ≤ (R:ℝ)/2) (n : ℕ) :
    ‖F (z+w) - p.partialSum n w‖ ≤ 2*M*(‖w‖/(R:ℝ))^n := by
  have hR' : 0 < (R:ℝ) := hR
  let a := ‖w‖/(R:ℝ)
  have ha0 : 0 ≤ a := div_nonneg (norm_nonneg _) hR'.le
  have ha1 : a ≤ 1/2 := (div_le_iff₀ hR').mpr (by linarith only [hw])
  have ha : ‖a‖ < 1 := by rw [Real.norm_of_nonneg ha0]; linarith only [ha1]
  have hw' : w ∈ Metric.eball 0 (R:ℝ≥0∞) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt (half_lt_self hR')
  have hSum : HasSum (fun k : ℕ => p (k+n) (fun _ => w))
      (F (z+w)-p.partialSum n w) := (hasSum_nat_add_iff' n).2 (hp.hasSum hw')
  have hGeo : HasSum (fun k : ℕ => (M*a^n)*a^k) ((M*a^n)*(1-a)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one ha).mul_left (M*a^n)
  have hN (k : ℕ) : ‖p (k+n) (fun _ => w)‖ ≤ (M*a^n)*a^k := by
    calc
      _ ≤ ‖p (k+n)‖*‖w‖^(k+n) := by
        simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          ((p (k+n)).le_opNorm (fun _ => w))
      _ ≤ (M*((R:ℝ)⁻¹)^(k+n))*‖w‖^(k+n) :=
        mul_le_mul_of_nonneg_right (hCoeff (k+n)) (by positivity)
      _ = _ := by simp only [a,div_eq_mul_inv,mul_pow,pow_add]; ring
  have hTwo : (1-a)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith only [ha1] : 0 < 1-a)).mpr
    linarith only [ha1]
  exact (hSum.norm_le_of_bounded hGeo hN).trans
    ((mul_le_mul_of_nonneg_left hTwo (by positivity)).trans_eq (by ring))

/-- The uniform quadratic Taylor remainder in the disk of half the
Cauchy radius. This gives the cubic estimate used in (10.51). -/
theorem characteristicCauchy_quadratic_remainder
    {F : ℂ → ℂ} {z w : ℂ} {R : ℝ≥0} {M : ℝ}
    (hR : 0 < R) (hM0 : 0 ≤ M) (hF : DifferentiableOn ℂ F (Metric.closedBall z R))
    (hM : ∀ v ∈ Metric.closedBall z R, ‖F v‖ ≤ M) (hw : ‖w‖ ≤ (R:ℝ)/2) :
    ‖F (z+w) - (F z + deriv F z*w + (iteratedDeriv 2 F z/2)*w^2)‖ ≤
      (2*M/((R:ℝ)^3))*‖w‖^3 := by
  let p := cauchyPowerSeries F z R
  have hp : HasFPowerSeriesOnBall F p z (R:ℝ≥0∞) := hF.hasFPowerSeriesOnBall hR
  have hB := norm_sub_partialSum_of_coefficient_bound hR hM0 hp
    (norm_cauchy_coeff_of_bound hF.continuousOn hM) hw 3
  have h₀ : p 0 (fun _ => w) = F z := hp.coeff_zero _
  have h₁ : p 1 (fun _ => w) = deriv F z*w := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,hp.hasFPowerSeriesAt.deriv,
      pow_one,smul_eq_mul]
    exact mul_comm _ _
  have h₂ : p 2 (fun _ => w) = (iteratedDeriv 2 F z/2)*w^2 := by
    have hh := hp.factorial_smul w 2
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    norm_num at hh
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]
    linear_combination (1/2:ℂ)*hh
  have hPoly : p.partialSum 3 w = F z + deriv F z*w + (iteratedDeriv 2 F z/2)*w^2 := by
    simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,h₀,h₁,h₂]
  rw [hPoly] at hB
  refine hB.trans_eq ?_
  rw [div_pow]
  ring

/-- Continuous slope functions extend analytically across a countable
set of critical values in the chart of Proposition 10.5. -/
theorem characteristic_analyticAt_off_countable
    {F : ℂ → ℂ} {z : ℂ} {W S : Set ℂ}
    (hW : IsOpen W) (hz : z ∈ W) (hS : S.Countable)
    (hF : ContinuousOn F W) (hDiff : ∀ w ∈ W \ S, DifferentiableAt ℂ F w) :
    AnalyticAt ℂ F z := by
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hz)
  let R : ℝ≥0 := ⟨r/2,(half_pos hr).le⟩
  have hR : 0 < R := half_pos hr
  have hRW : Metric.closedBall z R ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrW
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable hS (hF.mono hRW)
    (fun w hw => hDiff w ⟨hRW (Metric.ball_subset_closedBall hw.1),hw.2⟩) hR).analyticAt

end

end AggarwalHuang
