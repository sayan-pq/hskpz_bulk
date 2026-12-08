import AggarwalHuang.QuarterQuarticTailMoments

/-! # Exponentially small mass and first moments beyond a moving cutoff -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

theorem halfQuartic_tail_point {R r : ℝ} (hR : 1 ≤ R) (hr : R < r) :
    halfExponentialQuarticPoleWeight r ≤ 2*Real.exp (-R/4)*quarterQuarticWeight r := by
  have hr0 : 0 < r := (zero_lt_one.trans_le hR).trans hr
  have hPole : 1+r⁻¹ ≤ 2 := by
    have h := (inv_le_one₀ hr0).mpr (hR.trans hr.le)
    linarith only [h]
  have hEx := mul_le_mul
    (Real.exp_le_exp.mpr (by linarith only [hr] : -r/4 ≤ -R/4)) hPole
    (by positivity : 0 ≤ 1+r⁻¹) (Real.exp_nonneg (-R/4))
  have hQ0 : 0 ≤ quarterQuarticWeight r := by unfold quarterQuarticWeight;positivity
  have h := mul_le_mul_of_nonneg_right hEx hQ0
  have hExp : Real.exp (-r/2)=Real.exp (-r/4)*Real.exp (-r/4) := by
    rw [←Real.exp_add]
    congr 1
    ring
  dsimp only [halfExponentialQuarticPoleWeight,quarterQuarticWeight] at h ⊢
  rw [hExp]
  convert h using 1 <;> ring

theorem halfQuartic_tail_moments {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn halfExponentialQuarticPoleWeight (Ioi R) volume ∧
      (∫ r in Ioi R,halfExponentialQuarticPoleWeight r) ≤ 200000*Real.exp (-R/4) ∧
    IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*r) (Ioi R) volume ∧
      (∫ r in Ioi R,halfExponentialQuarticPoleWeight r*r) ≤ 32000000*Real.exp (-R/4) := by
  obtain ⟨hQI,hQB,hQFI,hQFB⟩ := quarterQuartic_tail_moments hR
  have hM : Measurable halfExponentialQuarticPoleWeight := by
    unfold halfExponentialQuarticPoleWeight
    fun_prop
  have hNonneg (r : ℝ) (hr : r ∈ Ioi R) : 0 ≤ halfExponentialQuarticPoleWeight r :=
    halfExponentialQuarticPoleWeight_nonneg ((zero_lt_one.trans_le hR).trans hr).le
  have hI : IntegrableOn halfExponentialQuarticPoleWeight (Ioi R) volume :=
    (hQI.const_mul (2*Real.exp (-R/4))).mono' hM.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        rw [Real.norm_of_nonneg (hNonneg r hr)]
        exact halfQuartic_tail_point hR hr)
  have hB := integral_mono_ae hI (hQI.const_mul (2*Real.exp (-R/4)))
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => halfQuartic_tail_point hR hr)
  rw [integral_const_mul] at hB
  have hFPoint (r : ℝ) (hr : r ∈ Ioi R) :
      halfExponentialQuarticPoleWeight r*r ≤ (2*Real.exp (-R/4))*(quarterQuarticWeight r*r) := by
    have h := mul_le_mul_of_nonneg_right (halfQuartic_tail_point hR hr)
      ((zero_lt_one.trans_le hR).trans hr).le
    exact h.trans_eq (by ring)
  have hFI : IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*r) (Ioi R) volume :=
    (hQFI.const_mul (2*Real.exp (-R/4))).mono' (hM.mul measurable_id).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        rw [Real.norm_of_nonneg (mul_nonneg (hNonneg r hr) ((zero_lt_one.trans_le hR).trans hr).le)]
        exact hFPoint r hr)
  have hFB := integral_mono_ae hFI (hQFI.const_mul (2*Real.exp (-R/4)))
    ((ae_restrict_mem measurableSet_Ioi).mono hFPoint)
  rw [integral_const_mul] at hFB
  refine ⟨hI,?_,hFI,?_⟩
  · exact hB.trans ((mul_le_mul_of_nonneg_left hQB (by positivity : 0 ≤ 2*Real.exp (-R/4))).trans_eq (by ring))
  · exact hFB.trans ((mul_le_mul_of_nonneg_left hQFB (by positivity : 0 ≤ 2*Real.exp (-R/4))).trans_eq (by ring))

end
end AggarwalHuang
