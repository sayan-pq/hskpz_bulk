import AggarwalHuang.HalfExponentialQuarticPoleMoment
import AggarwalHuang.HalfQuarticFirstMoment

/-! # Mass and first moments of the quartic quarter-exponential tail -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def quarterQuarticWeight (r : ℝ) : ℝ := Real.exp (-r/4)*(1+r)^4

theorem quarterQuarticWeight_le_scaled_half {r : ℝ} (hr : 0 < r) :
    quarterQuarticWeight r ≤ 16*halfExponentialQuarticPoleWeight ((1/2)*r) := by
  have hP : (1+r)^4 ≤ 16*(1+(1/2:ℝ)*r)^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r)
      (show 1+r ≤ 2*(1+(1/2:ℝ)*r) by linarith only []) 4
    convert h using 1
    ring
  have hPole : 1 ≤ 1+((1/2:ℝ)*r)⁻¹ :=
    le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))
  have hPoly := mul_le_mul_of_nonneg_right hPole (pow_nonneg (by positivity : 0 ≤ 1+(1/2:ℝ)*r) 4)
  simp only [one_mul] at hPoly
  have h := mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left hPoly (by norm_num : (0:ℝ)≤16)))
    (Real.exp_nonneg (-r/4))
  dsimp only [quarterQuarticWeight,halfExponentialQuarticPoleWeight]
  rw [show -((1/2:ℝ)*r)/2= -r/4 by ring]
  convert h using 1
  ring

theorem quarterQuartic_tail_moments {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn quarterQuarticWeight (Ioi R) volume ∧
      (∫ r in Ioi R,quarterQuarticWeight r) ≤ 100000 ∧
    IntegrableOn (fun r => quarterQuarticWeight r*r) (Ioi R) volume ∧
      (∫ r in Ioi R,quarterQuarticWeight r*r) ≤ 16000000 := by
  have hHalfR : (1/2:ℝ) ≤ (1/2)*R := by linarith only [hR]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hHalf0 : 0 < (1/2:ℝ) := by norm_num
  obtain ⟨hW,hWB⟩ := halfExponentialQuarticPoleWeight_integrable_integral_le hHalf0 (by norm_num : (1/2:ℝ)≤1)
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hLogHalf : Real.log (1/2:ℝ)= -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [hLogHalf] at hWB
  have hWBound : (∫ r in Ioi (1/2:ℝ),halfExponentialQuarticPoleWeight r) ≤ 2944 := by linarith only [hWB,hLog2]
  have hSub : Ioi ((1/2:ℝ)*R) ⊆ Ioi (1/2:ℝ) := fun _ hr => hHalfR.trans_lt hr
  have hWCut := hW.mono_set hSub
  have hWCutB : (∫ r in Ioi ((1/2:ℝ)*R),halfExponentialQuarticPoleWeight r) ≤ 2944 :=
    (setIntegral_mono_set hW ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      halfExponentialQuarticPoleWeight_nonneg (hHalf0.trans hr).le) (ae_of_all _ fun _ hmem => hSub hmem)).trans hWBound
  have hComp := (integrableOn_Ioi_comp_mul_left_iff halfExponentialQuarticPoleWeight R
    (a:=(1/2:ℝ)) (by norm_num)).mpr hWCut
  obtain ⟨hFirst,hFirstB⟩ := halfQuartic_first_moment_integrable_integral_le
  have hSub0 : Ioi ((1/2:ℝ)*R) ⊆ Ioi (0:ℝ) := fun _ hr => (mul_pos hHalf0 hR0).trans hr
  have hFirstCut := hFirst.mono_set hSub0
  have hFirstCutB : (∫ r in Ioi ((1/2:ℝ)*R),halfExponentialQuarticPoleWeight r*r) ≤ 250000 :=
    (setIntegral_mono_set hFirst ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hr.le) hr.le) (ae_of_all _ fun _ hmem => hSub0 hmem)).trans hFirstB
  have hCompFirst := (integrableOn_Ioi_comp_mul_left_iff
    (fun r => halfExponentialQuarticPoleWeight r*r) R (a:=(1/2:ℝ)) (by norm_num)).mpr hFirstCut
  have hQM : Measurable quarterQuarticWeight := by unfold quarterQuarticWeight;fun_prop
  have hQNonneg (r : ℝ) : 0 ≤ quarterQuarticWeight r := by unfold quarterQuarticWeight;positivity
  have hQI : IntegrableOn quarterQuarticWeight (Ioi R) volume :=
    (hComp.const_mul 16).mono' hQM.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        rw [Real.norm_of_nonneg (hQNonneg r)]
        exact quarterQuarticWeight_le_scaled_half (hR0.trans hr))
  have hQBound := integral_mono_ae hQI (hComp.const_mul 16)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => quarterQuarticWeight_le_scaled_half (hR0.trans hr))
  rw [integral_const_mul,integral_comp_mul_left_Ioi halfExponentialQuarticPoleWeight R (by norm_num : (0:ℝ)<1/2)] at hQBound
  simp only [smul_eq_mul,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hQBound
  have hFirstDom (r : ℝ) (hr : r ∈ Ioi R) : quarterQuarticWeight r*r ≤
      32*(halfExponentialQuarticPoleWeight ((1/2)*r)*((1/2)*r)) := by
    have h := mul_le_mul_of_nonneg_right (quarterQuarticWeight_le_scaled_half (hR0.trans hr))
      (hR0.trans hr).le
    exact h.trans_eq (by ring)
  have hQFirstI : IntegrableOn (fun r => quarterQuarticWeight r*r) (Ioi R) volume :=
    (hCompFirst.const_mul 32).mono' (hQM.mul measurable_id).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        rw [Real.norm_of_nonneg (mul_nonneg (hQNonneg r) (hR0.trans hr).le)]
        exact hFirstDom r hr)
  have hQFirstB := integral_mono_ae hQFirstI (hCompFirst.const_mul 32)
    ((ae_restrict_mem measurableSet_Ioi).mono hFirstDom)
  rw [integral_const_mul,integral_comp_mul_left_Ioi
    (fun r => halfExponentialQuarticPoleWeight r*r) R (by norm_num : (0:ℝ)<1/2)] at hQFirstB
  simp only [smul_eq_mul,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hQFirstB
  exact ⟨hQI,by linarith only [hQBound,hWCutB],hQFirstI,by linarith only [hQFirstB,hFirstCutB]⟩

end
end AggarwalHuang
