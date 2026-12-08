import AggarwalHuang.QuarterQuarticTailMoments
import AggarwalHuang.LargeShiftedLogCompactMoment

/-! # Exponential tail control for a logarithm with an arbitrarily distant endpoint -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

def largeShiftedLogMajorant (c r : ℝ) : ℝ :=
  quarterQuarticWeight r*r+c*quarterQuarticWeight r+
    81*c^4*(Ioc (0:ℝ) (2*c)).indicator (fun u => |Real.log (|u-c|)|) r

theorem halfQuartic_large_shifted_log_tail_point {R c r : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hr : R < r) :
    halfExponentialQuarticPoleWeight r*|Real.log (|r-c|)| ≤
      2*Real.exp (-R/4)*largeShiftedLogMajorant c r := by
  have hr0 : 0 < r := (zero_lt_one.trans_le hR).trans hr
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hQ0 : 0 ≤ quarterQuarticWeight r := by unfold quarterQuarticWeight;positivity
  have hM : quarterQuarticWeight r*|Real.log (|r-c|)| ≤ largeShiftedLogMajorant c r := by
    by_cases hSmall : r ≤ 2*c
    · have hInd : (Ioc (0:ℝ) (2*c)).indicator (fun u => |Real.log (|u-c|)|) r=|Real.log (|r-c|)| := by
        rw [Set.indicator_of_mem (show r ∈ Ioc (0:ℝ) (2*c) from ⟨hr0,hSmall⟩)]
      have hPoly : (1+r)^4 ≤ 81*c^4 := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r)
          (show 1+r ≤ 3*c by linarith only [hc,hSmall]) 4
        convert h using 1
        ring
      have hQ : quarterQuarticWeight r ≤ 81*c^4 := by
        have h := mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by linarith only [hr0] : -r/4 ≤ 0))
          (pow_nonneg (by positivity : 0 ≤ 1+r) 4)
        have hQ' : quarterQuarticWeight r ≤ (1+r)^4 := by
          simpa only [quarterQuarticWeight,one_mul] using h
        exact hQ'.trans hPoly
      have h := mul_le_mul_of_nonneg_right hQ (abs_nonneg (Real.log |r-c|))
      dsimp only [largeShiftedLogMajorant]
      rw [hInd]
      nlinarith only [h,mul_nonneg hQ0 hr0.le,mul_nonneg hc0.le hQ0]
    · have hBig : 2*c < r := lt_of_not_ge hSmall
      have hNot : r ∉ Ioc (0:ℝ) (2*c) := fun h => hBig.not_ge h.2
      have hDiff : 1 ≤ r-c := by linarith only [hBig,hc]
      have hL : |Real.log (|r-c|)| ≤ r+c := by
        rw [abs_of_pos (zero_lt_one.trans_le hDiff),abs_of_nonneg (Real.log_nonneg hDiff)]
        exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hDiff)).trans (by linarith only [hc])
      have h := mul_le_mul_of_nonneg_left hL hQ0
      dsimp only [largeShiftedLogMajorant]
      rw [Set.indicator_of_notMem hNot,mul_zero,add_zero]
      exact h.trans_eq (by ring)
  have hPole : 1+r⁻¹ ≤ 2 := by
    have h := (inv_le_one₀ hr0).mpr (hR.trans hr.le)
    linarith only [h]
  have hEx := mul_le_mul
    (Real.exp_le_exp.mpr (by linarith only [hr] : -r/4 ≤ -R/4)) hPole
    (by positivity : 0 ≤ 1+r⁻¹) (Real.exp_nonneg (-R/4))
  have hFactor : halfExponentialQuarticPoleWeight r ≤ 2*Real.exp (-R/4)*quarterQuarticWeight r := by
    have h := mul_le_mul_of_nonneg_right hEx hQ0
    have hExp : Real.exp (-r/2)=Real.exp (-r/4)*Real.exp (-r/4) := by
      rw [←Real.exp_add]
      congr 1
      ring
    dsimp only [halfExponentialQuarticPoleWeight,quarterQuarticWeight] at h ⊢
    rw [hExp]
    convert h using 1 <;> ring
  have h := mul_le_mul_of_nonneg_right hFactor (abs_nonneg (Real.log |r-c|))
  calc
    _ ≤ (2*Real.exp (-R/4)*quarterQuarticWeight r)*|Real.log (|r-c|)| := h
    _ = 2*Real.exp (-R/4)*(quarterQuarticWeight r*|Real.log (|r-c|)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

theorem halfQuartic_large_shifted_log_tail_integrable_integral_le {R c : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) :
    IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*|Real.log (|r-c|)|) (Ioi R) volume ∧
      (∫ r in Ioi R,halfExponentialQuarticPoleWeight r*|Real.log (|r-c|)|) ≤
        1000000000000*c^6*Real.exp (-R/4) := by
  let L := fun r : ℝ => |Real.log (|r-c|)|
  let J := (Ioc (0:ℝ) (2*c)).indicator L
  let M := largeShiftedLogMajorant c
  let F := fun r => halfExponentialQuarticPoleWeight r*L r
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨hQI,hQB,hQFI,hQFB⟩ := quarterQuartic_tail_moments hR
  obtain ⟨hLI,hLB⟩ := large_shifted_log_compact_integrable_integral_le hc
  have hJI : Integrable J volume := (integrable_indicator_iff measurableSet_Ioc).mpr hLI
  have hJ0 (r : ℝ) : 0 ≤ J r := by
    dsimp only [J,L]
    by_cases hr : r ∈ Ioc (0:ℝ) (2*c)
    · rw [Set.indicator_of_mem hr]
      exact abs_nonneg _
    · rw [Set.indicator_of_notMem hr]
  have hJB : (∫ r in Ioi R,J r) ≤ 56*c^2 := by
    have h := setIntegral_le_integral (s:=Ioi R) hJI (ae_of_all _ hJ0)
    have hEq : (∫ r,J r)=∫ r in Ioc (0:ℝ) (2*c),L r := integral_indicator measurableSet_Ioc
    exact (h.trans_eq hEq).trans hLB
  have hMI : IntegrableOn M (Ioi R) volume :=
    (hQFI.add (hQI.const_mul c)).add (hJI.integrableOn.const_mul (81*c^4))
  have hIntM : (∫ r in Ioi R,M r)=
      (∫ r in Ioi R,quarterQuarticWeight r*r)+c*(∫ r in Ioi R,quarterQuarticWeight r)+
        81*c^4*(∫ r in Ioi R,J r) := by
    have h01 := integral_add hQFI (hQI.const_mul c)
    have h012 := integral_add (hQFI.add (hQI.const_mul c)) (hJI.integrableOn.const_mul (81*c^4))
    simp only [Pi.add_apply] at h01 h012
    dsimp only [M,largeShiftedLogMajorant]
    rw [h012,h01]
    simp only [integral_const_mul]
  have hMBound : (∫ r in Ioi R,M r) ≤ 500000000000*c^6 := by
    have hMass := mul_le_mul_of_nonneg_left hQB hc0
    have hLog := mul_le_mul_of_nonneg_left hJB (by positivity : 0 ≤ 81*c^4)
    have hC6 : 1 ≤ c^6 := one_le_pow₀ hc
    have hLift : c ≤ c^6 := by
      have h := le_mul_of_one_le_right hc0 (one_le_pow₀ hc (n:=5))
      exact h.trans_eq (by ring)
    rw [hIntM]
    nlinarith only [hQFB,hMass,hLog,hC6,hLift]
  have hFM : AEStronglyMeasurable F (volume.restrict (Ioi R)) := by
    apply Measurable.aestronglyMeasurable
    dsimp only [F,L,halfExponentialQuarticPoleWeight]
    fun_prop
  have hDom (r : ℝ) (hr : r ∈ Ioi R) : ‖F r‖ ≤ 2*Real.exp (-R/4)*M r := by
    have hr0 : 0 ≤ r := ((zero_lt_one.trans_le hR).trans hr).le
    rw [Real.norm_of_nonneg (mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hr0) (abs_nonneg _))]
    exact halfQuartic_large_shifted_log_tail_point hR hc hr
  have hFI : IntegrableOn F (Ioi R) volume := (hMI.const_mul (2*Real.exp (-R/4))).mono' hFM
    ((ae_restrict_mem measurableSet_Ioi).mono hDom)
  have hCompare := integral_mono_ae hFI (hMI.const_mul (2*Real.exp (-R/4)))
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      have h := hDom r hr
      rw [Real.norm_of_nonneg (mul_nonneg
        (halfExponentialQuarticPoleWeight_nonneg ((zero_lt_one.trans_le hR).trans hr).le) (abs_nonneg _))] at h
      exact h)
  rw [integral_const_mul] at hCompare
  exact ⟨hFI,hCompare.trans ((mul_le_mul_of_nonneg_left hMBound (by positivity : 0 ≤ 2*Real.exp (-R/4))).trans_eq (by ring))⟩

end
end AggarwalHuang
