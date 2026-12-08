import AggarwalHuang.HalfQuarticTailMoments
import AggarwalHuang.HalfQuarticLargeShiftedLogTail

/-! # Tail majorants for endpoints whose logarithmic singularity moves to infinity -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

theorem halfQuartic_large_endpoint_tail_integrable_integral_le {R c C : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hC : 0 ≤ C) :
    IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*
      (C+11*r+|Real.log (|r-c|)|)) (Ioi R) volume ∧
    (∫ r in Ioi R,halfExponentialQuarticPoleWeight r*(C+11*r+|Real.log (|r-c|)|)) ≤
      (200000*C+352000000+1000000000000*c^6)*Real.exp (-R/4) := by
  obtain ⟨hI,hB,hFI,hFB⟩ := halfQuartic_tail_moments hR
  obtain ⟨hLI,hLB⟩ := halfQuartic_large_shifted_log_tail_integrable_integral_le hR hc
  have hTotal := ((hI.const_mul C).add (hFI.const_mul 11)).add hLI
  have hInt : (∫ r in Ioi R,halfExponentialQuarticPoleWeight r*
      (C+11*r+|Real.log (|r-c|)|)) =
      C*(∫ r in Ioi R,halfExponentialQuarticPoleWeight r)+
        11*(∫ r in Ioi R,halfExponentialQuarticPoleWeight r*r)+
        (∫ r in Ioi R,halfExponentialQuarticPoleWeight r*|Real.log (|r-c|)|) := by
    have hPoint (r : ℝ) : halfExponentialQuarticPoleWeight r*(C+11*r+|Real.log (|r-c|)|)=
        C*halfExponentialQuarticPoleWeight r+11*(halfExponentialQuarticPoleWeight r*r)+
          halfExponentialQuarticPoleWeight r*|Real.log (|r-c|)| := by ring
    simp_rw [hPoint]
    have h01 := integral_add (hI.const_mul C) (hFI.const_mul 11)
    have h012 := integral_add ((hI.const_mul C).add (hFI.const_mul 11)) hLI
    simp only [Pi.add_apply] at h01 h012
    rw [h012,h01]
    simp only [integral_const_mul]
  refine ⟨?_,?_⟩
  · show Integrable (fun r => halfExponentialQuarticPoleWeight r*
      (C+11*r+|Real.log (|r-c|)|)) (volume.restrict (Ioi R))
    convert hTotal using 1
    funext r
    change halfExponentialQuarticPoleWeight r*(C+11*r+|Real.log (|r-c|)|)=
      C*halfExponentialQuarticPoleWeight r+11*(halfExponentialQuarticPoleWeight r*r)+
        halfExponentialQuarticPoleWeight r*|Real.log (|r-c|)|
    ring
  · rw [hInt]
    have h1 := mul_le_mul_of_nonneg_left hB hC
    have h2 := mul_le_mul_of_nonneg_left hFB (by norm_num : (0:ℝ) ≤ 11)
    nlinarith only [h1,h2,hLB]

end
end AggarwalHuang
