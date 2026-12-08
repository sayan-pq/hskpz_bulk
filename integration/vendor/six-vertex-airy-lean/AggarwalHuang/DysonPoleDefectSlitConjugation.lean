import AggarwalHuang.DysonGraphSideLogDefectZero
import AggarwalHuang.DysonNativeEnclosingTransfer

/-! # Exact defect conjugation with every principal endpoint cut excluded -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem nativeSimplePoleLogDefect_conjugate_curve_argument_of_slit {a b : ℝ}
    (U : DysonContourArc a b) {v : ℂ}
    (hA : v-U.path a ∈ Complex.slitPlane) (hB : v-U.path b ∈ Complex.slitPlane) :
    nativeSimplePoleLogDefect U.conjugate (conj v)=conj (nativeSimplePoleLogDefect U v) := by
  have hInt := U.integral_conjugate_eq (fun u => (u-conj v)⁻¹)
  simp only [map_inv₀,map_sub,Complex.conj_conj] at hInt
  unfold nativeSimplePoleLogDefect
  rw [hInt]
  change conj (U.integral (fun z => (z-v)⁻¹))-
      (Complex.log (conj v-conj (U.path b))-Complex.log (conj v-conj (U.path a)))=_
  rw [←map_sub,←map_sub,Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hB),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hA)]
  simp only [map_sub]

theorem nativeReflectedSimplePoleLogDefect_conj_of_endpoint_slits {a b : ℝ}
    (U : DysonContourArc a b) {v : ℂ}
    (hA : v-U.path a ∈ Complex.slitPlane) (hB : v-U.path b ∈ Complex.slitPlane)
    (hAS : v-conj (U.path a) ∈ Complex.slitPlane) (hBS : v-conj (U.path b) ∈ Complex.slitPlane) :
    nativeReflectedSimplePoleLogDefect U (conj v)= -conj (nativeReflectedSimplePoleLogDefect U v) := by
  have hSlitConj {z : ℂ} (hz : z ∈ Complex.slitPlane) : conj z ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_iff.mp hz with hz|hz
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.conj_re] using hz))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.conj_im,neg_ne_zero] using hz))
  have hAC : conj v-U.path a ∈ Complex.slitPlane := by
    simpa only [map_sub,Complex.conj_conj] using hSlitConj hAS
  have hBC : conj v-U.path b ∈ Complex.slitPlane := by
    simpa only [map_sub,Complex.conj_conj] using hSlitConj hBS
  have h₁ := nativeSimplePoleLogDefect_conjugate_curve_argument_of_slit U hA hB
  have h₂ := congrArg (starRingEnd ℂ) (nativeSimplePoleLogDefect_conjugate_curve_argument_of_slit U hAC hBC)
  simp only [Complex.conj_conj] at h₂
  rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,
    nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference,h₁,←h₂]
  simp only [map_sub]
  ring

end
end AggarwalHuang
