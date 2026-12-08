import AggarwalHuang.DysonBranchDefectReciprocityCrossings

/-! # The two actual reflected branch corrections equal the four-sector defect pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def nativeReflectedBranchCorrectionPair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ) : ℂ :=
  (V.integral (fun v => H v*nativeReflectedSimplePoleLogDefect U v)-
    V.conjugate.integral (fun v => H v*nativeReflectedSimplePoleLogDefect U v))+
  (U.integral (fun u => H u*nativeReflectedSimplePoleLogDefect V u)-
    U.conjugate.integral (fun u => H u*nativeReflectedSimplePoleLogDefect V u))

theorem DysonContourArc.integral_mul_reflected_defect_eq_sub
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hU : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d)
    (hUS : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U.conjugate (V.path r))) volume c d) :
    IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeReflectedSimplePoleLogDefect U (V.path r))) volume c d ∧
    V.integral (fun v => H v*nativeReflectedSimplePoleLogDefect U v)=
      V.integral (fun v => H v*nativeSimplePoleLogDefect U v)-
        V.integral (fun v => H v*nativeSimplePoleLogDefect U.conjugate v) := by
  have hEq (r : ℝ) : V.velocity r*(H (V.path r)*nativeReflectedSimplePoleLogDefect U (V.path r))=
      V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))-
      V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U.conjugate (V.path r)) := by
    rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
    ring
  refine ⟨(hU.sub hUS).congr (fun r _ => (hEq r).symm),?_⟩
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_sub hU hUS]
  exact intervalIntegral.integral_congr fun r _ => hEq r

theorem nativeReflectedBranchCorrectionPair_eq_four_defect_pairs
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d) (H : ℂ → ℂ)
    (hUV : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U (V.path r))) volume c d)
    (hUSV : IntervalIntegrable (fun r => V.velocity r*(H (V.path r)*nativeSimplePoleLogDefect U.conjugate (V.path r))) volume c d)
    (hUVS : IntervalIntegrable (fun r => V.conjugate.velocity r*(H (V.conjugate.path r)*nativeSimplePoleLogDefect U (V.conjugate.path r))) volume c d)
    (hUSVS : IntervalIntegrable (fun r => V.conjugate.velocity r*(H (V.conjugate.path r)*nativeSimplePoleLogDefect U.conjugate (V.conjugate.path r))) volume c d)
    (hVU : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V (U.path q))) volume a b)
    (hVSU : IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*nativeSimplePoleLogDefect V.conjugate (U.path q))) volume a b)
    (hVUS : IntervalIntegrable (fun q => U.conjugate.velocity q*(H (U.conjugate.path q)*nativeSimplePoleLogDefect V (U.conjugate.path q))) volume a b)
    (hVSUS : IntervalIntegrable (fun q => U.conjugate.velocity q*(H (U.conjugate.path q)*nativeSimplePoleLogDefect V.conjugate (U.conjugate.path q))) volume a b) :
    nativeReflectedBranchCorrectionPair U V H=
      nativeBranchDefectPair U V H-nativeBranchDefectPair U V.conjugate H-
        nativeBranchDefectPair U.conjugate V H+nativeBranchDefectPair U.conjugate V.conjugate H := by
  have h₁ := (U.integral_mul_reflected_defect_eq_sub V H hUV hUSV).2
  have h₂ := (U.integral_mul_reflected_defect_eq_sub V.conjugate H hUVS hUSVS).2
  have h₃ := (V.integral_mul_reflected_defect_eq_sub U H hVU hVSU).2
  have h₄ := (V.integral_mul_reflected_defect_eq_sub U.conjugate H hVUS hVSUS).2
  unfold nativeReflectedBranchCorrectionPair nativeBranchDefectPair
  rw [h₁,h₂,h₃,h₄]
  ring

end
end AggarwalHuang
