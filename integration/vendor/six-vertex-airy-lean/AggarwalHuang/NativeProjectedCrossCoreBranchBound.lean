import AggarwalHuang.ReflectedEndpointComplexLogBound
import AggarwalHuang.DysonArcReflectedProjectionDefect
import AggarwalHuang.DysonNativeInteriorZero
import AggarwalHuang.DysonArcPoleDefectMeasurable
import AggarwalHuang.DysonArcWeightedMeasurableMultiplier
import AggarwalHuang.DysonReflectedBranchCorrectionPair

/-! # A projected cross-core and its true zero opposite defect give a complete four-sheet branch bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem native_projected_core_branch_correction_bound
    {a b c d B : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (K : DysonContourArc a b) (V : DysonContourArc c d)
    (hProj : InjOn (fun q => (K.path q).re) (Icc a b))
    (hZero : ∀ q ∈ Ioo a b,∀ e : Bool,
      nativeReflectedSimplePoleLogDefect V (dysonConjugateIf e (K.path q))=0)
    (hAvoid : ∀ q ∈ Ioo c d,∀ e f : Bool,
      dysonConjugateIf e (V.path q) ∉ (if f then K.conjugate else K).path '' Icc a b)
    (H : ℂ → ℂ)
    (hMass : ∀ e : Bool,let A := if e then V.conjugate else V
      IntervalIntegrable (fun q => A.velocity q*H (A.path q)) volume c d ∧
      (∫ q in c..d,‖A.velocity q*H (A.path q)‖) ≤ B) :
    (∀ e : Bool,let A := if e then V.conjugate else V
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect K (A.path q))) volume c d ∧
      (∫ q in c..d,‖A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect K (A.path q))‖) ≤ 32*B) ∧
    (∀ e : Bool,let A := if e then K.conjugate else K
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect V (A.path q))) volume a b ∧
      A.integral (fun z => H z*nativeReflectedSimplePoleLogDefect V z)=0) ∧
    ‖nativeReflectedBranchCorrectionPair K V H‖ ≤ 64*B := by
  have hMeas := measurable_nativeReflectedSimplePoleLogDefect hab K
  have hFar (e : Bool) : let A := if e then V.conjugate else V
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect K (A.path q))) volume c d ∧
      (∫ q in c..d,‖A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect K (A.path q))‖) ≤ 32*B := by
    intro A
    have hBound (q : ℝ) (hq : q ∈ Ioo c d) : ‖nativeReflectedSimplePoleLogDefect K (A.path q)‖ ≤ 32 := by
      have hA : A.path q=dysonConjugateIf e (V.path q) := by cases e <;> rfl
      have h := norm_nativeReflectedSimplePoleLogDefect_le_eight_pi_of_real_projection (v:=A.path q) hab K hProj
        (by rw [hA];exact hAvoid q hq e false) (by rw [hA];exact hAvoid q hq e true)
      exact h.trans (by linarith only [Real.pi_lt_four])
    obtain ⟨hI,hB⟩ := A.native_mass_mul_measurable_bound hcd H _ hMeas (hMass e).1 hBound
    exact ⟨hI,hB.trans (mul_le_mul_of_nonneg_left (hMass e).2 (by norm_num))⟩
  have hCore (e : Bool) : let A := if e then K.conjugate else K
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*nativeReflectedSimplePoleLogDefect V (A.path q))) volume a b ∧
      A.integral (fun z => H z*nativeReflectedSimplePoleLogDefect V z)=0 := by
    intro A
    have hZ (q : ℝ) (hq : q ∈ Ioo a b) :
        H (A.path q)*nativeReflectedSimplePoleLogDefect V (A.path q)=0 := by
      have hA : A.path q=dysonConjugateIf e (K.path q) := by cases e <;> rfl
      rw [hA,hZero q hq e,mul_zero]
    exact DysonContourArc.integrable_integral_zero_of_interior_zero hab A
      (fun z => H z*nativeReflectedSimplePoleLogDefect V z) hZ
  refine ⟨hFar,hCore,?_⟩
  unfold nativeReflectedBranchCorrectionPair
  have hKF : K.integral (fun z => H z*nativeReflectedSimplePoleLogDefect V z)=0 := (hCore false).2
  have hKC : K.conjugate.integral (fun z => H z*nativeReflectedSimplePoleLogDefect V z)=0 := (hCore true).2
  rw [hKF,hKC,sub_self,add_zero]
  apply (norm_sub_le _ _).trans
  have h₀ := (intervalIntegral.norm_integral_le_integral_norm hcd).trans (hFar false).2
  have h₁ := (intervalIntegral.norm_integral_le_integral_norm hcd).trans (hFar true).2
  change ‖V.integral (fun z => H z*nativeReflectedSimplePoleLogDefect K z)‖ ≤ 32*B at h₀
  change ‖V.conjugate.integral (fun z => H z*nativeReflectedSimplePoleLogDefect K z)‖ ≤ 32*B at h₁
  linarith only [h₀,h₁]

end
end AggarwalHuang
