import AggarwalHuang.NativeRealStartedCoreEndpointLogs

/-! # The actual four-sheet core-to-far identity with every surviving cutoff term -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem native_reflected_core_far_pair_eq_fixed_endpoints_and_defect
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B)
    (hVB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.velocity q‖ ≤ B)
    (H : ℂ → ℂ)
    (hHU : ContinuousOn H (U.path '' Icc a b)) (hHV : ContinuousOn H (V.path '' Icc c d))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc a b))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc c d))
    (hBase : ∀ e f : Bool,Integrable (fun p : ℝ × ℝ =>
      (dysonConjugateIf e (U.path p.1)-dysonConjugateIf f (V.path p.2))⁻¹)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hNo : ∀ e f : Bool,∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)),
      dysonConjugateIf e (U.path p.1) ≠ dysonConjugateIf f (V.path p.2))
    (hReal : (V.path c).im=0) (hLog : NativeEndpointLogIntegrable U V H) :
    nativeReflectedDividedDifferencePair U V H=
      -nativeReflectedBranchCorrectionPair U V H-nativeCoreFarFixedEndpointLogPair U V H := by
  have h := native_reflected_branch_reciprocity_of_bounded_velocity_and_log_integrable hab hcd U V
    hUB hVB H hHU hHV hHUS hHVS hBase hNo hLog
  rw [native_endpoint_log_pairs_eq_fixed_of_real_start U V H hReal hLog] at h
  linear_combination h

end
end AggarwalHuang
