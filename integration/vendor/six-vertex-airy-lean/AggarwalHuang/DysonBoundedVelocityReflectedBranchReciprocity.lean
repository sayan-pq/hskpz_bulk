import AggarwalHuang.DysonBoundedVelocityBranchReciprocity
import AggarwalHuang.DysonReflectedBranchCorrectionPair

/-! # All four genuine capped branch identities retain their endpoint logarithms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem native_reflected_branch_reciprocity_of_bounded_velocity_and_log_integrable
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
    (hLog : ∀ e f : Bool,
      let A := if e then U.conjugate else U
      let B := if f then V.conjugate else V
      IntervalIntegrable (fun r => B.velocity r*(H (B.path r)*
        (Complex.log (B.path r-A.path b)-Complex.log (B.path r-A.path a)))) volume c d ∧
      IntervalIntegrable (fun q => A.velocity q*(H (A.path q)*
        (Complex.log (A.path q-B.path d)-Complex.log (A.path q-B.path c)))) volume a b) :
    nativeReflectedBranchCorrectionPair U V H=
      -nativeReflectedDividedDifferencePair U V H-
      ((nativeEndpointLogPair U V H+nativeEndpointLogPair V U H)-
        (nativeEndpointLogPair U V.conjugate H+nativeEndpointLogPair V.conjugate U H)-
        (nativeEndpointLogPair U.conjugate V H+nativeEndpointLogPair V U.conjugate H)+
        (nativeEndpointLogPair U.conjugate V.conjugate H+nativeEndpointLogPair V.conjugate U.conjugate H)) := by
  have hUConjB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.conjugate.velocity q‖ ≤ B := by
    obtain ⟨B,hB⟩ := hUB
    exact ⟨B,hB.mono (fun q h => by simpa only [DysonContourArc.conjugate,Complex.norm_conj] using h)⟩
  have hVConjB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc c d),‖V.conjugate.velocity q‖ ≤ B := by
    obtain ⟨B,hB⟩ := hVB
    exact ⟨B,hB.mono (fun q h => by simpa only [DysonContourArc.conjugate,Complex.norm_conj] using h)⟩
  have hBaseUU := hBase false false
  have hBaseUL := hBase false true
  have hBaseLU := hBase true false
  have hBaseLL := hBase true true
  have hNoUU := hNo false false
  have hNoUL := hNo false true
  have hNoLU := hNo true false
  have hNoLL := hNo true true
  dsimp only [dysonConjugateIf,Bool.false_eq_true] at hBaseUU hBaseUL hBaseLU hBaseLL hNoUU hNoUL hNoLU hNoLL
  have hLogUU := hLog false false
  have hLogUL := hLog false true
  have hLogLU := hLog true false
  have hLogLL := hLog true true
  dsimp only [Bool.false_eq_true] at hLogUU hLogUL hLogLU hLogLL
  have hUU := native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable
    hab hcd U V hUB hVB H hHU hHV hBaseUU hNoUU hLogUU.1 hLogUU.2
  have hUL := native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable
    hab hcd U V.conjugate hUB hVConjB H hHU hHVS hBaseUL hNoUL hLogUL.1 hLogUL.2
  have hLU := native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable
    hab hcd U.conjugate V hUConjB hVB H hHUS hHV hBaseLU hNoLU hLogLU.1 hLogLU.2
  have hLL := native_branch_defect_reciprocity_finite_of_bounded_velocity_and_log_integrable
    hab hcd U.conjugate V.conjugate hUConjB hVConjB H hHUS hHVS hBaseLL hNoLL hLogLL.1 hLogLL.2
  rw [nativeReflectedBranchCorrectionPair_eq_four_defect_pairs U V H
    hUU.1 hLU.1 hUL.1 hLL.1 hUU.2.1 hUL.2.1 hLU.2.1 hLL.2.1]
  unfold nativeReflectedDividedDifferencePair
  linear_combination hUU.2.2-hUL.2.2-hLU.2.2+hLL.2.2

end
end AggarwalHuang
