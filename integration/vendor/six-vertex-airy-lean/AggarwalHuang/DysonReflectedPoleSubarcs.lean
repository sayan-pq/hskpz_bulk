import AggarwalHuang.DysonReflectedSimplePolePair
import AggarwalHuang.DysonSimplePoleBranchDefect
import AggarwalHuang.DysonContourSubarcs

/-! # Exact additivity of a reflected pole primitive under a contour split -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem DysonContourArc.reflectedPoleIntegral_eq_add_subarcs
    {a b c : ℝ} (U : DysonContourArc a b) (hac : a ≤ c) (hcb : c ≤ b) {z : ℂ}
    (hNo : z ∉ U.path '' Icc a b) (hNoC : z ∉ U.conjugate.path '' Icc a b) :
    nativeReflectedPoleIntegral U z =
      nativeReflectedPoleIntegral (U.subarc le_rfl hac hcb) z +
      nativeReflectedPoleIntegral (U.subarc hac hcb le_rfl) z := by
  let f : ℂ → ℂ := fun w => (w-z)⁻¹
  have hW {V : DysonContourArc a b} (hV : z ∉ V.path '' Icc a b) :
      ContinuousOn f (V.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hw => sub_ne_zero.mpr fun he => hV (he ▸ hw))
  unfold nativeReflectedPoleIntegral
  change U.integral f-U.conjugate.integral f = _
  rw [U.integral_eq_add_subarcs hac hcb (hW hNo),
    U.conjugate.integral_eq_add_subarcs hac hcb (hW hNoC)]
  change _ = ((U.subarc le_rfl hac hcb).integral f-
    (U.conjugate.subarc le_rfl hac hcb).integral f)+
    ((U.subarc hac hcb le_rfl).integral f-(U.conjugate.subarc hac hcb le_rfl).integral f)
  ring

theorem DysonContourArc.reflectedPoleIntegral_eq_logs_of_defect_zero
    {a b : ℝ} (U : DysonContourArc a b) {z : ℂ}
    (hReal : conj (U.path a) = U.path a) (hZero : nativeReflectedSimplePoleLogDefect U z = 0) :
    nativeReflectedPoleIntegral U z = Complex.log (z-U.path b)-Complex.log (z-conj (U.path b)) := by
  unfold nativeReflectedSimplePoleLogDefect at hZero
  rw [hReal,sub_self,sub_zero,sub_eq_zero] at hZero
  exact hZero

theorem DysonContourArc.reflectedPoleIntegral_eq_of_path_eqOn
    {a b : ℝ} (U V : DysonContourArc a b) (hab : a ≤ b)
    (hPath : EqOn U.path V.path (Icc a b)) (z : ℂ) :
    nativeReflectedPoleIntegral U z = nativeReflectedPoleIntegral V z := by
  have hConj : EqOn U.conjugate.path V.conjugate.path (Icc a b) :=
    fun q hq => congrArg conj (hPath hq)
  unfold nativeReflectedPoleIntegral
  rw [DysonContourArc.integral_eq_of_path_eqOn hab V U hPath,
    DysonContourArc.integral_eq_of_path_eqOn hab V.conjugate U.conjugate hConj]

end
end AggarwalHuang
