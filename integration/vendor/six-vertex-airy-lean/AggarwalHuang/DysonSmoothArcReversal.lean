import AggarwalHuang.DysonContourReparametrization
import AggarwalHuang.DysonFiniteCrossCoefficient

/-! # Exact reversal of smooth finite native arcs

Reversal changes one native integral by a minus sign. Reversing both
contours therefore preserves the four-reflection double integral.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def DysonContourArc.reversed {a b : ℝ} (U : DysonContourArc a b) (hab : a ≤ b)
    (hVel : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q) : DysonContourArc a b :=
  U.reparametrize hab hVel hD (fun q => a+b-q) (fun _ => -1)
    (by fun_prop) continuousOn_const (fun q _ => by
      simpa only [id_eq,zero_sub] using (hasDerivAt_const q (a+b)).sub (hasDerivAt_id q))
    (fun q hq => ⟨by linarith only [hq.2],by linarith only [hq.1]⟩)

@[simp] theorem DysonContourArc.reversed_path {a b : ℝ} (U : DysonContourArc a b) (hab : a ≤ b)
    (hVel : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q) (q : ℝ) :
    (U.reversed hab hVel hD).path q=U.path (a+b-q) := rfl

@[simp] theorem DysonContourArc.reversed_velocity {a b : ℝ} (U : DysonContourArc a b) (hab : a ≤ b)
    (hVel : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q) (q : ℝ) :
    (U.reversed hab hVel hD).velocity q= -U.velocity (a+b-q) := by
  change ((-1:ℝ):ℂ)*U.velocity (a+b-q)=_
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]

theorem DysonContourArc.integral_reversed {a b : ℝ} (U : DysonContourArc a b) (hab : a ≤ b)
    (hVel : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q) (f : ℂ → ℂ) :
    (U.reversed hab hVel hD).integral f= -U.integral f := by
  unfold DysonContourArc.integral
  simp_rw [U.reversed_path,U.reversed_velocity,neg_mul]
  rw [intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_sub_left (a:=a) (b:=b)
    (fun q => U.velocity q*f (U.path q)) (a+b)
  simpa only [add_sub_cancel_right,add_sub_cancel_left] using congrArg (fun z : ℂ => -z) h

theorem DysonContourArc.integral_conjugate_reversed {a b : ℝ} (U : DysonContourArc a b) (hab : a ≤ b)
    (hVel : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q) (f : ℂ → ℂ) :
    (U.reversed hab hVel hD).conjugate.integral f= -U.conjugate.integral f := by
  unfold DysonContourArc.integral
  simp only [DysonContourArc.conjugate,U.reversed_path,U.reversed_velocity,map_neg,neg_mul]
  rw [intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_sub_left (a:=a) (b:=b)
    (fun q => conj (U.velocity q)*f (conj (U.path q))) (a+b)
  simpa only [add_sub_cancel_right,add_sub_cancel_left] using congrArg (fun z : ℂ => -z) h

theorem nativeFourReflectedDoubleIntegral_reversed
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hUD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q)
    (hVV : ContinuousOn V.velocity (Icc c d)) (hVD : ∀ r ∈ Icc c d,HasDerivAt V.path (V.velocity r) r)
    (K : ℂ → ℂ → ℂ) :
    nativeFourReflectedDoubleIntegral (U.reversed hab hUV hUD) (V.reversed hcd hVV hVD) K=
      nativeFourReflectedDoubleIntegral U V K := by
  unfold nativeFourReflectedDoubleIntegral
  simp_rw [V.integral_reversed,V.integral_conjugate_reversed,
    U.integral_reversed,U.integral_conjugate_reversed]
  have hNeg (A : DysonContourArc a b) (F : ℂ → ℂ) : A.integral (fun z => -F z)= -A.integral F := by
    unfold DysonContourArc.integral
    simp_rw [mul_neg]
    exact intervalIntegral.integral_neg
  simp_rw [hNeg]
  ring

theorem DysonContourArc.integral_neg_complex {a b : ℝ} (U : DysonContourArc a b) (F : ℂ → ℂ) :
    U.integral (fun z => -F z)= -U.integral F := by
  unfold DysonContourArc.integral
  simp_rw [mul_neg]
  exact intervalIntegral.integral_neg

theorem nativeReflectedSimplePoleLogDefect_reversed {a b : ℝ}
    (U : DysonContourArc a b) (hab : a ≤ b)
    (hV : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q) (z : ℂ) :
    nativeReflectedSimplePoleLogDefect (U.reversed hab hV hD) z=
      -nativeReflectedSimplePoleLogDefect U z := by
  unfold nativeReflectedSimplePoleLogDefect
  rw [U.integral_reversed,U.integral_conjugate_reversed]
  simp only [U.reversed_path,add_sub_cancel_right,add_sub_cancel_left]
  ring

theorem nativeReflectedBranchCorrectionPair_reversed
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hUD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q)
    (hVV : ContinuousOn V.velocity (Icc c d)) (hVD : ∀ r ∈ Icc c d,HasDerivAt V.path (V.velocity r) r)
    (H : ℂ → ℂ) :
    nativeReflectedBranchCorrectionPair (U.reversed hab hUV hUD) (V.reversed hcd hVV hVD) H=
      nativeReflectedBranchCorrectionPair U V H := by
  unfold nativeReflectedBranchCorrectionPair
  simp_rw [nativeReflectedSimplePoleLogDefect_reversed,
    V.integral_reversed,V.integral_conjugate_reversed,U.integral_reversed,U.integral_conjugate_reversed,
    mul_neg,DysonContourArc.integral_neg_complex]
  ring

end
end AggarwalHuang
