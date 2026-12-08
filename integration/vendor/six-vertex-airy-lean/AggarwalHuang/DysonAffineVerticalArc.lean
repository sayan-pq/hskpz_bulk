import AggarwalHuang.DysonOrientedAffineNativeArc
import AggarwalHuang.VerticalGraphDoublePole

/-!
# Native vertical caps on an arbitrary increasing parameter interval
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem hasDerivAt_verticalLinePoint (U r : ℝ) : HasDerivAt (verticalLinePoint U) I r := by
  unfold verticalLinePoint
  simpa only [id_eq,Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id r).ofReal_comp).mul_const I).const_add (U:ℂ)

theorem deriv_verticalLinePoint (U : ℝ) : deriv (verticalLinePoint U)=(fun _ => I) :=
  funext fun r => (hasDerivAt_verticalLinePoint U r).deriv

theorem continuous_deriv_verticalLinePoint (U : ℝ) : Continuous (deriv (verticalLinePoint U)) := by
  rw [deriv_verticalLinePoint]
  exact continuous_const

def affineVerticalDysonContourArc (U h₀ h₁ a b : ℝ) (hab : a < b) : DysonContourArc a b :=
  orientedAffineDysonContourArc (verticalLinePoint U)
    (fun r => (hasDerivAt_verticalLinePoint U r).differentiableAt)
    (continuous_deriv_verticalLinePoint U) h₀ h₁ a b hab

@[simp] theorem affineVerticalDysonContourArc_path (U h₀ h₁ a b : ℝ) (hab : a < b) (r : ℝ) :
    (affineVerticalDysonContourArc U h₀ h₁ a b hab).path r=
      verticalLinePoint U (affineIntervalParameter h₀ h₁ a b r) := rfl

theorem hasDerivAt_affineVerticalDysonContourArc (U h₀ h₁ a b : ℝ) (hab : a < b)
    {r : ℝ} (hr : r ∈ Icc a b) :
    HasDerivAt (affineVerticalDysonContourArc U h₀ h₁ a b hab).path
      ((affineVerticalDysonContourArc U h₀ h₁ a b hab).velocity r) r :=
  hasDerivAt_orientedAffineDysonContourArc (verticalLinePoint U)
    (fun q => (hasDerivAt_verticalLinePoint U q).differentiableAt)
    (continuous_deriv_verticalLinePoint U) h₀ h₁ a b hab hr

theorem affineVerticalDysonContourArc_integral (U h₀ h₁ a b : ℝ) (hab : a < b)
    {f : ℂ → ℂ} (hf : ContinuousOn f (verticalLinePoint U '' uIcc h₀ h₁)) :
    (affineVerticalDysonContourArc U h₀ h₁ a b hab).integral f=
      ((VerticalGraph.vertical U).arc h₀ h₁).integral f := by
  have h := orientedAffineDysonContourArc_integral (verticalLinePoint U)
    (fun q => (hasDerivAt_verticalLinePoint U q).differentiableAt)
    (continuous_deriv_verticalLinePoint U) h₀ h₁ a b hab hf
  apply h.trans
  unfold c1DysonContourArc DysonContourArc.integral VerticalGraph.arc VerticalGraph.vertical
  simp only [deriv_verticalLinePoint]

end

end AggarwalHuang
