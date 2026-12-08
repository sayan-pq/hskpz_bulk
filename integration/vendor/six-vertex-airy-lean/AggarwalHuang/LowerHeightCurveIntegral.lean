import AggarwalHuang.LowerHeightCurveReparam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exact oriented integral transfer for a decreasing-height curve
-/
namespace AggarwalHuang
open Set Filter Complex MeasureTheory
open scoped Topology Interval
noncomputable section

variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))

lemma antitoneOn_lowerHeightInverseParameter :
    AntitoneOn (lowerHeightInverseParameter W hStrict hEnd hTop) (Ioo (0:ℝ) v) := by
  intro a ha b hb hab
  rw [lowerHeightInverseParameter_of_mem W hStrict hEnd hTop ha,
    lowerHeightInverseParameter_of_mem W hStrict hEnd hTop hb]
  exact (lowerHeightOrderIso W hStrict hEnd hTop).symm.monotone hab

theorem lowerHeightDysonContourArc_integral
    (s : ℂ) (V : ℝ → ℂ) (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) {f : ℂ → ℂ}
    (hf : ContinuousOn f (positiveCurveExtension W s ''
      Icc (lowerHeightInverseParameter W hStrict hEnd hTop b)
        (lowerHeightInverseParameter W hStrict hEnd hTop a))) :
    (lowerHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha hb).integral f =
      ∫ q in lowerHeightInverseParameter W hStrict hEnd hTop a..
        lowerHeightInverseParameter W hStrict hEnd hTop b,
        V q*f (positiveCurveExtension W s q) := by
  let ρ := lowerHeightInverseParameter W hStrict hEnd hTop
  let ρ' (y : ℝ) := ((V (ρ y)).im)⁻¹
  have hMem (y : ℝ) (hy : y ∈ Icc a b) : y ∈ Ioo (0:ℝ) v :=
    ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  have hPos (y : ℝ) (hy : y ∈ Icc a b) : 0 < ρ y :=
    lowerHeightInverseParameter_pos W hStrict hEnd hTop (hMem y hy)
  have hAnti := antitoneOn_lowerHeightInverseParameter W hStrict hEnd hTop
  have hMaps : MapsTo ρ (Icc a b) (Icc (ρ b) (ρ a)) := by
    intro y hy
    exact ⟨hAnti (hMem y hy) (hMem b ⟨hab,le_rfl⟩) hy.2,
      hAnti (hMem a ⟨le_rfl,hab⟩) (hMem y hy) hy.1⟩
  have hSubPos : Icc (ρ b) (ρ a) ⊆ Ioi (0:ℝ) := by
    intro q hq
    exact (hPos b ⟨hab,le_rfl⟩).trans_le hq.1
  have hContρ : ContinuousOn ρ (Icc a b) :=
    (continuousOn_lowerHeightInverseParameter W hStrict hEnd hTop).mono hMem
  have hVcomp : ContinuousOn (fun y => V (ρ y)) (Icc a b) :=
    hV.comp hContρ (fun y hy => hPos y hy)
  have hContρ' : ContinuousOn ρ' (Icc a b) :=
    (Complex.continuous_im.comp_continuousOn hVcomp).inv₀
      (fun y hy => (hVIm (ρ y) (hPos y hy)).ne)
  have hDρ : ∀ y ∈ Icc a b,HasDerivAt ρ (ρ' y) y := fun y hy =>
    hasDerivAt_lowerHeightInverseParameter W hStrict hEnd hTop s V hDeriv hVIm (hMem y hy)
  have hG : ContinuousOn (fun q => V q*f (positiveCurveExtension W s q)) (Icc (ρ b) (ρ a)) :=
    (hV.mono hSubPos).mul (hf.comp
      ((continuousOn_positiveCurveExtension_Ioi W s).mono hSubPos) (mapsTo_image _ _))
  have hDρu : ∀ y ∈ uIcc a b,HasDerivAt ρ (ρ' y) y := by
    simpa only [uIcc_of_le hab] using hDρ
  have hContρ'u : ContinuousOn ρ' (uIcc a b) := by
    simpa only [uIcc_of_le hab] using hContρ'
  have hImage : ρ '' uIcc a b ⊆ Icc (ρ b) (ρ a) := by
    rw [uIcc_of_le hab]
    exact hMaps.image_subset
  have hSub := intervalIntegral.integral_deriv_smul_comp' hDρu hContρ'u (hG.mono hImage)
  calc
    _ = ∫ y in a..b,ρ' y • (V (ρ y)*f (positiveCurveExtension W s (ρ y))) := by
      unfold DysonContourArc.integral
      apply intervalIntegral.integral_congr
      intro y hy
      simp only [lowerHeightDysonContourArc_velocity,lowerHeightDysonContourArc_path,
        lowerHeightCurveVelocity,lowerHeightCurvePath,real_smul,ρ',ρ,
        div_eq_mul_inv,Complex.ofReal_inv]
      ring
    _ = _ := hSub

end
end AggarwalHuang
