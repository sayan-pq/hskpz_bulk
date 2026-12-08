import AggarwalHuang.PositiveHeightCurveReparam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exact integral transfer to the original positive curve parameter
-/
namespace AggarwalHuang
open Set Filter Complex MeasureTheory
open scoped Topology Interval
noncomputable section

variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop)

lemma monotoneOn_positiveHeightInverseParameter :
    MonotoneOn (positiveHeightInverseParameter W hStrict hEnd hTop) (Ioi v) := by
  intro a ha b hb hab
  rw [positiveHeightInverseParameter_of_gt W hStrict hEnd hTop ha,
    positiveHeightInverseParameter_of_gt W hStrict hEnd hTop hb]
  exact (positiveHeightOrderIso W hStrict hEnd hTop).symm.monotone hab

theorem positiveHeightDysonContourArc_integral
    (s : ℂ) (V : ℝ → ℂ) (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {a b : ℝ} (hab : a ≤ b) (ha : v < a)
    {f : ℂ → ℂ}
    (hf : ContinuousOn f (positiveCurveExtension W s ''
      Icc (positiveHeightInverseParameter W hStrict hEnd hTop a)
        (positiveHeightInverseParameter W hStrict hEnd hTop b))) :
    (positiveHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha).integral f =
      ∫ q in positiveHeightInverseParameter W hStrict hEnd hTop a..
        positiveHeightInverseParameter W hStrict hEnd hTop b,
        V q*f (positiveCurveExtension W s q) := by
  let ρ := positiveHeightInverseParameter W hStrict hEnd hTop
  let ρ' (y : ℝ) := ((V (ρ y)).im)⁻¹
  have hPos (y : ℝ) (hy : y ∈ Icc a b) : 0 < ρ y :=
    positiveHeightInverseParameter_pos W hStrict hEnd hTop (ha.trans_le hy.1)
  have hMono := monotoneOn_positiveHeightInverseParameter W hStrict hEnd hTop
  have hMaps : MapsTo ρ (Icc a b) (Icc (ρ a) (ρ b)) := by
    intro y hy
    exact ⟨hMono ha (ha.trans_le hy.1) hy.1,
      hMono (ha.trans_le hy.1) (ha.trans_le hab) hy.2⟩
  have hSubPos : Icc (ρ a) (ρ b) ⊆ Ioi (0:ℝ) := by
    intro q hq
    exact (hPos a ⟨le_rfl,hab⟩).trans_le hq.1
  have hContρ : ContinuousOn ρ (Icc a b) :=
    (continuousOn_positiveHeightInverseParameter W hStrict hEnd hTop).mono
      (fun _ hy => ha.trans_le hy.1)
  have hVcomp : ContinuousOn (fun y => V (ρ y)) (Icc a b) :=
    hV.comp hContρ (fun y hy => hPos y hy)
  have hContρ' : ContinuousOn ρ' (Icc a b) :=
    (Complex.continuous_im.comp_continuousOn hVcomp).inv₀
      (fun y hy => (hVIm (ρ y) (hPos y hy)).ne')
  have hDρ : ∀ y ∈ Icc a b,HasDerivAt ρ (ρ' y) y := fun y hy =>
    hasDerivAt_positiveHeightInverseParameter W hStrict hEnd hTop s V hDeriv hVIm
      (ha.trans_le hy.1)
  have hG : ContinuousOn (fun q => V q*f (positiveCurveExtension W s q)) (Icc (ρ a) (ρ b)) :=
    (hV.mono hSubPos).mul (hf.comp
      ((continuousOn_positiveCurveExtension_Ioi W s).mono hSubPos) (mapsTo_image _ _))
  have hDρu : ∀ y ∈ uIcc a b,HasDerivAt ρ (ρ' y) y := by
    simpa only [uIcc_of_le hab] using hDρ
  have hContρ'u : ContinuousOn ρ' (uIcc a b) := by
    simpa only [uIcc_of_le hab] using hContρ'
  have hImage : ρ '' uIcc a b ⊆ Icc (ρ a) (ρ b) := by
    rw [uIcc_of_le hab]
    exact hMaps.image_subset
  have hSub := intervalIntegral.integral_deriv_smul_comp' hDρu hContρ'u (hG.mono hImage)
  calc
    _ = ∫ y in a..b,ρ' y • (V (ρ y)*f (positiveCurveExtension W s (ρ y))) := by
      unfold DysonContourArc.integral
      apply intervalIntegral.integral_congr
      intro y hy
      simp only [positiveHeightDysonContourArc_velocity,positiveHeightDysonContourArc_path,
        positiveHeightCurveVelocity,positiveHeightCurvePath,real_smul,ρ',ρ,
        div_eq_mul_inv,Complex.ofReal_inv]
      ring
    _ = _ := hSub

end
end AggarwalHuang
