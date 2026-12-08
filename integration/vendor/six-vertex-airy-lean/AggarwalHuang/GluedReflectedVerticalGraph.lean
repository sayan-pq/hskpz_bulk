import AggarwalHuang.PositiveHeightGraphGluing
import AggarwalHuang.ReflectedVerticalGraph

/-!
# A native vertical graph from the two genuine descent height pieces

The deterministic constructor combines the lower source-to-saddle piece
and the upper saddle-to-infinity piece, then reflects across the real
axis. Matching true saddle derivatives supplies the global graph.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem positiveHeightGluedPath_im {L H : ℝ → ℂ} {v : ℝ}
    (hL : ∀ y ∈ Icc (0:ℝ) v,(L y).im=y) (hH : ∀ y ∈ Ici v,(H y).im=y)
    {y : ℝ} (hy : 0 ≤ y) : (positiveHeightGluedPath L H v y).im=y := by
  unfold positiveHeightGluedPath
  split_ifs with h
  · exact hL y ⟨hy,h⟩
  · exact hH y (le_of_not_ge h)

def gluedReflectedVerticalGraph (L H VL VH : ℝ → ℂ) {v : ℝ} (hv : 0 < v)
    (hLC : ContinuousOn L (Icc 0 v)) (hHC : ContinuousOn H (Ici v))
    (hJoin : L v=H v) (hVel : VL v=VH v)
    (hLI : ∀ y ∈ Icc (0:ℝ) v,(L y).im=y) (hHI : ∀ y ∈ Ici v,(H y).im=y)
    (hLD : ∀ y ∈ Ioo (0:ℝ) v,HasDerivAt L (VL y) y)
    (hHD : ∀ y ∈ Ioi v,HasDerivAt H (VH y) y)
    (hLZero : HasDerivWithinAt L (VL 0) (Ioi 0) 0)
    (hLV : HasDerivWithinAt L (VL v) (Iio v) v)
    (hHV : HasDerivWithinAt H (VH v) (Ioi v) v)
    (hVLC : ContinuousOn VL (Icc 0 v)) (hVHC : ContinuousOn VH (Ici v)) : VerticalGraph := by
  refine reflectedUpperVerticalGraph (positiveHeightGluedPath L H v)
    (positiveHeightGluedVelocity VL VH v)
    (continuousOn_positiveHeightGluedPath hv hLC hHC hJoin)
    (positiveHeightGluedPath_im hLI hHI (y := 0) le_rfl)
    (fun y hy => positiveHeightGluedPath_im hLI hHI hy)
    (fun y hy => hasDerivAt_positiveHeightGluedPath hv hJoin hVel hLD hHD hLV hHV hy)
    (hasDerivWithinAt_positiveHeightGluedPath_zero hv hLZero) ?_
  intro a b
  exact (continuous_positiveHeightGluedVelocity hv hVLC hVHC hVel).intervalIntegrable a b

theorem norm_positiveHeightGluedVelocity_le {VL VH : ℝ → ℂ} {v M : ℝ} (hv : 0 < v)
    (hL : ∀ y ∈ Icc (0:ℝ) v,‖VL y‖ ≤ M) (hH : ∀ y ∈ Ici v,‖VH y‖ ≤ M)
    (y : ℝ) : ‖positiveHeightGluedVelocity VL VH v y‖ ≤ M := by
  unfold positiveHeightGluedVelocity
  split_ifs with hZero hBelow
  · exact hL 0 ⟨le_rfl,hv.le⟩
  · exact hL y ⟨le_of_not_ge hZero,hBelow⟩
  · exact hH y (le_of_not_ge hBelow)

theorem abs_re_positiveHeightGluedPath_le {L H : ℝ → ℂ} {v B : ℝ}
    (hL : ∀ y ∈ Icc (0:ℝ) v,|(L y).re| ≤ B) (hH : ∀ y ∈ Ici v,|(H y).re| ≤ B)
    {y : ℝ} (hy : 0 ≤ y) : |(positiveHeightGluedPath L H v y).re| ≤ B := by
  unfold positiveHeightGluedPath
  split_ifs with h
  · exact hL y ⟨hy,h⟩
  · exact hH y (le_of_not_ge h)

theorem norm_reflected_positiveHeightGluedVelocity_le {VL VH : ℝ → ℂ} {v M : ℝ} (hv : 0 < v)
    (hL : ∀ y ∈ Icc (0:ℝ) v,‖VL y‖ ≤ M) (hH : ∀ y ∈ Ici v,‖VH y‖ ≤ M)
    (y : ℝ) : ‖reflectedUpperHeightVelocity (positiveHeightGluedVelocity VL VH v) y‖ ≤ M := by
  unfold reflectedUpperHeightVelocity
  split_ifs
  · exact norm_positiveHeightGluedVelocity_le hv hL hH y
  · rw [norm_neg,norm_conj]
    exact norm_positiveHeightGluedVelocity_le hv hL hH (-y)

theorem abs_re_reflected_positiveHeightGluedPath_le {L H : ℝ → ℂ} {v B : ℝ}
    (hL : ∀ y ∈ Icc (0:ℝ) v,|(L y).re| ≤ B) (hH : ∀ y ∈ Ici v,|(H y).re| ≤ B)
    (y : ℝ) : |(reflectedUpperHeightPath (positiveHeightGluedPath L H v) y).re| ≤ B := by
  unfold reflectedUpperHeightPath
  split_ifs with h
  · exact abs_re_positiveHeightGluedPath_le hL hH h
  · rw [Complex.conj_re]
    exact abs_re_positiveHeightGluedPath_le hL hH (neg_nonneg.mpr (le_of_not_ge h))

end
end AggarwalHuang
