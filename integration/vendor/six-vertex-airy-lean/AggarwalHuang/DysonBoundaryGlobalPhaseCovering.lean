import AggarwalHuang.DysonBoundaryGlobalLevelCharts
import AggarwalHuang.ProperRealRestriction
import AggarwalHuang.ProperLocalHomeomorphCovering

/-!
# The actual half-phase coordinate is a covering off its critical value

The local real charts and compact phase strips make the real coordinate an
actual covering over every open base set avoiding the saddle's real phase.
The fibers are constructed by the proper-local-homeomorphism theorem.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem isCoveringMap_dysonHalfPhaseCoordinate_restrict_base {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ) {J : Set ℝ} (hJ : IsOpen J)
    (hAvoid : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ∉ J) :
    IsCoveringMap (J.restrictPreimage (dysonHalfPhaseCoordinate x t (dysonGraphEdge t x u v) k)) := by
  let E := dysonGraphEdge t x u v
  let f := dysonHalfPhaseCoordinate x t E k
  have hSub : f ⁻¹' J ⊆ {w : dysonHalfPhaseLevel x t E k | (w:ℂ) ≠ stieltjesSpectralPoint u v} := by
    intro w hw he
    apply hAvoid
    change (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).re ∈ J
    change (finiteDysonPhase t E x (w:ℂ)).re ∈ J at hw
    rwa [he] at hw
  have hLocal := isLocalHomeomorph_restrictPreimage_of_open
    (continuous_dysonHalfPhaseCoordinate x ht E k)
    (isLocalHomeomorphOn_dysonHalfPhaseCoordinate_off_saddle x ht hv hMass k) hJ hSub
  exact isCoveringMap_of_proper_localHomeomorph hLocal
    (isProperMap_restrictPreimage_real (isProperMap_dysonHalfPhaseCoordinate x ht E k) J)

end
end AggarwalHuang
