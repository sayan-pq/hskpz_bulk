import SixVertexJams.GeometricSchurContourExit
import SixVertexJams.GeometricLPPBulkLimit

/-! # The bulk Fredholm band comparison for the original geometric weights -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped Topology Classical

noncomputable section

/-- Compare the finite contour determinant with the original geometric
bulk law at its actual collection of boundary exits. -/
theorem bulkGapBandComparison {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    BulkGapBandComparison q h₁ := by
  intro T sizes a β c d hc hd hSize hTime
  let ε (n : ℕ) := geometricEdgeEpsilon q (sizes n)
  let p (n : ℕ) (t : T) := exitBulkWidth (a n t)
  let l (n : ℕ) (t : T) := exitBulkRows (a n t)
  have hε (n : ℕ) : 0 < ε n := geometricEdgeEpsilon_pos hq h₁ _
  have he := (tendsto_geometricEdgeEpsilon hq h₁).comp hSize
  have hm (t : T) := tendsto_geometricExitEndpointMid_indexed hq h₁ sizes hSize
    (fun n => a n t) (hTime t)
  have hu (t : T) := tendsto_geometricExitEndpointTime_indexed hq h₁ sizes hSize
    (fun n => a n t) (hTime t)
  have hPositive : ∀ᶠ n in atTop, ∀ (t : T) (k : ℕ),
      0 < pngBandHeight (β t) (ε n) (pngCurvedCenter q (ε n) t.val (p n t) (l n t)) k := by
    rw [eventually_all]
    intro t
    exact eventually_pngBandHeight_pos hq h₁ ε hε he (fun n => p n t) (fun n => l n t) (hm t)
  have hOrder : ∀ᶠ n in atTop, ∀ t s : T,
      exitBulkFrontCut (a n t) < exitBulkFrontCut (a n s) ↔ t.val < s.val := by
    rw [eventually_all]
    intro t
    rw [eventually_all]
    intro s
    exact (eventually_exitBulkEndpoint_order_indexed hq h₁ T sizes a hu t s).mono
      fun n hn => (exitBulkFrontCut_lt_iff (a n t) (a n s)).trans hn
  filter_upwards [hPositive,hOrder,eventually_contour_admissible h₁ ε he c,
    eventually_contour_admissible h₁ ε he (-c),eventually_contour_admissible h₁ ε he d,
    eventually_contour_admissible h₁ ε he (-d)] with n hPos hOrd hR hR' hV hV'
  have hInj : Function.Injective (exitBulkFrontCut ∘ a n) := by
    intro t s heq
    change exitBulkFrontCut (a n t) = exitBulkFrontCut (a n s) at heq
    apply Subtype.ext
    exact le_antisymm
      (le_of_not_gt fun h => lt_irrefl _ (heq ▸ (hOrd s t).mpr h))
      (le_of_not_gt fun h => lt_irrefl _ (heq ▸ (hOrd t s).mpr h))
  have hLevel (t : T) : 0 ≤ curvedBulkLevel q (ε n) T (a n) β t := by
    have h := hPos t 0
    change 0 < pngBandHeight (β t) (ε n) (pngCurvedCenter q (ε n) t.val
      (exitBulkWidth (a n t)) (exitBulkRows (a n t))) 0 at h
    rw [← curvedBulkLevel_add_band q (ε n) T (a n) β t 0] at h
    omega
  have hR₂ : q*Real.exp (-(ε n*c)) < 1 := by simpa only [mul_neg] using hR'
  have hV₂ : q*Real.exp (-(ε n*d)) < 1 := by simpa only [mul_neg] using hV'
  have hRV : 0 < ε n*c+ε n*d := add_pos (mul_pos (hε n) hc) (mul_pos (hε n) hd)
  let μ := geometricBulkLaw (sizes n+1) (sizes n+1) (diagonalBulkParameter q)
  let F (w : Fin (sizes n+1) → Fin (sizes n+1) → ℕ) (t : T) :=
    ((exitBulkHeight w (a n t) : ℝ) - pngCurvedCenter q (ε n) t.val (p n t) (l n t))*ε n
  have hC :
      ((curvedBulkObservationLaw h₁ T (a n) : Measure (T → ℝ)) (Iic β)).toReal =
        μ.real {w | ∀ t : T, F w t ≤ β t} := by
    change (Measure.map F μ (Iic β)).toReal = _
    rw [Measure.map_apply (measurable_of_countable F) measurableSet_Iic]
    rfl
  have hBand := exitBulkGapBand_measureReal_eq_contour hq h₁ hR hR₂ hV hV₂ hRV
    T (a n) hInj β hLevel (sizes n)
  have hOne (t : T) (k : ℕ) :
      let x := pngBandHeight (β t) (ε n) (pngCurvedCenter q (ε n) t.val (p n t) (l n t)) (sizes n+1+k)
      μ.real (exitBulkLatticeMarkEvent (sizes n+1) (a n t) x) =
        pngIntegerKernel q (p n t) (l n t) x (p n t) (l n t) x (ε n*c) (ε n*d) :=
    exitBulkLatticeMark_measureReal_eq_contour hq h₁ hR hR₂ hV hV₂ hRV (a n t) _
      (hPos t (sizes n+1+k))
  dsimp only
  rw [hC]
  exact curvedBulkBand_error_of_exact_marks h₁ (hε n) T (a n) β (sizes n) _ hBand hOne

end

end SixVertexJams.GeometricLPP
