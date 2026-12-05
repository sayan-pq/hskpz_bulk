module

public import HalfSpaceKPZ.Probability.BrownianInteriorRecentering
import HalfSpaceKPZ.Probability.PathLaws

/-! # Stationary increments on the full two-sided continuous path space -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Translate a continuous path by `a` and subtract its value there. -/
@[expose] def recenteredRealPath (a : ℝ) (p : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := p (a + x) - p a
  continuous_toFun := (p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const

theorem measurable_recenteredRealPath (a : ℝ) : Measurable (recenteredRealPath a) :=
  ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (ContinuousMap.measurable_eval (a + x)).sub (ContinuousMap.measurable_eval a)

private def interiorPath (u : ℝ≥0) (p : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  twoSidedBrownianPath (shiftedBrownianPath u p, backwardRecenteringPath u p)

private theorem measurable_interiorPath (u : ℝ≥0) : Measurable (interiorPath u) :=
  measurable_twoSidedBrownianPath.comp
    ((measurable_shiftedBrownianPath u).prodMk (measurable_backwardRecenteringPath u))

private def stoppedPath (u : ℝ≥0) (p : BrownianPathPair) : C(ℝ, ℝ) :=
  twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p)

private theorem measurable_stoppedPath (u : ℝ≥0) : Measurable (stoppedPath u) :=
  measurable_twoSidedBrownianPath.comp (measurable_id.prodMap (measurable_stoppedBrownianPath u))

private theorem map_interiorPath (u : ℝ≥0) :
    brownianPathLaw.map (interiorPath u) = brownianPathPairLaw.map (stoppedPath u) :=
  map_BrownianPath_interior_recentered u

/-- Recentring the two-sided Brownian process at any real time preserves
its entire compact-open path law. -/
theorem map_recenteredRealPath_twoSidedBrownian (a : ℝ) :
    (brownianPathPairLaw.map twoSidedBrownianPath).map (recenteredRealPath a) =
      brownianPathPairLaw.map twoSidedBrownianPath := by
  let μ := brownianPathPairLaw.map twoSidedBrownianPath
  have : IsFiniteMeasure μ := brownianPathPairLaw.isFiniteMeasure_map _
  change μ.map (recenteredRealPath a) = μ
  have : IsFiniteMeasure (μ.map (recenteredRealPath a)) := μ.isFiniteMeasure_map _
  apply measure_eq_of_map_finset_eval_eq
  intro s
  let E (p : C(ℝ, ℝ)) : s → ℝ := fun x ↦ p x
  have mE : Measurable E := Measurable.of_eval fun x ↦ ContinuousMap.measurable_eval (x : ℝ)
  have hBounded : BddBelow (insert a ((fun x : ℝ ↦ a + x) '' (s : Set ℝ))) :=
    (((s.finite_toSet.image _).insert _).bddBelow)
  obtain ⟨L, hL⟩ := hBounded
  let u : ℝ≥0 := (-L).toNNReal
  have hu : -(u : ℝ) ≤ L := by
    have h := Real.le_coe_toNNReal (-L)
    change -L ≤ (u : ℝ) at h
    linarith
  have ha : -(u : ℝ) ≤ a := hu.trans (hL (mem_insert _ _))
  have hx (x : s) : -(u : ℝ) ≤ a + x := hu.trans (hL (mem_insert_of_mem _ ⟨x, x.2, rfl⟩))
  let v : ℝ≥0 := ((u : ℝ) + a).toNNReal
  have hv : (v : ℝ) = (u : ℝ) + a := Real.coe_toNNReal _ (by linarith)
  have hvx (x : s) : -(v : ℝ) ≤ x := by
    rw [hv]
    linarith [hx x]
  let R := E ∘ recenteredRealPath a
  have mR : Measurable R := mE.comp (measurable_recenteredRealPath a)
  have hU : R ∘ stoppedPath u = R ∘ twoSidedBrownianPath := by
    funext p x
    change twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p) (a + x) -
      twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p) a = _
    rw [twoSidedBrownianPath_stopped_apply u p (hx x), twoSidedBrownianPath_stopped_apply u p ha]
    rfl
  have hV : E ∘ stoppedPath v = E ∘ twoSidedBrownianPath := by
    funext p x
    exact twoSidedBrownianPath_stopped_apply v p (hvx x)
  have hI : R ∘ interiorPath u = E ∘ interiorPath v := by
    funext p x
    change twoSidedBrownianPath (shiftedBrownianPath u p, backwardRecenteringPath u p) (a + x) -
      twoSidedBrownianPath (shiftedBrownianPath u p, backwardRecenteringPath u p) a =
      twoSidedBrownianPath (shiftedBrownianPath v p, backwardRecenteringPath v p) x
    rw [twoSidedBrownianPath_interior_branches_apply u p (hx x),
      twoSidedBrownianPath_interior_branches_apply u p ha,
      twoSidedBrownianPath_interior_branches_apply v p (hvx x), hv, add_assoc]
    change _ = p ((u : ℝ) + (a + x)).toNNReal - p (((u : ℝ) + a).toNNReal)
    ring
  change (μ.map (recenteredRealPath a)).map E = μ.map E
  rw [Measure.map_map mE (measurable_recenteredRealPath a)]
  change μ.map R = μ.map E
  calc
    μ.map R = (brownianPathPairLaw.map (stoppedPath u)).map R := by
      rw [Measure.map_map mR (measurable_stoppedPath u), hU, ← Measure.map_map mR measurable_twoSidedBrownianPath]
    _ = (brownianPathLaw.map (interiorPath u)).map R := by rw [map_interiorPath]
    _ = (brownianPathLaw.map (interiorPath v)).map E := by
      rw [Measure.map_map mR (measurable_interiorPath u), hI, ← Measure.map_map mE (measurable_interiorPath v)]
    _ = (brownianPathPairLaw.map (stoppedPath v)).map E := by rw [map_interiorPath]
    _ = μ.map E := by
      rw [Measure.map_map mE (measurable_stoppedPath v), hV, ← Measure.map_map mE measurable_twoSidedBrownianPath]

end HalfSpaceKPZ
