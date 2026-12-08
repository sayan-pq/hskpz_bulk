import SixVertexJams.ClosedBridgeExtension
import SixVertexJams.DysonZeroBridgeDensity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Passing an open-event Dyson bound to closed initial data

Strict endpoint approximations stay within a doubled support radius
eventually.  The actual Dyson law is continuous in the starting
configuration, so the open-event probability bound passes to every
closed configuration in the smaller support interval.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem dysonMotionMeasure_open_le_of_strict_support
    {n : ℕ} {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {G : Set (Fin n → ℝ)} (hG : IsOpen G) (q : ℝ≥0∞)
    (hStrict : ∀ z : strictChamber n,(∀ i,|z.val i| ≤ 2*r) →
      dysonMotionMeasure t ⟨z.val,z.property.monotone⟩ G ≤ q)
    (x : closedChamber n) (hx : ∀ i,|x.val i| ≤ r) :
    dysonMotionMeasure t x G ≤ q := by
  let y (k : ℕ) := strictBridgeEndpointApprox x k
  let X (k : ℕ) : closedChamber n := ⟨(y k).val,(y k).property.monotone⟩
  have hX : Tendsto X atTop (𝓝 x) := tendsto_subtype_rng.mpr
    (tendsto_strictBridgeEndpointApprox x)
  have hLaw := (continuous_dysonMotionLaw ht).continuousAt.tendsto.comp hX
  have hLower := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLaw hG
  refine hLower.trans (liminf_le_of_frequently_le' ?_)
  have hN : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hSize : Tendsto (fun k : ℕ => ((n:ℝ)+1)/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  apply Eventually.frequently
  filter_upwards [hSize.eventually_lt_const hr] with k hk
  apply hStrict (y k)
  intro i
  change |x.val i+(i.val:ℝ)/((k:ℝ)+1)| ≤ 2*r
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hPerturb : |(i.val:ℝ)/((k:ℝ)+1)| ≤ r := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
    exact (div_le_div_of_nonneg_right (by linarith only [hi]) (by positivity)).trans hk.le
  exact (abs_add_le _ _).trans ((add_le_add (hx i) hPerturb).trans_eq (by ring))

end
end AggarwalHuang
