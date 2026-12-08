import AggarwalHuang.DysonClosedStartUpperLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Extending a square-root Dyson weak limit from strict to closed starts
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

/-- Finite-dimensional continuity in the initial vector and a strict-start sequential limit
extend that limit to coincident starts with the same empirical hypotheses. -/
theorem tendsto_squareRootDysonLaw_of_strict
    {m : ℕ → ℕ} {Ω : Type*} [PseudoMetricSpace Ω] [TopologicalSpace.SeparableSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (F : ∀ j, closedChamber (m j+1) → ProbabilityMeasure Ω)
    (hF : ∀ j, Continuous (F j)) {ν : ProbabilityMeasure Ω}
    (hStrict : ∀ (ζ : ℕ → ℝ) (y : ∀ j, strictChamber (m j+1)),
      Tendsto ζ atTop (𝓝 0) → (∀ j, HasSquareRootDysonEmpirical (ζ j) (y j).val) →
      Tendsto (fun j => F j ⟨(y j).val,(y j).property.monotone⟩) atTop (𝓝 ν))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (x : ∀ j, closedChamber (m j+1))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j).val) :
    Tendsto (fun j => F j (x j)) atTop (𝓝 ν) := by
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := Ω)
  let δ (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  let ζ (j : ℕ) := η j+max 1 (3/dysonSquareRootCutoff)*δ j
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hδT : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hζ : Tendsto ζ atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hη.add (hδT.const_mul (max 1 (3/dysonSquareRootCutoff)))
  let w (j p : ℕ) := strictBridgeEndpointApprox (x j) p
  let z (j p : ℕ) : closedChamber (m j+1) := ⟨(w j p).val,(w j p).property.monotone⟩
  have hChoose (j : ℕ) : ∃ p : ℕ,
      HasSquareRootDysonEmpirical (ζ j) (w j p).val ∧
      dist (e (F j (z j p))) (e (F j (x j))) < δ j := by
    have hZ : Tendsto (z j) atTop (𝓝 (x j)) :=
      tendsto_subtype_rng.mpr (tendsto_strictBridgeEndpointApprox (x j))
    have hT := ((e.continuous.comp (hF j)).tendsto (x j)).comp hZ
    exact ((eventually_squareRootDysonEmpirical_strictBridgeEndpointApprox (x j) (hx j) (hδ j)).and
      ((Metric.tendsto_nhds.mp hT) (δ j) (hδ j))).exists
  choose p hpEmp hpDist using hChoose
  have hS := hStrict ζ (fun j => w j (p j)) hζ hpEmp
  have hSe := (e.continuous.tendsto ν).comp hS
  apply e.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hErr := hδT.add (tendsto_iff_dist_tendsto_zero.mp hSe)
  rw [zero_add] at hErr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hErr
  exact (dist_triangle _ (e (F j (z j (p j)))) _).trans
    (add_le_add_right (by rw [dist_comm]; exact (hpDist j).le) _)

end
end AggarwalHuang
