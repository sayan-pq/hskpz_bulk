module

public import HalfSpaceKPZ.Probability.PoissonPolygonalMoment
public import HalfSpaceKPZ.Polymer.RankedPathCompactOpen

/-! # Compact-open tightness and weak convergence of polygonal Poisson drivers -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The finite family of centered polygonal drivers on the compact-open
path space. Negative times use the value at zero. -/
@[expose] def poissonCenteredRankedDriver {Ω : Type*} {d : ℕ} (N : ℕ)
    (Z : Fin (d+1) → ℕ → Ω → ℕ) (ω : Ω) : C(Fin (d+1) × ℝ,ℝ) where
  toFun x := poissonCenteredPolygonal N (Z x.1) (max 0 x.2) ω
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun i ↦
    (continuous_poissonCenteredPolygonal N (Z i) ω).comp (continuous_const.max continuous_id)

theorem measurable_poissonCenteredRankedDriver {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (N : ℕ)
    (Z : Fin (d+1) → ℕ → Ω → ℕ) (mZ : ∀ i j, Measurable (Z i j)) :
    Measurable (poissonCenteredRankedDriver N Z) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have h (j : ℤ) : Measurable (poissonCenteredGrid N (Z x.1) j) := by
    unfold poissonCenteredGrid
    exact ((((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp (mZ x.1 j.toNat)).sub_const _).div_const _)
  change Measurable (fun ω ↦ poissonCenteredPolygonal N (Z x.1) (max 0 x.2) ω)
  unfold poissonCenteredPolygonal linearInterpolate
  exact (h _).add (measurable_const.mul ((h _).sub (h _)))

/-- The uniform eighth increment estimate in compact-open path coordinates. -/
theorem moment_poissonCenteredRankedDriver_law {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} {μ : Measure Ω} (hN : 0 < N) (Z : Fin (d+1) → ℕ → Ω → ℕ)
    (mZ : ∀ i j, Measurable (Z i j))
    (hMono : ∀ i, ∀ᵐ ω ∂μ, Monotone (fun j ↦ Z i j ω))
    (hInc : ∀ i j k, j ≤ k →
      HasLaw (fun ω ↦ Z i k ω-Z i j ω) (poissonMeasure ((k-j:ℕ):ℝ≥0)) μ)
    (i : Fin (d+1)) (s t : ℝ) :
    let P := μ.map (poissonCenteredRankedDriver N Z)
    let F (f : C(Fin (d+1) × ℝ,ℝ)) := (f (i,s)-f (i,t))^8
    Integrable F P ∧ (∫ f, F f ∂P) ≤ (2145:ℝ)^8*dist s t^4 := by
  intro P F
  have mF : Measurable F :=
    ((ContinuousMap.measurable_eval (i,s)).sub (ContinuousMap.measurable_eval (i,t))).pow_const _
  have hMom := moment_poissonCenteredPolygonal hN (Z i) (mZ i) (hMono i) (hInc i)
    (le_max_left 0 s) (le_max_left 0 t)
  have mD := measurable_poissonCenteredRankedDriver N Z mZ
  refine ⟨(integrable_map_measure mF.aestronglyMeasurable mD.aemeasurable).mpr hMom.1,?_⟩
  rw [show P = μ.map (poissonCenteredRankedDriver N Z) from rfl,
    integral_map mD.aemeasurable mF.aestronglyMeasurable]
  refine hMom.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hMax : dist (max 0 s) (max 0 t) ≤ dist s t := by
    simpa only [NNReal.coe_one,one_mul,id_eq] using (LipschitzWith.id.const_max (0:ℝ)).dist_le_mul s t
  exact pow_le_pow_left₀ dist_nonneg hMax _

/-- Once the finite-dimensional laws have converged, the Poisson
polygonal family converges on the entire compact-open path space. -/
theorem tendsto_poissonCenteredRankedDriverLaw_of_fdd
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (μ : ℕ → ProbabilityMeasure Ω) (Z : ℕ → Fin (d+1) → ℕ → Ω → ℕ)
    (mZ : ∀ n i j, Measurable (Z n i j))
    (hMono : ∀ n i, ∀ᵐ ω ∂(μ n : Measure Ω), Monotone (fun j ↦ Z n i j ω))
    (hInc : ∀ n i j k, j ≤ k →
      HasLaw (fun ω ↦ Z n i k ω-Z n i j ω) (poissonMeasure ((k-j:ℕ):ℝ≥0)) (μ n : Measure Ω))
    {ν : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ)}
    (hFDD : ∀ S : Finset (Fin (d+1) × ℝ),
      Tendsto (fun n ↦ ((μ n).map (poissonCenteredRankedDriver (N n) (Z n))).map
        (fun f ↦ S.restrict (⇑f))) atTop (𝓝 (ν.map (fun f ↦ S.restrict (⇑f))))) :
    Tendsto (fun n ↦ (μ n).map (poissonCenteredRankedDriver (N n) (Z n))) atTop (𝓝 ν) := by
  apply tendsto_rankedPaths_of_eighthMoment_of_finset_weakLimit (C := (2145:ℝ)^8) (by positivity) ?_ hFDD
  intro n i s t
  rw [ProbabilityMeasure.toMeasure_map]
  exact moment_poissonCenteredRankedDriver_law (hN n) (Z n) (mZ n) (hMono n) (hInc n) i s t

end HalfSpaceKPZ.Polymer
