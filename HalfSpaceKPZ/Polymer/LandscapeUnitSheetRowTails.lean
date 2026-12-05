module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetOnePoint
public import HalfSpaceKPZ.Polymer.LandscapeNeighborGapFromMarginals
public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality

/-! # Centered point marginals and uniform row tails for SHE sheet limits -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Restoring the unit-time parabola to any evaluation in an actual sheet
limit gives exactly the GUE Tracy–Widom law. -/
theorem map_landscapeUnitSheet_centered_onePoint_eq_of_tendstoInDistribution
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hτ n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (hσ : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure)
    (x y : ℝ) : σ.toMeasure.map (fun f ↦ f (x,y)+(y-x)^2) = gueTracyWidomMeasure := by
  let E (f : C(ℝ × ℝ,ℝ)) := f (x,y)
  let P (v : ℝ) := v+(y-x)^2
  let N (v : ℝ) := v-(y-x)^2
  have mE : Measurable E := ContinuousMap.measurable_eval _
  have mP : Measurable P := measurable_id.add_const _
  have mN : Measurable N := measurable_id.sub_const _
  have h := map_landscapeUnitSheet_onePoint_eq_of_tendstoInDistribution Z mZ (fullSHEAiryCrossoverLaw Z)
    τ hτ hScale Y hY σ hσ x y
  change σ.toMeasure.map (P ∘ E) = _
  rw [← Measure.map_map mP mE,h,Measure.map_map mP mN]
  rw [show P ∘ N = id from funext fun v ↦ sub_add_cancel _ _,Measure.map_id]

/-- Uniform centered row tails are inherited by every realization of a
sheet with a common finite centered point marginal. -/
theorem uniformParabolicRowPointTails_of_sheetLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(ℝ × ℝ,ℝ)) (mX : Measurable X)
    {σ : Measure C(ℝ × ℝ,ℝ)} (hX : μ.map X = σ)
    (x : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hPoint : ∀ y : ℝ, σ.map (fun f ↦ f (x,y)+(y-x)^2) = ν) :
    UniformParabolicRowPointTails μ x (fun y ω ↦ X ω (x,y)) := by
  have hM (y : ℝ) : Measurable (fun f : C(ℝ × ℝ,ℝ) ↦ f (x,y)+(y-x)^2) :=
    (ContinuousMap.measurable_eval _).add_const _
  refine uniformParabolicRowPointTails_of_map_eq μ x (fun y ω ↦ X ω (x,y)) ν
    (fun y ↦ (hM y).comp mX) (fun y ↦ ?_)
  change μ.map ((fun f : C(ℝ × ℝ,ℝ) ↦ f (x,y)+(y-x)^2) ∘ X) = ν
  rw [← Measure.map_map (hM y) mX,hX,hPoint y]

end HalfSpaceKPZ.Polymer
