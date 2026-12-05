module

public import HalfSpaceKPZ.Polymer.AiryCrossover

/-! # Real-Laplace normalization of the Airy crossover kernel -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The real-Laplace Airy kernel on the positive half-line, parametrized by
the multiplier of the centered stochastic heat equation partition function. -/
@[expose] noncomputable def airyRealLaplaceKernel (κ S x y : ℝ) : ℝ :=
  ∫ r : ℝ, (S/(S+exp (-κ*r))) * airyAi (x+r) * airyAi (y+r)

end HalfSpaceKPZ.Polymer
