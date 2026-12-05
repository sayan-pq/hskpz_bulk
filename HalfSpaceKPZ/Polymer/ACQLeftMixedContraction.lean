module

public import HalfSpaceKPZ.Polymer.ACQSaddleSineResidues
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Cauchy contractions adjacent to sine residues -/

public section

open Complex Filter Finset Matrix
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The Mellin part of one edge in a contour Fredholm cycle. -/
@[expose] noncomputable def mellinSineWeight (F : ℂ → ℂ) (v w : ℂ) : ℂ :=
  ((Real.pi:ℂ)/sin ((Real.pi:ℂ)*(v-w)))*(F w/F v)

/-- The sine residue weight before the Cauchy resolvent is attached. -/
@[expose] noncomputable def mellinSineResidueWeight (F : ℂ → ℂ) (v : ℂ) (m : ℕ) : ℂ :=
  (-1:ℂ)^(m+1)*(F (v+(m:ℂ))/F v)

/-- The Cauchy matrix after varying just one incoming contour point. -/
@[expose] noncomputable def movingCauchyColumn {n : ℕ} (w v : Fin (n+1) → ℂ)
    (j : Fin (n+1)) (x : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i k ↦ (w i-Function.update v j x k)⁻¹

end HalfSpaceKPZ.Polymer
