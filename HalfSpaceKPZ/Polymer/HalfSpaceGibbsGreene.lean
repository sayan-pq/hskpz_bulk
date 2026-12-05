module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsArrayLaw
public import HalfSpaceKPZ.Polymer.GeometricRSKGreene

/-! # Greene products on the staggered half-space array -/

public section

open Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- The positive symmetric input rectangle underlying the actual Robin
triangle. Positivity of all bulk weights holds on a single full event. -/
@[expose] noncomputable def halfSpaceGibbsSymmetricInput (T : ℕ) {θ α : ℝ} (hα : 0 < θ+α)
    (ω : Environment) (hBulk : ∀ v, 0 < bulkWeight ω v) :
    GRSKRectangle ((2*(T:ℤ)).toNat+1) ((2*(T:ℤ)).toNat+1) :=
  fun p ↦ ⟨symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (p.1.val,p.2.val),by
    unfold symmetricWeights
    split_ifs
    · exact hBulk _
    · exact div_pos (boundaryWeight_pos hα _ _) two_pos
    · exact hBulk _⟩

end HalfSpaceKPZ.Polymer
