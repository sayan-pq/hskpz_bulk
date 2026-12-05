module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonCoalescingBridge
public import HalfSpaceKPZ.Polymer.OConnellYorBinomialWeightedAtoms

/-! # Exact one-cut binomial ensemble of a consecutive Poisson bridge -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Reflecting a level array and reversing its labels preserves its Vandermonde. -/
theorem det_vandermonde_reflect_reverse {m : ℕ} (x : Fin m → ℝ) (a : ℝ) :
    (Matrix.vandermonde fun i ↦ a-x i.rev).det = (Matrix.vandermonde x).det := by
  let D := Σ i : Fin m, ↥(Finset.Ioi i)
  let U := {p : Fin m × Fin m // p.1 < p.2}
  let e₁ : D ≃ U :=
    { toFun := fun p ↦ ⟨(p.1,p.2.val),Finset.mem_Ioi.mp p.2.property⟩
      invFun := fun p ↦ ⟨p.val.1,⟨p.val.2,Finset.mem_Ioi.mpr p.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : U ≃ U :=
    { toFun := fun p ↦ ⟨(p.val.2.rev,p.val.1.rev),Fin.rev_lt_rev.mpr p.property⟩
      invFun := fun p ↦ ⟨(p.val.2.rev,p.val.1.rev),Fin.rev_lt_rev.mpr p.property⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (Fin.rev_rev p.val.1) (Fin.rev_rev p.val.2))
      right_inv := fun p ↦ Subtype.ext (Prod.ext (Fin.rev_rev p.val.1) (Fin.rev_rev p.val.2)) }
  let e := e₁.trans (e₂.trans e₁.symm)
  have hD (y : Fin m → ℝ) : (Matrix.vandermonde y).det = ∏ p : D, (y p.2.val-y p.1) := by
    rw [Matrix.det_vandermonde,Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.prod_coe_sort (Finset.Ioi i) fun j ↦ y j-y i).symm
  rw [hD,hD]
  apply Fintype.prod_equiv e
  intro p
  change a-x p.2.val.rev-(a-x p.1.rev) = x p.1.rev-x p.2.val.rev
  ring

end HalfSpaceKPZ.Polymer
