module

public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionChart
public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionLimit
public import HalfSpaceKPZ.Probability.CompactCoupledEvaluation

/-! # Compact-uniform Airy edge stability under deletion of one driver -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The first finitely many paths restricted to a closed spatial window. -/
@[expose] def brownianMelonRankWindow (m : ℕ) (l r : ℝ) (f : ℕ → C(ℝ,ℝ)) :
    C(Fin (m+1) × Icc l r,ℝ) :=
  (restrictRankedPaths m f).comp
    ⟨fun p ↦ (p.1,p.2.val),continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)⟩

theorem continuous_restrictRanks (m : ℕ) : Continuous (restrictRankedPaths m) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := (ℕ → C(ℝ,ℝ)) × (Fin (m+1) × ℝ)
  have c : Continuous fun p : X ↦ p.1 p.2.1.val := by
    let E (q : (ℕ → C(ℝ,ℝ)) × Fin (m+1)) := q.1 q.2.val
    have cE : Continuous E := continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i.val
    exact cE.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact continuous_eval.comp (c.prodMk (continuous_snd.comp continuous_snd))

end HalfSpaceKPZ.Polymer
