module

public import HalfSpaceKPZ.Polymer.LandscapeCompactInitialRewards
public import HalfSpaceKPZ.Polymer.LandscapeSheetIdentification
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Identifying a unit-sheet law from compact rewards with the input retained -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem tendsto_compactRewardInterval_shrinking {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 ≤ δ n)
    (x : ℝ) (f : C(ℝ,ℝ)) :
    Tendsto (fun n ↦ sSup (f '' Icc (x-δ n) (x+δ n))) atTop (𝓝 (f x)) := by
  have hUnit (v : Unit → ℝ) : finiteTerminalMaximum v = v () := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty v (fun i _ ↦ by cases i; exact le_rfl)
    · exact Finset.le_sup' v (Finset.mem_univ ())
  simpa only [terminalBlockMaximum,hUnit,sub_zero] using
    tendsto_terminalBlockMaximum_shrinking (ι := Unit) hδ hpos (fun _ ↦ x) (fun _ ↦ 0) f

end HalfSpaceKPZ.Polymer
