module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLog
import Mathlib.Probability.Independence.InfinitePi

/-! # The original ranked law under the coalescing common-noise coupling -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Restricting the independent Brownian lines to any deterministic
translated half-line preserves the original environment law. -/
theorem measurePreserving_oyBrownianSample_shift (d : ℕ) :
    MeasurePreserving (fun ω : OYBrownianSample ↦ fun j : ℕ ↦ ω (d+j)) oyBrownianLaw oyBrownianLaw := by
  have hMeas : Measurable (fun ω : OYBrownianSample ↦ fun j : ℕ ↦ ω (d+j)) :=
    Measurable.of_eval (fun j ↦ measurable_pi_apply (d+j))
  apply HasLaw.measurePreserving _ hMeas
  have hInd : iIndepFun (fun j (ω : OYBrownianSample) ↦ ω j) oyBrownianLaw :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hShift := hInd.precomp (g := fun j : ℕ ↦ d+j) (fun i j h ↦ Nat.add_left_cancel h)
  have hMarg (j : ℕ) : HasLaw (fun ω : OYBrownianSample ↦ ω (d+j)) brownianPathPairLaw oyBrownianLaw :=
    ⟨(measurable_pi_apply (d+j)).aemeasurable,Measure.infinitePi_map_eval _ (d+j)⟩
  exact hShift.hasLaw_infinitePi hMarg hMeas.aemeasurable

/-- For each discretization the common-noise and shifted-strip realization
has exactly the original finite ranked OY path law. -/
theorem hasLaw_oyRankedPath_shiftedCommonNoise {N : ℕ} (hN : 0 < N)
    (n d : ℕ) (β : ℝ) :
    HasLaw (fun ω ↦ oyRankedPath n β
      (fun j ↦ oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (d+j)))
      (oyRankedPathLaw n β) whiteNoiseLaw := by
  have hB : Measurable oyBrownianLines :=
    Measurable.of_eval (fun j ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply j))
  have hRanked : HasLaw (oyRankedPath n β ∘ oyBrownianLines) (oyRankedPathLaw n β) oyBrownianLaw :=
    ⟨((measurable_oyRankedPath n β).comp hB).aemeasurable,rfl⟩
  exact hRanked.comp ((measurePreserving_oyBrownianSample_shift d).comp_hasLaw
    (hasLaw_oyWhiteNoiseSample.comp (measurePreserving_oyDiffusiveNoiseReindex hN).hasLaw))

end HalfSpaceKPZ.Polymer
