module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridInduction
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # The finite-start candidate upper path kernel from geometric insertion -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The full upper path from an initial row, a lower path, and one
independent Brownian driver. -/
@[expose] def oyGiventalFiniteInsertionPath (n : ℕ) (x : Fin (n+2) → ℝ)
    (p : (Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) : Fin (n+2) → C(ℝ,ℝ) :=
  oyGiventalFiniteInsertion (n+1) x p.1 (p.2.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩)

theorem measurable_oyGiventalFiniteInsertionPath (n : ℕ) :
    Measurable (fun p : (Fin (n+2) → ℝ) × ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) ↦
      oyGiventalFiniteInsertionPath n p.1 p.2) :=
  (continuous_oyGiventalFiniteInsertion (n+1)).measurable.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((ContinuousMap.continuous_precomp _).measurable.comp measurable_snd.snd)))

/-- At a finite upper start, mix the lower start by the Whittaker link
and evolve the lower process before inserting the independent driver. -/
@[expose] def oyGiventalFiniteUpperKernel (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) :
    Kernel (Fin (n+2) → ℝ) (Fin (n+2) → C(ℝ,ℝ)) :=
  ((Kernel.deterministic id measurable_id).prod
      ((P ∘ₖ oyGiventalRankHiddenKernel n).prod (Kernel.const _ brownianPathLaw))).map
    (fun p ↦ oyGiventalFiniteInsertionPath n p.1 p.2)

theorem isMarkovKernel_oyGiventalFiniteUpperKernel (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] :
    IsMarkovKernel (oyGiventalFiniteUpperKernel n P) := by
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel n) := isMarkovKernel_oyGiventalRankHiddenKernel n
  unfold oyGiventalFiniteUpperKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_oyGiventalFiniteInsertionPath n)

theorem oyGiventalFiniteUpperKernel_apply (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (x : Fin (n+2) → ℝ) :
    oyGiventalFiniteUpperKernel n P x =
      (((oyGiventalRankHiddenKernel n x).compProd P).snd.prod brownianPathLaw).map
        (oyGiventalFiniteInsertionPath n x) := by
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel n) := isMarkovKernel_oyGiventalRankHiddenKernel n
  have m := measurable_oyGiventalFiniteInsertionPath n
  rw [oyGiventalFiniteUpperKernel,Kernel.map_apply _ m,Kernel.prod_apply,Kernel.deterministic_apply,id_eq,
    Kernel.prod_apply,Kernel.const_apply,Kernel.comp_apply,← Measure.snd_compProd]
  apply Measure.ext_of_lintegral
  intro f mf
  have mF : Measurable (fun p : (Fin (n+2) → ℝ) × ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) ↦
      f (oyGiventalFiniteInsertionPath n p.1 p.2)) := mf.comp m
  have mX : Measurable (oyGiventalFiniteInsertionPath n x) := m.comp measurable_prodMk_left
  rw [lintegral_map mf m,lintegral_prod _ mF.aemeasurable,lintegral_dirac',lintegral_map mf mX]
  exact mF.lintegral_prod_right'

/-- The candidate finite-start path has the prescribed initial row. -/
theorem ae_oyGiventalFiniteUpperKernel_start (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (x : Fin (n+2) → ℝ) :
    ∀ᵐ p ∂oyGiventalFiniteUpperKernel n P x, ∀ i, p i 0 = x i := by
  rw [oyGiventalFiniteUpperKernel_apply]
  have m : Measurable (oyGiventalFiniteInsertionPath n x) :=
    (measurable_oyGiventalFiniteInsertionPath n).comp measurable_prodMk_left
  have mA : MeasurableSet {p : Fin (n+2) → C(ℝ,ℝ) | ∀ i, p i 0 = x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (show Measurable (fun p : Fin (n+2) → C(ℝ,ℝ) ↦ p i 0) from
        (ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i)) measurable_const
  apply (ae_map_iff m.aemeasurable mA).mpr
  exact ae_of_all _ fun p i ↦ oyGiventalFiniteInsertion_zero (n+1) x p.1 _ i

end HalfSpaceKPZ.Polymer
