module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankSemigroup
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFilter
public import HalfSpaceKPZ.Polymer.OConnellYorRankedGiventalRestart
public import HalfSpaceKPZ.Polymer.OConnellYorTodaDynamics
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # One observed grid step of adjacent-rank Toda insertion -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The state space of the adjacent visible and hidden rows. -/
abbrev OYGiventalRows (n : ℕ) := (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)

/-- The upper-row readout of the actual Brownian environment. -/
@[expose] def oyGiventalObservedUpper (n : ℕ) (t : ℝ) (ω : OYBrownianSample) (i : Fin (n+2)) : ℝ :=
  oyRankedLogPartition (n+1) 1 (oyBrownianLines ω) i t

/-- A finite table of the observed upper rows. -/
@[expose] def oyGiventalObservedTable (n : ℕ) {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ))
    (ω : OYBrownianSample) (j : Fin (k+1)) : Fin (n+2) → ℝ := oyGiventalObservedUpper n (t j).val ω

private theorem measurable_oyGiventalDriverLines : Measurable oyBrownianLines :=
  Measurable.of_eval fun i ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply i)

theorem measurable_oyGiventalObservedUpper (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Measurable (oyGiventalObservedUpper n t) := by
  let τ : Ioi (0:ℝ) := ⟨t,ht⟩
  let X := oyRankedPath (n+1) 1 ∘ oyBrownianLines
  have mX : Measurable X := (measurable_oyRankedPath (n+1) 1).comp measurable_oyGiventalDriverLines
  apply Measurable.of_eval
  intro i
  change Measurable (fun ω ↦ X ω i τ)
  have mi : Measurable (fun ω ↦ X ω i) := (measurable_pi_apply i).comp mX
  exact (ContinuousMap.measurable_eval τ).comp mi

theorem measurable_oyGiventalObservedLower (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Measurable (oyGiventalObservedLower n t) := by
  let f (ω : OYBrownianSample) (j : ℕ) := oyBrownianLines ω (j+1)
  let τ : Ioi (0:ℝ) := ⟨t,ht⟩
  have m : Measurable f :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (j+1)).comp measurable_oyGiventalDriverLines
  let X := oyRankedPath n 1 ∘ f
  have mX : Measurable X := (measurable_oyRankedPath n 1).comp m
  apply Measurable.of_eval
  intro i
  change Measurable (fun ω ↦ X ω i τ)
  have mi : Measurable (fun ω ↦ X ω i) := (measurable_pi_apply i).comp mX
  exact (ContinuousMap.measurable_eval τ).comp mi

theorem measurable_oyGiventalObservedTable (n : ℕ) {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) :
    Measurable (oyGiventalObservedTable n t) :=
  Measurable.of_eval fun j ↦ measurable_oyGiventalObservedUpper n (t j).property

/-- The upper Doob transition from the Whittaker ground state. -/
@[expose] def oyGiventalUpperTransition (n : ℕ) (T : ℝ≥0) :
    Kernel (Fin (n+2) → ℝ) (Fin (n+2) → ℝ) :=
  (Kernel.const _ volume).withDensity (fun x y ↦ ENNReal.ofReal
    (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x y))

theorem measurable_oyGiventalUpperTransitionDensity (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    Measurable (fun p : (Fin (n+2) → ℝ) × (Fin (n+2) → ℝ) ↦
      brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T p.1 p.2) := by
  unfold brownianTodaHTransition
  exact ((measurable_oyTodaWhittakerGroundState.comp measurable_snd).div
    (measurable_oyTodaWhittakerGroundState.comp measurable_fst)).mul
      (measurable_brownianTodaTransitionDensity hT oyTodaHamiltonian)

theorem oyGiventalUpperTransition_apply (n : ℕ) {T : ℝ≥0} (hT : 0 < T) (x : Fin (n+2) → ℝ) :
    oyGiventalUpperTransition n T x = volume.withDensity (fun y ↦ ENNReal.ofReal
      (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x y)) := by
  rw [oyGiventalUpperTransition,
    Kernel.withDensity_apply _ (measurable_oyGiventalUpperTransitionDensity n hT).ennreal_ofReal,
    Kernel.const_apply]

theorem measurable_oyGiventalInsertionEndpoint_joint (n : ℕ) (T : ℝ≥0) :
    Measurable (fun p : (Fin (n+2) → ℝ) × ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) ↦
      oyGiventalFiniteInsertionEndpoint n T p.1 p.2) := by
  let D := (Fin (n+2) → ℝ) × ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ))
  let Q (p : D) := (p.1,p.2.1,p.2.2.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩)
  have mQ : Measurable Q := measurable_fst.prodMk (measurable_snd.fst.prodMk
    ((ContinuousMap.continuous_precomp _).measurable.comp measurable_snd.snd))
  let U (p : D) : Fin (n+2) → C(ℝ,ℝ) := oyGiventalFiniteInsertion (n+1) (Q p).1 (Q p).2.1 (Q p).2.2
  have mUpper : Measurable U :=
    (continuous_oyGiventalFiniteInsertion (n+1)).measurable.comp mQ
  have mU : Measurable (fun (p : D) (i : Fin (n+2)) ↦ (U p i) (T:ℝ)) := by
    apply Measurable.of_eval
    intro i
    have mUi : Measurable (fun p : D ↦ U p i) := (measurable_pi_apply i).comp mUpper
    exact (ContinuousMap.measurable_eval (T:ℝ)).comp mUi
  have mL : Measurable (fun (p : D) (i : Fin (n+1)) ↦ p.2.1 i (T:ℝ)) := by
    apply Measurable.of_eval
    intro i
    have mLi : Measurable (fun p : D ↦ p.2.1 i) := (measurable_pi_apply i).comp measurable_snd.fst
    exact (ContinuousMap.measurable_eval (T:ℝ)).comp mLi
  exact mU.prodMk mL

theorem measurable_oyGiventalInsertionEndpoint (n : ℕ) (T : ℝ≥0) (x : Fin (n+2) → ℝ) :
    Measurable (oyGiventalFiniteInsertionEndpoint n T x) := by
  let F (p : (Fin (n+2) → ℝ) × ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ))) :=
    oyGiventalFiniteInsertionEndpoint n T p.1 p.2
  have mF : Measurable F := measurable_oyGiventalInsertionEndpoint_joint n T
  change Measurable (F ∘ Prod.mk x)
  exact mF.comp measurable_prodMk_left

/-- Given the current two rows, run the lower Toda path independently
of a fresh Brownian input and insert it into the upper row. -/
@[expose] def oyGiventalEndpointStep (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) (T : ℝ≥0) :
    Kernel (OYGiventalRows n) (OYGiventalRows n) :=
  ((Kernel.deterministic Prod.fst measurable_fst).prod
    ((P.comap Prod.snd measurable_snd).prod (Kernel.const _ brownianPathLaw))).map
    (fun p ↦ oyGiventalFiniteInsertionEndpoint n T p.1 p.2)

theorem isMarkovKernel_oyGiventalEndpointStep (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (T : ℝ≥0) :
    IsMarkovKernel (oyGiventalEndpointStep n P T) := by
  unfold oyGiventalEndpointStep
  exact Kernel.IsMarkovKernel.map _ (measurable_oyGiventalInsertionEndpoint_joint n T)

theorem oyGiventalEndpointStep_apply (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P] (T : ℝ≥0)
    (z : OYGiventalRows n) :
    oyGiventalEndpointStep n P T z =
      ((P z.2).prod brownianPathLaw).map (oyGiventalFiniteInsertionEndpoint n T z.1) := by
  have m := measurable_oyGiventalInsertionEndpoint_joint n T
  rw [oyGiventalEndpointStep,Kernel.map_apply _ m,Kernel.prod_apply,Kernel.deterministic_apply,
    Kernel.prod_apply,Kernel.comap_apply,Kernel.const_apply]
  apply Measure.ext_of_lintegral
  intro f mf
  have m₁ : Measurable (fun p : (Fin (n+2) → ℝ) × ((Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) ↦
      f (oyGiventalFiniteInsertionEndpoint n T p.1 p.2)) := mf.comp m
  have m₂ := measurable_oyGiventalInsertionEndpoint n T z.1
  rw [lintegral_map mf m,lintegral_prod _ m₁.aemeasurable,lintegral_dirac',lintegral_map mf m₂]
  exact m₁.lintegral_prod_right'

/-- The stochastic restart interface for the actual rows. Conditional
on a finite upper history and the lower row at its last time, the
next two rows are obtained by the exact deterministic insertion with
an independent future Brownian input and the finite-start lower law. -/
@[expose] def ActualOYGiventalGridRestartAtRank (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) : Prop :=
  ∀ (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)), StrictMono t →
    ∀ (u : Ioi (0:ℝ)), t (Fin.last k) < u →
      let R (ω : OYBrownianSample) := (oyGiventalObservedTable n t ω,
        oyGiventalObservedLower n (t (Fin.last k)).val ω)
      let S (ω : OYBrownianSample) := (oyGiventalObservedUpper n u.val ω,oyGiventalObservedLower n u.val ω)
      let last (p : (Fin (k+1) → (Fin (n+2) → ℝ)) × (Fin (n+1) → ℝ)) := (p.1 (Fin.last k),p.2)
      oyBrownianLaw.map (fun ω ↦ (R ω,S ω)) = (oyBrownianLaw.map R).compProd
        ((oyGiventalEndpointStep n P (u.val-(t (Fin.last k)).val).toNNReal).comap last
          (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd))

/-- The upper row only needs a branching identity at arbitrarily
small positive times. No observation density is assumed here. -/
@[expose] def ActualOYGiventalEarlyBranchAtRank (n : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ s : Ioo (0:ℝ) a,
    oyBrownianLaw.map (fun ω ↦ (oyGiventalObservedUpper n s.val ω,oyGiventalObservedLower n s.val ω)) =
      (oyBrownianLaw.map (oyGiventalObservedUpper n s.val)).compProd (oyGiventalRankHiddenKernel n)

end HalfSpaceKPZ.Polymer
