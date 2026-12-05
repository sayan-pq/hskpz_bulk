module

public import HalfSpaceKPZ.Polymer.OConnellYorRankOneFiniteKernel
public import HalfSpaceKPZ.Polymer.OConnellYorFiniteRankedTodaKernels

/-! # The finite-start Feynman–Kac law of the sampled triangle restart -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Recursive finite-start kernel with the one-line Brownian law at its base. -/
@[expose] def oyGiventalTriangleRestartKernel : (n : ℕ) →
    Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))
  | 0 => oyRankOneFiniteKernel
  | n+1 => (oyGiventalFiniteUpperKernel n (oyGiventalTriangleRestartKernel n)).map oyGiventalClampFuture

instance isMarkovKernel_oyGiventalTriangleRestartKernel (n : ℕ) :
    IsMarkovKernel (oyGiventalTriangleRestartKernel n) := by
  induction n with
  | zero => exact isMarkovKernel_oyRankOneFiniteKernel
  | succ n ih =>
    let _ := ih
    let _ := isMarkovKernel_oyGiventalFiniteUpperKernel n (oyGiventalTriangleRestartKernel n)
    exact Kernel.IsMarkovKernel.map _ (measurable_oyGiventalClampFuture (n+1))

private abbrev Driver := C(ℝ≥0,ℝ)

/-- With one line, the finite-start Feynman–Kac weight and its ground
state are both constant. -/
theorem oyRankOneFiniteKernel_stoppedFeynmanKac :
    OYFiniteStartStoppedFeynmanKac 0 oyRankOneFiniteKernel := by
  intro T _ z f mf
  let F (w : Fin 1 → C(ℝ,ℝ)) := f (fun i ↦ oyPathWindowStop T (w i))
  have mF : Measurable F :=
    mf.comp (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp (measurable_pi_apply i))
  have mY : Measurable (oyRankOneFiniteDriver (z 0)) :=
    measurable_oyRankOneFiniteDriver.comp measurable_prodMk_left
  rw [oyRankOneFiniteKernel_apply,lintegral_map mF mY]
  simp only [oyTodaWhittakerGroundState_rankOne,brownianTodaRealWeight,Finset.univ_eq_empty,
    Finset.prod_empty,ENNReal.ofReal_one,inv_one,one_mul]
  let E := MeasurableEquiv.funUnique (Fin 1) Driver
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin 1 ↦ brownianPathLaw)) brownianPathLaw :=
    measurePreserving_funUnique brownianPathLaw (Fin 1)
  let G (p : Driver) := F (oyRankOneFiniteDriver (z 0) p)
  have mG : Measurable G := mF.comp mY
  change (∫⁻ p, G p ∂brownianPathLaw) =
    ∫⁻ p : Fin 1 → Driver, f (fun i ↦ oyPathWindowStop T (oyBrownianStartedPath (z i) (p i)))
      ∂Measure.pi (fun _ ↦ brownianPathLaw)
  conv_lhs => rw [←hE.map_eq,lintegral_map mG E.measurable]
  apply lintegral_congr
  intro p
  apply congrArg f
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

/-- The deterministic triangle restart followed by the normalized
Whittaker triangle sampling gives the stopped Toda density at every width. -/
theorem oyGiventalTriangleRestartKernel_stoppedFeynmanKac (n : ℕ) :
    OYFiniteStartStoppedFeynmanKac n (oyGiventalTriangleRestartKernel n) := by
  induction n with
  | zero => exact oyRankOneFiniteKernel_stoppedFeynmanKac
  | succ n ih => exact (oyGiventalFiniteUpperKernel_stoppedFeynmanKac _ ih).clampFuture

theorem oyGiventalTriangleRestartKernel_mixedStepLaw (n : ℕ) :
    OYGiventalMixedStepLaw n (oyGiventalTriangleRestartKernel n) :=
  oyGiventalMixedStepLaw_of_stoppedFeynmanKac _ (oyGiventalTriangleRestartKernel_stoppedFeynmanKac n)

end HalfSpaceKPZ.Polymer
