module

public import HalfSpaceKPZ.Polymer.LandscapeCompactRewardDeconvolution
public import HalfSpaceKPZ.Polymer.LandscapeBrownianStationaryScaling
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Brownian input has nonvanishing finite-dimensional characteristic functions -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem hasGaussianLaw_process_finiteVector {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (h : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω (i : ι) ↦ X i ω) P := by
  classical
  let I : Finset ι := Finset.univ
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi (fun i ↦
    ContinuousLinearMap.proj (⟨i,Finset.mem_univ i⟩ : I))
  exact (h.hasGaussianLaw I).map_fun L

private theorem hasGaussianLaw_twoSidedBrownian_finiteVector (k : ℕ) (x : Fin k → ℝ) :
    HasGaussianLaw (fun p (i : Fin k) ↦ twoSidedBrownianPath p (x i)) brownianPathPairLaw := by
  let R (p : BrownianPathPair) (i : Fin k) := twoSidedBrownianPath p ((x i).toNNReal : ℝ)
  let S (p : BrownianPathPair) (i : Fin k) := twoSidedBrownianPath p (-((-(x i)).toNNReal : ℝ))
  have hR : HasGaussianLaw R brownianPathPairLaw := hasGaussianLaw_process_finiteVector
    (isBrownianReal_twoSidedBrownianPath_nonneg.toIsPreBrownianReal.isGaussianProcess.comp_right (fun i ↦ (x i).toNNReal))
  have hS : HasGaussianLaw S brownianPathPairLaw := hasGaussianLaw_process_finiteVector
    (isBrownianReal_twoSidedBrownianPath_nonpos.toIsPreBrownianReal.isGaussianProcess.comp_right (fun i ↦ (-(x i)).toNNReal))
  have hI : IndepFun R S brownianPathPairLaw :=
    indepFun_twoSidedBrownianPath_branches.comp
      (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply (x i).toNNReal)
      (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply (-(x i)).toNNReal)
  apply (hI.hasGaussianLaw hR hS).fun_add.congr
  apply ae_of_all
  intro p
  funext i
  change R p i+S p i = twoSidedBrownianPath p (x i)
  by_cases hx : 0 ≤ x i
  · simp only [R,S,Real.coe_toNNReal _ hx,Real.toNNReal_of_nonpos (neg_nonpos.mpr hx),NNReal.coe_zero,
      neg_zero,twoSidedBrownianPath_zero,add_zero]
  · have hx' : x i ≤ 0 := le_of_not_ge hx
    simp only [R,S,Real.toNNReal_of_nonpos hx',Real.coe_toNNReal _ (neg_nonneg.mpr hx'),NNReal.coe_zero,
      neg_neg,twoSidedBrownianPath_zero,zero_add]

/-- Independently sampled variance-two Brownian initial heights with fixed
linear drift have nonvanishing characteristic function at every finite
vector of source evaluations, including repeated or zero source points. -/
theorem charFun_landscapeBrownianStartPath_finite_nonzero (drift : ℝ)
    (k : ℕ) (x : Fin k → ℝ) (t : EuclideanSpace ℝ (Fin k)) :
    charFun ((brownianPathPairLaw.toProbabilityMeasure.map (landscapeBrownianStartPath drift)).toMeasure.map
      (fun g ↦ WithLp.toLp 2 (fun i ↦ g (x i)))) t ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin k)
  let W (p : BrownianPathPair) : E := WithLp.toLp 2 (fun i ↦ √2*twoSidedBrownianPath p (x i))
  let d : E := WithLp.toLp 2 (fun i ↦ drift*x i)
  let R (g : C(ℝ,ℝ)) : E := WithLp.toLp 2 (fun i ↦ g (x i))
  have mR : Measurable R := (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦
    ContinuousMap.measurable_eval (x i))
  have hW : HasGaussianLaw W brownianPathPairLaw :=
    ((hasGaussianLaw_twoSidedBrownian_finiteVector k x).fun_smul √2).toLp_pi 2
  have := hW.isGaussian_map
  have mW : Measurable W := (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval (x i)).comp measurable_twoSidedBrownianPath).const_mul _)
  let T : E → E := fun v ↦ v+d
  have mT : Measurable T := measurable_id.add_const _
  have hComp : R ∘ landscapeBrownianStartPath drift = T ∘ W := by
    funext p
    rfl
  simp only [ProbabilityMeasure.toMeasure_map]
  change charFun ((brownianPathPairLaw.map (landscapeBrownianStartPath drift)).map R) t ≠ 0
  rw [Measure.map_map mR (measurable_landscapeBrownianStartPath drift),hComp,
    ← Measure.map_map mT mW]
  change charFun ((brownianPathPairLaw.map W).map (fun v ↦ v+d)) t ≠ 0
  rw [IsGaussian.charFun_eq]
  exact Complex.exp_ne_zero _

/-- Equality of compact Brownian reward marginals already determines the
sheet law, without retaining the Brownian input in the observation. -/
theorem landscapeUnitSheet_law_eq_of_compactBrownianMaxRewards_eq
    (drift : ℝ) (μ₁ μ₂ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hEq : ∀ (k : ℕ) (x y : Fin k → ℝ) (n : ℕ),
      let ν := brownianPathPairLaw.toProbabilityMeasure.map (landscapeBrownianStartPath drift)
      let δ := ((n:ℝ)+1)⁻¹
      (ν.prod μ₁).map (landscapeCompactInitialMaxRewards (fun i ↦ x i-δ) (fun i ↦ x i+δ) y) =
        (ν.prod μ₂).map (landscapeCompactInitialMaxRewards (fun i ↦ x i-δ) (fun i ↦ x i+δ) y)) : μ₁ = μ₂ :=
  landscapeUnitSheet_law_eq_of_compactInitialMaxRewards_eq _ μ₁ μ₂
    (charFun_landscapeBrownianStartPath_finite_nonzero drift) hEq

end HalfSpaceKPZ.Polymer
