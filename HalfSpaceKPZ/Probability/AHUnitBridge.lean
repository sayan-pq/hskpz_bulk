module

public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling
public import HalfSpaceKPZ.Probability.BrownianScaling
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Brownian laws on the unit interval -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ

abbrev AHUnitTime := Icc (0:ℝ) 1
abbrev AHUnitPath := C(AHUnitTime,ℝ)

/-- The linear time change from the unit interval to the first `T`
units of a nonnegative-time path. -/
@[expose] def ahUnitReadout (T : ℝ≥0) (f : C(ℝ≥0,ℝ)) : AHUnitPath :=
  ⟨fun t ↦ f (T*(t.val.toNNReal)),by fun_prop⟩

theorem measurable_ahUnitReadout (T : ℝ≥0) : Measurable (ahUnitReadout T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ ContinuousMap.measurable_eval (T*t.val.toNNReal)

/-- The Brownian motion law restricted to the unit interval. -/
@[expose] def ahBrownianUnitLaw : Measure AHUnitPath := brownianPathLaw.map (ahUnitReadout 1)

instance : IsProbabilityMeasure ahBrownianUnitLaw := inferInstanceAs
  (IsProbabilityMeasure (brownianPathLaw.map (ahUnitReadout 1)))

theorem ahBrownianUnitLaw_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (t : ι → AHUnitTime) (a : ι → ℝ) :
    ahBrownianUnitLaw.map (fun p ↦ ∑ i, a i*p (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (a i*a j)*min (t i).val (t j).val).toNNReal := by
  classical
  let v (i : ι) := (t i).val.toNNReal
  let B (s : ℝ≥0) (ω : C(ℝ≥0,ℝ)) := ω s
  let X (i : ι) (ω : C(ℝ≥0,ℝ)) := B (v i) ω
  let Y (ω : C(ℝ≥0,ℝ)) := ∑ i, a i*X i ω
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hY : HasGaussianLaw Y brownianPathLaw := by
    let U (_ : Unit) := Y
    suffices hU : IsGaussianProcess U brownianPathLaw from hU.hasGaussianLaw_eval ()
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro _
    let S := Finset.univ.image v
    let j (i : ι) : S := ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
    let C : (S → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∑ i, a i*f (j i)
        map_add' := fun f g ↦ by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    let CL : (S → ℝ) →L[ℝ] ℝ :=
      ⟨C,continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply (j i))⟩
    exact ⟨S,CL,fun _ ↦ rfl⟩
  have mF : Measurable (fun p : AHUnitPath ↦ ∑ i, a i*p (t i)) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (ContinuousMap.measurable_eval _)
  rw [ahBrownianUnitLaw,Measure.map_map mF (measurable_ahUnitReadout 1)]
  have he : (fun p : AHUnitPath ↦ ∑ i, a i*p (t i)) ∘ ahUnitReadout 1 = Y := by
    funext p
    simp [Y,X,B,v,ahUnitReadout]
  rw [he,hY.map_eq_gaussianReal]
  have hI : ∫ ω, Y ω ∂brownianPathLaw = 0 := by
    unfold Y
    rw [integral_finsetSum _ (fun i _ ↦ (hB.integrable_eval (v i)).const_mul _)]
    simp only [integral_const_mul,hB.integral_eval,mul_zero,Finset.sum_const_zero]
  have hV (i : ι) : MemLp (X i) 2 brownianPathLaw :=
    (hB.isGaussianProcess.hasGaussianLaw_eval (v i)).memLp_two
  rw [hI,show Var[Y; brownianPathLaw] = ∑ i, ∑ j, (a i*a j)*min (t i).val (t j).val from ?_]
  unfold Y
  rw [variance_fun_sum_mul hV]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change a i*(cov[B (v i),B (v j);brownianPathLaw]*a j) = _
  rw [hB.covariance_eval,NNReal.coe_min,Real.coe_toNNReal _ (t i).property.1,
    Real.coe_toNNReal _ (t j).property.1]
  ring

/-- Equality of all scalar linear observations identifies a probability law
on continuous paths on the unit interval. -/
theorem ahUnitPathLaw_eq_of_linearCombinations (μ ν : Measure AHUnitPath)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (s : Finset AHUnitTime) (a : s → ℝ),
      μ.map (fun f ↦ ∑ i, a i*f i.val) = ν.map (fun f ↦ ∑ i, a i*f i.val)) : μ = ν := by
  apply measure_eq_of_map_finset_eval_eq μ ν
  intro s
  let E (f : AHUnitPath) := s.restrict (⇑f)
  have mE : Measurable E := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable mE,Measure.map_map L.continuous.measurable mE]
  classical
  let a (i : s) : ℝ := L (Pi.single i 1)
  have hL (f : AHUnitPath) : L (E f) = ∑ i, a i*f i.val := by
    have he : E f = ∑ i : s, f i.val • Pi.single i (1:ℝ) := by
      funext j
      simp [E,Finset.sum_apply,Pi.single_apply]
    rw [he,map_sum]
    simp only [map_smul,smul_eq_mul,a,mul_comm]
  exact congrArg (fun ξ : Measure ℝ ↦ charFun ξ 1)
    (show μ.map (L ∘ E) = ν.map (L ∘ E) from by
      rw [show (L ∘ E) = (fun f ↦ ∑ i, a i*f i.val) from funext hL]
      exact h s a)

@[expose] def ahCenterUnitBridge (f : AHUnitPath) : AHUnitPath :=
  ⟨fun t ↦ f t-t.val*f ⟨1,zero_le_one,le_rfl⟩,by fun_prop⟩

theorem measurable_ahCenterUnitBridge : Measurable ahCenterUnitBridge :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (ContinuousMap.measurable_eval t).sub ((ContinuousMap.measurable_eval _).const_mul t.val)

/-- The standard zero-pinned Brownian bridge on the unit interval. -/
@[expose] def ahBrownianUnitBridgeLaw : Measure AHUnitPath :=
  ahBrownianUnitLaw.map ahCenterUnitBridge

/-- Affine interpolation of endpoints and diffusion rescaling on the unit interval. -/
@[expose] def ahAffineUnitBridge (σ : ℝ) (T : ℝ≥0) (x y : ℝ) (f : AHUnitPath) : AHUnitPath :=
  ⟨fun t ↦ x+t.val*(y-x)+σ*Real.sqrt T*f t,by fun_prop⟩

theorem measurable_ahAffineUnitBridge (σ : ℝ) (T : ℝ≥0) (x y : ℝ) :
    Measurable (ahAffineUnitBridge σ T x y) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    measurable_const.add ((ContinuousMap.measurable_eval t).const_mul _)

/-- The rescaled bridge over any positive duration has the unit-interval
affine-chord representation used by the integrated Gibbs law. -/
theorem map_ahUnitReadout_scaledBrownianBridgeReferenceMeasure
    (σ : ℝ) (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) :
    (scaledBrownianBridgeReferenceMeasure σ T x y).map (ahUnitReadout T) =
      ahBrownianUnitBridgeLaw.map (ahAffineUnitBridge σ T x y) := by
  let c := NNReal.sqrt T
  have hc : 0 < c := NNReal.sqrt_pos.mpr hT
  have hcR : 0 < (c:ℝ) := hc
  have hTR : 0 < (T:ℝ) := hT
  have hcT : c^2 = T := NNReal.sq_sqrt T
  have hscale : (fun p ↦ ahUnitReadout T (scaledBrownianBridgePath σ T x y p)) =
      fun p ↦ ahAffineUnitBridge σ T x y
        (ahCenterUnitBridge (ahUnitReadout 1 (scaledBrownianPath c p))) := by
    funext p
    ext t
    have ht : (t.val.toNNReal:ℝ) = t.val := Real.coe_toNNReal _ t.property.1
    change σ*(p (T*t.val.toNNReal) - ((T*t.val.toNNReal:ℝ≥0):ℝ)/(T:ℝ)*p T +
        (x/σ+((T*t.val.toNNReal:ℝ≥0):ℝ)/(T:ℝ)*(y/σ-x/σ))) =
      x+t.val*(y-x)+σ*Real.sqrt T*
        ((c:ℝ)⁻¹*p (c^2*(1*t.val.toNNReal)) -
          t.val*((c:ℝ)⁻¹*p (c^2*(1*(1:ℝ).toNNReal))))
    rw [hcT,one_mul,one_mul,Real.toNNReal_one,mul_one,NNReal.coe_mul,ht]
    rw [← Real.coe_sqrt]
    change _ = x+t.val*(y-x)+σ*(c:ℝ)*
      ((c:ℝ)⁻¹*p (T*t.val.toNNReal)-t.val*((c:ℝ)⁻¹*p T))
    field_simp [hσ.ne',hcR.ne',hTR.ne']
    ring
  have hm : Measurable (scaledBrownianBridgePath σ T x y) := by
    change Measurable ((fun _ : C(ℝ≥0,ℝ) ↦ σ) • brownianBridgePath T (x/σ) (y/σ))
    exact measurable_const.smul (measurable_brownianBridgePath T (x/σ) (y/σ))
  rw [scaledBrownianBridgeReferenceMeasure,Measure.map_map (measurable_ahUnitReadout T) hm]
  change brownianPathLaw.map (fun p ↦ ahUnitReadout T (scaledBrownianBridgePath σ T x y p)) = _
  rw [hscale,ahBrownianUnitBridgeLaw,ahBrownianUnitLaw]
  change brownianPathLaw.map
    ((ahAffineUnitBridge σ T x y ∘ ahCenterUnitBridge ∘ ahUnitReadout 1) ∘ scaledBrownianPath c) = _
  rw [← Measure.map_map ((measurable_ahAffineUnitBridge σ T x y).comp
        (measurable_ahCenterUnitBridge.comp (measurable_ahUnitReadout 1))) (measurable_scaledBrownianPath c),
    (hasLaw_scaledBrownianPath hc).map_eq]
  rw [Measure.map_map (measurable_ahCenterUnitBridge) (measurable_ahUnitReadout 1),
    Measure.map_map (measurable_ahAffineUnitBridge σ T x y)
      (measurable_ahCenterUnitBridge.comp (measurable_ahUnitReadout 1))]

end HalfSpaceKPZ
