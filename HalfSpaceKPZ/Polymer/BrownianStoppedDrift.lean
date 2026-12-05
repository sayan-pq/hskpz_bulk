module

public import HalfSpaceKPZ.Probability.BrownianPathVersion
import HalfSpaceKPZ.Probability.BrownianHardMidpointTilt
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # A stopped Brownian drift changes only the density of its marked endpoint -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- Add a drift up to time one and keep the resulting level shift
constant thereafter. -/
@[expose] def stoppedBrownianDrift (q : ℝ) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ p t+q*min (t:ℝ) 1,p.continuous.add ((NNReal.continuous_coe.min continuous_const).const_mul q)⟩

theorem measurable_stoppedBrownianDrift (q : ℝ) : Measurable (stoppedBrownianDrift q) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ContinuousMap.measurable_eval t).add_const _

private def stoppedBrownianResidual (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) := stoppedBrownianDrift (-(p 1)) p

private theorem measurable_stoppedBrownianResidual : Measurable stoppedBrownianResidual :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ContinuousMap.measurable_eval t).add
    ((ContinuousMap.measurable_eval (1:ℝ≥0)).neg.mul_const _)

private theorem indepFun_stoppedBrownianResidual_endpoint :
    IndepFun stoppedBrownianResidual (fun p : C(ℝ≥0,ℝ) ↦ p 1) brownianPathLaw := by
  let P (t : ℝ≥0) (p : C(ℝ≥0,ℝ)) := p t
  let R (t : ℝ≥0) (p : C(ℝ≥0,ℝ)) := stoppedBrownianResidual p t
  let E (_ : Unit) := P 1
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hG : IsGaussianProcess (Sum.elim R E) brownianPathLaw := by
    classical
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro i
    cases i with
    | inl t =>
      refine ⟨{t,1},
        { toFun := fun f ↦ f ⟨t,by simp⟩-min (t:ℝ) 1*f ⟨1,by simp⟩
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun a x ↦ by simp; ring },fun p ↦ ?_⟩
      change p t+-p 1*min (t:ℝ) 1 = p t-min (t:ℝ) 1*p 1
      ring
    | inr i => exact ⟨{1},ContinuousLinearMap.proj ⟨1,by simp⟩,fun p ↦ rfl⟩
  have hP (t : ℝ≥0) : MemLp (P t) 2 brownianPathLaw := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hCov (t : ℝ≥0) (i : Unit) : cov[R t,E i;brownianPathLaw] = 0 := by
    have hR : R t = fun p ↦ P t p-(min (t:ℝ) 1)*P 1 p := by
      funext p
      change p t+-p 1*min (t:ℝ) 1 = p t-min (t:ℝ) 1*p 1
      ring
    rw [hR,covariance_fun_sub_left (hP t) ((hP 1).const_mul _) (hP 1),covariance_const_mul_left,
      hB.covariance_eval,hB.covariance_eval]
    simp only [min_self,NNReal.coe_one,mul_one,NNReal.coe_min,sub_self]
  have hi := hG.indepFun_of_covariance_eq_zero (fun t ↦
    ((ContinuousMap.measurable_eval t).comp measurable_stoppedBrownianResidual).aemeasurable)
    (fun _ ↦ (ContinuousMap.measurable_eval (1:ℝ≥0)).aemeasurable) hCov
  have h := hi.comp measurable_id (measurable_pi_apply ())
  let U (p : C(ℝ≥0,ℝ)) : ℝ≥0 → ℝ := p
  have hU : (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap U =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
    rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup,ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.comap_comp,Function.comp_def,U]
  change IndepFun (U ∘ stoppedBrownianResidual) (P 1) brownianPathLaw at h
  unfold IndepFun Kernel.IndepFun at h ⊢
  rw [← MeasurableSpace.comap_comp,hU] at h
  exact h

/-- The endpoint-exponential density of a unit-duration stopped drift. -/
@[expose] def stoppedBrownianDriftDensity (q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (q*x-q^2/2))

theorem measurable_stoppedBrownianDriftDensity (q : ℝ) : Measurable (stoppedBrownianDriftDensity q) := by
  unfold stoppedBrownianDriftDensity
  fun_prop

/-- The full path law after adding a stopped drift is absolutely
continuous with the usual exponential density at the marked time.
The residual includes the entire future path. -/
theorem map_stoppedBrownianDrift_eq_withDensity (q : ℝ) :
    brownianPathLaw.map (stoppedBrownianDrift q) =
      brownianPathLaw.withDensity (fun p ↦ stoppedBrownianDriftDensity q (p 1)) := by
  let R := stoppedBrownianResidual
  let E (p : C(ℝ≥0,ℝ)) := p 1
  let U (p : C(ℝ≥0,ℝ)) := (E p,R p)
  let V (z : ℝ × C(ℝ≥0,ℝ)) := stoppedBrownianDrift z.1 z.2
  let S (x : ℝ) := x+q
  let D := stoppedBrownianDriftDensity q
  let μ := brownianPathLaw
  let ν := μ.map R
  have mE : Measurable E := ContinuousMap.measurable_eval _
  have mR : Measurable R := measurable_stoppedBrownianResidual
  have mU : Measurable U := mE.prodMk mR
  have mV : Measurable V := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ((ContinuousMap.measurable_eval t).comp measurable_snd).add (measurable_fst.mul_const _)
  have mD : Measurable D := measurable_stoppedBrownianDriftDensity q
  have mS : Measurable S := measurable_id.add_const q
  have hU : μ.map U = (gaussianReal 0 1).prod ν := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map mE.aemeasurable mR.aemeasurable).mp
      indepFun_stoppedBrownianResidual_endpoint.symm
    rw [(isBrownianReal_eval_brownianPathLaw.hasLaw_eval 1).map_eq] at h
    exact h
  have hVU : V ∘ U = id := by
    funext p
    ext t
    change p t+-p 1*min (t:ℝ) 1+p 1*min (t:ℝ) 1 = p t
    ring
  have hShift : V ∘ Prod.map S id ∘ U = stoppedBrownianDrift q := by
    funext p
    ext t
    change p t+-p 1*min (t:ℝ) 1+(p 1+q)*min (t:ℝ) 1 = p t+q*min (t:ℝ) 1
    ring
  have hGauss : (gaussianReal 0 1).withDensity D = (gaussianReal 0 1).map S := by
    have h := gaussianReal_zero_withDensity_shift (v := 1) (by norm_num) (-q)
    rw [neg_neg] at h
    have hW : D = fun x ↦ ENNReal.ofReal (exp (-(-q*x)/(1:ℝ≥0)-(-q)^2/(2*(1:ℝ≥0)))) := by
      funext x
      simp only [D,stoppedBrownianDriftDensity,NNReal.coe_one,div_one,mul_one]
      congr 2
      ring
    rw [hW,h]
    simpa only [S,zero_add] using (gaussianReal_map_add_const (μ := 0) (v := 1) q).symm
  calc
    μ.map (stoppedBrownianDrift q) = (μ.map U).map (V ∘ Prod.map S id) := by
      rw [Measure.map_map (mV.comp (mS.prodMap measurable_id)) mU,← hShift]
      rfl
    _ = ((μ.map U).withDensity (D ∘ Prod.fst)).map V := by
      rw [hU,← Measure.map_map mV (mS.prodMap measurable_id),
        ← Measure.map_prod_map _ _ mS measurable_id,Measure.map_id,← hGauss,
        prod_withDensity_left mD]
      rfl
    _ = μ.withDensity (fun p ↦ D (E p)) := by
      rw [← HalfSpaceKPZ.Polymer.map_withDensity_of_comp (⟨mU,rfl⟩ : MeasurePreserving U μ (μ.map U))
        _ (mD.comp measurable_fst),Measure.map_map mV mU,hVU,Measure.map_id]
      rfl

end HalfSpaceKPZ
