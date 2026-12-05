module

public import HalfSpaceKPZ.Polymer.BrownianEndpointMaximum
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Endpoint and running maximum for Brownian motion with deterministic drift -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Add a deterministic linear drift to a continuous Brownian path. -/
@[expose] def addBrownianLinearDrift (b : ℝ) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun u ↦ p u+b*(u:ℝ),p.continuous.add (continuous_const.mul NNReal.continuous_coe)⟩

theorem measurable_addBrownianLinearDrift (b : ℝ) : Measurable (addBrownianLinearDrift b) :=
  ContinuousMap.measurable_iff_eval.mpr fun u ↦
    (ContinuousMap.measurable_eval u).add_const _

/-- The finite-window drift likelihood of an endpoint `y`. -/
@[expose] def brownianEndpointDriftLikelihood (b : ℝ) (T : ℝ≥0) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (b*y-b^2*(T:ℝ)/2))

theorem measurable_brownianEndpointDriftLikelihood (b : ℝ) (T : ℝ≥0) :
    Measurable (brownianEndpointDriftLikelihood b T) := by
  unfold brownianEndpointDriftLikelihood
  fun_prop

/-- On any positive finite window, drift changes the joint endpoint and
maximum distribution by just the Gaussian likelihood of the terminal height. -/
theorem map_brownianDriftEndpoint_runningMaximum_eq_withDensity {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    brownianPathLaw.map (fun p ↦ ((addBrownianLinearDrift b p) T,
      brownianRunningMaximum T (addBrownianLinearDrift b p))) =
      (brownianPathLaw.map (fun p ↦ (p T,brownianRunningMaximum T p))).withDensity
        (fun z ↦ brownianEndpointDriftLikelihood b T z.1) := by
  let Q (p : C(ℝ≥0,ℝ)) := (p T,continuousCenteredBrownianBridge T p)
  let R (z : ℝ × C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
    ⟨fun u ↦ z.2 u+(u:ℝ)/(T:ℝ)*z.1,z.2.continuous.add ((NNReal.continuous_coe.div_const _).mul_const _)⟩
  let F (z : ℝ × C(ℝ≥0,ℝ)) := (z.1,brownianRunningMaximum T (R z))
  let S (z : ℝ × C(ℝ≥0,ℝ)) := (z.1+b*(T:ℝ),z.2)
  let L := brownianEndpointDriftLikelihood b T
  let ν := brownianPathLaw.map (continuousCenteredBrownianBridge T)
  have mL : Measurable L := measurable_brownianEndpointDriftLikelihood b T
  have mQ : Measurable Q := (ContinuousMap.measurable_eval T).prodMk (measurable_continuousCenteredBrownianBridge T)
  have mR : Measurable R := ContinuousMap.measurable_iff_eval.mpr fun u ↦
    ((ContinuousMap.measurable_eval u).comp measurable_snd).add (measurable_fst.const_mul _)
  have mF : Measurable F := measurable_fst.prodMk ((measurable_brownianRunningMaximum T).comp mR)
  have mS : Measurable S := (measurable_fst.add_const _).prodMk measurable_snd
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_continuousCenteredBrownianBridge T).aemeasurable).2 inferInstance
  have hQ : brownianPathLaw.map Q = (gaussianReal 0 T).prod ν := by
    have h := (indepFun_continuousCenteredBrownianBridge_endpoint hT).map_prod_eq_prod_map_map
      (ContinuousMap.measurable_eval T).aemeasurable (measurable_continuousCenteredBrownianBridge T).aemeasurable
    rw [(isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq] at h
    exact h
  have hR (c : ℝ) (p : C(ℝ≥0,ℝ)) {u : ℝ≥0} (hu : u ≤ T) :
      R (p T+c*(T:ℝ),continuousCenteredBrownianBridge T p) u = addBrownianLinearDrift c p u := by
    simp only [R,continuousCenteredBrownianBridge,ContinuousMap.coe_mk,min_eq_left hu,addBrownianLinearDrift]
    have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
    ring
  have hF (c : ℝ) (p : C(ℝ≥0,ℝ)) :
      F (p T+c*(T:ℝ),continuousCenteredBrownianBridge T p) =
        ((addBrownianLinearDrift c p) T,brownianRunningMaximum T (addBrownianLinearDrift c p)) := by
    apply Prod.ext
    · rfl
    · change brownianRunningMaximum T (R _) = _
      apply eq_of_forall_ge_iff
      intro a
      rw [brownianRunningMaximum_le_iff,brownianRunningMaximum_le_iff]
      exact forall_congr' fun u ↦ imp_congr_right fun hu ↦ by rw [hR c p hu]
  have hBase : F ∘ Q = fun p ↦ (p T,brownianRunningMaximum T p) := by
    funext p
    have h : addBrownianLinearDrift 0 p = p := by ext u; simp [addBrownianLinearDrift]
    simpa only [Q,Function.comp_apply,zero_mul,add_zero,h] using hF 0 p
  have hDrift : (F ∘ S) ∘ Q = fun p ↦ ((addBrownianLinearDrift b p) T,
      brownianRunningMaximum T (addBrownianLinearDrift b p)) := funext (hF b)
  have hShift : ((gaussianReal 0 T).prod ν).map S = (gaussianReal (b*(T:ℝ)) T).prod ν := by
    have he : S = Prod.map (· + b*(T:ℝ)) id := rfl
    have mA : Measurable (fun y : ℝ ↦ y+b*(T:ℝ)) := measurable_id.add_const _
    rw [he,← Measure.map_prod_map _ _ mA measurable_id,
      gaussianReal_map_add_const,zero_add,Measure.map_id]
  have hTilt : gaussianReal (b*(T:ℝ)) T = (gaussianReal 0 T).withDensity L := by
    rw [gaussianReal_mean_eq_withDensity _ hT.ne']
    congr 1
    funext y
    unfold L brownianEndpointDriftLikelihood
    congr 2
    have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  rw [← hDrift,← Measure.map_map (mF.comp mS) mQ,hQ,← Measure.map_map mF mS,hShift,hTilt,
    prod_withDensity_left mL,← hBase,← Measure.map_map mF mQ,hQ]
  exact map_withDensity_of_comp (⟨mF,rfl⟩ : MeasurePreserving F ((gaussianReal 0 T).prod ν)
    (((gaussianReal 0 T).prod ν).map F)) (fun z : ℝ × ℝ ↦ L z.1) (mL.comp measurable_fst)

/-- Exact joint density for Brownian motion with drift and its running maximum. -/
theorem map_brownianDriftEndpoint_runningMaximum_eq_density {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    brownianPathLaw.map (fun p ↦ ((addBrownianLinearDrift b p) T,
      brownianRunningMaximum T (addBrownianLinearDrift b p))) =
      (volume.prod volume).withDensity (fun z ↦ ENNReal.ofReal (brownianEndpointMaximumDensity T z) *
        brownianEndpointDriftLikelihood b T z.1) := by
  rw [map_brownianDriftEndpoint_runningMaximum_eq_withDensity hT b,
    map_brownianEndpoint_runningMaximum_eq_density hT]
  apply Eq.symm
  apply withDensity_mul
  · apply Measurable.ennreal_ofReal
    unfold brownianEndpointMaximumDensity
    apply Measurable.ite (measurableSet_lt (measurable_const.max measurable_fst) measurable_snd) _ measurable_const
    simp only [heatKernel_apply]
    fun_prop
  · exact (measurable_brownianEndpointDriftLikelihood b T).comp measurable_fst

end HalfSpaceKPZ.Polymer
