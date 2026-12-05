module

public import HalfSpaceKPZ.Polymer.StationarySHE
public import HalfSpaceKPZ.Polymer.BrownianRatioBounds
public import HalfSpaceKPZ.Probability.BrownianStationaryIncrements
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Laws of the integrated stationary ratios -/

public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The Brownian integral on the positive half-line with drift `-b`. -/
@[expose] noncomputable def brownianRightRatio (b : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ :=
  ∫ y in Ioi (0:ℝ), exp (p y.toNNReal-b*y)

/-- The Brownian integral on the compact left window, read in reverse. -/
@[expose] noncomputable def brownianLeftRatio (b L : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ :=
  ∫ y in Ioc (0:ℝ) L, exp (p y.toNNReal+b*y)

theorem measurable_brownianRightRatio (b : ℝ) : Measurable (brownianRightRatio b) := by
  have h : Continuous (fun z : ℝ × C(ℝ≥0,ℝ) ↦ exp (z.2 z.1.toNNReal-b*z.1)) :=
    continuous_exp.comp ((continuous_eval.comp (continuous_snd.prodMk
      (continuous_real_toNNReal.comp continuous_fst))).sub (continuous_fst.const_mul b))
  exact (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi (0:ℝ)))).measurable

theorem measurable_brownianLeftRatio (b L : ℝ) : Measurable (brownianLeftRatio b L) := by
  have h : Continuous (fun z : ℝ × C(ℝ≥0,ℝ) ↦ exp (z.2 z.1.toNNReal+b*z.1)) :=
    continuous_exp.comp ((continuous_eval.comp (continuous_snd.prodMk
      (continuous_real_toNNReal.comp continuous_fst))).add (continuous_fst.const_mul b))
  exact (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) L))).measurable

/-- The stationary profile on its original probability space has a
measurable, canonically distributed Brownian path after removing the drift. -/
theorem exists_stationarySHE_brownianPath (α : ℝ) {t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) :
    ∃ Q : (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) → C(ℝ≥0,ℝ), Measurable Q ∧
      HasLaw Q brownianPathLaw (brownianPathLaw.prod whiteNoiseLaw) ∧ ∀ y : ℝ≥0,
      (fun z ↦ log (stationarySHEPartition ht R y z)-log (stationarySHEPartition ht R 0 z)) =ᵐ[
        brownianPathLaw.prod whiteNoiseLaw] fun z ↦ Q z y+α*(y : ℝ) := by
  obtain ⟨B,hB,hlog⟩ := exists_stationarySHE_brownianModification α ht R mR cR
  obtain ⟨Q,mQ,hQ,hEq⟩ := exists_measurable_brownianPath_of_isBrownianReal hB
  refine ⟨Q,mQ,hQ,fun y ↦ ?_⟩
  filter_upwards [hEq,hlog y] with z h₁ h₂
  rw [h₂,h₁ y]

theorem ae_stationaryRatio_eq_path {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    {Q : (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) → C(ℝ≥0,ℝ)} (mQ : Measurable Q)
    (hQ : ∀ y : ℝ≥0,
      (fun z ↦ log (stationarySHEPartition ht R y z)-log (stationarySHEPartition ht R 0 z)) =ᵐ[
        brownianPathLaw.prod whiteNoiseLaw] fun z ↦ Q z y+(-b)*(y : ℝ))
    (x : ℝ≥0) (A : Set ℝ) :

    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw,
      (fun y : ℝ ↦ stationarySHEPartition ht R y.toNNReal z / stationarySHEPartition ht R x z) =ᵐ[
        volume.restrict A] fun y ↦ exp (Q z y.toNNReal-Q z x-b*((y.toNNReal : ℝ)-x)) := by
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let M := brownianPathLaw.prod whiteNoiseLaw
  let P := stationarySHEPartition ht R
  let F (y : ℝ) (z : Ω) := P y.toNNReal z / P x z
  let G (y : ℝ) (z : Ω) := exp (Q z y.toNNReal-Q z x-b*((y.toNNReal : ℝ)-x))
  have mP : Measurable (Function.uncurry P) := measurable_stationarySHEPartition ht R mR
  have mF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × Ω ↦ P z.1.toNNReal z.2/P x z.2)
    exact (mP.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).div
      (mP.comp (measurable_const.prodMk measurable_snd))
  have mG : Measurable (Function.uncurry G) := by
    let eval : C(ℝ≥0,ℝ) × ℝ≥0 → ℝ := fun q ↦ q.1 q.2
    have meval : Measurable eval := continuous_eval.measurable
    have h₁ : Measurable (fun z : ℝ × Ω ↦ Q z.2 z.1.toNNReal) := by
      change Measurable (eval ∘ fun z : ℝ × Ω ↦ (Q z.2,z.1.toNNReal))
      exact meval.comp ((mQ.comp measurable_snd).prodMk measurable_fst.real_toNNReal)
    have h₂ : Measurable (fun z : ℝ × Ω ↦ Q z.2 x) :=
      (ContinuousMap.measurable_eval (Y := ℝ) x).comp (mQ.comp measurable_snd)
    exact ((h₁.sub h₂).sub ((measurable_fst.real_toNNReal.subtypeVal.sub_const _).const_mul b)).exp
  have hpt (y : ℝ) : F y =ᵐ[M] G y := by
    filter_upwards [hQ x,hQ y.toNNReal,ae_stationarySHEPartition_pos ht R mR x,
      ae_stationarySHEPartition_pos ht R mR y.toNNReal] with z hx hy hpx hpy
    have he : Q z y.toNNReal-Q z x-b*((y.toNNReal : ℝ)-x) = log (P y.toNNReal z)-log (P x z) := by
      unfold P
      linarith
    change P y.toNNReal z / P x z = exp (Q z y.toNNReal-Q z x-b*((y.toNNReal : ℝ)-x))
    rw [he,exp_sub,exp_log (show 0 < P x z from hpx),exp_log (show 0 < P y.toNNReal z from hpy)]
  show ∀ᵐ z ∂M, (fun y ↦ F y z) =ᵐ[volume.restrict A] fun y ↦ G y z
  exact
    have hm : MeasurableSet {w : ℝ × Ω | F w.1 w.2 = G w.1 w.2} := measurableSet_eq_fun mF mG
    (Measure.ae_ae_comm (μ := volume.restrict A) (ν := M) hm).mp (Eventually.of_forall hpt)

private theorem ae_stationaryRatio_eq_pathIntegral {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    {Q : (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) → C(ℝ≥0,ℝ)} (mQ : Measurable Q)
    (hQ : ∀ y : ℝ≥0,
      (fun z ↦ log (stationarySHEPartition ht R y z)-log (stationarySHEPartition ht R 0 z)) =ᵐ[
        brownianPathLaw.prod whiteNoiseLaw] fun z ↦ Q z y+(-b)*(y : ℝ))
    (x : ℝ≥0) (A : Set ℝ) :
    (fun z ↦ ∫ y in A, stationarySHEPartition ht R y.toNNReal z / stationarySHEPartition ht R x z) =ᵐ[
      brownianPathLaw.prod whiteNoiseLaw] fun z ↦
      ∫ y in A, exp (Q z y.toNNReal-Q z x-b*((y.toNNReal : ℝ)-x)) :=
  (ae_stationaryRatio_eq_path ht R mR mQ hQ x A).mono fun _ h ↦ integral_congr_ae h

/-- The two marginal laws in (3.26), for the exact stationary Robin
superposition and the translated right and left integration domains. -/
theorem stationaryRatio_integral_laws (b : ℝ) {t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω))
    (x : ℝ≥0) {L : ℝ} (hL : 0 ≤ L) (hLx : L ≤ x) :
    HasLaw (fun z ↦ ∫ y in Ioi (x : ℝ), stationarySHEPartition ht R y.toNNReal z /
      stationarySHEPartition ht R x z) (brownianPathLaw.map (brownianRightRatio b))
      (brownianPathLaw.prod whiteNoiseLaw) ∧
    HasLaw (fun z ↦ ∫ y in Ioc ((x : ℝ)-L) (x : ℝ), stationarySHEPartition ht R y.toNNReal z /
      stationarySHEPartition ht R x z) (brownianPathLaw.map (brownianLeftRatio b L))
      (brownianPathLaw.prod whiteNoiseLaw) := by
  obtain ⟨Q,mQ,hQ,hLog⟩ := exists_stationarySHE_brownianPath (-b) ht R mR cR
  have hRight (p : C(ℝ≥0,ℝ)) :
      (∫ y in Ioi (x : ℝ), exp (p y.toNNReal-p x-b*((y.toNNReal : ℝ)-x))) =
        brownianRightRatio b (shiftedBrownianPath x p) := by
    let f (y : ℝ) := exp (p y.toNNReal-p x-b*((y.toNNReal : ℝ)-x))
    have hh := (measurePreserving_add_right (volume : Measure ℝ) (x : ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (x : ℝ)).measurableEmbedding f (Ioi (x : ℝ))
    change (∫ y in (fun y : ℝ ↦ y+(x : ℝ)) ⁻¹' Ioi (x : ℝ), f (y+(x : ℝ))) = _ at hh
    have hset : (fun y : ℝ ↦ y+(x : ℝ)) ⁻¹' Ioi (x : ℝ) = Ioi (0:ℝ) := by
      ext y
      simp
    rw [hset] at hh
    rw [← hh]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy₀ : 0 ≤ y := le_of_lt hy
    have he : (y+(x : ℝ)).toNNReal = x+y.toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity),NNReal.coe_add,Real.coe_toNNReal _ hy₀,add_comm]
    change exp (p (y+(x : ℝ)).toNNReal-p x-b*(((y+(x : ℝ)).toNNReal : ℝ)-x)) =
      exp ((shiftedBrownianPath x p) y.toNNReal-b*y)
    rw [he]
    simp only [shiftedBrownianPath,ContinuousMap.coe_mk,NNReal.coe_add,Real.coe_toNNReal _ hy₀]
    congr 1
    ring
  have hLeft (p : C(ℝ≥0,ℝ)) :
      (∫ y in Ioc ((x : ℝ)-L) (x : ℝ), exp (p y.toNNReal-p x-b*((y.toNNReal : ℝ)-x))) =
        brownianLeftRatio b L (reversedBrownianPath x p) := by
    let f (y : ℝ) := exp (p y.toNNReal-p x-b*((y.toNNReal : ℝ)-x))
    have hh := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := L) f (x : ℝ)
    rw [intervalIntegral.integral_of_le hL,intervalIntegral.integral_of_le (by linarith : (x : ℝ)-L ≤ x-0),
      sub_zero] at hh
    rw [← hh]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hy₀ : 0 ≤ y := hy.1.le
    have hyx : y ≤ (x : ℝ) := hy.2.trans hLx
    have hyx' : y.toNNReal ≤ x := Real.toNNReal_le_iff_le_coe.mpr hyx
    have he : ((x : ℝ)-y).toNNReal = x-y.toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by linarith),NNReal.coe_sub hyx',Real.coe_toNNReal _ hy₀]
    change exp (p ((x : ℝ)-y).toNNReal-p x-b*((((x : ℝ)-y).toNNReal : ℝ)-x)) =
      exp ((reversedBrownianPath x p) y.toNNReal+b*y)
    rw [he]
    simp only [reversedBrownianPath,ContinuousMap.coe_mk,max_eq_left hyx',NNReal.coe_sub hyx',
      Real.coe_toNNReal _ hy₀]
    congr 1
    ring
  have hl := (hasLaw_shiftedBrownianPath x).comp hQ
  have hr := (hasLaw_reversedBrownianPath x).comp hQ
  refine ⟨((hasLaw_map (measurable_brownianRightRatio b).aemeasurable).comp hl).congr ?_,
    ((hasLaw_map (measurable_brownianLeftRatio b L).aemeasurable).comp hr).congr ?_⟩
  · exact (ae_stationaryRatio_eq_pathIntegral ht R mR mQ hLog x (Ioi (x : ℝ))).trans
      (Eventually.of_forall fun z ↦ hRight (Q z))
  · exact (ae_stationaryRatio_eq_pathIntegral ht R mR mQ hLog x (Ioc ((x : ℝ)-L) (x : ℝ))).trans
      (Eventually.of_forall fun z ↦ hLeft (Q z))

end HalfSpaceKPZ.Polymer
