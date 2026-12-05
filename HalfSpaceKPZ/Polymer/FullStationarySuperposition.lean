module

public import HalfSpaceKPZ.Polymer.FullStationaryBoundaryLimit
public import HalfSpaceKPZ.Polymer.SpatialGaussianTail
public import HalfSpaceKPZ.Probability.BrownianInteriorRecentering
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Passing the shifted kernel limit through two-sided Brownian data -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Brownian initial data of drift `α` on both sides of zero. -/
@[expose] def twoSidedBrownianInitialWeight (α x : ℝ) (p : BrownianPathPair) : ℝ :=
  exp (twoSidedBrownianPath p x+α*x)

theorem measurable_twoSidedBrownianInitialWeight (α : ℝ) :
    Measurable (Function.uncurry (twoSidedBrownianInitialWeight α)) := by
  have hEval : Measurable (fun q : ℝ × BrownianPathPair => twoSidedBrownianPath q.2 q.1) :=
    continuous_eval.measurable.comp ((measurable_twoSidedBrownianPath.comp measurable_snd).prodMk measurable_fst)
  exact (hEval.add (measurable_const.mul measurable_fst)).exp

/-- The drifted exponential Brownian initial weight has the stated one-point mean. -/
theorem integrable_and_integral_twoSidedBrownianInitialWeight (α x : ℝ) :
    Integrable (twoSidedBrownianInitialWeight α x) brownianPathPairLaw ∧
      (∫ p, twoSidedBrownianInitialWeight α x p ∂brownianPathPairLaw) = exp (α*x+|x|/2) := by
  let f (p : BrownianPathPair) := twoSidedBrownianPath p x
  have hLaw : HasLaw f (gaussianReal 0 (|x|.toNNReal)) brownianPathPairLaw := by
    by_cases h : 0 ≤ x
    · have h' := isBrownianReal_twoSidedBrownianPath_nonneg.hasLaw_eval x.toNNReal
      simpa only [f,Real.coe_toNNReal _ h,abs_of_nonneg h] using h'
    · have h₀ : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge h)
      have h' := isBrownianReal_twoSidedBrownianPath_nonpos.hasLaw_eval (-x).toNNReal
      simpa only [f,Real.coe_toNNReal _ h₀,neg_neg,abs_of_nonpos (le_of_not_ge h)] using h'
  have hi : Integrable (fun p => exp (f p)) brownianPathPairLaw := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := |x|.toNNReal) 1
    simp only [one_mul,← hLaw.map_eq] at h
    exact h.comp_aemeasurable hLaw.aemeasurable
  have hE : (∫ p, exp (f p) ∂brownianPathPairLaw) = exp (|x|/2) := by
    simpa only [mgf,one_mul,zero_mul,one_pow,mul_one,zero_add,Real.coe_toNNReal _ (abs_nonneg x)]
      using mgf_gaussianReal hLaw 1
  have he : twoSidedBrownianInitialWeight α x = fun p => exp (α*x)*exp (f p) := by
    funext p
    rw [twoSidedBrownianInitialWeight,exp_add,mul_comm]
  rw [he]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,hE,← exp_add]⟩

/-- The full-line stochastic heat equation at time `t`, started from
independent two-sided exponential Brownian initial data. -/
@[expose] def twoSidedStationarySHEPartition {t : ℝ} (ht : 0 < t)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (α y : ℝ)
    (z : BrownianPathPair × (NoiseTests → ℝ)) : ℝ :=
  ∫ x : ℝ, twoSidedBrownianInitialWeight α x z.1 *
    Z.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩ z.2

/-- The shifted half-line source mass with the corresponding restriction
of the same independent two-sided Brownian initial data. -/
@[expose] def shiftedStationarySHEPartition {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (u y : ℝ)
    (z : BrownianPathPair × (NoiseTests → ℝ)) : ℝ :=
  ∫ x : ℝ, twoSidedBrownianInitialWeight α x z.1 *
    stationaryShiftedRobinKernel ht R u x y z.2

private theorem integrable_stationaryShiftedRobinKernel {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (u x y : ℝ) :
    Integrable (stationaryShiftedRobinKernel ht R u x y) whiteNoiseLaw := by
  by_cases h : 0 ≤ u+x ∧ 0 ≤ u+y
  · let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((u+x,0),(u+y,t)),h.1,h.2,ht⟩
    let K := sheChaosKernel (robinSHEKernelBound α (e.val.2.2-e.val.1.2)) e.property.2.2
    have hi : Integrable (R.kernel e) whiteNoiseLaw :=
      ((Lp.memLp K).integrable (by norm_num)).congr (R.ae_eq e)
    have he : stationaryShiftedRobinKernel ht R u x y = R.kernel e ∘ stationaryShiftedNoise u := by
      funext ω
      simp [stationaryShiftedRobinKernel,h,e]
    rw [he]
    exact (measurePreserving_stationaryShiftedNoise u).integrable_comp_of_integrable hi
  · have he : stationaryShiftedRobinKernel ht R u x y = fun _ => 0 := by
      funext ω
      simp [stationaryShiftedRobinKernel,h]
    rw [he]
    exact integrable_zero _ _ _

private theorem integrable_stationaryGaussianEnvelope (α y : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ => exp (α*x+|x|/2)*heatKernel t.toNNReal (y-x)) := by
  let A := (√(2*Real.pi*t))⁻¹
  let B := (2*t)⁻¹
  have hB : 0 < B := by unfold B; positivity
  let P (x : ℝ) := exp ((α+1/2)*x-B*(x-y)^2)
  let Q (x : ℝ) := exp ((α-1/2)*x-B*(x-y)^2)
  have hP : Integrable P := integrable_gaussian_with_drift B y (α+1/2) hB
  have hQ : Integrable Q := integrable_gaussian_with_drift B y (α-1/2) hB
  refine ((hP.add hQ).const_mul A).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (heatKernel_nonneg _ _))]
  have hKernel : heatKernel t.toNNReal (y-x) = A*exp (-B*(x-y)^2) := by
    rw [heatKernel_apply,Real.coe_toNNReal _ ht.le]
    unfold A B
    congr 2
    ring
  rw [hKernel]
  change exp (α*x+|x|/2)*(A*exp (-B*(x-y)^2)) ≤ A*(P x+Q x)
  by_cases hx : 0 ≤ x
  · have he : exp (α*x+|x|/2)*(A*exp (-B*(x-y)^2)) = A*P x := by
      rw [abs_of_nonneg hx,mul_left_comm,← exp_add]
      unfold P
      congr 2
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_nonneg _)) (by unfold A; positivity)
  · have he : exp (α*x+|x|/2)*(A*exp (-B*(x-y)^2)) = A*Q x := by
      rw [abs_of_nonpos (le_of_not_ge hx),mul_left_comm,← exp_add]
      unfold Q
      congr 2
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_nonneg _)) (by unfold A; positivity)

private theorem weightedStationaryIntegrand_measurable (α : ℝ)
    {K : ℝ → (NoiseTests → ℝ) → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (fun x (z : BrownianPathPair × (NoiseTests → ℝ)) =>
      twoSidedBrownianInitialWeight α x z.1 * K x z.2)) :=
  ((measurable_twoSidedBrownianInitialWeight α).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hK.comp (measurable_fst.prodMk measurable_snd.snd))

theorem measurable_twoSidedStationarySHEPartition {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (α y : ℝ) :
    Measurable (twoSidedStationarySHEPartition ht F α y) := by
  let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  have me : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have hK : Measurable (Function.uncurry (fun x => F.kernel (e x))) :=
    mF.comp ((me.comp measurable_fst).prodMk measurable_snd)
  exact (weightedStationaryIntegrand_measurable α hK).stronglyMeasurable.integral_prod_left'.measurable

theorem measurable_shiftedStationarySHEPartition {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (u y : ℝ) :
    Measurable (shiftedStationarySHEPartition ht R u y) :=
  (weightedStationaryIntegrand_measurable α
    (K := fun x => stationaryShiftedRobinKernel ht R u x y)
    (measurable_stationaryShiftedRobinKernel ht R mR u y)).stronglyMeasurable.integral_prod_left'.measurable

/-- The full-space Brownian-weighted profile is integrable on the product
of spatial volume and the Brownian and white-noise laws. -/
theorem integrable_twoSidedStationarySHEIntegrand {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (α y : ℝ) :
    Integrable (fun q : ℝ × (BrownianPathPair × (NoiseTests → ℝ)) =>
      twoSidedBrownianInitialWeight α q.1 q.2.1 *
        F.kernel ⟨((q.1,0),(y,t)),mem_univ _,mem_univ _,ht⟩ q.2.2)
      ((volume : Measure ℝ).prod (brownianPathPairLaw.prod whiteNoiseLaw)) := by
  let ν := brownianPathPairLaw.prod whiteNoiseLaw
  let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  let K (x : ℝ) := F.kernel (e x)
  let W (x : ℝ) (z : BrownianPathPair × (NoiseTests → ℝ)) := twoSidedBrownianInitialWeight α x z.1 * K x z.2
  have he : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have mK : Measurable (Function.uncurry K) := mF.comp ((he.comp measurable_fst).prodMk measurable_snd)
  have mW : Measurable (Function.uncurry W) := weightedStationaryIntegrand_measurable α mK
  have hI (x : ℝ) : Integrable (K x) whiteNoiseLaw := by
    let Q := sheChaosKernel (fullSHEKernelBound ((e x).val.2.2-(e x).val.1.2)) (e x).property.2.2
    exact ((Lp.memLp Q).integrable (by norm_num)).congr (F.ae_eq (e x))
  have hWint (x : ℝ) : Integrable (W x) ν :=
    (integrable_and_integral_twoSidedBrownianInitialWeight α x).1.mul_prod (hI x)
  have hWmean (x : ℝ) : (∫ z, ‖W x z‖ ∂ν) = exp (α*x+|x|/2)*heatKernel t.toNNReal (y-x) := by
    have hPos : ∀ᵐ ω ∂whiteNoiseLaw, 0 < K x ω := F.ae_pos_full.mono fun _ hp => hp (e x)
    have hWp : ∀ᵐ z ∂ν, ‖W x z‖ = W x z := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hPos] with z hz
      exact Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) hz.le)
    rw [integral_congr_ae hWp]
    have hHeat : (∫ ω, K x ω ∂whiteNoiseLaw) = heatKernel t.toNNReal (y-x) := by
      change (∫ ω, F.kernel (e x) ω ∂whiteNoiseLaw) = _
      rw [integral_congr_ae (F.ae_eq (e x)).symm,integral_sheChaosKernel]
      simp [e,fullChainKernel]
    unfold W ν
    rw [integral_prod_mul,(integrable_and_integral_twoSidedBrownianInitialWeight α x).2,hHeat]
  exact (spatial_integral_mean_norm_le volume ν mW (ae_of_all _ hWint)
    (integrable_stationaryGaussianEnvelope α y ht) (ae_of_all _ fun x => (hWmean x).le)).1

/-- The two-sided Brownian superposition is strictly positive almost surely. -/
theorem ae_twoSidedStationarySHEPartition_pos {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (α y : ℝ) :
    ∀ᵐ z ∂(brownianPathPairLaw.prod whiteNoiseLaw), 0 < twoSidedStationarySHEPartition ht F α y z := by
  filter_upwards [(integrable_twoSidedStationarySHEIntegrand ht F mF α y).prod_left_ae,
    Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full] with z hI hP
  let g (x : ℝ) := twoSidedBrownianInitialWeight α x z.1 *
        F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩ z.2
  have hPos (x : ℝ) : 0 < g x := mul_pos (exp_pos _) (hP _)
  have hSupport : Function.support g = univ := eq_univ_of_forall fun x => (hPos x).ne'
  change 0 < ∫ x, g x
  rw [integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hI,hSupport,Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- The physical-time Robin-to-full limit passes through the independent
two-sided Brownian source integral in mean absolute error. -/
theorem integrable_and_tendsto_mean_abs_shiftedStationarySHEPartition_sub_full_zero
    {α t : ℝ} (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel)) (mR : Measurable (Function.uncurry R.kernel))
    (y : ℝ) :
    (∀ u, Integrable (fun z => shiftedStationarySHEPartition ht R u y z -
      twoSidedStationarySHEPartition ht F α y z) (brownianPathPairLaw.prod whiteNoiseLaw)) ∧
    Tendsto (fun u => ∫ z, |shiftedStationarySHEPartition ht R u y z -
      twoSidedStationarySHEPartition ht F α y z| ∂(brownianPathPairLaw.prod whiteNoiseLaw))
        atTop (𝓝 0) := by
  let ν := brownianPathPairLaw.prod whiteNoiseLaw
  let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  let K (x : ℝ) := F.kernel (e x)
  let J (u x : ℝ) (ω : NoiseTests → ℝ) := stationaryShiftedRobinKernel ht R u x y ω-K x ω
  let W (x : ℝ) (z : BrownianPathPair × (NoiseTests → ℝ)) := twoSidedBrownianInitialWeight α x z.1 * K x z.2
  let X (u x : ℝ) (z : BrownianPathPair × (NoiseTests → ℝ)) := twoSidedBrownianInitialWeight α x z.1*J u x z.2
  let G (u x : ℝ) := exp (α*x+|x|/2)*(∫ ω, |J u x ω| ∂whiteNoiseLaw)
  let C := 3+2*|α-1/2| * exp ((α-1/2)^2*t)*√(Real.pi*t)
  let H (x : ℝ) := C*(exp (α*x+|x|/2)*heatKernel t.toNNReal (y-x))
  have he : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have mK : Measurable (Function.uncurry K) := mF.comp ((he.comp measurable_fst).prodMk measurable_snd)
  have mJ (u : ℝ) : Measurable (Function.uncurry (J u)) :=
    (measurable_stationaryShiftedRobinKernel ht R mR u y).sub mK
  have mX (u : ℝ) : Measurable (Function.uncurry (X u)) := weightedStationaryIntegrand_measurable α (mJ u)
  have hI (x : ℝ) : Integrable (K x) whiteNoiseLaw := by
    let Q := sheChaosKernel (fullSHEKernelBound ((e x).val.2.2-(e x).val.1.2)) (e x).property.2.2
    exact ((Lp.memLp Q).integrable (by norm_num)).congr (F.ae_eq (e x))
  have hXint (u x : ℝ) : Integrable (X u x) ν :=
    (integrable_and_integral_twoSidedBrownianInitialWeight α x).1.mul_prod
      ((integrable_stationaryShiftedRobinKernel ht R u x y).sub (hI x))
  have hXmean (u x : ℝ) : (∫ z, ‖X u x z‖ ∂ν) = G u x := by
    have hAbs (p : BrownianPathPair) :
        |twoSidedBrownianInitialWeight α x p| = twoSidedBrownianInitialWeight α x p :=
      abs_of_nonneg (exp_nonneg _)
    simp only [X,G,Real.norm_eq_abs,abs_mul,hAbs]
    change (∫ z, twoSidedBrownianInitialWeight α x z.1*|J u x z.2| ∂ν) = _
    unfold ν
    rw [integral_prod_mul (twoSidedBrownianInitialWeight α x) (fun ω => |J u x ω|),
      (integrable_and_integral_twoSidedBrownianInitialWeight α x).2]
  have hHp : Integrable H := (integrable_stationaryGaussianEnvelope α y ht).const_mul C
  have hDom (u x : ℝ) : ‖G u x‖ ≤ H x := by
    unfold G
    rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (integral_nonneg fun _ => abs_nonneg _))]
    rw [show H x = exp (α*x+|x|/2)*(C*heatKernel t.toNNReal (y-x)) by unfold H; ring]
    exact mul_le_mul_of_nonneg_left (integral_abs_stationaryShiftedRobinKernel_sub_full_le_gaussian
      ht D F R mF mR u x y) (exp_nonneg _)
  have hGint (u : ℝ) : Integrable (G u) := by
    have mh : Measurable (G u) := by
      have hAbs : Measurable (Function.uncurry (fun x ω => |J u x ω|)) :=
        continuous_abs.measurable.comp (mJ u)
      exact ((measurable_const.mul measurable_id).add (continuous_abs.measurable.div_const _)).exp.mul
        hAbs.stronglyMeasurable.integral_prod_right'.measurable
    exact hHp.mono' mh.aestronglyMeasurable (ae_of_all _ (hDom u))
  have hWprod : Integrable (Function.uncurry W) ((volume : Measure ℝ).prod ν) :=
    integrable_twoSidedStationarySHEIntegrand ht F mF α y
  have hXprod (u : ℝ) := spatial_integral_mean_norm_le volume ν (mX u) (ae_of_all _ (hXint u))
    (hGint u) (ae_of_all _ fun x => (hXmean u x).le)
  have hEq (u : ℝ) : (fun z => ∫ x, X u x z) =ᵐ[ν]
      fun z => shiftedStationarySHEPartition ht R u y z-twoSidedStationarySHEPartition ht F α y z := by
    filter_upwards [(hXprod u).1.prod_left_ae,hWprod.prod_left_ae] with z hX hW
    change Integrable (fun x => X u x z) at hX
    change Integrable (fun x => W x z) at hW
    have hSum (x : ℝ) : twoSidedBrownianInitialWeight α x z.1 *
        stationaryShiftedRobinKernel ht R u x y z.2 = X u x z+W x z := by
      unfold X J W
      ring
    unfold shiftedStationarySHEPartition twoSidedStationarySHEPartition
    simp_rw [hSum]
    change (∫ x, X u x z) = (∫ x, X u x z+W x z)-(∫ x, W x z)
    rw [integral_add hX hW]
    ring
  have hLim : Tendsto (fun u => ∫ x, G u x) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence H
      (Eventually.of_forall fun u => (hGint u).aestronglyMeasurable)
      (Eventually.of_forall fun u => ae_of_all _ (hDom u)) hHp
      (f := fun _ => (0:ℝ)) (ae_of_all _ fun x => by
        have hh := (tendsto_integral_abs_stationaryShiftedRobinKernel_sub_full_zero
          ht D F R mF mR x y).const_mul (exp (α*x+|x|/2))
        simpa only [mul_zero] using hh)
    simpa only [integral_zero] using h
  refine ⟨fun u => (hXprod u).1.integral_prod_right.congr (hEq u),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) (Eventually.of_forall fun u => ?_)
  have he : (∫ z, |shiftedStationarySHEPartition ht R u y z-
      twoSidedStationarySHEPartition ht F α y z| ∂ν) = ∫ z, ‖∫ x, X u x z‖ ∂ν :=
    integral_congr_ae ((hEq u).symm.mono fun _ hz =>
      (congrArg abs hz).trans (Real.norm_eq_abs _).symm)
  exact he.trans_le (hXprod u).2

end HalfSpaceKPZ.Polymer
