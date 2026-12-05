module

public import HalfSpaceKPZ.Polymer.BrownianTodaFeynmanKacGrid
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoSemigroup
public import HalfSpaceKPZ.Polymer.OConnellYorRankedSoftGibbs
public import HalfSpaceKPZ.Polymer.BrownianPitmanCenterGap

/-! # Center and relative factorization of the width-two Toda kernel -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- Center coordinate of a width-two configuration. -/
@[expose] def brownianTodaRankTwoCenter (x : Fin 2 → ℝ) : ℝ := (x 0+x 1)/2

/-- Relative coordinate, with the upper line first. -/
@[expose] def brownianTodaRankTwoRelative (x : Fin 2 → ℝ) : ℝ := (x 0-x 1)/2

/-- The two normalized drivers for the center and relative bridges.
The bridge paths below scale each standard driver by inverse square root two. -/
@[expose] def brownianTodaRankTwoDrivers (p : BrownianBridgeFamily 2) :
    C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) :=
  (normalizedBrownianCenter (p 1,p 0),normalizedBrownianDifference (p 1,p 0))

theorem measurable_brownianTodaRankTwoDrivers : Measurable brownianTodaRankTwoDrivers :=
  (measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference).comp
    ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0))

/-- The normalized center and relative drivers have the product standard
Brownian law before the final variance-one-half scaling. -/
theorem map_brownianTodaRankTwoDrivers :
    (Measure.pi fun _ : Fin 2 ↦ brownianPathLaw).map brownianTodaRankTwoDrivers =
      brownianPathLaw.prod brownianPathLaw := by
  let e := MeasurableEquiv.finTwoArrow (α := C(ℝ≥0,ℝ))
  have he := measurePreserving_finTwoArrow brownianPathLaw
  let R (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) :=
    (normalizedBrownianCenter p,normalizedBrownianDifference p)
  have mR : Measurable R := measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference
  change (Measure.pi fun _ : Fin 2 ↦ brownianPathLaw).map (R ∘ Prod.swap ∘ e) = _
  rw [← Measure.map_map mR (measurable_swap.comp e.measurable),
    ← Measure.map_map measurable_swap e.measurable,he.map_eq,Measure.prod_swap]
  exact map_normalizedBrownianCenter_difference

/-- The center and relative components of the two pinned unit-variance
bridges are bridges with diffusion coefficient one half. -/
theorem brownianTodaPinnedPaths_rankTwo_center_relative
    (T : ℝ≥0) (x y : Fin 2 → ℝ) (p : BrownianBridgeFamily 2) (u : ℝ≥0) :
    brownianTodaRankTwoCenter (fun i ↦ brownianTodaPinnedPaths T x y p i u) =
      scaledBrownianBridgePath (√2)⁻¹ T (brownianTodaRankTwoCenter x)
        (brownianTodaRankTwoCenter y) (brownianTodaRankTwoDrivers p).1 u ∧
    brownianTodaRankTwoRelative (fun i ↦ brownianTodaPinnedPaths T x y p i u) =
      scaledBrownianBridgePath (√2)⁻¹ T (brownianTodaRankTwoRelative x)
        (brownianTodaRankTwoRelative y) (brownianTodaRankTwoDrivers p).2 u := by
  have hS : (√2:ℝ) ≠ 0 := by positivity
  have hSq : (√2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  constructor
  · simp only [brownianTodaRankTwoCenter,brownianTodaPinnedPaths,scaledBrownianBridgePath,
      brownianTodaRankTwoDrivers,normalizedBrownianCenter,smul_apply,smul_eq_mul,
      add_apply,brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge]
    field_simp [hS]
    linear_combination ((p 0 u+p 1 u)-(u:ℝ)/(T:ℝ)*(p 0 T+p 1 T))*hSq
  · simp only [brownianTodaRankTwoRelative,brownianTodaPinnedPaths,scaledBrownianBridgePath,
      brownianTodaRankTwoDrivers,normalizedBrownianDifference,smul_apply,smul_eq_mul,
      sub_apply,brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge]
    field_simp [hS]
    linear_combination ((p 0 u-p 1 u)-(u:ℝ)/(T:ℝ)*(p 0 T-p 1 T))*hSq

private def brownianTodaRankTwoRelativeBridgeWeight (T : ℝ≥0) (x y : ℝ)
    (p : C(ℝ≥0,ℝ)) : ℝ :=
  exp (-(∫ u in (0:ℝ)..(T:ℝ),
    exp (-2*scaledBrownianBridgePath (√2)⁻¹ T x y p u.toNNReal)))

/-- The width-two Toda bridge mass depends only on the relative bridge. -/
theorem brownianTodaBridgeMass_rankTwo_eq_relative (T : ℝ≥0) (x y : Fin 2 → ℝ) :
    brownianTodaBridgeMass T oyTodaHamiltonian x y =
      ∫ p, exp (-(∫ u in (0:ℝ)..(T:ℝ), exp (-2*scaledBrownianBridgePath (√2)⁻¹ T
        (brownianTodaRankTwoRelative x) (brownianTodaRankTwoRelative y) p u.toNNReal))) ∂brownianPathLaw := by
  let f := brownianTodaRankTwoRelativeBridgeWeight T (brownianTodaRankTwoRelative x)
    (brownianTodaRankTwoRelative y)
  have hWeight (p : BrownianBridgeFamily 2) :
      brownianTodaRealWeight T oyTodaHamiltonian (brownianTodaPinnedPaths T x y p) =
        f (brownianTodaRankTwoDrivers p).2 := by
    unfold f brownianTodaRankTwoRelativeBridgeWeight brownianTodaRealWeight
    rw [Fin.prod_univ_one]
    change exp (-(∫ u in Icc (0:ℝ) (T:ℝ),
      exp (brownianTodaPinnedPaths T x y p 1 u.toNNReal-brownianTodaPinnedPaths T x y p 0 u.toNNReal))) = _
    rw [intervalIntegral.integral_of_le T.coe_nonneg,← integral_Icc_eq_integral_Ioc]
    congr 2
    apply integral_congr_ae
    filter_upwards [] with u
    congr 1
    rw [← (brownianTodaPinnedPaths_rankTwo_center_relative T x y p u.toNNReal).2]
    unfold brownianTodaRankTwoRelative
    ring
  have mf : Measurable f := by
    let b (p : C(ℝ≥0,ℝ)) := scaledBrownianBridgePath (√2)⁻¹ T
      (brownianTodaRankTwoRelative x) (brownianTodaRankTwoRelative y) p
    have mb : Measurable b := by
      unfold b scaledBrownianBridgePath
      exact (measurable_brownianBridgePath T
        (brownianTodaRankTwoRelative x/(√2)⁻¹)
        (brownianTodaRankTwoRelative y/(√2)⁻¹)).const_smul ((√2:ℝ)⁻¹)
    let F (q : C(ℝ≥0,ℝ) × ℝ) := exp (-2*b q.1 q.2.toNNReal)
    have mEval : Measurable (fun q : C(ℝ≥0,ℝ) × ℝ ↦ b q.1 q.2.toNNReal) :=
      continuous_eval.measurable.comp ((mb.comp measurable_fst).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd))
    have mF : Measurable F := (mEval.const_mul _).exp
    unfold f brownianTodaRankTwoRelativeBridgeWeight
    simp only [intervalIntegral.integral_of_le T.coe_nonneg]
    exact (mF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (T:ℝ)))).measurable.neg.exp
  unfold brownianTodaBridgeMass
  simp_rw [hWeight]
  change (∫ p : BrownianBridgeFamily 2, (f ∘ Prod.snd) (brownianTodaRankTwoDrivers p)
    ∂(Measure.pi fun _ : Fin 2 ↦ brownianPathLaw)) = ∫ p, f p ∂brownianPathLaw
  rw [← integral_map measurable_brownianTodaRankTwoDrivers.aemeasurable
      (mf.comp measurable_snd).aestronglyMeasurable,map_brownianTodaRankTwoDrivers]
  change (∫ p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ), f p.2 ∂(brownianPathLaw.prod brownianPathLaw)) = _
  rw [← integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable,
    measurePreserving_snd.map_eq]

private theorem heatKernel_rankTwo_free_factor {T : ℝ≥0} (hT : 0 < T) (a b : ℝ) :
    heatKernel T a*heatKernel T b =
      heatKernel (T/2) ((a+b)/2)*heatKernel (T/2) ((a-b)/2)/2 := by
  have hT₀ : 0 < (T:ℝ) := by exact_mod_cast hT
  have hP : 0 < Real.pi*(T:ℝ) := mul_pos Real.pi_pos hT₀
  have hS := sq_sqrt hP.le
  have hS' := sq_sqrt (show 0 ≤ 2*Real.pi*(T:ℝ) by positivity)
  have hDen : (2*Real.pi*((T/2:ℝ≥0):ℝ)) = Real.pi*(T:ℝ) := by push_cast; ring
  simp only [heatKernel_apply,hDen]
  have hE : -a^2/(2*(T:ℝ)) + -b^2/(2*(T:ℝ)) =
      -((a+b)/2)^2/(T:ℝ) + -((a-b)/2)^2/(T:ℝ) := by field_simp [hT₀.ne']; ring
  have hN : ((√(2*Real.pi*(T:ℝ)))⁻¹)^2 = ((√(Real.pi*(T:ℝ)))⁻¹)^2/2 := by
    rw [inv_pow,hS',inv_pow,hS]
    field_simp [Real.pi_pos.ne',hT₀.ne']
  have hTime : (2:ℝ)*((T/2:ℝ≥0):ℝ) = (T:ℝ) := by push_cast; ring
  simp only [hTime]
  calc
    _ = ((√(2*Real.pi*(T:ℝ)))⁻¹)^2*exp (-a^2/(2*(T:ℝ)) + -b^2/(2*(T:ℝ))) := by rw [exp_add]; ring
    _ = ((√(Real.pi*(T:ℝ)))⁻¹)^2*exp (-((a+b)/2)^2/(T:ℝ) + -((a-b)/2)^2/(T:ℝ))/2 := by
      rw [hE,hN]
      ring
    _ = _ := by rw [exp_add]; ring

/-- In its original line coordinates, the width-two Brownian–Toda kernel
is the product of the half-variance center heat kernel and the relative
Toda density, with the two-coordinate Jacobian factor of one half. -/
theorem brownianTodaTransitionDensity_rankTwo_eq_center_relative {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin 2 → ℝ) :
    brownianTodaTransitionDensity T oyTodaHamiltonian x y =
      heatKernel (T/2) (brownianTodaRankTwoCenter y-brownianTodaRankTwoCenter x) *
        oyRankTwoRelativeTodaDensity T (brownianTodaRankTwoRelative x) (brownianTodaRankTwoRelative y) / 2 := by
  unfold brownianTodaTransitionDensity independentHeatDensity
  rw [Fin.prod_univ_two,heatKernel_rankTwo_free_factor hT,brownianTodaBridgeMass_rankTwo_eq_relative]
  have hC : (y 0-x 0+(y 1-x 1))/2 = brownianTodaRankTwoCenter y-brownianTodaRankTwoCenter x := by
    unfold brownianTodaRankTwoCenter
    ring
  have hR : (y 0-x 0-(y 1-x 1))/2 = brownianTodaRankTwoRelative y-brownianTodaRankTwoRelative x := by
    unfold brownianTodaRankTwoRelative
    ring
  rw [hC,hR,oyRankTwoRelativeTodaDensity]
  ring

end HalfSpaceKPZ.Polymer
