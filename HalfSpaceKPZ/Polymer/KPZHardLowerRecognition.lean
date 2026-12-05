module

public import HalfSpaceKPZ.Polymer.KPZRankedHardOrdering
import HalfSpaceKPZ.Polymer.KPZHardPointAtomless
public import HalfSpaceKPZ.Probability.BrownianHardScalarKernel
import HalfSpaceKPZ.Probability.LocalLIntegralReplacement
import HalfSpaceKPZ.Probability.FiniteOrthantMeasureExt
import HalfSpaceKPZ.Probability.PathProductLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Recovering a lower height by probing the top path -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The duration of the (n)-th shrinking probe window. -/
@[expose] def probeWindowLength (n : ℕ) : ℝ≥0 := (n+1)⁻¹

theorem probeWindowLength_pos (n : ℕ) : 0 < probeWindowLength n := by
  unfold probeWindowLength
  positivity

theorem tendsto_probeWindowLength : Tendsto probeWindowLength atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa only [probeWindowLength, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    NNReal.coe_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop))

private def freeDipMass (a : ℝ) (T : ℝ≥0) (r : ℝ) (p : C(ℝ,ℝ)) : ℝ≥0∞ :=
  brownianBridgeDipProbability (√2) T (p a) (p (a+(T:ℝ))) r

private theorem measurable_freeDipMass (a : ℝ) (T : ℝ≥0) (r : ℝ) : Measurable (freeDipMass a T r) :=
  (measurable_brownianBridgeDipProbability (√2) T r).comp
    ((ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval (a+(T:ℝ))))

/-- The observed dip indicator divided by its free bridge probability at the observed endpoints. -/
def topCurveNormalizedProbe (a : ℝ) (T : ℝ≥0) (r : ℝ) (p : C(ℝ,ℝ)) : ℝ≥0∞ :=
  (brownianCompactDip T r).indicator (fun _ ↦ 1) (oySpatialWindow 0 a T (fun _ ↦ p)) /
    freeDipMass a T r p

private theorem measurable_topCurveNormalizedProbe (a : ℝ) (T : ℝ≥0) (r : ℝ) :
    Measurable (topCurveNormalizedProbe a T r) :=
  ((measurable_const.indicator (measurableSet_brownianCompactDip T r)).comp
    ((continuous_oySpatialWindow 0 a T).comp (continuous_pi fun _ ↦ continuous_id)).measurable).div
      (measurable_freeDipMass a T r)

private def scalarHardProbeMass (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (f : ℕ → C(ℝ,ℝ)) : ℝ≥0∞ :=
  let E := oySpatialTopBlockExterior 0 a T
  kpzHardKernel 0 a hT (E f) (brownianCompactDip T r) / freeDipMass a T r (f 0)

private theorem measurable_scalarHardProbeMass (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ) :
    Measurable (scalarHardProbeMass a hT r) :=
  (((kpzHardKernel 0 a hT).measurable_coe (measurableSet_brownianCompactDip T r)).comp
    (measurable_oySpatialTopBlockExterior 0 a T)).div
      ((measurable_freeDipMass a T r).comp (measurable_pi_apply 0))

private theorem lintegral_scalarHardProbeMass_exterior {μ : Measure (ℕ → C(ℝ,ℝ))} [IsProbabilityMeasure μ]
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (hGibbs : let E := oySpatialTopBlockExterior 0 a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow 0 a T f)) =
        (μ.map E).compProd (kpzHardKernel 0 a hT))
    (W : OYSpatialTopBlockExterior 0 a T → ℝ≥0∞) (mW : Measurable W) :
    (∫⁻ f, W (oySpatialTopBlockExterior 0 a T f) * scalarHardProbeMass a hT r f ∂μ) =
      ∫⁻ f, W (oySpatialTopBlockExterior 0 a T f) * topCurveNormalizedProbe a T r (f 0) ∂μ := by
  let E := oySpatialTopBlockExterior 0 a T
  let P := oySpatialPrefixParameters 0 0 a T ∘ prefixProductProjection 1
  let I := oySpatialTopBlockWindow 0 a T
  let J (f : ℕ → C(ℝ,ℝ)) := (E f,I f)
  let K := kpzHardKernel 0 a hT
  let V := brownianCompactDip T r
  let R (p : OYSpatialTopBlockExterior 0 a T) :=
    brownianBridgeDipProbability (√2) T ((P p).1.1 0) ((P p).1.2 0) r
  let G (pair : OYSpatialTopBlockExterior 0 a T × (Fin 1 → C(Iic T,ℝ))) :=
    W pair.1 * (V.indicator (fun _ ↦ (1:ℝ≥0∞)) pair.2 / R pair.1)
  have mE := measurable_oySpatialTopBlockExterior 0 a T
  have mI := (continuous_oySpatialTopBlockWindow 0 a T).measurable
  have mP := (continuous_oySpatialPrefixParameters 0 0 a T).measurable.comp (measurable_prefixProductProjection 1)
  have mR : Measurable R := (measurable_brownianBridgeDipProbability (√2) T r).comp
    (((measurable_pi_apply 0).comp mP.fst.fst).prodMk ((measurable_pi_apply 0).comp mP.fst.snd))
  have mV := measurableSet_brownianCompactDip T r
  have mG : Measurable G :=
    (mW.comp measurable_fst).mul
      (((measurable_const.indicator mV).comp measurable_snd).div (mR.comp measurable_fst))
  have hR (f : ℕ → C(ℝ,ℝ)) : R (E f) = freeDipMass a T r (f 0) := rfl
  have hG (f : ℕ → C(ℝ,ℝ)) : G (J f) = W (E f) * topCurveNormalizedProbe a T r (f 0) := by
    rw [topCurveNormalizedProbe, ← hR]
    rfl
  rw [show (∫⁻ f, W (E f) * topCurveNormalizedProbe a T r (f 0) ∂μ) =
    ∫⁻ f, G (J f) ∂μ from lintegral_congr fun f ↦ (hG f).symm]
  rw [← lintegral_map mG (mE.prodMk mI), hGibbs, Measure.lintegral_compProd mG,
    lintegral_map (mG.lintegral_kernel_prod_right' (κ := K)) mE]
  apply lintegral_congr
  intro f
  have he : (fun z ↦ G (E f,z)) =
      fun z ↦ (W (E f) * (R (E f))⁻¹) * V.indicator (fun _ ↦ (1:ℝ≥0∞)) z := by
    funext z
    change W (E f) * (_ / _) = _
    rw [div_eq_mul_inv, mul_comm (V.indicator (fun _ ↦ (1:ℝ≥0∞)) z), ← mul_assoc]
  rw [he, lintegral_const_mul _ (measurable_const.indicator mV), lintegral_indicator_const mV,
    one_mul, mul_assoc, mul_comm (R (E f))⁻¹, ← div_eq_mul_inv, hR]
  rfl

private theorem lintegral_scalarHardProbeMass {μ : Measure (ℕ → C(ℝ,ℝ))} [IsProbabilityMeasure μ]
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (hGibbs : let E := oySpatialTopBlockExterior 0 a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow 0 a T f)) =
        (μ.map E).compProd (kpzHardKernel 0 a hT)) :
    (∫⁻ f, scalarHardProbeMass a hT r f ∂μ) =
      ∫⁻ p, topCurveNormalizedProbe a T r p ∂(μ.map (fun f ↦ f 0)) := by
  rw [lintegral_map (measurable_topCurveNormalizedProbe a T r) (measurable_pi_apply 0)]
  simpa only [one_mul] using lintegral_scalarHardProbeMass_exterior a hT r hGibbs
    (fun _ ↦ (1:ℝ≥0∞)) measurable_const

private def scalarProbeParameters (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    BrownianBridgeEndpointPair 1 × C(Iic T,ℝ) :=
  oySpatialPrefixParameters 0 0 a T
    (prefixProductProjection 1 (oySpatialTopBlockExterior 0 a T f))

private def localLowerWall (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) : C(ℝ≥0,ℝ) :=
  brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ (scalarProbeParameters a T f).2) 0

private theorem localLowerWall_apply (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ))
    (u : ℝ≥0) (hu : u ≤ T) : localLowerWall a T f u = f 1 (a+(u:ℝ)) := by
  change f 1 (a+((min u T : ℝ≥0):ℝ)) = _
  rw [min_eq_left hu]

private theorem scalarHardProbeMass_eq (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (f : ℕ → C(ℝ,ℝ)) (h₀ : f 1 a < f 0 a)
    (h₁ : f 1 (a+(T:ℝ)) < f 0 (a+(T:ℝ))) :
    scalarHardProbeMass a hT r f =
      brownianPathLaw[brownianBridgeDip (√2) T (f 0 a) (f 0 (a+(T:ℝ))) r |
        (brownianBridgeCrossesLower (√2) T (f 0 a) (f 0 (a+(T:ℝ))) (localLowerWall a T f))ᶜ] /
          brownianPathLaw (brownianBridgeDip (√2) T (f 0 a) (f 0 (a+(T:ℝ))) r) := by
  dsimp only [scalarHardProbeMass, freeDipMass]
  rw [kpzHardKernel_apply_eq_prefix 0 0 a hT, kpzHardPrefixKernel_apply,
    ← measure_brownianBridgeDip_eq_probability (by positivity : 0 < √2) hT]
  have hx : (scalarProbeParameters a T f).2 ⟨0, mem_Iic.mpr zero_le⟩ <
      (scalarProbeParameters a T f).1.1 0 := by
    change f 1 (a+((0:ℝ≥0):ℝ)) < f 0 a
    simpa only [NNReal.coe_zero, add_zero] using h₀
  have hr : (scalarProbeParameters a T f).2 ⟨T, le_rfl⟩ <
      (scalarProbeParameters a T f).1.2 0 := h₁
  change brownianHardNearestLowerCompactKernel 0 (√2) hT (scalarProbeParameters a T f)
    (brownianCompactDip T r) / _ = _
  rw [brownianHardNearestLowerCompactKernel_scalar_dip (by positivity) hT
    (scalarProbeParameters a T f) hx hr r]
  rfl

private theorem scalarHardProbeMass_le_one (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (f : ℕ → C(ℝ,ℝ)) (h₀ : f 1 a < f 0 a)
    (h₁ : f 1 (a+(T:ℝ)) < f 0 (a+(T:ℝ))) : scalarHardProbeMass a hT r f ≤ 1 := by
  rw [scalarHardProbeMass_eq a hT r f h₀ h₁]
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero)).mpr
  rw [one_mul]
  exact cond_brownianBridgeDip_avoidsLower_le (by positivity) hT _ _ _ _

private theorem scalarHardProbeMass_eq_one_of_lt (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (f : ℕ → C(ℝ,ℝ)) (h₀ : f 1 a < f 0 a)
    (h₁ : f 1 (a+(T:ℝ)) < f 0 (a+(T:ℝ))) (h : f 0 a < r) :
    scalarHardProbeMass a hT r f = 1 := by
  rw [scalarHardProbeMass_eq a hT r f h₀ h₁]
  let μ := brownianPathLaw
  let D := brownianBridgeDip (√2) T (f 0 a) (f 0 (a+(T:ℝ))) r
  let C := brownianBridgeCrossesLower (√2) T (f 0 a) (f 0 (a+(T:ℝ))) (localLowerWall a T f)
  have mD : MeasurableSet D := measurableSet_brownianBridgeDip ..
  have mC : MeasurableSet C := measurableSet_brownianBridgeCrossesLower ..
  have hD : μ D = 1 := by
    change brownianPathLaw (brownianBridgeDip (√2) T (f 0 a) (f 0 (a+(T:ℝ))) r) = 1
    rw [measure_brownianBridgeDip_eq_probability (by positivity) hT,
      brownianBridgeDipProbability, ite_eq_right]
    exact fun hr ↦ (hr.trans_le (min_le_left _ _)).not_ge h.le
  have hA : μ Cᶜ ≠ 0 := by
    apply measure_brownianHardScalarAvoidance_ne_zero (by positivity) hT (scalarProbeParameters a T f)
    · change f 1 (a+((0:ℝ≥0):ℝ)) < f 0 a
      simpa only [NNReal.coe_zero, add_zero] using h₀
    · exact h₁
  have hcD : μ Dᶜ = 0 := by rw [measure_compl mD (measure_ne_top μ _), measure_univ, hD, tsub_self]
  have hI : μ (Cᶜ ∩ D) = μ Cᶜ := by
    have h' := measure_inter_add_sdiff (μ := μ) Cᶜ mD
    rw [Set.sdiff_eq, measure_mono_null inter_subset_right hcD, add_zero] at h'
    exact h'
  change μ[D | Cᶜ] / μ D = 1
  rw [cond_apply mC.compl, hI, hD, div_one, ENNReal.inv_mul_cancel hA (measure_ne_top μ _)]

private theorem tendsto_scalarHardProbeMass (a r : ℝ) (f : ℕ → C(ℝ,ℝ))
    (hOrdered : ∀ x : ℝ, f 1 x < f 0 x) (hTop : f 0 a ≠ r) (hLower : f 1 a ≠ r) :
    Tendsto (fun n ↦ scalarHardProbeMass a (probeWindowLength_pos n) r f) atTop
      (𝓝 (if f 1 a < r then 1 else 0)) := by
  by_cases hr : r < f 0 a
  · have hT : Tendsto (fun n ↦ (probeWindowLength n:ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero, Function.comp_def] using
        NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_probeWindowLength
    have hNear : Tendsto (fun n ↦ a+(probeWindowLength n:ℝ)) atTop (𝓝 a) := by
      simpa only [add_zero] using hT.const_add a
    have hy := (f 0).continuous.continuousAt.tendsto.comp hNear
    have hLocal (d : ℝ) (hd : 0 < d) :
        ∀ᶠ n in atTop, ∀ u ≤ probeWindowLength n,
          |localLowerWall a (probeWindowLength n) f u-f 1 a| < d := by
      obtain ⟨ε,hε,hMod⟩ := Metric.tendsto_nhds_nhds.mp
        ((f 1).continuous.continuousAt.tendsto) d hd
      filter_upwards [hT.eventually_lt_const hε] with n hn u hu
      have huv : (u:ℝ) ≤ probeWindowLength n := hu
      have ht : dist (a+(u:ℝ)) a < ε := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg u)]
        exact huv.trans_lt hn
      rw [localLowerWall_apply a _ f u hu]
      simpa only [Real.dist_eq] using hMod ht
    have hClose {q : ℝ} (hq : f 1 a < q) :
        ∀ᶠ n in atTop, ∀ u ≤ probeWindowLength n, localLowerWall a (probeWindowLength n) f u ≤ q := by
      filter_upwards [hLocal (q-f 1 a) (sub_pos.mpr hq)] with n hn u hu
      linarith [(abs_lt.mp (hn u hu)).2]
    have hFar {q : ℝ} (hq : q < f 1 a) :
        ∀ᶠ n in atTop, ∀ u ≤ probeWindowLength n, q ≤ localLowerWall a (probeWindowLength n) f u := by
      filter_upwards [hLocal (f 1 a-q) (sub_pos.mpr hq)] with n hn u hu
      linarith [(abs_lt.mp (hn u hu)).1]
    have h := tendsto_brownianBridgeNormalizedDip probeWindowLength_pos tendsto_probeWindowLength
      (by positivity : 0 < √2) (x := fun _ ↦ f 0 a) (y := fun n ↦ f 0 (a+(probeWindowLength n:ℝ)))
      tendsto_const_nhds hy (hOrdered a) hr hLower (lower := fun n ↦ localLowerWall a (probeWindowLength n) f)
      (fun _ ↦ hClose) (fun _ ↦ hFar)
    exact h.congr fun n ↦ (scalarHardProbeMass_eq a (probeWindowLength_pos n) r f
      (hOrdered a) (hOrdered _)).symm
  · have hra : f 0 a < r := lt_of_le_of_ne (le_of_not_gt hr) hTop
    rw [ite_eq_left ((hOrdered a).trans hra)]
    exact tendsto_const_nhds.congr fun n ↦
      (scalarHardProbeMass_eq_one_of_lt a (probeWindowLength_pos n) r f
        (hOrdered a) (hOrdered _) hra).symm

/-- At a threshold without atoms, the second curve's one-point distribution
is recovered from normalized dip observables of the top path alone. -/
theorem tendsto_topCurveNormalizedProbe_to_lower_probability
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} (a r : ℝ)
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (s : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m s T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m s T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m s hT))
    (hTop : ∀ᵐ f ∂μ.toMeasure, f 0 a ≠ r) (hLower : ∀ᵐ f ∂μ.toMeasure, f 1 a ≠ r) :
    Tendsto (fun n ↦ ∫⁻ p, topCurveNormalizedProbe a (probeWindowLength n) r p
        ∂(μ.toMeasure.map (fun f ↦ f 0))) atTop
      (𝓝 (μ.toMeasure {f | f 1 a < r})) := by
  let A := {f : ℕ → C(ℝ,ℝ) | f 1 a < r}
  have mA : MeasurableSet A :=
    measurableSet_lt ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply 1)) measurable_const
  have hOrder := ae_strictAnti_paths_of_kpzHardGibbs hOrdered hGibbs
  have hDom (n : ℕ) :
      (fun f ↦ scalarHardProbeMass a (probeWindowLength_pos n) r f) ≤ᵐ[μ.toMeasure] fun _ ↦ 1 := by
    filter_upwards [hOrder] with f hf
    exact scalarHardProbeMass_le_one a (probeWindowLength_pos n) r f (hf a Nat.zero_lt_one)
      (hf _ Nat.zero_lt_one)
  have hConv : ∀ᵐ f ∂μ.toMeasure,
      Tendsto (fun n ↦ scalarHardProbeMass a (probeWindowLength_pos n) r f)
        atTop (𝓝 (A.indicator (fun _ ↦ (1:ℝ≥0∞)) f)) := by
    filter_upwards [hOrder, hTop, hLower] with f hf ht hl
    have h := tendsto_scalarHardProbeMass a r f (fun s ↦ hf s Nat.zero_lt_one) ht hl
    by_cases hm : f 1 a < r
    · simpa only [ite_eq_left hm, indicator_of_mem (show f ∈ A from hm)] using h
    · simpa only [ite_eq_right hm, indicator_of_notMem (show f ∉ A from hm)] using h
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ.toMeasure) (fun _ ↦ (1:ℝ≥0∞))
    (fun n ↦ measurable_scalarHardProbeMass a (probeWindowLength_pos n) r) hDom (by simp) hConv
  rw [lintegral_indicator_const mA, one_mul] at h
  refine h.congr fun n ↦ ?_
  exact lintegral_scalarHardProbeMass a (probeWindowLength_pos n) r
    (hGibbs 0 a (probeWindowLength n) (probeWindowLength_pos n))

/-- Two hard Gibbs laws with the same top path law have the same second-curve
marginal at every deterministic point. -/
theorem map_secondCurve_eval_eq_of_topCurveLaw
    {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hνOrder : ∀ x : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hμGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hνGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hTop : μ.toMeasure.map (fun f ↦ f 0) = ν.toMeasure.map (fun f ↦ f 0)) (a : ℝ) :
    μ.toMeasure.map (fun f ↦ f 1 a) = ν.toMeasure.map (fun f ↦ f 1 a) := by
  let q (f : ℕ → C(ℝ,ℝ)) := f 1 a
  have mq : Measurable q := (ContinuousMap.measurable_eval a).comp (measurable_pi_apply 1)
  change μ.toMeasure.map q = ν.toMeasure.map q
  apply Measure.ext_of_Iic
  intro r
  have hμA := ae_kpzHardGibbs_eval_ne hμGibbs 1 a r
  have hνA := ae_kpzHardGibbs_eval_ne hνGibbs 1 a r
  have hμ₁ : μ.toMeasure.map q {r} = 0 := by
    rw [Measure.map_apply mq (measurableSet_singleton r)]
    change μ.toMeasure {f | f 1 a = r} = 0
    simpa only [ae_iff, not_not] using hμA
  have hν₁ : ν.toMeasure.map q {r} = 0 := by
    rw [Measure.map_apply mq (measurableSet_singleton r)]
    change ν.toMeasure {f | f 1 a = r} = 0
    simpa only [ae_iff, not_not] using hνA
  rw [← measure_congr (Iio_ae_eq_Iic' hμ₁), ← measure_congr (Iio_ae_eq_Iic' hν₁),
    Measure.map_apply mq measurableSet_Iio, Measure.map_apply mq measurableSet_Iio]
  have hμ := tendsto_topCurveNormalizedProbe_to_lower_probability a r hμOrder hμGibbs
    (ae_kpzHardGibbs_eval_ne hμGibbs 0 a r) hμA
  have hν := tendsto_topCurveNormalizedProbe_to_lower_probability a r hνOrder hνGibbs
    (ae_kpzHardGibbs_eval_ne hνGibbs 0 a r) hνA
  rw [hTop] at hμ
  exact tendsto_nhds_unique hμ hν

/-- The same probe recovers the second-curve height jointly with arbitrary
bounded nonnegative tests of finitely many top-curve heights. -/
theorem tendsto_topCurveNormalizedProbe_mul_top_eval
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} (a r : ℝ)
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (s : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m s T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m s T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m s hT))
    {ι : Type*} [Finite ι] (b : ι → ℝ) (φ : (ι → ℝ) → ℝ≥0∞)
    (mφ : Measurable φ) {C : ℝ≥0∞} (hC : C ≠ ∞) (hφ : ∀ p, φ p ≤ C) :
    Tendsto (fun n ↦ ∫⁻ p, φ (fun i ↦ p (b i)) * topCurveNormalizedProbe a (probeWindowLength n) r p
        ∂(μ.toMeasure.map (fun f ↦ f 0))) atTop
      (𝓝 (∫⁻ f in {f | f 1 a < r}, φ (fun i ↦ f 0 (b i)) ∂μ.toMeasure)) := by
  let A := {f : ℕ → C(ℝ,ℝ) | f 1 a < r}
  let w (f : ℕ → C(ℝ,ℝ)) := φ (fun i ↦ f 0 (b i))
  have mw : Measurable w := mφ.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (b i)).comp (measurable_pi_apply 0))
  have mA : MeasurableSet A :=
    measurableSet_lt ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply 1)) measurable_const
  have hOrder := ae_strictAnti_paths_of_kpzHardGibbs hOrdered hGibbs
  have hTop := ae_kpzHardGibbs_eval_ne hGibbs 0 a r
  have hLower := ae_kpzHardGibbs_eval_ne hGibbs 1 a r
  have hDom (n : ℕ) :
      (fun f ↦ w f * scalarHardProbeMass a (probeWindowLength_pos n) r f) ≤ᵐ[μ.toMeasure]
        fun _ ↦ C := by
    filter_upwards [hOrder] with f hf
    have hs := scalarHardProbeMass_le_one a (probeWindowLength_pos n) r f (hf a Nat.zero_lt_one)
      (hf _ Nat.zero_lt_one)
    exact (mul_le_mul' (hφ _) hs).trans_eq (mul_one C)
  have hConv : ∀ᵐ f ∂μ.toMeasure,
      Tendsto (fun n ↦ w f * scalarHardProbeMass a (probeWindowLength_pos n) r f)
        atTop (𝓝 (A.indicator w f)) := by
    filter_upwards [hOrder, hTop, hLower] with f hf ht hl
    have hw : w f ≠ ∞ := ne_top_of_le_ne_top hC (hφ _)
    have h := ENNReal.Tendsto.const_mul (a := w f)
      (tendsto_scalarHardProbeMass a r f (fun s ↦ hf s Nat.zero_lt_one) ht hl) (Or.inr hw)
    by_cases hm : f 1 a < r
    · simpa only [ite_eq_left hm, mul_one, indicator_of_mem (show f ∈ A from hm)] using h
    · simpa only [ite_eq_right hm, mul_zero, indicator_of_notMem (show f ∉ A from hm)] using h
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ.toMeasure) (fun _ ↦ C)
    (fun n ↦ mw.mul (measurable_scalarHardProbeMass a (probeWindowLength_pos n) r))
    hDom (by simpa using hC) hConv
  rw [lintegral_indicator mA] at h
  refine h.congr' ?_
  have ht : Tendsto (fun n ↦ a+(probeWindowLength n:ℝ)) atTop (𝓝 a) := by
    have h' : Tendsto (fun n ↦ (probeWindowLength n:ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero, Function.comp_def] using
        NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_probeWindowLength
    simpa only [add_zero] using h'.const_add a
  have hOut (i : ι) : ∀ᶠ n in atTop, b i ∈ OYSpatialOutsideTime a (probeWindowLength n) := by
    by_cases hb : b i ≤ a
    · exact Eventually.of_forall fun _ ↦ Or.inl hb
    · filter_upwards [ht.eventually_lt_const (lt_of_not_ge hb)] with n hn
      exact Or.inr hn.le
  filter_upwards [Filter.eventually_all.mpr hOut] with n hn
  let T := probeWindowLength n
  let W (p : OYSpatialTopBlockExterior 0 a T) := φ (fun i ↦ p.2 0 ⟨b i,hn i⟩)
  have mW : Measurable W := mφ.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (⟨b i,hn i⟩ : OYSpatialOutsideTime a T)).comp
      ((measurable_pi_apply 0).comp measurable_snd))
  have hEq := lintegral_scalarHardProbeMass_exterior a (probeWindowLength_pos n) r
    (hGibbs 0 a T (probeWindowLength_pos n)) W mW
  have mObs : Measurable (fun p : C(ℝ,ℝ) ↦ φ (fun i ↦ p (b i)) * topCurveNormalizedProbe a T r p) :=
    (mφ.comp (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (b i))).mul
      (measurable_topCurveNormalizedProbe a T r)
  rw [lintegral_map mObs (measurable_pi_apply 0)]
  exact hEq

@[expose] def readDisjointSpatialWindow {a b : ℝ} {T U : ℝ≥0}
    (h : ∀ u : Iic U, b+(u.val:ℝ) ∈ OYSpatialOutsideTime a T)
    (p : C(OYSpatialOutsideTime a T,ℝ)) : C(Iic U,ℝ) :=
  p.comp ⟨fun u ↦ ⟨b+(u.val:ℝ),h u⟩, (by fun_prop : Continuous (fun u : Iic U ↦ b+(u.val:ℝ))).subtype_mk h⟩

theorem measurable_readDisjointSpatialWindow {a b : ℝ} {T U : ℝ≥0}
    (h : ∀ u : Iic U, b+(u.val:ℝ) ∈ OYSpatialOutsideTime a T) :
    Measurable (readDisjointSpatialWindow h) := ContinuousMap.continuous_precomp _ |>.measurable

private def compactProbeEndpoints (U : ℝ≥0) (p : C(Iic U,ℝ)) : BrownianBridgeEndpointPair 1 :=
  (fun _ ↦ p ⟨0,mem_Iic.mpr zero_le⟩,fun _ ↦ p ⟨U,le_rfl⟩)

private theorem measurable_compactProbeEndpoints (U : ℝ≥0) : Measurable (compactProbeEndpoints U) :=
  (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic U)).prodMk
    (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval (⟨U,le_rfl⟩ : Iic U))

private theorem exists_topCurveProbe_exterior {a b : ℝ} {T U : ℝ≥0} (r : ℝ)
    (h : ∀ u : Iic U, b+(u.val:ℝ) ∈ OYSpatialOutsideTime a T) :
    ∃ H : OYSpatialTopBlockExterior 0 a T → ℝ≥0∞, Measurable H ∧
      ∀ f, H (oySpatialTopBlockExterior 0 a T f) = topCurveNormalizedProbe b U r (f 0) := by
  let P (p : OYSpatialTopBlockExterior 0 a T) := readDisjointSpatialWindow h (p.2 0)
  have mP : Measurable P := (measurable_readDisjointSpatialWindow h).comp
    ((measurable_pi_apply 0).comp measurable_snd)
  let d (p : OYSpatialTopBlockExterior 0 a T) := compactProbeEndpoints U (P p)
  have md : Measurable d := (measurable_compactProbeEndpoints U).comp mP
  let R (p : OYSpatialTopBlockExterior 0 a T) :=
    brownianBridgeDipProbability (√2) U ((d p).1 0) ((d p).2 0) r
  have mR : Measurable R := (measurable_brownianBridgeDipProbability (√2) U r).comp
    (((measurable_pi_apply 0).comp md.fst).prodMk ((measurable_pi_apply 0).comp md.snd))
  let H (p : OYSpatialTopBlockExterior 0 a T) :=
    (brownianCompactDip U r).indicator (fun _ ↦ (1:ℝ≥0∞)) (fun _ ↦ P p) / R p
  refine ⟨H, ((measurable_const.indicator (measurableSet_brownianCompactDip U r)).comp
    (Measurable.of_eval fun _ ↦ mP)).div mR, ?_⟩
  intro f
  have hR : R (oySpatialTopBlockExterior 0 a T f) = freeDipMass b U r (f 0) := by
    change brownianBridgeDipProbability (√2) U (f 0 (b+((0:ℝ≥0):ℝ))) (f 0 (b+(U:ℝ))) r = _
    rw [NNReal.coe_zero, add_zero]
    rfl
  rw [topCurveNormalizedProbe, ← hR]
  rfl

private theorem exists_scalarHardProbeMass_exterior {a b : ℝ} {T U : ℝ≥0} (hU : 0 < U) (r : ℝ)
    (h : ∀ u : Iic U, b+(u.val:ℝ) ∈ OYSpatialOutsideTime a T) :
    ∃ H : OYSpatialTopBlockExterior 0 a T → ℝ≥0∞, Measurable H ∧
      ∀ f, H (oySpatialTopBlockExterior 0 a T f) = scalarHardProbeMass b hU r f := by
  let P (p : OYSpatialTopBlockExterior 0 a T) :=
    (compactProbeEndpoints U (readDisjointSpatialWindow h (p.2 0)),
      readDisjointSpatialWindow h (p.1 0).1)
  have mRead := measurable_readDisjointSpatialWindow h
  have mP : Measurable P :=
    ((measurable_compactProbeEndpoints U).comp (mRead.comp ((measurable_pi_apply 0).comp measurable_snd))).prodMk
      (mRead.comp ((measurable_pi_apply 0).comp measurable_fst).fst)
  let R (p : OYSpatialTopBlockExterior 0 a T) :=
    brownianBridgeDipProbability (√2) U ((P p).1.1 0) ((P p).1.2 0) r
  have mR : Measurable R := (measurable_brownianBridgeDipProbability (√2) U r).comp
    (((measurable_pi_apply 0).comp mP.fst.fst).prodMk ((measurable_pi_apply 0).comp mP.fst.snd))
  let H (p : OYSpatialTopBlockExterior 0 a T) :=
    brownianHardNearestLowerCompactKernel 0 (√2) hU (P p) (brownianCompactDip U r) / R p
  refine ⟨H, (((brownianHardNearestLowerCompactKernel 0 (√2) hU).measurable_coe
    (measurableSet_brownianCompactDip U r)).comp mP).div mR, ?_⟩
  intro f
  have hP : P (oySpatialTopBlockExterior 0 a T f) = scalarProbeParameters b U f := by
    apply Prod.ext
    · apply Prod.ext
      · funext i
        rw [Subsingleton.elim i 0]
        change f 0 (b+((0:ℝ≥0):ℝ)) = f 0 b
        rw [NNReal.coe_zero, add_zero]
      · funext i
        rw [Subsingleton.elim i 0]
        rfl
    · rfl
  have hR : R (oySpatialTopBlockExterior 0 a T f) = freeDipMass b U r (f 0) := by
    change brownianBridgeDipProbability (√2) U ((P (oySpatialTopBlockExterior 0 a T f)).1.1 0)
      ((P (oySpatialTopBlockExterior 0 a T f)).1.2 0) r = _
    rw [hP]
    rfl
  change brownianHardNearestLowerCompactKernel 0 (√2) hU (P (oySpatialTopBlockExterior 0 a T f))
    (brownianCompactDip U r) / R (oySpatialTopBlockExterior 0 a T f) = _
  rw [hP, hR]
  dsimp only [scalarHardProbeMass]
  rw [kpzHardKernel_apply_eq_prefix 0 0 b hU, kpzHardPrefixKernel_apply]
  rfl

theorem eventually_probeWindows_separated {ι : Type*} [Finite ι]
    (a : ι → ℝ) (ha : Function.Injective a) :
    ∀ᶠ n in atTop, ∀ i j, j ≠ i → ∀ u : Iic (probeWindowLength n),
      a j+(u.val:ℝ) ∈ OYSpatialOutsideTime (a i) (probeWindowLength n) := by
  have h0 : Tendsto (fun n ↦ (probeWindowLength n:ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero, Function.comp_def] using
      NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_probeWindowLength
  have hτ (i : ι) : Tendsto (fun n ↦ a i+(probeWindowLength n:ℝ)) atTop (𝓝 (a i)) := by
    simpa only [add_zero] using h0.const_add (a i)
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : j = i
  · exact Eventually.of_forall fun _ h' ↦ (h' h).elim
  rcases lt_or_gt_of_ne (fun h' ↦ h (ha h')) with hji | hij
  · filter_upwards [(hτ j).eventually_lt_const hji] with n hn _ u
    exact Or.inl ((add_le_add_right (show (u.val:ℝ) ≤ probeWindowLength n from u.property) _).trans hn.le)
  · filter_upwards [(hτ i).eventually_lt_const hij] with n hn _ u
    exact Or.inr (hn.le.trans (le_add_of_nonneg_right u.val.property))

/-- Products of normalized dip probes recover second-curve joint orthants
weighted by a bounded function of arbitrary finitely many top-curve values. -/
theorem tendsto_topCurveNormalizedProbe_prod_mul_top_eval
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (s : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m s T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m s T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m s hT))
    {ι κ : Type*} [Fintype ι] [Finite κ] (a r : ι → ℝ) (ha : Function.Injective a)
    (b : κ → ℝ) (φ : (κ → ℝ) → ℝ≥0∞) (mφ : Measurable φ)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hφ : ∀ p, φ p ≤ C) :
    Tendsto (fun n ↦ ∫⁻ p, φ (fun j ↦ p (b j)) *
        ∏ i, topCurveNormalizedProbe (a i) (probeWindowLength n) (r i) p
        ∂(μ.toMeasure.map (fun f ↦ f 0))) atTop
      (𝓝 (∫⁻ f in {f | ∀ i, f 1 (a i) < r i}, φ (fun j ↦ f 0 (b j)) ∂μ.toMeasure)) := by
  classical
  let A := {f : ℕ → C(ℝ,ℝ) | ∀ i, f 1 (a i) < r i}
  let w (f : ℕ → C(ℝ,ℝ)) := φ (fun j ↦ f 0 (b j))
  let G (n : ℕ) (i : ι) (f : ℕ → C(ℝ,ℝ)) :=
    scalarHardProbeMass (a i) (probeWindowLength_pos n) (r i) f
  have mw : Measurable w := mφ.comp (Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval (b j)).comp (measurable_pi_apply 0))
  have mA : MeasurableSet A := by
    rw [show A = ⋂ i, {f : ℕ → C(ℝ,ℝ) | f 1 (a i) < r i} from by ext f; simp [A]]
    exact .iInter fun i ↦ measurableSet_lt ((ContinuousMap.measurable_eval (a i)).comp
      (measurable_pi_apply 1)) measurable_const
  have hOrder := ae_strictAnti_paths_of_kpzHardGibbs hOrdered hGibbs
  have hDom (n : ℕ) : (fun f ↦ w f * ∏ i, G n i f) ≤ᵐ[μ.toMeasure] fun _ ↦ C := by
    filter_upwards [hOrder] with f hf
    have h : (∏ i, G n i f) ≤ 1 := Finset.prod_le_one fun i _ ↦
      scalarHardProbeMass_le_one (a i) (probeWindowLength_pos n) (r i) f
        (hf _ Nat.zero_lt_one) (hf _ Nat.zero_lt_one)
    exact (mul_le_mul' (hφ _) h).trans_eq (mul_one C)
  have hConv :
      ∀ᵐ f ∂μ.toMeasure, Tendsto (fun n ↦ w f * ∏ i, G n i f) atTop (𝓝 (A.indicator w f)) := by
    have hTop := ae_all_iff.mpr (fun i ↦ ae_kpzHardGibbs_eval_ne hGibbs 0 (a i) (r i))
    have hLower := ae_all_iff.mpr (fun i ↦ ae_kpzHardGibbs_eval_ne hGibbs 1 (a i) (r i))
    filter_upwards [hOrder,hTop,hLower] with f hf ht hl
    have h := ENNReal.tendsto_finsetProd_of_ne_top (f := fun i n ↦ G n i f)
      (a := fun i ↦ if f 1 (a i) < r i then 1 else 0) Finset.univ
      (fun i _ ↦ tendsto_scalarHardProbeMass (a i) (r i) f (fun s ↦ hf s Nat.zero_lt_one) (ht i) (hl i))
      (fun i _ ↦ by split <;> simp)
    have hw : w f ≠ ∞ := ne_top_of_le_ne_top hC (hφ _)
    convert ENNReal.Tendsto.const_mul (a := w f) h (Or.inr hw) using 1
    by_cases hA : f ∈ A
    · simp only [indicator_of_mem hA, ite_eq_left (hA _), Finset.prod_const_one, mul_one]
    · obtain ⟨i, hi⟩ := not_forall.mp hA
      rw [indicator_of_notMem hA, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ.toMeasure) (fun _ ↦ C)
    (fun n ↦ mw.mul (Finset.measurable_prod _ fun i _ ↦ measurable_scalarHardProbeMass
      (a i) (probeWindowLength_pos n) (r i))) hDom (by simpa using hC) hConv
  rw [lintegral_indicator mA] at h
  refine h.congr' ?_
  have hOut (i : ι) (j : κ) : ∀ᶠ n in atTop, b j ∈ OYSpatialOutsideTime (a i) (probeWindowLength n) := by
    by_cases hb : b j ≤ a i
    · exact Eventually.of_forall fun _ ↦ Or.inl hb
    · have ht : Tendsto (fun n ↦ (probeWindowLength n:ℝ)) atTop (𝓝 0) := by
        simpa only [NNReal.coe_zero, Function.comp_def] using
          NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_probeWindowLength
      have hA : Tendsto (fun n ↦ a i+(probeWindowLength n:ℝ)) atTop (𝓝 (a i)) := by
        simpa only [add_zero] using ht.const_add (a i)
      filter_upwards [hA.eventually_lt_const (lt_of_not_ge hb)] with n hn
      exact Or.inr hn.le
  have hBoth : ∀ᶠ n in atTop, ∀ i j, b j ∈ OYSpatialOutsideTime (a i) (probeWindowLength n) :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hOut i)
  filter_upwards [eventually_probeWindows_separated a ha, hBoth] with n hn ho
  let T := probeWindowLength n
  let hT := probeWindowLength_pos n
  let E (i : ι) := oySpatialTopBlockExterior 0 (a i) T
  let F (i : ι) (f : ℕ → C(ℝ,ℝ)) := topCurveNormalizedProbe (a i) T (r i) (f 0)
  have hAverage (i : ι) (w : OYSpatialTopBlockExterior 0 (a i) T → ℝ≥0∞) (mw : Measurable w) :
      (∫⁻ f, w (E i f) * F i f ∂μ.toMeasure) = ∫⁻ f, w (E i f) * G n i f ∂μ.toMeasure :=
    (lintegral_scalarHardProbeMass_exterior (a i) hT (r i) (hGibbs 0 (a i) T hT) w mw).symm
  have hW (i : ι) : ∃ U : OYSpatialTopBlockExterior 0 (a i) T → ℝ≥0∞, Measurable U ∧
      ∀ f, U (E i f) = w f := by
    let U (p : OYSpatialTopBlockExterior 0 (a i) T) := φ (fun j ↦ p.2 0 ⟨b j,ho i j⟩)
    refine ⟨U, mφ.comp (Measurable.of_eval fun j ↦ ?_), fun f ↦ rfl⟩
    exact (ContinuousMap.measurable_eval (⟨b j,ho i j⟩ : OYSpatialOutsideTime (a i) T)).comp
      ((measurable_pi_apply 0).comp measurable_snd)
  have hReplace := lintegral_prod_eq_of_local_exterior (μ := μ.toMeasure) E F (G n) hAverage
    (fun i j hij ↦ exists_topCurveProbe_exterior (r j) (hn i j hij))
    (fun i j hij ↦ exists_scalarHardProbeMass_exterior hT (r j) (hn i j hij)) w hW
  have mObs : Measurable (fun p : C(ℝ,ℝ) ↦ φ (fun j ↦ p (b j)) *
      ∏ i, topCurveNormalizedProbe (a i) T (r i) p) :=
    (mφ.comp (Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval (b j))).mul
      (Finset.measurable_prod _ fun i _ ↦ measurable_topCurveNormalizedProbe (a i) T (r i))
  rw [lintegral_map mObs (measurable_pi_apply 0)]
  exact hReplace.symm

/-- The top path law determines all lower-orthant probabilities at finitely
many distinct times on the second curve. -/
theorem tendsto_topCurveNormalizedProbe_prod
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (s : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m s T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m s T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m s hT))
    {ι : Type*} [Fintype ι] (a r : ι → ℝ) (ha : Function.Injective a) :
    Tendsto (fun n ↦ ∫⁻ p, ∏ i, topCurveNormalizedProbe (a i) (probeWindowLength n) (r i) p
        ∂(μ.toMeasure.map (fun f ↦ f 0))) atTop
      (𝓝 (μ.toMeasure {f | ∀ i, f 1 (a i) < r i})) := by
  have h := tendsto_topCurveNormalizedProbe_prod_mul_top_eval hOrdered hGibbs a r ha
    (fun _ : Fin 0 ↦ 0) (fun _ ↦ (1:ℝ≥0∞)) measurable_const ENNReal.one_ne_top (fun _ ↦ le_rfl)
  simpa only [one_mul, lintegral_const, Measure.restrict_apply_univ, mul_one] using h

/-- The top path law of a hard Gibbs ensemble determines the joint path law
of its first two curves. -/
theorem map_topTwoCurves_eq_of_topCurveLaw
    {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hνOrder : ∀ x : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hμGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hνGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hTop : μ.toMeasure.map (fun f ↦ f 0) = ν.toMeasure.map (fun f ↦ f 0)) :
    μ.toMeasure.map (fun f ↦ (f 0,f 1)) = ν.toMeasure.map (fun f ↦ (f 0,f 1)) := by
  classical
  let L (f : ℕ → C(ℝ,ℝ)) := (f 0,f 1)
  have mL : Measurable L := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  change μ.toMeasure.map L = ν.toMeasure.map L
  apply measure_eq_of_map_finset_pathPairEvaluation_eq
  intro S T
  let Q (p : C(ℝ,ℝ) × C(ℝ,ℝ)) := (S.restrict (⇑p.1),T.restrict (⇑p.2))
  have mQ : Measurable Q :=
    (Measurable.of_eval fun i : S ↦ (ContinuousMap.measurable_eval i.val).comp measurable_fst).prodMk
      (Measurable.of_eval fun j : T ↦ (ContinuousMap.measurable_eval j.val).comp measurable_snd)
  change (μ.toMeasure.map L).map Q = (ν.toMeasure.map L).map Q
  rw [Measure.map_map mQ mL,Measure.map_map mQ mL]
  apply measure_eq_of_prod_lowerOrthants
  intro V mV r
  let a (i : T) : ℝ := i.val
  let b (i : S) : ℝ := i.val
  let φ := V.indicator (fun _ ↦ (1:ℝ≥0∞))
  have mφ : Measurable φ := measurable_const.indicator mV
  have hφ (z) : φ z ≤ 1 := by
    by_cases hz : z ∈ V <;> simp [φ, hz]
  have hμ := tendsto_topCurveNormalizedProbe_prod_mul_top_eval hμOrder hμGibbs a r
    Subtype.val_injective b φ mφ ENNReal.one_ne_top hφ
  have hν := tendsto_topCurveNormalizedProbe_prod_mul_top_eval hνOrder hνGibbs a r
    Subtype.val_injective b φ mφ ENNReal.one_ne_top hφ
  rw [hTop] at hμ
  have h := tendsto_nhds_unique hμ hν
  let A := {f : ℕ → C(ℝ,ℝ) | ∀ i, f 1 (a i) < r i}
  let B := {f : ℕ → C(ℝ,ℝ) | (fun i ↦ f 0 (b i)) ∈ V}
  let D := {x : T → ℝ | ∀ i, x i < r i}
  have mD : MeasurableSet D := by
    rw [show D = ⋂ i, {x : T → ℝ | x i < r i} by ext x; simp [D]]
    exact .iInter fun i ↦ measurableSet_lt (measurable_pi_apply i) measurable_const
  have mB : MeasurableSet B := mV.preimage (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (b i)).comp (measurable_pi_apply 0))
  have hVal : (fun f : ℕ → C(ℝ,ℝ) ↦ φ (fun i ↦ f 0 (b i))) =
      B.indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    funext f
    by_cases hf : f ∈ B <;> simp [B,φ] at hf ⊢ <;> simp [hf]
  have hRead (ρ : Measure (ℕ → C(ℝ,ℝ))) :
      ρ.map (Q ∘ L) (V ×ˢ D) = ∫⁻ f in A, φ (fun i ↦ f 0 (b i)) ∂ρ := by
    rw [Measure.map_apply (mQ.comp mL) (mV.prod mD), hVal, lintegral_indicator_const mB,
      one_mul, Measure.restrict_apply mB]
    rfl
  rw [hRead μ.toMeasure,hRead ν.toMeasure]
  exact h

end HalfSpaceKPZ.Polymer
