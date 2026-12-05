module

public import HalfSpaceKPZ.Polymer.KPZActualSoftGibbs
public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceStationarity
public import HalfSpaceKPZ.Probability.BrownianSoftAcceptancePrefix

/-! # Actual acceptance tails reduce to long windows at the origin -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The actual KPZ soft Gibbs law compares the lower tails of the
normalizing masses on nested windows with the same left endpoint. -/
theorem measure_oyLargeDurationRankedPaths_smallAcceptance_prefix_le {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (m : ℕ) (a : ℝ) {S T : ℝ≥0}
    (hS : 0 < S) (hST : S < T) (α δ : ℝ≥0∞) :
    let hT := hS.trans hST
    let c := (landscapeSHEInverseTemperature t).toNNReal
    whiteNoiseLaw {ω | kpzScaledWindowAcceptance m a hS c (oyLargeDurationRankedPaths G ω) < δ} ≤
      whiteNoiseLaw {ω | kpzScaledWindowAcceptance m a hT c (oyLargeDurationRankedPaths G ω) < α} + α⁻¹*δ := by
  intro hT c
  let F := oyLargeDurationRankedPaths G
  let P := kpzScaledGibbsAcceptanceParameters m a T
  let I := oySpatialTopBlockWindow m a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let K := brownianSoftNearestLowerCompactKernel m (Real.sqrt 2) hT H
  let X := BrownianCompactOneLowerParameters m T
  let Y := Fin (m+1) → C(Iic T,ℝ)
  let C (f : Y) (i : Fin (m+1)) := compactBridgePrefix hST.le (f i)
  let B : Set (X × Y) := {p | brownianSoftNearestLowerAcceptance m (Real.sqrt 2) hS H
    (brownianCompactPrefixParameters hST.le p.1 (C p.2)) < δ}
  let D : Set X := {p | brownianSoftNearestLowerAcceptance m (Real.sqrt 2) hT H p < α}
  let μ := whiteNoiseLaw.map F
  have mF := measurable_oyLargeDurationRankedPaths G
  have mP := (continuous_kpzScaledGibbsAcceptanceParameters m a T).measurable
  have mI := (continuous_oySpatialTopBlockWindow m a T).measurable
  have mC : Measurable C := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have mB : MeasurableSet B := measurableSet_lt ((measurable_brownianSoftNearestLowerAcceptance _ _ _ _).comp
    ((measurable_brownianCompactPrefixParameters hST.le).comp (measurable_id.prodMap mC))) measurable_const
  have mD : MeasurableSet D := measurableSet_lt (measurable_brownianSoftNearestLowerAcceptance _ _ _ _) measurable_const
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).mpr inferInstance
  have hJoint : μ.map (fun f ↦ (P f,I f)) = (μ.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix m a hT c
      (oyLargeDurationRankedPaths_actualPrefixScaledSoftGibbs G m 0 a T hT)
  have hSmall : ((μ.map P).compProd K) B =
      whiteNoiseLaw {ω | kpzScaledWindowAcceptance m a hS c (F ω) < δ} := by
    rw [← hJoint,Measure.map_apply (mP.prodMk mI) mB,Measure.map_apply mF ((mP.prodMk mI) mB)]
    rfl
  have hLarge : (μ.map P) D =
      whiteNoiseLaw {ω | kpzScaledWindowAcceptance m a hT c (F ω) < α} := by
    rw [Measure.map_apply mP mD,Measure.map_apply mF (mP mD)]
    rfl
  rw [← hSmall,← hLarge]
  exact measure_compProd_softNearestLowerCompactKernel_smallPrefixAcceptance_le
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne' hS hST H
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c) (μ.map P) α δ

/-- Tail bounds at the origin on a cofinal sequence of lengths yield the
acceptance lower-tail estimates on all actual deterministic windows. -/
theorem exists_eventually_oyLargeDurationRankedPaths_acceptance_of_origin_natWindows
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hOrigin : ∀ (m j : ℕ) (η : ℝ≥0∞), 0 < η → ∃ α : ℝ≥0∞,
      α ≠ 0 ∧ α ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
        kpzScaledWindowAcceptance m 0 (T := ((j+1:ℕ):ℝ≥0)) (by positivity)
          (landscapeSHEInverseTemperature (τ n)).toNNReal (oyLargeDurationRankedPaths (G n) ω) < α} ≤ η)
    (m : ℕ) (a : ℝ) {S : ℝ≥0} (hS : 0 < S) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
      kpzScaledWindowAcceptance m a hS (landscapeSHEInverseTemperature (τ n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω) < δ} ≤ η := by
  obtain ⟨j,hj⟩ := exists_nat_gt S
  let T : ℝ≥0 := ((j+1:ℕ):ℝ≥0)
  have hST : S < T := hj.trans_le (by simp [T])
  let r : ℝ≥0∞ := min η 1 / 2
  have hr : r ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(lt_min hη zero_lt_one).ne',by norm_num⟩
  have hrt : r ≠ ∞ := by
    apply (lt_of_le_of_lt (ENNReal.div_le_of_le_mul ?_) ENNReal.one_lt_top).ne
    exact (min_le_right η 1).trans (by norm_num)
  have hSum : r+r ≤ η := by
    have hN : (2:ℝ≥0∞) ≠ 0 := by norm_num
    have hT : (2:ℝ≥0∞) ≠ ∞ := by norm_num
    change min η 1 / 2 + min η 1 / 2 ≤ η
    rw [← two_mul, mul_comm, ENNReal.div_mul_cancel hN hT]
    exact min_le_left _ _
  obtain ⟨α,hα,hαt,hEv⟩ := hOrigin m j r (pos_iff_ne_zero.mpr hr)
  refine ⟨α*r,mul_ne_zero hα hr,ENNReal.mul_ne_top hαt hrt,?_⟩
  filter_upwards [hEv] with n hn
  let c := (landscapeSHEInverseTemperature (τ n)).toNNReal
  have hStationary := map_oyLargeDurationRankedPaths_acceptance_spatial_shift (G n) m a (hS.trans hST)
  have hA (b : ℝ) : Measurable (fun ω ↦ kpzScaledWindowAcceptance m b (hS.trans hST) c
      (oyLargeDurationRankedPaths (G n) ω)) := (measurable_kpzScaledWindowAcceptance _ _ _ _).comp
        (measurable_oyLargeDurationRankedPaths (G n))
  have he := congrArg (fun μ : Measure ℝ≥0∞ ↦ μ (Iio α)) hStationary
  rw [Measure.map_apply (hA a) measurableSet_Iio,Measure.map_apply (hA 0) measurableSet_Iio] at he
  change whiteNoiseLaw {ω | kpzScaledWindowAcceptance m a (hS.trans hST) c
      (oyLargeDurationRankedPaths (G n) ω) < α} =
    whiteNoiseLaw {ω | kpzScaledWindowAcceptance m 0 (hS.trans hST) c
      (oyLargeDurationRankedPaths (G n) ω) < α} at he
  have hh := measure_oyLargeDurationRankedPaths_smallAcceptance_prefix_le (G n) m a hS hST α (α*r)
  dsimp only at hh
  rw [he,← mul_assoc,ENNReal.inv_mul_cancel hα hαt,one_mul] at hh
  exact hh.trans ((add_le_add hn le_rfl).trans hSum)

end HalfSpaceKPZ.Polymer
