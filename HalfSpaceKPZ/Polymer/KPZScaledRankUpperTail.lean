module

public import HalfSpaceKPZ.Polymer.KPZScaledGapOccupation
public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankDyadicCaps
public import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation

/-! # Upper point tails of the next rank from tight preceding ranks -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At any adjacent pair, the chance of a nonnegative reversed gap of size
`r` tends to zero from pointwise tightness of the preceding ranks. -/
theorem tendsto_measure_kpzScaledAdjacentGap_ge_zero
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (c : ℕ → ℝ≥0)
    (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (hPoint : ∀ (j : Fin (m+1)) (x : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val x)))
    {r : ℝ} (hr : 0 ≤ r)
    (hStat : ∀ n x, (μ n).toMeasure {p | r ≤ p (m+1) x-p m x} =
      (μ n).toMeasure {p | r ≤ p (m+1) 0-p m 0})
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 (-1) (2:ℝ≥0)
      let I := oySpatialTopBlockWindow m (-1) (2:ℝ≥0)
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 (-1) (by norm_num : 0 < (2:ℝ≥0)) (c n)))
    (x : ℝ) :
    Tendsto (fun n ↦ (μ n).toMeasure {p | r ≤ p (m+1) x-p m x}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  let η := ε/2
  have hη : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have hηSum : η+η = ε := by
    rw [← two_mul,mul_comm]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨M,hM,hCap⟩ := exists_kpzScaledTentForceCap_compl_le μ m hPoint (-1) 2 η hη
    (gaussianVectorMean m) (continuous_gaussianVectorMean _)
  let v : ℝ≥0 := ((2:ℝ≥0)/4)/((m:ℝ≥0)+1)
  let A := 2*M/(√2)
  let K := (A+1)/(v:ℝ)
  let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
  let Q := ENNReal.ofReal (exp K-1+exp K*C)
  have hA : 0 < 1-exp (-√2) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (sqrt_pos.mpr two_pos)))
  have hβ : Tendsto (fun n ↦ kpzScaledAdjacentGapOccupationFactor (c n) r) atTop atTop := by
    have h := ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp hc).const_mul_atTop hA
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun n ↦ ?_) h
    exact le_mul_of_one_le_right (mul_nonneg hA.le (pow_nonneg (c n).coe_nonneg _))
      (one_le_exp_iff.mpr (mul_nonneg (c n).coe_nonneg hr))
  have hInv : Tendsto (fun n ↦ (ENNReal.ofReal (kpzScaledAdjacentGapOccupationFactor (c n) r))⁻¹)
      atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top,Function.comp_def] using
      (tendsto_inv_iff.2 (ENNReal.tendsto_ofReal_atTop.comp hβ))
  have hBound : Tendsto (fun n ↦ Q/ENNReal.ofReal (kpzScaledAdjacentGapOccupationFactor (c n) r))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      ENNReal.Tendsto.const_mul (a := Q) hInv (Or.inr ENNReal.ofReal_ne_top)
  have hc' : ∀ᶠ n in atTop, 1 ≤ c n := hc.eventually_ge_atTop 1
  filter_upwards [hc',hGibbs,hBound.eventually_le_const hη] with n hn hg hq
  rw [hStat n x]
  have h := measure_kpzScaledAdjacentGap_ge_le_of_stationary (μ n) m (c n) hn hM r (hStat n) hg
  exact h.trans ((add_le_add (hCap n) hq).trans_eq hηSum)

/-- Adjacent gaps under the actual scaled law are spatially stationary
because the deterministic parabola cancels from the difference. -/
theorem measure_oyLargeDurationAdjacentGap_spatial_shift {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (m : ℕ) (r x : ℝ) :
    whiteNoiseLaw {ω | r ≤ oyLargeDurationRankedPaths G ω (m+1) x-oyLargeDurationRankedPaths G ω m x} =
      whiteNoiseLaw {ω | r ≤ oyLargeDurationRankedPaths G ω (m+1) 0-oyLargeDurationRankedPaths G ω m 0} := by
  let P := ℕ → C(ℝ,ℝ)
  let D : Set P := {p | r ≤ p (m+1) 0-p m 0}
  have mD : MeasurableSet D := measurableSet_le measurable_const
    (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (m+1))).sub
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply m)))
  have mR (a : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths G a) :=
    Measurable.of_eval fun j ↦ ContinuousMap.measurable_iff_eval.mpr fun z ↦
      ((ContinuousMap.measurable_eval (z+a)).comp
        ((measurable_pi_apply j).comp (measurable_oyLargeDurationRankedPaths G))).add_const _
  have h := congrArg (fun ν : Measure P ↦ ν D) (map_oyLargeDurationRestoredRankedPaths_spatial_shift G x)
  rw [Measure.map_apply (mR x) mD,Measure.map_apply (mR 0) mD] at h
  have e (a : ℝ) : oyLargeDurationRestoredRankedPaths G a ⁻¹' D =
      {ω | r ≤ oyLargeDurationRankedPaths G ω (m+1) a-oyLargeDurationRankedPaths G ω m a} := by
    ext ω
    change r ≤ (oyLargeDurationRankedPaths G ω (m+1) (0+a)+(0+a)^2)-
      (oyLargeDurationRankedPaths G ω m (0+a)+(0+a)^2) ↔ _
    rw [zero_add,add_sub_add_right_eq_sub]
    rfl
  simpa only [e] using h

/-- Reversed order of any adjacent pair vanishes for the actual scaled laws
once the preceding ranks are pointwise tight. -/
theorem tendsto_measure_oyLargeDurationAdjacentGap_ge_zero
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (m : ℕ)
    (hPoint : ∀ (j : Fin (m+1)) (x : ℝ), IsTightMeasureSet
      (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω j.val x)))
    {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    Tendsto (fun n ↦ whiteNoiseLaw {ω | r ≤ oyLargeDurationRankedPaths (G n) ω (m+1) x-
      oyLargeDurationRankedPaths (G n) ω m x}) atTop (𝓝 0) := by
  let P (n : ℕ) := oyLargeDurationRankedPaths (G n)
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (P n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (t n)).toNNReal
  have mP (n : ℕ) : Measurable (P n) := measurable_oyLargeDurationRankedPaths (G n)
  have hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (ht _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale
  have hPoint' (j : Fin (m+1)) (y : ℝ) : IsTightMeasureSet
      (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val y)) := by
    have e (n : ℕ) : (μ n).toMeasure.map (fun p ↦ p j.val y) =
        whiteNoiseLaw.map (fun ω ↦ P n ω j.val y) :=
      Measure.map_map ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply j.val)) (mP n)
    simpa only [e] using hPoint j y
  let S (y : ℝ) : Set (ℕ → C(ℝ,ℝ)) := {p | r ≤ p (m+1) y-p m y}
  have mS (y : ℝ) : MeasurableSet (S y) := measurableSet_le measurable_const
    (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (m+1))).sub
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply m)))
  have hMap (n : ℕ) (y : ℝ) : (μ n).toMeasure (S y) =
      whiteNoiseLaw {ω | r ≤ P n ω (m+1) y-P n ω m y} := by
    change (whiteNoiseLaw.map (P n)) (S y) = _
    exact Measure.map_apply (mP n) (mS y)
  have hStat (n : ℕ) (y : ℝ) : (μ n).toMeasure (S y) = (μ n).toMeasure (S 0) := by
    rw [hMap,hMap]
    exact measure_oyLargeDurationAdjacentGap_spatial_shift (G n) m r y
  have h := tendsto_measure_kpzScaledAdjacentGap_ge_zero μ m c hc hPoint' hr hStat
    (Eventually.of_forall fun n ↦
      oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) m 0 (-1) 2 (by norm_num)) x
  change Tendsto (fun n ↦ (μ n).toMeasure (S x)) atTop (𝓝 0) at h
  simpa only [hMap] using h

/-- The next scaled curve has tight upper one-point tails if the previous
curves have tight one-point laws. -/
theorem exists_eventually_oyLargeDurationNextRank_upperTail
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (m : ℕ)
    (hPoint : ∀ (j : Fin (m+1)) (x : ℝ), IsTightMeasureSet
      (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω j.val x)))
    (x : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      whiteNoiseLaw {ω | M < oyLargeDurationRankedPaths (G n) ω (m+1) x} ≤ ε := by
  let P (n : ℕ) := oyLargeDurationRankedPaths (G n)
  have mP (n : ℕ) : Measurable (P n) := measurable_oyLargeDurationRankedPaths (G n)
  let S (y : ℝ) : Set (ℕ → C(ℝ,ℝ)) := {p | 1 ≤ p (m+1) y-p m y}
  have h := tendsto_measure_oyLargeDurationAdjacentGap_ge_zero t ht hScale G hG m hPoint
    (show (0:ℝ) ≤ 1 by norm_num) x
  let η := ε/2
  have hη : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have hηSum : η+η = ε := by
    rw [← two_mul,mul_comm]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (hPoint (Fin.last m) x) η hη
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hTop (n : ℕ) : whiteNoiseLaw {ω | M < P n ω m x} ≤ η := by
    let F (ω : NoiseTests → ℝ) := P n ω m x
    have mF : Measurable F := (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply _).comp (mP n))
    have hSub : {ω | M < F ω} ⊆ F ⁻¹' Kᶜ := fun _ hp h' ↦ hp.not_ge ((hB h').trans (le_max_right _ _))
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply mF hK.measurableSet.compl]
    exact hTail _ (mem_range_self n)
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [h.eventually_le_const hη] with n hn
  have hGap : whiteNoiseLaw (P n ⁻¹' S x) ≤ η := hn
  have hSub : {ω | M+1 < P n ω (m+1) x} ⊆ {ω | M < P n ω m x} ∪ (P n ⁻¹' S x) := by
    intro ω hω
    by_cases hM' : M < P n ω m x
    · exact Or.inl hM'
    · apply Or.inr
      change 1 ≤ P n ω (m+1) x-P n ω m x
      exact (le_sub_iff_add_le).2 (by linarith only [show M+1 < P n ω (m+1) x from hω,le_of_not_gt hM'])
  exact (measure_mono hSub).trans ((measure_union_le ..).trans ((add_le_add (hTop n) hGap).trans_eq hηSum))

end HalfSpaceKPZ.Polymer
