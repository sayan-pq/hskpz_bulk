module

public import HalfSpaceKPZ.Probability.BrownianBridgeGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A soft lower-neighbor weight increases bridge survival probabilities -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The Gibbs weight of a continuous bridge path above a fixed lower curve,
with a continuous nonnegative increasing interaction. -/
@[expose] noncomputable def bridgeSoftWeight (T : ℝ≥0) (H : C(ℝ,ℝ)) (lower f : C(ℝ≥0,ℝ)) : ℝ :=
  exp (-(∫ y in Icc (0:ℝ) (T:ℝ), H (lower y.toNNReal-f y.toNNReal)))

private noncomputable def bridgeSampleSoftWeight (T : ℝ≥0) (H : C(ℝ,ℝ)) (lower : C(ℝ≥0,ℝ)) (n : ℕ)
    (v : Fin (n+1) → ℝ) : ℝ :=
  exp (-(∫ y in Icc (0:ℝ) (T:ℝ), H (lower y.toNNReal-v (bridgeLeftGridIndex T n y.toNNReal))))

private theorem measurable_bridgeSampleSoftWeight (T : ℝ≥0) (H : C(ℝ,ℝ)) (lower : C(ℝ≥0,ℝ)) (n : ℕ) :
    Measurable (bridgeSampleSoftWeight T H lower n) := by
  let J (y : ℝ) := bridgeLeftGridIndex T n y.toNNReal
  have mJ : Measurable J := (measurable_bridgeLeftGridIndex T n).comp continuous_real_toNNReal.measurable
  have mEval : Measurable (fun p : (Fin (n+1) → ℝ) × Fin (n+1) ↦ p.1 p.2) :=
    measurable_from_prod_countable_left fun i ↦ measurable_pi_apply i
  have mK : Measurable (fun p : (Fin (n+1) → ℝ) × ℝ ↦ H (lower p.2.toNNReal-p.1 (J p.2))) :=
    H.continuous.measurable.comp ((lower.continuous.measurable.comp (continuous_real_toNNReal.measurable.comp measurable_snd)).sub
      (mEval.comp (measurable_fst.prodMk (mJ.comp measurable_snd))))
  exact mK.stronglyMeasurable.integral_prod_right'.measurable.neg.exp

private theorem bridgeSampleSoftWeight_mem_unitInterval (T : ℝ≥0) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (lower : C(ℝ≥0,ℝ))
    (n : ℕ) (v : Fin (n+1) → ℝ) : bridgeSampleSoftWeight T H lower n v ∈ Icc 0 1 := by
  unfold bridgeSampleSoftWeight
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _))⟩

private theorem monotone_bridgeSampleSoftWeight (T : ℝ≥0) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H) (lower : C(ℝ≥0,ℝ)) (n : ℕ) :
    Monotone (bridgeSampleSoftWeight T H lower n) := by
  intro v w hvw
  let K (v : Fin (n+1) → ℝ) (y : ℝ) := H (lower y.toNNReal-v (bridgeLeftGridIndex T n y.toNNReal))
  let μ := (volume : Measure ℝ).restrict (Icc 0 (T:ℝ))
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).bddAbove_image lower.continuous.continuousOn
  have hInt (v : Fin (n+1) → ℝ) : Integrable (K v) μ := by
    have mK : Measurable (K v) := by
      unfold K
      exact H.continuous.measurable.comp ((lower.continuous.measurable.comp continuous_real_toNNReal.measurable).sub
        ((measurable_of_countable v).comp ((measurable_bridgeLeftGridIndex T n).comp continuous_real_toNNReal.measurable)))
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -v i)
    refine Integrable.of_bound mK.aestronglyMeasurable (H (L+M)) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with y hy
    have hyT : y.toNNReal ≤ T := by exact_mod_cast (coe_toNNReal _ hy.1).trans_le hy.2
    rw [Real.norm_of_nonneg (hH _)]
    exact hMon (add_le_add (hL (mem_image_of_mem _ ⟨y.toNNReal.property,hyT⟩))
      (Finset.le_sup' (fun i ↦ -v i) (Finset.mem_univ _)))
  exact exp_le_exp.mpr (neg_le_neg (integral_mono (hInt w) (hInt v) fun y ↦
    hMon (sub_le_sub_left (hvw _) _)))

private theorem tendsto_bridgeSampleSoftWeight {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H) (lower f : C(ℝ≥0,ℝ)) :
    Tendsto (fun n ↦ bridgeSampleSoftWeight T H lower n (fun i ↦ f (bridgeLeftGrid T n i)))
      atTop (𝓝 (bridgeSoftWeight T H lower f)) := by
  let ρ := (volume : Measure ℝ).restrict (Icc 0 (T:ℝ))
  let K (n : ℕ) (y : ℝ) := H (lower y.toNNReal-f (bridgeLeftGrid T n (bridgeLeftGridIndex T n y.toNNReal)))
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).bddAbove_image lower.continuous.continuousOn
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).bddAbove_image f.continuous.neg.continuousOn
  have hDom (n : ℕ) : ∀ᵐ y ∂ρ, ‖K n y‖ ≤ H (L+M) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with y hy
    have hyT : y.toNNReal ≤ T := by exact_mod_cast (coe_toNNReal _ hy.1).trans_le hy.2
    rw [Real.norm_of_nonneg (hH _)]
    exact hMon (add_le_add (hL (mem_image_of_mem _ ⟨y.toNNReal.property,hyT⟩))
      (hM (mem_image_of_mem _ ⟨(bridgeLeftGrid T n _).property,(bridgeLeftGrid_lt hT n _).le⟩)))
  have mK (n : ℕ) : Measurable (K n) := by
    unfold K
    exact H.continuous.measurable.comp ((lower.continuous.measurable.comp continuous_real_toNNReal.measurable).sub
      ((measurable_of_countable (fun i ↦ f (bridgeLeftGrid T n i))).comp
        ((measurable_bridgeLeftGridIndex T n).comp continuous_real_toNNReal.measurable)))
  have hConv : Tendsto (fun n ↦ ∫ y, K n y ∂ρ) atTop
      (𝓝 (∫ y in Icc (0:ℝ) (T:ℝ), H (lower y.toNNReal-f y.toNNReal))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ H (L+M))
      (fun n ↦ (mK n).aestronglyMeasurable) (integrable_const _) hDom
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with y hy
    have hyT : y.toNNReal ≤ T := by exact_mod_cast (coe_toNNReal _ hy.1).trans_le hy.2
    exact H.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (f.continuous.continuousAt.tendsto.comp (tendsto_bridgeLeftGrid_round hT hyT)))
  exact Real.continuous_exp.continuousAt.tendsto.comp hConv.neg

private theorem measurableSet_bridgeSurvival (r : ℝ≥0) (K : ℝ) :
    MeasurableSet {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y} := by
  have he : {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y} =
      ⋂ y : Iic r, {f : C(ℝ≥0,ℝ) | K ≤ f y} := by ext f; simp
  rw [he]
  have hClosed (y : Iic r) : IsClosed {f : C(ℝ≥0,ℝ) | K ≤ f y} :=
    isClosed_le continuous_const (continuous_eval_const (y:ℝ≥0))
  exact (isClosed_iInter hClosed).measurableSet

private theorem tendsto_bridgeSampleSurvival {T r : ℝ≥0} (hT : 0 < T) (hr : r ≤ T) (K : ℝ)
    (f : C(ℝ≥0,ℝ)) :
    Tendsto (fun n ↦ ({v : Fin (n+1) → ℝ | ∀ i, bridgeLeftGrid T n i ≤ r → K ≤ v i}).indicator
      (fun _ ↦ (1:ℝ)) (fun i ↦ f (bridgeLeftGrid T n i))) atTop
      (𝓝 ({f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y}.indicator (fun _ ↦ (1:ℝ)) f)) := by
  by_cases h : ∀ y ≤ r, K ≤ f y
  · have he (n : ℕ) : (fun i ↦ f (bridgeLeftGrid T n i)) ∈
        {v : Fin (n+1) → ℝ | ∀ i, bridgeLeftGrid T n i ≤ r → K ≤ v i} := fun i hi ↦ h _ hi
    simp only [indicator_of_mem (show f ∈ {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y} from h),indicator_of_mem (he _)]
    exact tendsto_const_nhds
  · push Not at h
    obtain ⟨y,hy,hKy⟩ := h
    have hNot : f ∉ {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y} := fun h ↦ hKy.not_ge (h y hy)
    rw [indicator_of_notMem hNot]
    refine tendsto_const_nhds.congr' ?_
    have hLim := f.continuous.continuousAt.tendsto.comp (tendsto_bridgeLeftGrid_round hT (hy.trans hr))
    filter_upwards [hLim.eventually_lt_const hKy] with n hn
    have hGrid : bridgeLeftGrid T n (bridgeLeftGridIndex T n y) ≤ r :=
      (show bridgeLeftGrid T n (bridgeLeftGridIndex T n y) ≤ y from
        (bridgeLeftGrid_round_bounds hT n (hy.trans hr)).1).trans hy
    have hn' : (fun i ↦ f (bridgeLeftGrid T n i)) ∉
        {v : Fin (n+1) → ℝ | ∀ i, bridgeLeftGrid T n i ≤ r → K ≤ v i} := fun hMem ↦
      hn.not_ge (hMem _ hGrid)
    exact (indicator_of_notMem hn' _).symm

private theorem tendsto_integral_of_unitInterval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ} {f : Ω → ℝ} (mg : ∀ n, Measurable (g n))
    (hg : ∀ n ω, g n ω ∈ Icc 0 1) (hl : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω))) :
    Tendsto (fun n ↦ ∫ ω, g n ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ (mg n).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (hg n ω).1).trans_le (hg n ω).2) (Eventually.of_forall hl)

/-- The exponential weight from the lower neighbor is positively
correlated with survival in any initial interval of the bridge. -/
theorem integral_bridgeSoftWeight_survival_ge {T r : ℝ≥0} (hT : 0 < T) (hr : r ≤ T)
    (a b K : ℝ) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H)
    (lower : C(ℝ≥0,ℝ)) :
    let μ := brownianPathLaw.map (brownianBridgePath T a b)
    let A := {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y}
    (∫ f, bridgeSoftWeight T H lower f ∂μ)*(∫ f, A.indicator (fun _ ↦ (1:ℝ)) f ∂μ) ≤
      ∫ f in A, bridgeSoftWeight T H lower f ∂μ := by
  classical
  let μ := brownianPathLaw.map (brownianBridgePath T a b)
  let A := {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y}
  let V (n : ℕ) (f : C(ℝ≥0,ℝ)) (i : Fin (n+1)) := f (bridgeLeftGrid T n i)
  let W (n : ℕ) := bridgeSampleSoftWeight T H lower n
  let D (n : ℕ) := {v : Fin (n+1) → ℝ | ∀ i, bridgeLeftGrid T n i ≤ r → K ≤ v i}
  let S (n : ℕ) (v : Fin (n+1) → ℝ) : ℝ := (D n).indicator (fun _ ↦ 1) v
  have mV (n : ℕ) : Measurable (V n) := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
  have mW (n : ℕ) : Measurable (W n) := measurable_bridgeSampleSoftWeight T H lower n
  have mD (n : ℕ) : MeasurableSet (D n) := by
    have he : D n = ⋂ i : {i : Fin (n+1) // bridgeLeftGrid T n i ≤ r},
        {v : Fin (n+1) → ℝ | K ≤ v i.val} := by ext v; simp [D]
    rw [he]
    exact .iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i.val)
  have mS (n : ℕ) : Measurable (S n) := measurable_const.indicator (mD n)
  have hS (n : ℕ) : Monotone (S n) := by
    intro v w hvw
    by_cases hv : v ∈ D n
    · have hw : w ∈ D n := fun i hi ↦ (hv i hi).trans (hvw i)
      simp only [S,indicator_of_mem hv,indicator_of_mem hw,le_rfl]
    · dsimp only [S]
      rw [indicator_of_notMem hv]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hSW (n : ℕ) (v : Fin (n+1) → ℝ) : S n v ∈ Icc 0 1 := by
    by_cases hv : v ∈ D n <;> simp [S,hv]
  have hWW (n : ℕ) (v : Fin (n+1) → ℝ) : W n v ∈ Icc 0 1 :=
    bridgeSampleSoftWeight_mem_unitInterval T H hH lower n v
  have hAssoc (n : ℕ) : IsPositivelyAssociated (μ.map (V n)) := by
    rw [Measure.map_map (mV n) (measurable_brownianBridgePath T a b)]
    exact isPositivelyAssociated_brownianBridge_positions hT a b _ (monotone_bridgeLeftGrid T n)
      (bridgeLeftGrid_zero T n) (bridgeLeftGrid_lt hT n)
  have hIneq (n : ℕ) : (∫ f, W n (V n f) ∂μ)*(∫ f, S n (V n f) ∂μ) ≤
      ∫ f, W n (V n f)*S n (V n f) ∂μ := by
    have h := hAssoc n (W n) (S n) (mW n) (mS n) (monotone_bridgeSampleSoftWeight T H hH hMon lower n) (hS n)
      (hWW n) (hSW n)
    have mWS : Measurable (fun v ↦ W n v*S n v) := (mW n).mul (mS n)
    rwa [integral_map (mV n).aemeasurable (mW n).aestronglyMeasurable,
      integral_map (mV n).aemeasurable (mS n).aestronglyMeasurable,
      integral_map (mV n).aemeasurable mWS.aestronglyMeasurable] at h
  have hWlim (f : C(ℝ≥0,ℝ)) : Tendsto (fun n ↦ W n (V n f)) atTop (𝓝 (bridgeSoftWeight T H lower f)) :=
    tendsto_bridgeSampleSoftWeight hT H hH hMon lower f
  have hSlim (f : C(ℝ≥0,ℝ)) : Tendsto (fun n ↦ S n (V n f)) atTop (𝓝 (A.indicator (fun _ ↦ (1:ℝ)) f)) :=
    tendsto_bridgeSampleSurvival hT hr K f
  have hWI := tendsto_integral_of_unitInterval (μ := μ) (fun n ↦ (mW n).comp (mV n))
    (fun n f ↦ hWW n (V n f)) hWlim
  have hSI := tendsto_integral_of_unitInterval (μ := μ) (fun n ↦ (mS n).comp (mV n))
    (fun n f ↦ hSW n (V n f)) hSlim
  have hProd := tendsto_integral_of_unitInterval (μ := μ) (fun n ↦ ((mW n).comp (mV n)).mul ((mS n).comp (mV n)))
    (fun n f ↦ ⟨mul_nonneg (hWW n (V n f)).1 (hSW n (V n f)).1,by
      simpa using (mul_le_mul (hWW n (V n f)).2 (hSW n (V n f)).2 (hSW n (V n f)).1 zero_le_one)⟩)
    (fun f ↦ (hWlim f).mul (hSlim f))
  have hLim := le_of_tendsto_of_tendsto' (hWI.mul hSI) hProd hIneq
  have hEq (f : C(ℝ≥0,ℝ)) : bridgeSoftWeight T H lower f*A.indicator (fun _ ↦ (1:ℝ)) f =
      A.indicator (bridgeSoftWeight T H lower) f := by by_cases hf : f ∈ A <;> simp [hf]
  have mA : MeasurableSet A := measurableSet_bridgeSurvival r K
  simp_rw [hEq] at hLim
  change (∫ f, bridgeSoftWeight T H lower f ∂μ)*(∫ f, A.indicator (fun _ ↦ (1:ℝ)) f ∂μ) ≤
    ∫ f in A, bridgeSoftWeight T H lower f ∂μ
  simpa only [integral_indicator mA] using hLim

theorem measurable_bridgeSoftWeight {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H) (lower : C(ℝ≥0,ℝ)) :
    Measurable (bridgeSoftWeight T H lower) := by
  apply measurable_of_tendsto_metrizable (f := fun n f ↦ bridgeSampleSoftWeight T H lower n
    (fun i ↦ f (bridgeLeftGrid T n i)))
  · exact fun n ↦ (measurable_bridgeSampleSoftWeight T H lower n).comp
      (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _)
  · exact tendsto_pi_nhds.mpr (tendsto_bridgeSampleSoftWeight hT H hH hMon lower)

/-- The normalized path law for the one-line Gibbs tilt by a continuous
lower neighbor on the resampled interval. -/
@[expose] noncomputable def brownianBridgeSoftLaw (T : ℝ≥0) (a b : ℝ) (H : C(ℝ,ℝ)) (lower : C(ℝ≥0,ℝ)) :
    Measure C(ℝ≥0,ℝ) :=
  let μ := brownianPathLaw.map (brownianBridgePath T a b)
  let Z := ENNReal.ofReal (∫ f, bridgeSoftWeight T H lower f ∂μ)
  Z⁻¹ • μ.withDensity (fun f ↦ ENNReal.ofReal (bridgeSoftWeight T H lower f))

theorem measure_survival_le_brownianBridgeSoftLaw {T r : ℝ≥0} (hT : 0 < T) (hr : r ≤ T)
    (a b K : ℝ) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (hMon : Monotone H)
    (lower : C(ℝ≥0,ℝ)) :
    brownianPathLaw {p | ∀ y ≤ r, K ≤ brownianBridgePath T a b p y} ≤
      brownianBridgeSoftLaw T a b H lower {f | ∀ y ≤ r, K ≤ f y} := by
  let μ := brownianPathLaw.map (brownianBridgePath T a b)
  let A := {f : C(ℝ≥0,ℝ) | ∀ y ≤ r, K ≤ f y}
  let W := bridgeSoftWeight T H lower
  let Z := ENNReal.ofReal (∫ f, W f ∂μ)
  have mA : MeasurableSet A := measurableSet_bridgeSurvival r K
  have mW : Measurable W := measurable_bridgeSoftWeight hT H hH hMon lower
  have hW (f : C(ℝ≥0,ℝ)) : 0 < W f := exp_pos _
  have hWi : Integrable W μ := Integrable.of_bound mW.aestronglyMeasurable 1
    (Eventually.of_forall fun f ↦ by
      rw [norm_of_nonneg (hW f).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _)))
  have hZpos : 0 < ∫ f, W f ∂μ := integral_exp_pos hWi
  have hI := integral_bridgeSoftWeight_survival_ge hT hr a b K H hH hMon lower
  change (∫ f, W f ∂μ)*(∫ f, A.indicator (fun _ ↦ (1:ℝ)) f ∂μ) ≤ _ at hI
  rw [show (fun _ : C(ℝ≥0,ℝ) ↦ (1:ℝ)) = 1 from rfl,integral_indicator_one mA] at hI
  have hM := ENNReal.ofReal_le_ofReal hI
  rw [ENNReal.ofReal_mul hZpos.le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal hWi.integrableOn (Eventually.of_forall fun f ↦ (hW f).le)] at hM
  change brownianPathLaw (brownianBridgePath T a b ⁻¹' A) ≤
    (Z⁻¹ • μ.withDensity (fun f ↦ ENNReal.ofReal (W f))) A
  rw [← Measure.map_apply (measurable_brownianBridgePath T a b) mA,smul_apply,
    withDensity_apply (fun f ↦ ENNReal.ofReal (W f)) mA,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hZpos).ne')
    (.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [Z,mul_comm] using hM)

end HalfSpaceKPZ
