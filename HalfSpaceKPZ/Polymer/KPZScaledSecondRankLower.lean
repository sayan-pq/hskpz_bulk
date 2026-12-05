module

public import HalfSpaceKPZ.Polymer.KPZSecondRankFirstHit
public import HalfSpaceKPZ.Polymer.KPZScaledSecondRankEntrance
public import HalfSpaceKPZ.Polymer.KPZScaledSecondRankResampling
public import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation
public import HalfSpaceKPZ.Polymer.BrownianBridgeCompactTwoWallDipBound
import Mathlib.Topology.ContinuousMap.Compact

/-! # Fixed-point lower tails for the second scaled KPZ curve -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)

private theorem measure_secondRank_intervalDip_le_of_topTwo (μ : ProbabilityMeasure Paths)
    {a b l r q U k : ℝ} (hab : a < b) (hal : a ≤ l) (hrb : r ≤ b) (c : ℝ≥0) (ε : ℝ≥0∞)
    (hRes : let T := (b-a).toNNReal
      let hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
      let P := oySpatialTopBlockPrefixExterior 1 0 a T
      let I := oySpatialTopBlockWindow 1 a T
      μ.toMeasure.map (fun f ↦ (P f,I f)) =
        (μ.toMeasure.map P).compProd (kpzScaledSoftPrefixKernel 1 0 a hT c))
    (hBound : let T := (b-a).toNNReal
      let hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
      ∀ p ∈ kpzSecondRankExteriorAbove a T q U,
        kpzScaledSecondRankSoftKernel a hT c p {f | ∃ s : Iic T, f s < k} ≤ ε)
    {A : Set (KPZSecondRankExterior a (b-a).toNNReal)} (mA : MeasurableSet A)
    (hA : A ⊆ kpzSecondRankExteriorAbove a (b-a).toNNReal q U) :
    μ.toMeasure ((kpzSecondRankExterior a (b-a).toNNReal ⁻¹' A) ∩ {f | ∃ x ∈ Icc l r, f 1 x < k}) ≤
      ε * μ.toMeasure (kpzSecondRankExterior a (b-a).toNNReal ⁻¹' A) := by
  let T := (b-a).toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  let E := kpzSecondRankExterior a T
  let I (f : Paths) := oySpatialTopBlockWindow 1 a T f 1
  let K := kpzScaledSecondRankSoftKernel a hT c
  let S : Set C(Iic T,ℝ) := {f | ∃ s : Iic T, f s < k}
  have mE : Measurable E := measurable_kpzSecondRankExterior _ _
  have mI : Measurable I := (measurable_pi_apply (1:Fin 2)).comp (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mS : MeasurableSet S := by
    rw [show S = ⋃ s : Iic T, {f : C(Iic T,ℝ) | f s < k} by ext f; simp [S]]
    exact (isOpen_iUnion fun s : Iic T ↦ isOpen_lt (continuous_eval_const s) continuous_const).measurableSet
  have hLaw : μ.toMeasure.map (fun f ↦ (E f,I f)) = (μ.toMeasure.map E).compProd K :=
    kpzScaledSecondRank_resampling_of_topTwo a hT c hRes
  have hEv : {f : Paths | ∃ x ∈ Icc l r, f 1 x < k} ⊆ I ⁻¹' S := by
    rintro f ⟨x,hx,hf⟩
    have hs₀ : 0 ≤ x-a := sub_nonneg.mpr (hal.trans hx.1)
    have hsT : (x-a).toNNReal ≤ T := Real.toNNReal_mono (sub_le_sub_right (hx.2.trans hrb) _)
    refine ⟨⟨(x-a).toNNReal,hsT⟩,?_⟩
    change f 1 (a+((x-a).toNNReal:ℝ)) < k
    rwa [Real.coe_toNNReal _ hs₀,add_sub_cancel]
  refine (measure_mono (inter_subset_inter_right _ hEv)).trans ?_
  change μ.toMeasure ((fun f ↦ (E f,I f)) ⁻¹' (A ×ˢ S)) ≤ ε*μ.toMeasure (E ⁻¹' A)
  rw [← Measure.map_apply (mE.prodMk mI) (mA.prod mS),hLaw,Measure.compProd_apply_prod mA mS,
    ← Measure.map_apply mE mA,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mA (μ := μ.toMeasure.map E)] with p hp
  exact hBound p (hA hp)

private theorem eventual_secondRankKernels_anyDip_le {Tmax : ℝ≥0} (hTmax : 0 < Tmax) (q U : ℝ)
    (hU : q+1+1 ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ c : ℝ≥0 in atTop,
      ∀ (a : ℝ) {T : ℝ≥0} (hT : 0 < T), T ≤ Tmax →
      ∀ p ∈ kpzSecondRankExteriorAbove a T q U,
        kpzScaledSecondRankSoftKernel a hT c p {f | ∃ s : Iic T, f s < q-r} ≤ ENNReal.ofReal ε := by
  have hσ : 0 < (√2:ℝ) := sqrt_pos.mpr two_pos
  let Z := exp (-1)*(1-exp (-2*(1:ℝ)^2/((√2)^2*(Tmax:ℝ))))
  have hTC : (0:ℝ) < Tmax := hTmax
  have hZ : 0 < Z := mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (sq_pos_of_pos hσ) hTC))))
  let W := (√2)^2*(Tmax:ℝ)
  have hW : 0 < W := mul_pos (sq_pos_of_pos hσ) hTC
  have hPo : Tendsto (fun r : ℝ ↦ -2*r^2/W) atTop atBot := by
    have h := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) :
      Tendsto (fun r : ℝ ↦ r^2) atTop atTop).const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) hW)
    convert h using 1
    ext x
    ring
  have hL : Tendsto (fun r : ℝ ↦ exp (-2*r^2/W)/Z) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_div] using (tendsto_exp_atBot.comp hPo).div_const Z
  have hR : ∀ᶠ r : ℝ in atTop, 0 < r ∧ exp (-2*r^2/W)/Z ≤ ε := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hL.eventually_le_const hε] with r hr h
    exact ⟨hr,h⟩
  obtain ⟨r,hr,hR⟩ := hR.exists
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_brownianSoftCompactTwoWallKernel_anyDip_le (b := q) hσ
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) hr hTmax] with c hc
  intro a T hT hTT p hp
  rw [kpzScaledSecondRankSoftKernel_apply]
  let P := kpzScaledSecondTwoWallParameters a T p
  have hA : q ≤ P.1.1 := hp.1
  have hB : q ≤ P.1.2 := hp.2.1
  have hTop (s : Iic T) : q+1+1 ≤ P.2.1 s := hU.trans (hp.2.2 s)
  exact (hc hT hTT P hA hB hTop).trans (ENNReal.ofReal_le_ofReal hR)

private theorem uniform_top_floor_of_tight (μ : ℕ → ProbabilityMeasure Paths)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)))
    (a b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U : ℝ, ∀ n, (μ n).toMeasure {f | ∃ z ∈ Icc a b, f 0 z < U} ≤ ε := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : LocallyCompactSpace (Icc a b) := isClosed_Icc.locallyCompactSpace
  let F (f : C(ℝ,ℝ)) := f.restrict (Icc a b)
  have cF : Continuous F := ContinuousMap.continuous_precomp
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hTop.map cF) ε hε
  obtain ⟨M,hM⟩ := (hK.image (continuous_norm : Continuous (fun f : C(Icc a b,ℝ) ↦ ‖f‖))).bddAbove
  refine ⟨-M,fun n ↦ ?_⟩
  have hSub : {f : Paths | ∃ z ∈ Icc a b, f 0 z < -M} ⊆ (F ∘ fun f : Paths ↦ f 0) ⁻¹' Kᶜ := by
    rintro f ⟨z,hz,h⟩ hf
    have hKf : F (f 0) ∈ K := hf
    have hSup := ContinuousMap.norm_coe_le_norm (F (f 0)) ⟨z,hz⟩
    have hN : ‖F (f 0)‖ ≤ M := hM ⟨_,hKf,rfl⟩
    change |f 0 z| ≤ ‖F (f 0)‖ at hSup
    linarith only [(abs_le.mp (hSup.trans hN)).1,h]
  refine (measure_mono hSub).trans ?_
  rw [← Measure.map_apply (cF.measurable.comp (measurable_pi_apply (0:ℕ))) hK.measurableSet.compl,
    ← Measure.map_map cF.measurable (measurable_pi_apply (0:ℕ))]
  exact hTail _ ⟨_,mem_range_self n,rfl⟩

/-- Top compact tightness, one-point parabolic tail control, and exact
soft Gibbs for the top one and two curves give an eventual second-curve
lower envelope on any fixed compact interval. -/
theorem exists_eventually_kpzScaledSecondRank_compactFloor
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)))
    (hStatTail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n x, (μ n).toMeasure {f | M < |f 0 x+x^2|} ≤ ENNReal.ofReal ε)
    (hGibbs : ∀ (n m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      (μ n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT (c n)))
    (l r : ℝ) (hlr : l ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, ∀ᶠ n in atTop, (μ n).toMeasure {f | ∃ x ∈ Icc l r, f 1 x < k} ≤ ENNReal.ofReal η := by
  let ε := η/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T,hT,hWin⟩ := exists_windowLength_eventually_kpzScaledSecondRank_reaches μ hc hStatTail
    (fun a T hT ↦ Eventually.of_forall fun n ↦ hGibbs n 0 a T hT) hε
  let a' := l-1
  let b' := r+1
  let a := a'-(T:ℝ)
  let b := b'+(T:ℝ)
  have hEq : a+(T:ℝ) = a' := by unfold a; ring
  obtain ⟨ML,hL⟩ := hWin a
  obtain ⟨MR,hR⟩ := hWin b'
  have ha' : a' ≤ l := by dsimp [a']; linarith
  have hb' : r ≤ b' := by dsimp [b']; linarith
  have horder : a' < b' := by dsimp [a',b']; linarith only [hlr]
  obtain ⟨U,hU⟩ := uniform_top_floor_of_tight μ hTop a b (ENNReal.ofReal_pos.mpr hε)
  let q := min (min (-ML) (-MR)) (U-2)
  have hqL : q ≤ -ML := (min_le_left ..).trans (min_le_left ..)
  have hqR : q ≤ -MR := (min_le_left ..).trans (min_le_right ..)
  have hqU : q+1+1 ≤ U := by linarith only [min_le_right (min (-ML) (-MR)) (U-2)]
  have ha : a ≤ a' := by dsimp [a]; linarith only [NNReal.coe_nonneg T]
  have hb : b' ≤ b := by dsimp [b]; linarith only [NNReal.coe_nonneg T]
  have hab : a < b := (ha.trans_lt horder).trans_le hb
  let Tmax := (b-a).toNNReal
  have hMax : 0 < Tmax := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨d,hd,hRes⟩ := eventual_secondRankKernels_anyDip_le hMax q U hqU hε
  refine ⟨q-d,?_⟩
  filter_upwards [hL,hR,hc.eventually hRes] with n hl hR hn
  have hD (x : ℝ) (hx : x ∈ Icc a a') (y : ℝ) (hy : y ∈ Icc b' b) :=
    fun (A : Set (KPZSecondRankExterior x (y-x).toNNReal)) (mA : MeasurableSet A)
      (hA : A ⊆ kpzSecondRankExteriorAbove x (y-x).toNNReal q U) ↦
      measure_secondRank_intervalDip_le_of_topTwo (μ n) ((hx.2.trans_lt horder).trans_le hy.1)
        (hx.2.trans ha') (hb'.trans hy.1) (c n) (ENNReal.ofReal ε)
        (hGibbs n 1 x _ _) (by
          intro T₀ hT₀
          apply hn x hT₀
          exact Real.toNNReal_mono (sub_le_sub hy.2 hx.1)) mA hA
  let D : Set Paths := {f | ∃ x ∈ Icc l r, f 1 x < q-d}
  have mD : MeasurableSet D := by
    rw [show D = ⋃ x : Icc l r, {f : Paths | f 1 x.val < q-d} by ext f; simp [D]]
    exact (isOpen_iUnion fun x : Icc l r ↦ isOpen_lt
      ((continuous_eval_const x.val).comp (continuous_apply 1)) continuous_const).measurableSet
  have hFirst := measure_kpzSecondRank_event_le_of_fixedWindowExterior (μ n)
    ha horder hb (ENNReal.ofReal ε) mD hD
  have hL' : (μ n).toMeasure {f | ∀ x ∈ Icc a a', f 1 x ≤ q} ≤ ENNReal.ofReal ε := by
    rw [hEq] at hl
    have hs : {f : Paths | ∀ x ∈ Icc a a', f 1 x ≤ q} ⊆ {f | ∀ x ∈ Icc a a', f 1 x ≤ -ML} :=
      fun f hf x hx ↦ (hf x hx).trans hqL
    exact (measure_mono hs).trans hl
  have hR' : (μ n).toMeasure {f | ∀ x ∈ Icc b' b, f 1 x ≤ q} ≤ ENNReal.ofReal ε := by
    have hs : {f : Paths | ∀ x ∈ Icc b' b, f 1 x ≤ q} ⊆ {f | ∀ x ∈ Icc b' b, f 1 x ≤ -MR} :=
      fun f hf x hx ↦ (hf x hx).trans hqR
    exact (measure_mono hs).trans hR
  refine hFirst.trans ?_
  calc
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (add_le_add (add_le_add hL' hR') (hU n)) le_rfl
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hε.le hε.le) hε.le) hε.le]
      congr 1
      unfold ε
      ring

/-- Top compact tightness, one-point parabolic tail control, and exact
soft Gibbs for the top one and two curves give an eventual second-curve
lower tail at the origin. -/
theorem exists_eventually_kpzScaledSecondRank_lowerTail
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)))
    (hStatTail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n x, (μ n).toMeasure {f | M < |f 0 x+x^2|} ≤ ENNReal.ofReal ε)
    (hGibbs : ∀ (n m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      (μ n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT (c n)))
    {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, ∀ᶠ n in atTop, (μ n).toMeasure {f | f 1 0 < k} ≤ ENNReal.ofReal η := by
  obtain ⟨k,h⟩ := exists_eventually_kpzScaledSecondRank_compactFloor μ hc hTop hStatTail hGibbs 0 0 le_rfl hη
  refine ⟨k,h.mono fun n hn ↦ ?_⟩
  have e : {f : Paths | ∃ x ∈ Icc (0:ℝ) 0, f 1 x < k} = {f | f 1 0 < k} := by
    ext f
    simp
  rwa [e] at hn

/-- Under continuum soft Gibbs, the actual second scaled curve has
an eventual lower floor in probability on each fixed compact interval. -/
theorem exists_eventually_oyLargeDurationRankedPaths_second_compactFloor
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (l r : ℝ) (hlr : l ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, ∀ᶠ n in atTop,
      whiteNoiseLaw {ω | ∃ x ∈ Icc l r, oyLargeDurationRankedPaths (G n) ω 1 x < k} ≤ ENNReal.ofReal η := by
  let ν (n : ℕ) := whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))
  let mν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_oyLargeDurationRankedPaths (G n)).aemeasurable).2 inferInstance
  let μ (n : ℕ) : ProbabilityMeasure Paths := @Measure.toProbabilityMeasure _ _ (ν n) (mν n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (T n)).toNNReal
  have hc : Tendsto c atTop atTop := NNReal.tendsto_coe_atTop.1 (by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hT _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale)
  have hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun f ↦ f 0)) := by
    have h (n : ℕ) : (μ n).toMeasure.map (fun f ↦ f 0) =
        whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 0) :=
      Measure.map_map (measurable_pi_apply 0) (measurable_oyLargeDurationRankedPaths (G n))
    simp_rw [h]
    exact isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ T hT hScale G
  have hStatTail (ε : ℝ) (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ n x, (μ n).toMeasure {f | M < |f 0 x+x^2|} ≤ ENNReal.ofReal ε := by
    let Eval (f : C(ℝ,ℝ)) := f 0
    have cEval : Continuous Eval := continuous_eval_const _
    obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hTop.map cEval) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨M,hM⟩ := (hK.image continuous_abs).bddAbove
    let R := max 0 M
    refine ⟨R,le_max_left ..,fun n x ↦ ?_⟩
    let D (x : ℝ) : Set Paths := {f | R < |f 0 x+x^2|}
    let D₀ : Set Paths := {f | R < |f 0 0|}
    have mE (x : ℝ) : Measurable (fun f : Paths ↦ f 0 x) :=
      (ContinuousMap.measurable_eval x).comp (measurable_pi_apply 0)
    have mD (x : ℝ) : MeasurableSet (D x) :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((mE x).add_const (x^2)))
    have mD₀ : MeasurableSet D₀ := measurableSet_lt measurable_const (continuous_abs.measurable.comp (mE 0))
    have mR (a : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths (G n) a) :=
      Measurable.of_eval fun m ↦ ContinuousMap.measurable_iff_eval.mpr fun y ↦
        ((ContinuousMap.measurable_eval (y+a)).comp
          ((measurable_pi_apply m).comp (measurable_oyLargeDurationRankedPaths (G n)))).add_const _
    have hStat : (μ n).toMeasure (D x) = (μ n).toMeasure D₀ := by
      have h := congrArg (fun μ : Measure Paths ↦ μ D₀) (map_oyLargeDurationRestoredRankedPaths_spatial_shift (G n) x)
      rw [Measure.map_apply (mR x) mD₀,Measure.map_apply (mR 0) mD₀] at h
      have e₁ : oyLargeDurationRestoredRankedPaths (G n) x ⁻¹' D₀ =
          oyLargeDurationRankedPaths (G n) ⁻¹' D x := by
        ext ω
        change R < |oyLargeDurationRankedPaths (G n) ω 0 (0+x)+(0+x)^2| ↔
          R < |oyLargeDurationRankedPaths (G n) ω 0 x+x^2|
        rw [zero_add]
      have e₂ : oyLargeDurationRestoredRankedPaths (G n) 0 ⁻¹' D₀ =
          oyLargeDurationRankedPaths (G n) ⁻¹' D₀ := by
        ext ω
        change R < |oyLargeDurationRankedPaths (G n) ω 0 (0+0)+(0+0)^2| ↔
          R < |oyLargeDurationRankedPaths (G n) ω 0 0|
        norm_num
      rw [e₁,e₂] at h
      change (ν n) (D x) = (ν n) D₀
      unfold ν
      rwa [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) (mD x),
        Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) mD₀]
    change (μ n).toMeasure (D x) ≤ _
    rw [hStat]
    have hSub : D₀ ⊆ (Eval ∘ fun f : Paths ↦ f 0) ⁻¹' Kᶜ := by
      intro f hf h
      have h' : f 0 0 ∈ K := h
      exact (show R < |f 0 0| from hf).not_ge ((hM ⟨_,h',rfl⟩).trans (le_max_right _ _))
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply (cEval.measurable.comp (measurable_pi_apply (0:ℕ))) hK.measurableSet.compl,
      ← Measure.map_map cEval.measurable (measurable_pi_apply (0:ℕ))]
    exact hTail _ ⟨_,mem_range_self n,rfl⟩
  obtain ⟨k,hk⟩ := exists_eventually_kpzScaledSecondRank_compactFloor μ hc hTop hStatTail
    (fun n m a U hU ↦ oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) m 0 a U hU) l r hlr hη
  refine ⟨k,?_⟩
  filter_upwards [hk] with n hn
  let D : Set Paths := {f | ∃ x ∈ Icc l r, f 1 x < k}
  change (ν n) D ≤ _ at hn
  unfold ν at hn
  have mD : MeasurableSet D := by
    rw [show D = ⋃ x : Icc l r, {f : Paths | f 1 x.val < k} by ext f; simp [D]]
    exact (isOpen_iUnion fun x : Icc l r ↦ isOpen_lt
      ((continuous_eval_const x.val).comp (continuous_apply 1)) continuous_const).measurableSet
  rwa [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) mD] at hn
/-- Under continuum soft Gibbs, the actual second scaled curve has
uniformly small eventual lower tails at the origin. -/
theorem exists_eventually_oyLargeDurationRankedPaths_second_lowerTail
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, ∀ᶠ n in atTop,
      whiteNoiseLaw {ω | oyLargeDurationRankedPaths (G n) ω 1 0 < k} ≤ ENNReal.ofReal η := by
  obtain ⟨k,h⟩ := exists_eventually_oyLargeDurationRankedPaths_second_compactFloor Z mZ T hT hScale G hG 0 0 le_rfl hη
  refine ⟨k,h.mono fun n hn ↦ ?_⟩
  have e : {ω | ∃ x ∈ Icc (0:ℝ) 0, oyLargeDurationRankedPaths (G n) ω 1 x < k} =
      {ω | oyLargeDurationRankedPaths (G n) ω 1 0 < k} := by
    ext ω
    simp
  rwa [e] at hn


end HalfSpaceKPZ.Polymer
