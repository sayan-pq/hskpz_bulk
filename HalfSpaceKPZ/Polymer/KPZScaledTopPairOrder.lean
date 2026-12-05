module

public import HalfSpaceKPZ.Polymer.KPZScaledTopPairGap
public import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation

/-! # Reversed order of the top two scaled curves has vanishing probability -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def T₂ : ℝ≥0 := 2
private theorem T₂pos : 0 < T₂ := by norm_num [T₂]

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev P := BrownianCompactOneLowerParameters 0 T₂
private abbrev Y := Fin 1 → C(Iic T₂,ℝ)
private def F := kpzScaledGibbsAcceptanceParameters 0 (-1) T₂
private def I := oySpatialTopBlockWindow 0 (-1) T₂
private def g (p : P) := brownianBridgeWindowExtend T₂ (fun _ : Fin 1 ↦ p.2) 0
private def f (v : Y) := brownianBridgeWindowExtend T₂ v 0
private def J : Set ℝ := Icc (1/2) (3/2)
private def A : Set ((P × Y) × ℝ) := {z | z.2 ∈ J ∧ f z.1.2 z.2.toNNReal ≤ g z.1.1 z.2.toNNReal}

private theorem measurableSet_A : MeasurableSet A := by
  have mg : Measurable g := ((measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T₂)).comp
    (Measurable.of_eval fun _ : Fin 1 ↦ measurable_snd)
  have mf : Measurable f := (measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T₂)
  have mG : Measurable (fun z : (P × Y) × ℝ ↦ g z.1.1 z.2.toNNReal) := continuous_eval.measurable.comp
    ((mg.comp measurable_fst.fst).prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have mF : Measurable (fun z : (P × Y) × ℝ ↦ f z.1.2 z.2.toNNReal) := continuous_eval.measurable.comp
    ((mf.comp measurable_fst.snd).prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  exact (measurable_snd measurableSet_Icc).inter (measurableSet_le mF mG)

private def L (z : P × Y) := volume (Prod.mk z ⁻¹' A)

private theorem A_section (p : P) (v : Y) : Prod.mk (p,v) ⁻¹' A = brownianSoftReverseGapSet T₂ 0 (f v) (g p) := by
  unfold brownianSoftReverseGapSet
  have h : Icc ((T₂:ℝ)/4) (3*(T₂:ℝ)/4) = J := by norm_num [T₂,J]
  rw [h]
  ext r
  change r ∈ J ∧ f v r.toNNReal ≤ g p r.toNNReal ↔ r ∈ J ∧ 0 ≤ g p r.toNNReal-f v r.toNNReal
  simp only [sub_nonneg]

private theorem measurable_L : Measurable L := by
  have h (z : P × Y) : L z = ∫⁻ t, A.indicator (1 : ((P × Y) × ℝ) → ℝ≥0∞) (z,t) := by
    let S := Prod.mk z ⁻¹' A
    have e (t : ℝ) : A.indicator (1:((P × Y) × ℝ) → ℝ≥0∞) (z,t) = S.indicator (1:ℝ → ℝ≥0∞) t := by
      by_cases h : t ∈ S
      · rw [indicator_of_mem h,indicator_of_mem (show (z,t) ∈ A from h)]
        rfl
      · rw [indicator_of_notMem h,indicator_of_notMem (show (z,t) ∉ A from h)]
    simp_rw [e]
    exact (lintegral_indicator_one (measurable_prodMk_left measurableSet_A)).symm
  rw [show L = _ from funext h]
  exact (measurable_const.indicator measurableSet_A).lintegral_prod_right'

private theorem L_le_one (z : P × Y) : L z ≤ 1 := by
  have h : Prod.mk z ⁻¹' A ⊆ J := fun _ ht ↦ ht.1
  exact (measure_mono h).trans_eq (by unfold J; rw [Real.volume_Icc]; norm_num)

private theorem L_apply (p : Paths) : L (F p,I p) = volume (J ∩ {t | p 0 (t-1) ≤ p 1 (t-1)}) := by
  unfold L
  congr 1
  ext t
  change t ∈ J ∧ f (I p) t.toNNReal ≤ g (F p) t.toNNReal ↔ t ∈ J ∧ p 0 (t-1) ≤ p 1 (t-1)
  refine and_congr_right fun ht ↦ ?_
  have h₀ : 0 ≤ t := by have h : (1/2:ℝ) ≤ t := ht.1; linarith
  have hT : t.toNNReal ≤ T₂ := (Real.toNNReal_le_iff_le_coe).2 (by
    have h : t ≤ (3/2:ℝ) := ht.2
    norm_num [T₂]; linarith)
  change p 0 (-1+((min t.toNNReal T₂:ℝ≥0):ℝ)) ≤ p 1 (-1+((min t.toNNReal T₂:ℝ≥0):ℝ)) ↔ _
  rw [min_eq_left hT,Real.coe_toNNReal _ h₀,add_comm (-1) t,sub_eq_add_neg]

private def Bad (M : ℝ) : Set Paths := {p | I p ∉ brownianCompactTopBridgeCap T₂ M}

private theorem measure_reverseOccupation_le (μ : ProbabilityMeasure Paths) (c : ℝ≥0)
    {M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 (-1) T₂
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 (-1) T₂pos c)) :
    μ.toMeasure {p | ENNReal.ofReal d ≤ L (F p,I p)} ≤ μ.toMeasure (Bad M) +
      brownianSoftWallOccupationBound T₂ (√2) 2 M 0 d c := by
  let K := brownianSoftNearestLowerCompactKernel 0 (√2) T₂pos
    (scaledPrefactorExponentialBridgeHamiltonian 2 c)
  let C := brownianSoftWallOccupationBound T₂ (√2) 2 M 0 d c
  let B : Set (P × Y) := {z | (|z.1.1.1 0| ≤ M ∧ |z.1.1.2 0| ≤ M) ∧
    z.2 ∈ brownianCompactTopBridgeCap T₂ M ∧ ENNReal.ofReal d ≤ L z}
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel 0 (√2) T₂pos _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
  have mF : Measurable F := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mB : MeasurableSet B := by
    have e₀ : Continuous (fun z : P × Y ↦ z.1.1.1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have e₁ : Continuous (fun z : P × Y ↦ z.1.1.2 0) :=
      (continuous_apply 0).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    exact ((measurableSet_le e₀.abs.measurable measurable_const).inter
      (measurableSet_le e₁.abs.measurable measurable_const)).inter
      ((measurable_snd (measurableSet_brownianCompactTopBridgeCap _ _)).inter
        (measurableSet_le measurable_const measurable_L))
  have hLaw : μ.toMeasure.map (fun p ↦ (F p,I p)) = (μ.toMeasure.map F).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix 0 (-1) T₂pos c hGibbs
  have hSub : {p : Paths | ENNReal.ofReal d ≤ L (F p,I p)} ⊆ Bad M ∪ (fun p ↦ (F p,I p)) ⁻¹' B := by
    intro p hp
    by_cases h : I p ∈ brownianCompactTopBridgeCap T₂ M
    · refine Or.inr ⟨⟨?_,?_⟩,h,hp⟩
      · have h' := h ⟨0,show (0:ℝ) ≤ T₂ from NNReal.coe_nonneg T₂⟩
        change |p 0 (-1+(0:ℝ≥0))| ≤ M at h'
        change |p 0 (-1)| ≤ M
        simpa only [NNReal.coe_zero,add_zero] using h'
      · exact h ⟨T₂,le_rfl⟩
    · exact Or.inl h
  refine (measure_mono hSub).trans ((measure_union_le ..).trans (add_le_add le_rfl ?_))
  rw [← Measure.map_apply (mF.prodMk mI) mB,hLaw,Measure.compProd_apply mB]
  have hK (p : P) : K p (Prod.mk p ⁻¹' B) ≤ C := by
    by_cases hp : |p.1.1 0| ≤ M ∧ |p.1.2 0| ≤ M
    · apply brownianSoftNearestLowerCompactKernel_event_le_of_reverseGapOccupation (sqrt_pos.mpr two_pos)
        (by norm_num) hM hd T₂pos c p hp.1 hp.2 (measurable_prodMk_left mB)
      · exact fun _ hv ↦ hv.2.1
      · intro v hv
        have hFin := ne_top_of_le_ne_top ENNReal.one_ne_top (L_le_one (p,v))
        have h := ENNReal.toReal_mono hFin hv.2.2
        rw [ENNReal.toReal_ofReal hd] at h
        change d ≤ (volume (Prod.mk (p,v) ⁻¹' A)).toReal at h
        rwa [A_section] at h
    · have hEmpty : Prod.mk p ⁻¹' B = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hp h.1)
      rw [hEmpty,measure_empty]
      exact zero_le
  have hProb : IsProbabilityMeasure (μ.toMeasure.map F) := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance
  exact (lintegral_mono hK).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

private theorem reverseMeasure_eq_lintegral (μ : ProbabilityMeasure Paths)
    (hStat : ∀ x : ℝ, μ.toMeasure {p | p 0 x ≤ p 1 x} = μ.toMeasure {p | p 0 0 ≤ p 1 0}) :
    μ.toMeasure {p | p 0 0 ≤ p 1 0} = ∫⁻ p, L (F p,I p) ∂μ.toMeasure := by
  let E : Set (Paths × ℝ) := {z | z.1 0 (z.2-1) ≤ z.1 1 (z.2-1)}
  let Ψ (p : Paths) (y : ℝ) := E.indicator (1:Paths × ℝ → ℝ≥0∞) (p,y)
  have mEval (i : ℕ) : Measurable (fun z : Paths × ℝ ↦ z.1 i (z.2-1)) :=
    continuous_eval.measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_snd.sub_const _))
  have mE : MeasurableSet E := measurableSet_le (mEval 0) (mEval 1)
  have mΨ : Measurable (Function.uncurry Ψ) := measurable_const.indicator mE
  have hL (p : Paths) : L (F p,I p) = ∫⁻ y in J, Ψ p y := by
    let B : Set ℝ := Prod.mk p ⁻¹' E
    have mB : MeasurableSet B := measurable_prodMk_left mE
    have h (y : ℝ) : Ψ p y = B.indicator (1:ℝ → ℝ≥0∞) y := by
      by_cases hy : y ∈ B
      · rw [show Ψ p y = _ from indicator_of_mem (show (p,y) ∈ E from hy) _,indicator_of_mem hy]
        rfl
      · rw [show Ψ p y = _ from indicator_of_notMem (show (p,y) ∉ E from hy) _,indicator_of_notMem hy]
    simp_rw [h]
    rw [lintegral_indicator_one mB,Measure.restrict_apply mB,inter_comm]
    exact L_apply p
  have hY (y : ℝ) : (∫⁻ p, Ψ p y ∂μ.toMeasure) = μ.toMeasure {p | p 0 0 ≤ p 1 0} := by
    let B : Set Paths := {p | p 0 (y-1) ≤ p 1 (y-1)}
    have mB : MeasurableSet B := measurableSet_le
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (0:ℕ)))
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (1:ℕ)))
    have h (p : Paths) : Ψ p y = B.indicator (1:Paths → ℝ≥0∞) p := by
      by_cases hp : p ∈ B
      · rw [show Ψ p y = _ from indicator_of_mem (show (p,y) ∈ E from hp) _,indicator_of_mem hp]
        rfl
      · rw [show Ψ p y = _ from indicator_of_notMem (show (p,y) ∉ E from hp) _,indicator_of_notMem hp]
    simp_rw [h]
    rw [lintegral_indicator_one mB]
    exact hStat (y-1)
  rw [show (∫⁻ p, L (F p,I p) ∂μ.toMeasure) = ∫⁻ p, (∫⁻ y in J, Ψ p y) ∂μ.toMeasure from lintegral_congr hL,
    lintegral_lintegral_swap mΨ.aemeasurable]
  simp_rw [hY]
  rw [setLIntegral_const,show volume J = 1 by unfold J; rw [Real.volume_Icc]; norm_num,mul_one]

private theorem lintegral_reverseOccupation_le (μ : ProbabilityMeasure Paths) (d : ℝ) :
    (∫⁻ p, L (F p,I p) ∂μ.toMeasure) ≤ ENNReal.ofReal d + μ.toMeasure {p | ENNReal.ofReal d ≤ L (F p,I p)} := by
  let B := {p | ENNReal.ofReal d ≤ L (F p,I p)}
  have mB : MeasurableSet B := measurableSet_le measurable_const
    (measurable_L.comp ((continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable.prodMk
      (continuous_oySpatialTopBlockWindow _ _ _).measurable))
  have h (p : Paths) : L (F p,I p) ≤ ENNReal.ofReal d + B.indicator (1:Paths → ℝ≥0∞) p := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      exact (L_le_one _).trans (self_le_add_left _ _)
    · rw [indicator_of_notMem hp,add_zero]
      exact le_of_not_ge hp
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_indicator_one mB]

private theorem topCap_of_tight (μ : ℕ → ProbabilityMeasure Paths)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p 0)))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (μ n).toMeasure (Bad M) ≤ ε := by
  let _ : CompactSpace (Iic T₂) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T₂)))
  let R : C(ℝ,ℝ) → C(Iic T₂,ℝ) := fun p ↦ p.comp ⟨fun s ↦ -1+(s.val:ℝ),by fun_prop⟩
  have cR : Continuous R := ContinuousMap.continuous_precomp _
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hTop.map cR) ε hε
  obtain ⟨M,hM⟩ := (hK.image (continuous_norm : Continuous (fun p : C(Iic T₂,ℝ) ↦ ‖p‖))).bddAbove
  let B := max 0 M
  refine ⟨B,le_max_left ..,fun n ↦ ?_⟩
  have mE : Measurable (fun p : Paths ↦ p 0) := measurable_pi_apply 0
  have hS : Bad B ⊆ (R ∘ fun p : Paths ↦ p 0) ⁻¹' Kᶜ := by
    intro p hp hP
    apply hp
    intro s
    have hP' : R (p 0) ∈ K := hP
    exact (ContinuousMap.norm_coe_le_norm _ s).trans ((hM ⟨R (p 0),hP',rfl⟩).trans (le_max_right _ _))
  refine (measure_mono hS).trans ?_
  rw [← Measure.map_apply (cR.measurable.comp mE) hK.measurableSet.compl,← Measure.map_map cR.measurable mE]
  exact hTail _ ⟨_,mem_range_self n,rfl⟩

/-- Spatial stationarity of the top gap and tightness of the top profile
rule out reversed order at the origin asymptotically, using only the
scalar resampling law. -/
theorem tendsto_measure_kpzScaledTopPair_reverseOrder_zero
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {c : ℕ → ℝ≥0}
    (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p 0)))
    (hStat : ∀ n x, (μ n).toMeasure {p | p 0 x ≤ p 1 x} = (μ n).toMeasure {p | p 0 0 ≤ p 1 0})
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 (-1) (2:ℝ≥0)
      let I := oySpatialTopBlockWindow 0 (-1) (2:ℝ≥0)
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 (-1) (by norm_num : 0 < (2:ℝ≥0)) (c n))) :
    Tendsto (fun n ↦ (μ n).toMeasure {p | p 0 0 ≤ p 1 0}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδFin : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ..)
  let d := δ.toReal/2
  have hδR : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδFin
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : ENNReal.ofReal d < ε := calc
    _ < ENNReal.ofReal δ.toReal := ENNReal.ofReal_lt_ofReal_iff hδR |>.2 (by dsimp [d]; linarith)
    _ = δ := ENNReal.ofReal_toReal hδFin
    _ ≤ ε := min_le_left ..
  let d₀ := d/3
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  obtain ⟨M,hM,hCap⟩ := topCap_of_tight μ hTop (ENNReal.ofReal_pos.mpr hd₀)
  have hDecay : Tendsto (fun n ↦ exp (-(c n:ℝ)*((√2)/2))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    simpa only [Function.comp_def,neg_mul,mul_comm] using
      (tendsto_neg_atTop_atBot.comp (hc.const_mul_atTop (by positivity : (0:ℝ)<(√2)/2)))
  have hHalf : ∀ᶠ n in atTop, (1/2:ℝ) ≤ 1-exp (-(c n:ℝ)*((√2)/2)) := by
    filter_upwards [hDecay.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn
    linarith only [hn]
  have hBig : Tendsto (fun n ↦ (c n:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hc
  have hGain : Tendsto (fun n ↦ d₀*(2*(c n:ℝ)^2*(1-exp (-(c n:ℝ)*((√2)/2))))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hBig.const_mul_atTop hd₀)
    filter_upwards [hHalf] with n hn
    have hPos : 0 ≤ d₀*(c n:ℝ)^2 := by positivity
    nlinarith only [mul_nonneg hPos (sub_nonneg.mpr hn)]
  let bin := gaussianReal 0 (T₂/4) (Icc (2*M/(√2)+1) (2*M/(√2)+2))
  have hBin : bin ≠ 0 := (gaussianReal_midpoint_bin_pos T₂pos _).ne'
  have hExp := ENNReal.tendsto_ofReal_atTop.comp (tendsto_exp_atTop.comp hGain)
  have hProd := ENNReal.Tendsto.const_mul (a := bin) hExp (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top hBin] at hProd
  have hC : Tendsto (fun n ↦ brownianSoftWallOccupationBound T₂ (√2) 2 M 0 d₀ (c n)) atTop (𝓝 0) := by
    simpa [brownianSoftWallOccupationBound,bin,mul_zero,exp_zero,mul_one] using (tendsto_inv_iff.2 hProd)
  filter_upwards [hGibbs,hC.eventually_le_const (ENNReal.ofReal_pos.mpr hd₀)] with n hn hn'
  have hOcc := measure_reverseOccupation_le (μ n) (c n) hM hd₀.le hn
  have hFinal : (μ n).toMeasure {p | p 0 0 ≤ p 1 0} ≤ ENNReal.ofReal d := calc
    _ = ∫⁻ p, L (F p,I p) ∂(μ n).toMeasure := reverseMeasure_eq_lintegral (μ n) (hStat n)
    _ ≤ ENNReal.ofReal d₀ + (μ n).toMeasure {p | ENNReal.ofReal d₀ ≤ L (F p,I p)} :=
      lintegral_reverseOccupation_le (μ n) d₀
    _ ≤ ENNReal.ofReal d₀ + (ENNReal.ofReal d₀+ENNReal.ofReal d₀) :=
      add_le_add le_rfl (hOcc.trans (add_le_add (hCap n) hn'))
    _ = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add hd₀.le hd₀.le,← ENNReal.ofReal_add hd₀.le (add_nonneg hd₀.le hd₀.le)]
      congr 1
      unfold d₀
      ring
  exact hFinal.trans hD.le

/-- The two-coordinate readout for a fixed spatial point. -/
@[expose] def kpzTopPairAt (x : ℝ) (p : ℕ → C(ℝ,ℝ)) : ℝ × ℝ := (p 0 x,p 1 x)

theorem continuous_kpzTopPairAt (x : ℝ) : Continuous (kpzTopPairAt x) :=
  ((continuous_eval_const x).comp (continuous_apply 0)).prodMk
    ((continuous_eval_const x).comp (continuous_apply 1))

/-- Every weak subsequential law of the top pair at a fixed point is strictly
ordered, once the asymptotic reversed-order and small-gap bounds hold. -/
theorem ae_strict_kpzTopPair_limit (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (x : ℝ) (ν : ProbabilityMeasure (ℝ × ℝ))
    (hν : Tendsto (fun n ↦ (μ n).map (kpzTopPairAt x)) atTop (𝓝 ν))
    (hReverse : Tendsto (fun n ↦ (μ n).toMeasure {p | p 0 x ≤ p 1 x}) atTop (𝓝 0))
    (hGap : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in atTop, (μ n).toMeasure {p | |p 0 x-p 1 x| ≤ ε} ≤ ENNReal.ofReal η) :
    ∀ᵐ p ∂ν.toMeasure, p.2 < p.1 := by
  let R : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  let E := kpzTopPairAt x
  have mE : Measurable E := (continuous_kpzTopPairAt x).measurable
  have hR : ν.toMeasure R = 0 := by
    apply le_antisymm _ zero_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    rw [zero_add]
    have hOpen : IsOpen R := isOpen_lt continuous_fst continuous_snd
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hOpen
    refine h.trans (liminf_le_of_frequently_le' ?_)
    apply Filter.Eventually.frequently
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hReverse ε (ENNReal.coe_pos.mpr hε)] with n hn
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply mE hOpen.measurableSet]
    exact (measure_mono (fun p hp ↦ (show p 0 x < p 1 x from hp).le)).trans hn
  have hD : ν.toMeasure D = 0 := by
    apply le_antisymm _ zero_le
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη _
    rw [zero_add]
    obtain ⟨ε,hε,hεn⟩ := hGap (η:ℝ) hη
    let B : Set (ℝ × ℝ) := {p | |p.1-p.2| < ε}
    have hOpen : IsOpen B := isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const
    have hSub : D ⊆ B := fun p hp ↦ by
      change |p.1-p.2| < ε
      rw [show p.1 = p.2 from hp,sub_self,abs_zero]
      exact hε
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hOpen
    refine (measure_mono hSub).trans (h.trans (liminf_le_of_frequently_le' ?_))
    apply Filter.Eventually.frequently
    filter_upwards [hεn] with n hn
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply mE hOpen.measurableSet]
    exact (measure_mono (fun p hp ↦ (show |p 0 x-p 1 x| < ε from hp).le)).trans (by
      simpa only [ENNReal.ofReal_coe_nnreal] using hn)
  rw [ae_iff]
  have hSub : {p : ℝ × ℝ | ¬ p.2 < p.1} ⊆ R ∪ D := fun p hp ↦ lt_or_eq_of_le (le_of_not_gt hp)
  exact le_antisymm ((measure_mono hSub).trans ((measure_union_le ..).trans_eq (by rw [hR,hD,zero_add]))) zero_le

/-- Every weak pointwise limit of the actual scaled top pair is strictly
ordered, given the continuum top soft Gibbs law. -/
theorem ae_strict_oyLargeDurationTopPair_limit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (x : ℝ) (ν : ProbabilityMeasure (ℝ × ℝ))
    (hν : Tendsto (fun n ↦ whiteNoiseLaw.toProbabilityMeasure.map
      (fun ω ↦ (oyLargeDurationRankedPaths (G n) ω 0 x,oyLargeDurationRankedPaths (G n) ω 1 x))) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, p.2 < p.1 := by
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (oyLargeDurationRankedPaths (G n))
  let c (n : ℕ) := (landscapeSHEInverseTemperature (T n)).toNNReal
  have hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hT _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale
  have hTight : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p 0)) := by
    have h (n : ℕ) : (μ n).toMeasure.map (fun f ↦ f 0) =
        whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 0) :=
      Measure.map_map (measurable_pi_apply 0) (measurable_oyLargeDurationRankedPaths (G n))
    simp_rw [h]
    exact isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ T hT hScale G
  have hStat (n : ℕ) (y : ℝ) :
      (μ n).toMeasure {p | p 0 y ≤ p 1 y} = (μ n).toMeasure {p | p 0 0 ≤ p 1 0} := by
    let D (y : ℝ) : Set Paths := {p | p 0 y ≤ p 1 y}
    have mD (y : ℝ) : MeasurableSet (D y) := measurableSet_le
      ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply (0:ℕ)))
      ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply (1:ℕ)))
    have mR (a : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths (G n) a) :=
      Measurable.of_eval fun m ↦ ContinuousMap.measurable_iff_eval.mpr fun z ↦
        ((ContinuousMap.measurable_eval (z+a)).comp
          ((measurable_pi_apply m).comp (measurable_oyLargeDurationRankedPaths (G n)))).add_const _
    have h := congrArg (fun μ : Measure Paths ↦ μ (D 0))
      (map_oyLargeDurationRestoredRankedPaths_spatial_shift (G n) y)
    rw [Measure.map_apply (mR y) (mD 0),Measure.map_apply (mR 0) (mD 0)] at h
    have e (a : ℝ) : oyLargeDurationRestoredRankedPaths (G n) a ⁻¹' D 0 =
        oyLargeDurationRankedPaths (G n) ⁻¹' D a := by
      ext ω
      change oyLargeDurationRankedPaths (G n) ω 0 (0+a)+(0+a)^2 ≤
          oyLargeDurationRankedPaths (G n) ω 1 (0+a)+(0+a)^2 ↔
        oyLargeDurationRankedPaths (G n) ω 0 a ≤ oyLargeDurationRankedPaths (G n) ω 1 a
      rw [zero_add,add_le_add_iff_right]
    rw [e,e] at h
    change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) (D y) =
      (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) (D 0)
    rwa [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) (mD y),
      Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n)) (mD 0)]
  have hPair (n : ℕ) : (μ n).map (kpzTopPairAt x) = whiteNoiseLaw.toProbabilityMeasure.map
      (fun ω ↦ (oyLargeDurationRankedPaths (G n) ω 0 x,oyLargeDurationRankedPaths (G n) ω 1 x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (continuous_kpzTopPairAt x).measurable (measurable_oyLargeDurationRankedPaths (G n))
  have hPairLim : Tendsto (fun n ↦ (μ n).map (kpzTopPairAt x)) atTop (𝓝 ν) := by simpa only [hPair] using hν
  have hG₀ (y : ℝ) := Eventually.of_forall (f := atTop) fun n ↦
    oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) 0 0 y 2 (by norm_num)
  have hRev := tendsto_measure_kpzScaledTopPair_reverseOrder_zero μ hc hTight hStat (hG₀ (-1))
  refine ae_strict_kpzTopPair_limit μ x ν hPairLim ?_ ?_
  · simpa only [hStat _ x] using hRev
  · exact fun η hη ↦ exists_eventually_kpzScaledTopPairGap_le μ c hTight x (hG₀ (x-1)) hη

end HalfSpaceKPZ.Polymer
