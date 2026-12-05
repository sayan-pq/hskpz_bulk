module

public import HalfSpaceKPZ.Polymer.KPZScaledTopPairTightness
public import HalfSpaceKPZ.Probability.BrownianSoftTopTwoCentralForce

/-! # Force tightness between ranks two and three from top-two resampling -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Params (T : ℝ≥0) := BrownianCompactOneLowerParameters 1 T
private abbrev Window (T : ℝ≥0) := Fin 2 → C(Iic T,ℝ)

private def forceReadout (T : ℝ≥0) (c : ℝ≥0) (z : Params T × Window T) : ℝ :=
  (c:ℝ) * bridgeCentralEnergy T (scaledPrefactorExponentialBridgeHamiltonian 2 c)
    (brownianBridgeWindowExtend T z.2 1) (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ z.1.2) 0)

/-- The integrated force of the third curve on the second, on the central
half of the spatial window of length `T` rooted at `a`. -/
@[expose] def kpzScaledSecondPairCentralForce (a : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : ℕ → C(ℝ,ℝ)) : ℝ :=
  ∫ s in Icc ((T:ℝ)/4) (3*(T:ℝ)/4), (c:ℝ)*scaledPrefactorExponentialBridgeHamiltonian 2 c
    (p 2 (a+s)-p 1 (a+s))

@[expose] def kpzScaledTopPairAvgAt (x : ℝ) (p : ℕ → C(ℝ,ℝ)) : ℝ :=
  (p 0 x+p 1 x)/2

private theorem forceReadout_eq (a : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : Paths) :
    forceReadout T c (kpzScaledGibbsAcceptanceParameters 1 a T p,oySpatialTopBlockWindow 1 a T p) =
      kpzScaledSecondPairCentralForce a T c p := by
  unfold forceReadout bridgeCentralEnergy kpzScaledSecondPairCentralForce
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hx : (T:ℝ)/4 ≤ s := hs.1
  have hy : s ≤ 3*(T:ℝ)/4 := hs.2
  have h₀ : 0 ≤ s := by linarith only [hx,NNReal.coe_nonneg T]
  have hT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 (by linarith only [hy,NNReal.coe_nonneg T])
  change (c:ℝ)*scaledPrefactorExponentialBridgeHamiltonian 2 c
    (p 2 (a+((min s.toNNReal T:ℝ≥0):ℝ))-p 1 (a+((min s.toNNReal T:ℝ≥0):ℝ))) = _
  rw [min_eq_left hT,Real.coe_toNNReal _ h₀]

private theorem measurable_forceReadout (T : ℝ≥0) (c : ℝ≥0) : Measurable (forceReadout T c) := by
  let g (p : Params T) := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let f (v : Window T) := brownianBridgeWindowExtend T v 1
  have mg : Measurable g := ((measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).comp
    (Measurable.of_eval fun _ : Fin 1 ↦ measurable_snd)
  have mf : Measurable f := (measurable_pi_apply 1).comp (measurable_brownianBridgeWindowExtend T)
  exact ((measurable_bridgeCentralEnergy _ _).comp ((mf.comp measurable_snd).prodMk (mg.comp measurable_fst))).const_mul _

@[expose] def kpzScaledSecondPairForceConstant (T : ℝ≥0) (M : ℝ) : ℝ :=
  let v : ℝ≥0 := (T/4)/2
  let A := 2*M/(√2)
  let K := (A+1)/(v:ℝ)
  let C := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
  (exp K-1+exp K*C)/(1-exp (-((√2)/2)))

/-- Exact scalar-in-the-common-mode control of the force from the third
rank. Only three bounded top-pair averages enter the error term. -/
theorem measure_kpzScaledSecondPairCentralForce_le (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 1 0 a T
      let I := oySpatialTopBlockWindow 1 a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 1 0 a hT c)) :
    μ.toMeasure {p | d ≤ kpzScaledSecondPairCentralForce a T c p} ≤
      (μ.toMeasure {p | M < |kpzScaledTopPairAvgAt a p|} +
      μ.toMeasure {p | M < |kpzScaledTopPairAvgAt (a+(T:ℝ)/2) p|} +
      μ.toMeasure {p | M < |kpzScaledTopPairAvgAt (a+(T:ℝ)) p|}) +
        ENNReal.ofReal (kpzScaledSecondPairForceConstant T M/d) := by
  let P := kpzScaledGibbsAcceptanceParameters 1 a T
  let I := oySpatialTopBlockWindow 1 a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let K := brownianSoftNearestLowerCompactKernel 1 (√2) hT H
  let C := ENNReal.ofReal (kpzScaledSecondPairForceConstant T M/d)
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let B : Set (Params T × Window T) := {z | (|(z.1.1.1 0+z.1.1.1 1)/2| ≤ M ∧
    |(z.1.1.2 0+z.1.1.2 1)/2| ≤ M) ∧ |(z.2 0 s+z.2 1 s)/2| ≤ M ∧ d ≤ forceReadout T c z}
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel 1 (√2) hT _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mB : MeasurableSet B := by
    let X := Params T × Window T
    have e₀ (i : Fin 2) : Continuous (fun z : X ↦ z.1.1.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have e₁ (i : Fin 2) : Continuous (fun z : X ↦ z.1.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have e₂ (i : Fin 2) : Continuous (fun z : X ↦ z.2 i s) :=
      (continuous_eval_const _).comp ((continuous_apply i).comp continuous_snd)
    exact ((measurableSet_le (((e₀ 0).add (e₀ 1)).div_const (2:ℝ)).abs.measurable measurable_const).inter
      (measurableSet_le (((e₁ 0).add (e₁ 1)).div_const (2:ℝ)).abs.measurable measurable_const)).inter
      ((measurableSet_le (((e₂ 0).add (e₂ 1)).div_const (2:ℝ)).abs.measurable measurable_const).inter
        (measurableSet_le measurable_const (measurable_forceReadout _ _)))
  have hLaw : μ.toMeasure.map (fun p ↦ (P p,I p)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix 1 a hT c hGibbs
  let D (t : ℝ) : Set Paths := {p | M < |kpzScaledTopPairAvgAt t p|}
  have hSub : {p : Paths | d ≤ kpzScaledSecondPairCentralForce a T c p} ⊆
      (D a ∪ D (a+(T:ℝ)/2) ∪ D (a+(T:ℝ))) ∪ (fun p ↦ (P p,I p)) ⁻¹' B := by
    intro p hp
    by_cases h : p ∈ D a ∪ D (a+(T:ℝ)/2) ∪ D (a+(T:ℝ))
    · exact Or.inl h
    have h₀ : |kpzScaledTopPairAvgAt a p| ≤ M := le_of_not_gt fun h₀ ↦ h (Or.inl (Or.inl h₀))
    have hm : |kpzScaledTopPairAvgAt (a+(T:ℝ)/2) p| ≤ M := le_of_not_gt fun hm ↦ h (Or.inl (Or.inr hm))
    have h₁ : |kpzScaledTopPairAvgAt (a+(T:ℝ)) p| ≤ M := le_of_not_gt fun h₁ ↦ h (Or.inr h₁)
    exact Or.inr ⟨⟨h₀,h₁⟩,hm,(forceReadout_eq a T c p).symm ▸ hp⟩
  refine (measure_mono hSub).trans ((measure_union_le ..).trans (add_le_add
    ((measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)) ?_))
  rw [← Measure.map_apply (mP.prodMk mI) mB,hLaw,Measure.compProd_apply mB]
  have hK (p : Params T) : K p (Prod.mk p ⁻¹' B) ≤ C := by
    by_cases hp : |(p.1.1 0+p.1.1 1)/2| ≤ M ∧ |(p.1.2 0+p.1.2 1)/2| ≤ M
    · have hE : Prod.mk p ⁻¹' B =
          {v | |(v 0 s+v 1 s)/2| ≤ M ∧ d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T v 1)
            (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0)} := by
        ext v
        exact ⟨fun h ↦ h.2,fun h ↦ ⟨hp,h⟩⟩
      rw [hE]
      have h := brownianSoftNearestLowerCompactKernel_topTwo_centralForce_le
        (sqrt_pos.mpr two_pos) (by norm_num : 0 ≤ (2:ℝ)) hM hd hT c hc p hp.1 hp.2
      simpa only [C,kpzScaledSecondPairForceConstant,div_div] using h
    · have hEmpty : Prod.mk p ⁻¹' B = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hp h.1)
      rw [hEmpty,measure_empty]
      exact zero_le
  have hProb : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  exact (lintegral_mono hK).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

/-- Between ranks two and three, the actual continuum scaled force is
tight on the central half of every deterministic spatial window. This
uses only the verified top-pair query tightness and the two-line Gibbs
law. -/
theorem exists_eventually_oyLargeDurationSecondPairCentralForce_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (T n) (hT n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (a : ℝ) {L : ℝ≥0} (hL : 0 < L) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      whiteNoiseLaw {ω | d ≤ kpzScaledSecondPairCentralForce a L (landscapeSHEInverseTemperature (T n)).toNNReal
        (oyLargeDurationRankedPaths (G n) ω)} ≤ ENNReal.ofReal η := by
  let P (n : ℕ) := oyLargeDurationRankedPaths (G n)
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (P n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (T n)).toNNReal
  let ε := η/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hC : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hT _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale
  have hc : ∀ᶠ n in atTop, 1 ≤ c n := hC.eventually_ge_atTop 1
  let x : Fin 3 → ℝ := ![a,a+(L:ℝ)/2,a+(L:ℝ)]
  let F (p : Paths) (i : Fin 3) := kpzTopPairAt (x i) p
  let avg (v : ℝ × ℝ) := |(v.1+v.2)/2|
  let R (v : Fin 3 → ℝ × ℝ) := max (avg (v 0)) (max (avg (v 1)) (avg (v 2)))
  have cR : Continuous R := by
    have h (i : Fin 3) : Continuous (fun v : Fin 3 → ℝ × ℝ ↦ avg (v i)) := by
      unfold avg
      fun_prop
    exact (h 0).max ((h 1).max (h 2))
  have mF : Measurable F := Measurable.of_eval fun i ↦ (continuous_kpzTopPairAt (x i)).measurable
  have mP (n : ℕ) : Measurable (P n) := measurable_oyLargeDurationRankedPaths (G n)
  have hTight : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (R ∘ F)) := by
    have h := (isTightMeasureSet_oyLargeDurationTopPair_queries x Z mZ T hT hScale G hG).map cR
    rw [← Set.range_comp'] at h
    have e (n : ℕ) : (μ n).toMeasure.map (R ∘ F) =
        (whiteNoiseLaw.map (F ∘ P n)).map R := by
      change (whiteNoiseLaw.map (P n)).map (R ∘ F) = _
      rw [Measure.map_map cR.measurable (mF.comp (mP n)),
        Measure.map_map (cR.measurable.comp mF) (mP n)]
      rfl
    simp_rw [e]
    exact h
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left ..
  have hAvg (t : ℝ) (ht : ∀ p : Paths, |kpzScaledTopPairAvgAt t p| ≤ R (F p)) (n : ℕ) :
      (μ n).toMeasure {p | M < |kpzScaledTopPairAvgAt t p|} ≤ ENNReal.ofReal ε := by
    have hSub : {p : Paths | M < |kpzScaledTopPairAvgAt t p|} ⊆ (R ∘ F) ⁻¹' Kᶜ := by
      intro p hp hp'
      exact (show M < |kpzScaledTopPairAvgAt t p| from hp).not_ge
        ((ht p).trans ((hB (show R (F p) ∈ K from hp')).trans (le_max_right ..)))
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply (cR.measurable.comp mF) hK.measurableSet.compl]
    exact hTail _ (mem_range_self n)
  let D := kpzScaledSecondPairForceConstant L M
  let d := max 0 D / ε + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : D/d ≤ ε := (div_le_iff₀ hd).2 (by
    dsimp [d]
    rw [mul_add,mul_one]
    have hEq : ε * (max 0 D/ε) = max 0 D := by field_simp [hε.ne']
    linarith only [le_max_right 0 D,hEq,hε])
  refine ⟨d,hd,?_⟩
  filter_upwards [hc] with n hn
  have hGibbs := oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) 1 0 a L hL
  have h := measure_kpzScaledSecondPairCentralForce_le (μ n) a hL (c n) hn hM hd hGibbs
  have hTail' : (μ n).toMeasure {p | d ≤ kpzScaledSecondPairCentralForce a L (c n) p} ≤ ENNReal.ofReal η := by
    refine h.trans ?_
    calc
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε :=
        add_le_add (add_le_add (add_le_add
          (hAvg a (fun _ ↦ le_max_left ..) n)
          (hAvg (a+(L:ℝ)/2) (fun _ ↦ (le_max_left ..).trans (le_max_right ..)) n))
          (hAvg (a+(L:ℝ)) (fun _ ↦ (le_max_right ..).trans (le_max_right ..)) n))
          (ENNReal.ofReal_le_ofReal hD)
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hε.le hε.le) hε.le) hε.le]
        congr 1
        unfold ε
        ring
  let B₀ : Set Paths := {p | d ≤ kpzScaledSecondPairCentralForce a L (c n) p}
  have mB₀ : MeasurableSet B₀ := by
    have hF₀ (p : Paths) : kpzScaledSecondPairCentralForce a L (c n) p =
        forceReadout L (c n) (kpzScaledGibbsAcceptanceParameters 1 a L p,oySpatialTopBlockWindow 1 a L p) :=
      (forceReadout_eq a L (c n) p).symm
    have m : Measurable (kpzScaledSecondPairCentralForce a L (c n)) := by
      rw [show kpzScaledSecondPairCentralForce a L (c n) = _ from funext hF₀]
      exact (measurable_forceReadout _ _).comp ((continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable.prodMk
        (continuous_oySpatialTopBlockWindow _ _ _).measurable)
    exact measurableSet_le measurable_const m
  change (whiteNoiseLaw.map (P n)) B₀ ≤ _ at hTail'
  rwa [Measure.map_apply (mP n) mB₀] at hTail'

end HalfSpaceKPZ.Polymer
