module

public import HalfSpaceKPZ.Polymer.KPZScaledTopPairOrder
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeCentralForce
import Mathlib.Topology.ContinuousMap.Compact

/-! # Tight integrated interaction force between the first two KPZ curves -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Params (T : ℝ≥0) := BrownianCompactOneLowerParameters 0 T
private abbrev Window (T : ℝ≥0) := Fin 1 → C(Iic T,ℝ)

private def forceReadout (T : ℝ≥0) (c : ℝ≥0) (z : Params T × Window T) : ℝ :=
  (c:ℝ) * bridgeCentralEnergy T (scaledPrefactorExponentialBridgeHamiltonian 2 c)
    (brownianBridgeWindowExtend T z.2 0) (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ z.1.2) 0)

/-- Integral of the exponential interaction force on the central half
of the spatial window of length `T` rooted at `a`. -/
@[expose] def kpzScaledTopPairCentralForce (a : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : ℕ → C(ℝ,ℝ)) : ℝ :=
  ∫ s in Icc ((T:ℝ)/4) (3*(T:ℝ)/4), (c:ℝ)*scaledPrefactorExponentialBridgeHamiltonian 2 c
    (p 1 (a+s)-p 0 (a+s))

private theorem forceReadout_eq (a : ℝ) (T : ℝ≥0) (c : ℝ≥0) (p : Paths) :
    forceReadout T c (kpzScaledGibbsAcceptanceParameters 0 a T p,oySpatialTopBlockWindow 0 a T p) =
      kpzScaledTopPairCentralForce a T c p := by
  unfold forceReadout bridgeCentralEnergy kpzScaledTopPairCentralForce
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hx : (T:ℝ)/4 ≤ s := hs.1
  have hy : s ≤ 3*(T:ℝ)/4 := hs.2
  have h₀ : 0 ≤ s := by linarith only [hx,NNReal.coe_nonneg T]
  have hT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 (by linarith only [hy,NNReal.coe_nonneg T])
  change (c:ℝ)*scaledPrefactorExponentialBridgeHamiltonian 2 c
    (p 1 (a+((min s.toNNReal T:ℝ≥0):ℝ))-p 0 (a+((min s.toNNReal T:ℝ≥0):ℝ))) = _
  rw [min_eq_left hT,Real.coe_toNNReal _ h₀]

private theorem measurable_forceReadout (T : ℝ≥0) (c : ℝ≥0) : Measurable (forceReadout T c) := by
  let g (p : Params T) := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let f (v : Window T) := brownianBridgeWindowExtend T v 0
  have mg : Measurable g := ((measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).comp
    (Measurable.of_eval fun _ : Fin 1 ↦ measurable_snd)
  have mf : Measurable f := (measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)
  exact ((measurable_bridgeCentralEnergy _ _).comp ((mf.comp measurable_snd).prodMk (mg.comp measurable_fst))).const_mul _

@[expose] def kpzScaledTopPairCentralForceConstant (T : ℝ≥0) (M : ℝ) : ℝ :=
  let A := 2*M/(√2)
  let K := (A+1)/((T/4:ℝ≥0):ℝ)
  let C := (√(2*π*((T/4:ℝ≥0):ℝ)))⁻¹ / (gaussianReal 0 (T/4)).real (Icc (A+1) (A+2))
  (exp K-1+exp K*C)/(1-exp (-((√2)/2)))

/-- An exact scalar Gibbs bound for the force on the center of a window. -/
theorem measure_kpzScaledTopPairCentralForce_le (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (hc : 1 ≤ c) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 a T
      let I := oySpatialTopBlockWindow 0 a T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 a hT c)) :
    μ.toMeasure {p | d ≤ kpzScaledTopPairCentralForce a T c p} ≤
      μ.toMeasure {p | oySpatialTopBlockWindow 0 a T p ∉ brownianCompactTopBridgeCap T M} +
        ENNReal.ofReal (kpzScaledTopPairCentralForceConstant T M/d) := by
  let P := kpzScaledGibbsAcceptanceParameters 0 a T
  let I := oySpatialTopBlockWindow 0 a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let K := brownianSoftNearestLowerCompactKernel 0 (√2) hT H
  let C := ENNReal.ofReal (kpzScaledTopPairCentralForceConstant T M/d)
  let B : Set (Params T × Window T) := {z | (|z.1.1.1 0| ≤ M ∧ |z.1.1.2 0| ≤ M) ∧
    z.2 ∈ brownianCompactTopBridgeCap T M ∧ d ≤ forceReadout T c z}
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel 0 (√2) hT _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mB : MeasurableSet B := by
    have e₀ : Continuous (fun z : Params T × Window T ↦ z.1.1.1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have e₁ : Continuous (fun z : Params T × Window T ↦ z.1.1.2 0) :=
      (continuous_apply 0).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    exact ((measurableSet_le e₀.abs.measurable measurable_const).inter
      (measurableSet_le e₁.abs.measurable measurable_const)).inter
      ((measurable_snd (measurableSet_brownianCompactTopBridgeCap _ _)).inter
        (measurableSet_le measurable_const (measurable_forceReadout _ _)))
  have hLaw : μ.toMeasure.map (fun p ↦ (P p,I p)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix 0 a hT c hGibbs
  have hSub : {p : Paths | d ≤ kpzScaledTopPairCentralForce a T c p} ⊆
      {p | I p ∉ brownianCompactTopBridgeCap T M} ∪ (fun p ↦ (P p,I p)) ⁻¹' B := by
    intro p hp
    by_cases h : I p ∈ brownianCompactTopBridgeCap T M
    · refine Or.inr ⟨⟨?_,?_⟩,h,?_⟩
      · have h' := h ⟨0,show (0:ℝ) ≤ T from NNReal.coe_nonneg T⟩
        change |p 0 (a+(0:ℝ≥0))| ≤ M at h'
        change |p 0 a| ≤ M
        simpa only [NNReal.coe_zero,add_zero] using h'
      · exact h ⟨T,le_rfl⟩
      · change d ≤ forceReadout T c (P p,I p)
        rwa [forceReadout_eq]
    · exact Or.inl h
  refine (measure_mono hSub).trans ((measure_union_le ..).trans (add_le_add le_rfl ?_))
  rw [← Measure.map_apply (mP.prodMk mI) mB,hLaw,Measure.compProd_apply mB]
  have hK (p : Params T) : K p (Prod.mk p ⁻¹' B) ≤ C := by
    by_cases hp : |p.1.1 0| ≤ M ∧ |p.1.2 0| ≤ M
    · have hE : Prod.mk p ⁻¹' B = brownianCompactTopBridgeCap T M ∩
          {v | d ≤ (c:ℝ)*bridgeCentralEnergy T H (brownianBridgeWindowExtend T v 0)
            (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0)} := by
        ext v
        exact ⟨fun h ↦ h.2,fun h ↦ ⟨hp,h⟩⟩
      rw [hE]
      have h := brownianSoftNearestLowerCompactKernel_cap_centralForce_le
        (sqrt_pos.mpr two_pos) (by norm_num : 0 ≤ (2:ℝ)) hM hd hT c hc p hp.1 hp.2
      simpa only [C,kpzScaledTopPairCentralForceConstant,div_div] using h
    · have hEmpty : Prod.mk p ⁻¹' B = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hp h.1)
      rw [hEmpty,measure_empty]
      exact zero_le
  have hProb : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  exact (lintegral_mono hK).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

/-- Tight top paths and scalar soft Gibbs give tight integrated force on
the central half of any deterministic spatial window. -/
theorem exists_eventually_kpzScaledTopPairCentralForce_le
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {c : ℕ → ℝ≥0}
    (hc : ∀ᶠ n in atTop, 1 ≤ c n)
    (hTop : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p 0)))
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 a T
      let I := oySpatialTopBlockWindow 0 a T
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 a hT (c n)))
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      (μ n).toMeasure {p | d ≤ kpzScaledTopPairCentralForce a T (c n) p} ≤ ENNReal.ofReal η := by
  let ε := η/2
  have hε : 0 < ε := half_pos hη
  let _ : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T)))
  let R : C(ℝ,ℝ) → C(Iic T,ℝ) := fun p ↦ p.comp ⟨fun s ↦ a+(s.val:ℝ),by fun_prop⟩
  have cR : Continuous R := ContinuousMap.continuous_precomp _
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (hTop.map cR) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨B,hB⟩ := (hK.image (continuous_norm : Continuous (fun p : C(Iic T,ℝ) ↦ ‖p‖))).bddAbove
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left ..
  have hCap (n : ℕ) : (μ n).toMeasure {p | oySpatialTopBlockWindow 0 a T p ∉ brownianCompactTopBridgeCap T M} ≤
      ENNReal.ofReal ε := by
    have mE : Measurable (fun p : Paths ↦ p 0) := measurable_pi_apply 0
    have hS : {p : Paths | oySpatialTopBlockWindow 0 a T p ∉ brownianCompactTopBridgeCap T M} ⊆
        (R ∘ fun p : Paths ↦ p 0) ⁻¹' Kᶜ := by
      intro p hp hP
      apply hp
      intro s
      have hP' : R (p 0) ∈ K := hP
      exact (ContinuousMap.norm_coe_le_norm _ s).trans ((hB ⟨R (p 0),hP',rfl⟩).trans (le_max_right _ _))
    refine (measure_mono hS).trans ?_
    rw [← Measure.map_apply (cR.measurable.comp mE) hK.measurableSet.compl,← Measure.map_map cR.measurable mE]
    exact hTail _ ⟨_,mem_range_self n,rfl⟩
  let D := kpzScaledTopPairCentralForceConstant T M
  let d := max 0 D / ε + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : D/d ≤ ε := (div_le_iff₀ hd).2 (by
    dsimp [d]
    rw [mul_add,mul_one]
    have hEq : ε * (max 0 D/ε) = max 0 D := by
      field_simp [hε.ne']
    linarith only [le_max_right 0 D,hEq,hε])
  refine ⟨d,hd,?_⟩
  filter_upwards [hc,hGibbs] with n hn hg
  refine (measure_kpzScaledTopPairCentralForce_le (μ n) a hT (c n) hn hM hd hg).trans ?_
  calc
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add (hCap n) (ENNReal.ofReal_le_ofReal hD)
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add hε.le hε.le]; congr 1; unfold ε; ring

end HalfSpaceKPZ.Polymer
