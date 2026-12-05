module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeHardWeight
public import HalfSpaceKPZ.Probability.WeightedPathLimit
public import HalfSpaceKPZ.Probability.BrownianSoftNearestLower
import HalfSpaceKPZ.Probability.BrownianBridgeContinuousBarrier
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity
import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeNoBoundary

/-! # Soft top-block bridge laws converge to hard avoidance -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

private def extendBridgeEndpoints {m : ℕ} (a : Fin (m+1) → ℝ) : Fin ((m+1)+1) → ℝ :=
  Fin.append a (fun _ ↦ 0)

/-- The soft top-block law in one-lower-wall band parameters. The last
endpoint pair in the larger bridge kernel is unused. -/
def brownianSoftBridgeBandTopProbability (m : ℕ) (σ : ℝ) (T : ℝ≥0)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (p : BrownianBridgeBandParameters (m+1) 1 0) :
    ProbabilityMeasure (BrownianBridgeFamily (m+1)) := by
  let a := extendBridgeEndpoints p.1
  let b := extendBridgeEndpoints p.2.1
  let _ := isMarkovKernel_brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H hH σ a b
  exact (brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H σ a b p.2.2.1).toProbabilityMeasure

theorem brownianSoftBridgeBandTopProbability_toMeasure (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (p : BrownianBridgeBandParameters (m+1) 1 0) :
    let R := brownianBridgeFamilyReferenceKernel σ hT p
    let W (f : BrownianBridgeFamily (m+1)) := brownianSoftBridgeTopBlockWeight T H (p.2.2.1,f)
    (brownianSoftBridgeBandTopProbability m σ T H hH p).toMeasure =
      (∫⁻ f, W f ∂R)⁻¹ • R.withDensity W := by
  intro R W
  change brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H σ
    (extendBridgeEndpoints p.1) (extendBridgeEndpoints p.2.1) p.2.2.1 = _
  rw [brownianSoftBridgeTopBlockKernel,normalizedWeightedSectionKernel_apply _
    (measurable_brownianSoftBridgeTopBlockWeight _ _)]
  simp only [extendBridgeEndpoints,Fin.append_left]
  have hR : R = Measure.pi (fun j ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1 j) (p.2.1 j)) :=
    brownianBridgeFamilyReferenceKernel_apply_pi σ hT p
  rw [← hR]
  change R.withDensity ((∫⁻ f, W f ∂R)⁻¹ • W) = _
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  exact withDensity_smul _ mW

private theorem normalize_boundedDensityMappedFiniteMeasure_toMeasure
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Nonempty Y]
    (ν : Measure Ω) [IsFiniteMeasure ν] (W : Ω → ℝ≥0∞) (hW : ∀ x, W x ≤ 1)
    {F : Ω → Y} (mF : Measurable F) (hMass : (∫⁻ x, W x ∂ν) ≠ 0) :
    ((boundedDensityMappedFiniteMeasure ν W hW F).normalize : Measure Y) =
      (∫⁻ x, W x ∂ν)⁻¹ • (ν.withDensity W).map F := by
  let Q := boundedDensityMappedFiniteMeasure ν W hW F
  have hQ : Q.toMeasure univ = ∫⁻ x, W x ∂ν := by
    change ((ν.withDensity W).map F) univ = _
    rw [Measure.map_apply mF MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have hQ' : Q ≠ 0 := fun h ↦ hMass (hQ ▸ congrArg (fun R : FiniteMeasure Y ↦ R.toMeasure univ) h)
  change (Q.normalize : Measure Y) = _
  rw [Q.toMeasure_normalize_eq_of_ne_zero hQ']
  change ((Q.mass⁻¹ : ℝ≥0):ℝ≥0∞) • Q.toMeasure = _
  rw [ENNReal.coe_inv (Q.mass_ne_zero_iff.mpr hQ'),FiniteMeasure.ennreal_mass,hQ]
  rfl

/-- As the exponential penalty steepens, the exact soft conditional law
converges to the normalized avoiding bridge law. Endpoints and the
continuous lower wall may move with the parameter. -/
theorem tendsto_brownianSoftBridgeBandTopProbability_hard {m : ℕ} {σ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < T)
    {c : ℕ → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) atTop atTop)
    {P : ℕ → BrownianBridgeBandParameters (m+1) 1 0} {P₀ : BrownianBridgeBandParameters (m+1) 1 0}
    (hP : Tendsto P atTop (𝓝 P₀)) (h₀ : StrictAnti P₀.1) (h₁ : StrictAnti P₀.2.1)
    (hL₀ : P₀.2.2.1 0 0 < P₀.1 (Fin.last m)) (hL₁ : P₀.2.2.1 0 T < P₀.2.1 (Fin.last m)) :
    Tendsto (fun i ↦ brownianSoftBridgeBandTopProbability m σ T
      (scaledPrefactorExponentialBridgeHamiltonian κ (c i))
      (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) (P i)) atTop
      (𝓝 ((brownianAvoidingBridgeFamilyKernel σ hT P₀).toProbabilityMeasure)) := by
  let U := BrownianBridgeFamily (m+1)
  let μ : Measure U := Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw
  let B := continuousBridgeFamilyReferenceMap (n := m+1) (l := 1) (u := 0) σ hT
  let F (i : ℕ) (x : U) := B (P i,x)
  let F₀ (x : U) := B (P₀,x)
  let V : Set U := brownianBridgeBandEvent T P₀.2.2.1 P₀.2.2.2
  let W (i : ℕ) (x : U) := brownianSoftBridgeTopBlockWeight (m := m) (l := 0) T
    (scaledPrefactorExponentialBridgeHamiltonian κ (c i)) ((P i).2.2.1,F i x)
  let W₀ (x : U) : ℝ≥0∞ := V.indicator 1 (F₀ x)
  have cB : Continuous B := continuous_continuousBridgeFamilyReferenceMap σ hT
  have cF (i : ℕ) : Continuous (F i) := cB.comp (continuous_const.prodMk continuous_id)
  have cF₀ : Continuous F₀ := cB.comp (continuous_const.prodMk continuous_id)
  have mV : MeasurableSet V := measurableSet_brownianBridgeBandEvent T _ _
  have mW (i : ℕ) : Measurable (W i) := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk (cF i).measurable)
  have mW₀ : Measurable W₀ := ((measurable_const : Measurable (1 : U → ℝ≥0∞)).indicator mV).comp cF₀.measurable
  have hW (i : ℕ) (x : U) : W i x ≤ 1 := brownianSoftBridgeTopBlockWeight_le_one _ _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) _
  have hW₀ (x : U) : W₀ x ≤ 1 := by
    by_cases h : F₀ x ∈ V <;> simp [W₀,h]
  have hMap (p : BrownianBridgeBandParameters (m+1) 1 0) :
      μ.map (fun x ↦ B (p,x)) = brownianBridgeFamilyReferenceKernel σ hT p :=
    (brownianBridgeFamilyReferenceKernel_apply σ hT p).symm
  have hRefPos : 0 < brownianBridgeFamilyReferenceKernel σ hT P₀ V := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT P₀ h₀ h₁
    · intro i j
      rw [Subsingleton.elim j 0]
      exact hL₀.trans_le (h₀.antitone (Fin.le_last i))
    · intro i j
      rw [Subsingleton.elim j 0]
      exact hL₁.trans_le (h₁.antitone (Fin.le_last i))
  have hHard : (μ.withDensity W₀).map F₀ = (brownianBridgeFamilyReferenceKernel σ hT P₀).restrict V := by
    have h : (μ.withDensity W₀).map F₀ =
        (brownianBridgeFamilyReferenceKernel σ hT P₀).withDensity (V.indicator (1 : U → ℝ≥0∞)) :=
      map_withDensity_comp_eq cF₀.measurable (hMap P₀)
        ((measurable_const : Measurable (1 : U → ℝ≥0∞)).indicator mV) (fun _ ↦ rfl)
    rw [withDensity_indicator_one mV] at h
    exact h
  have hMass₀ : (∫⁻ x, W₀ x ∂μ) = brownianBridgeFamilyReferenceKernel σ hT P₀ V := by
    have h := congrArg (fun Q : Measure U ↦ Q univ) hHard
    simpa only [Measure.map_apply cF₀.measurable MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.restrict_apply_univ] using h
  have hRegRef : ∀ᵐ x ∂brownianBridgeFamilyReferenceKernel σ hT P₀,
      x ∈ brownianBridgeWeakBandEvent T P₀.2.2.1 P₀.2.2.2 → x ∈ V := by
    apply Polymer.ae_brownianBridgeFamilyReference_weak_imp_strict_of_wall hσ hT P₀ h₀ h₁
    · intro i j
      let L := σ⁻¹ • P₀.2.2.1 j
      have hj : j = 0 := Subsingleton.elim j 0
      have ha : L 0 < P₀.1 i/σ := by
        change σ⁻¹ * P₀.2.2.1 j 0 < _
        rw [hj,inv_mul_eq_div]
        exact (div_lt_div_iff_of_pos_right hσ).2 (hL₀.trans_le (h₀.antitone (Fin.le_last i)))
      have hb : L T < P₀.2.1 i/σ := by
        change σ⁻¹ * P₀.2.2.1 j T < _
        rw [hj,inv_mul_eq_div]
        exact (div_lt_div_iff_of_pos_right hσ).2 (hL₁.trans_le (h₁.antitone (Fin.le_last i)))
      filter_upwards [ae_brownianBridge_strictBarrier_iff_weak hT L ha hb] with w hw
      intro hWeak t ht
      have hL (u : ℝ≥0) : L u = P₀.2.2.1 j u/σ := inv_mul_eq_div ..
      have h := hw.mp (fun u hu ↦ by
        rw [hL]
        exact (div_le_iff₀ hσ).2 (by simpa only [smul_apply,smul_eq_mul,mul_comm] using hWeak u hu)) t ht
      rw [hL] at h
      simpa only [smul_apply,smul_eq_mul,mul_comm] using (div_lt_iff₀ hσ).1 h
    · intro _ j
      exact Fin.elim0 j
  have hReg : ∀ᵐ x ∂μ, F₀ x ∈ brownianBridgeWeakBandEvent T P₀.2.2.1 P₀.2.2.2 → F₀ x ∈ V := by
    rw [← hMap P₀] at hRegRef
    exact ae_of_ae_map cF₀.measurable.aemeasurable hRegRef
  have hF (x : U) : Tendsto (fun i ↦ F i x) atTop (𝓝 (F₀ x)) :=
    (cB.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hP
  have hLower : Tendsto (fun i ↦ (P i).2.2.1 0) atTop (𝓝 (P₀.2.2.1 0)) :=
    ((continuous_apply 0).comp continuous_snd.snd.fst).continuousAt.tendsto.comp hP
  have hWlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ W i x) atTop (𝓝 (W₀ x)) := by
    filter_upwards [hReg] with x hx
    have hL (p : BrownianBridgeBandParameters (m+1) 1 0) : (fun _ : Fin 1 ↦ p.2.2.1 0) = p.2.2.1 :=
      funext fun j ↦ congrArg _ (Subsingleton.elim 0 j)
    have hU : (Fin.elim0 : BrownianBridgeFamily 0) = P₀.2.2.2 := funext fun j ↦ Fin.elim0 j
    have h := tendsto_brownianSoftBridgeTopBlockWeight_hard hT hκ hc (hF x) hLower
      (by simpa only [hL,hU] using hx)
    simpa only [W,W₀,V,hL,hU] using h
  have hLim := tendsto_boundedDensityMappedFiniteMeasure_normalize μ F F₀
    (fun i ↦ (cF i).measurable) cF₀.measurable mW mW₀ hW hW₀
    (by rw [hMass₀]; exact hRefPos.ne') (ae_of_all _ hF) hWlim
  have hHardEq : (boundedDensityMappedFiniteMeasure μ W₀ hW₀ F₀).normalize =
      (brownianAvoidingBridgeFamilyKernel σ hT P₀).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [normalize_boundedDensityMappedFiniteMeasure_toMeasure μ W₀ hW₀ cF₀.measurable
      (by rw [hMass₀]; exact hRefPos.ne'),hHard,hMass₀]
    change _ = brownianAvoidingBridgeFamilyLaw σ hT P₀
    unfold brownianAvoidingBridgeFamilyLaw
    rw [ite_eq_right hRefPos.ne']
  have hSoftEq (i : ℕ) : (boundedDensityMappedFiniteMeasure μ (W i) (hW i) (F i)).normalize =
      brownianSoftBridgeBandTopProbability m σ T (scaledPrefactorExponentialBridgeHamiltonian κ (c i))
        (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) (P i) := by
    let H := scaledPrefactorExponentialBridgeHamiltonian κ (c i)
    let ν := brownianBridgeFamilyReferenceKernel σ hT (P i)
    let w (f : U) := brownianSoftBridgeTopBlockWeight (m := m) (l := 0) T H ((P i).2.2.1,f)
    have hw : Measurable w := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
    have hD : (μ.withDensity (W i)).map (F i) = ν.withDensity w :=
      map_withDensity_comp_eq (cF i).measurable (hMap (P i)) hw (fun _ ↦ rfl)
    have hM : (∫⁻ x, W i x ∂μ) = ∫⁻ f, w f ∂ν := by
      change (∫⁻ x, w (F i x) ∂μ) = _
      unfold ν
      rw [← hMap (P i),lintegral_map hw (cF i).measurable]
    have hP : (∫⁻ x, W i x ∂μ) ≠ 0 := by
      intro hZero
      have h := (lintegral_eq_zero_iff (mW i)).mp hZero
      obtain ⟨x,hx⟩ := h.exists
      exact (brownianSoftBridgeTopBlockWeight_pos _ _ _).ne' hx
    apply ProbabilityMeasure.toMeasure_injective
    rw [normalize_boundedDensityMappedFiniteMeasure_toMeasure μ (W i) (hW i) (cF i).measurable hP,hD,hM]
    change _ = brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H σ
      (extendBridgeEndpoints (P i).1) (extendBridgeEndpoints (P i).2.1) (P i).2.2.1
    rw [brownianSoftBridgeTopBlockKernel,normalizedWeightedSectionKernel_apply _
      (measurable_brownianSoftBridgeTopBlockWeight _ _)]
    simp only [extendBridgeEndpoints,Fin.append_left]
    have hν : ν = Measure.pi (fun j ↦ scaledBrownianBridgeReferenceMeasure σ T ((P i).1 j) ((P i).2.1 j)) :=
      brownianBridgeFamilyReferenceKernel_apply_pi σ hT (P i)
    rw [← hν]
    change _ = ν.withDensity ((∫⁻ u, w u ∂ν)⁻¹ • w)
    rw [withDensity_smul _ hw]
  simpa only [hHardEq,hSoftEq] using hLim

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

theorem continuous_brownianBridgeWindowRestrict_finite {n : ℕ} (T : ℝ≥0) :
    Continuous (brownianBridgeWindowRestrict (ι := Fin n) T) := by
  apply continuous_pi
  intro i
  exact (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply i)

/-- Band data for the avoiding bridge on a compact observation interval. -/
@[expose] def brownianCompactOneLowerBandParameters (m : ℕ) (T : ℝ≥0)
    (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) : BrownianBridgeBandParameters (m+1) 1 0 :=
  (p.1.1,p.1.2,brownianBridgeWindowExtend T (fun _ ↦ p.2),Fin.elim0)

theorem continuous_brownianCompactOneLowerBandParameters (m : ℕ) (T : ℝ≥0) :
    Continuous (brownianCompactOneLowerBandParameters m T) := by
  unfold brownianCompactOneLowerBandParameters
  refine continuous_fst.fst.prodMk (continuous_fst.snd.prodMk ((continuous_pi fun j ↦ ?_).prodMk continuous_const))
  exact (ContinuousMap.continuous_precomp _).comp continuous_snd

/-- The exact compact avoiding resampling probability, with continuous
lower wall and no upper wall. -/
def brownianHardNearestLowerCompactKernel (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) (Fin (m+1) → C(Iic T,ℝ)) :=
  ((brownianAvoidingBridgeFamilyKernel σ hT).comap (brownianCompactOneLowerBandParameters m T)
    (continuous_brownianCompactOneLowerBandParameters m T).measurable).map (brownianBridgeWindowRestrict T)

instance (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianHardNearestLowerCompactKernel m σ hT) := by
  unfold brownianHardNearestLowerCompactKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict T)

@[expose] def brownianHardNearestLowerCompactProbability (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) : ProbabilityMeasure (Fin (m+1) → C(Iic T,ℝ)) :=
  (brownianHardNearestLowerCompactKernel m σ hT p).toProbabilityMeasure

theorem brownianHardNearestLowerCompactProbability_toMeasure (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) :
    (brownianHardNearestLowerCompactProbability m σ hT p).toMeasure = brownianHardNearestLowerCompactKernel m σ hT p := rfl

theorem brownianHardNearestLowerCompactProbability_eq_map (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) :
    brownianHardNearestLowerCompactProbability m σ hT p =
      ((brownianAvoidingBridgeFamilyKernel σ hT (brownianCompactOneLowerBandParameters m T p)).toProbabilityMeasure).map
        (brownianBridgeWindowRestrict T) := by
  apply ProbabilityMeasure.toMeasure_injective
  change brownianHardNearestLowerCompactKernel m σ hT p =
    (brownianAvoidingBridgeFamilyKernel σ hT (brownianCompactOneLowerBandParameters m T p)).map _
  rw [brownianHardNearestLowerCompactKernel,Kernel.map_apply _ (measurable_brownianBridgeWindowRestrict T),Kernel.comap_apply]

theorem brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map (m : ℕ) (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) :
    brownianSoftNearestLowerCompactKernel m σ hT H p =
      (brownianSoftBridgeBandTopProbability m σ T H hH (brownianCompactOneLowerBandParameters m T p)).toMeasure.map
        (brownianBridgeWindowRestrict T) := by
  let r := fun p : BrownianBridgeEndpointPair (m+1) ↦ (extendBridgeEndpoints p.1,extendBridgeEndpoints p.2)
  have mr : Measurable r := by
    unfold r extendBridgeEndpoints
    refine (Measurable.of_eval ?_).prodMk (Measurable.of_eval ?_)
    · intro i
      refine Fin.addCases ?_ ?_ i
      · exact fun j ↦ by simpa only [Fin.append_left,Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
      · exact fun j ↦ by simpa only [Fin.append_right] using (measurable_const : Measurable (fun _ : BrownianBridgeEndpointPair (m+1) ↦ (0:ℝ)))
    · intro i
      refine Fin.addCases ?_ ?_ i
      · exact fun j ↦ by simpa only [Fin.append_left,Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
      · exact fun j ↦ by simpa only [Fin.append_right] using (measurable_const : Measurable (fun _ : BrownianBridgeEndpointPair (m+1) ↦ (0:ℝ)))
  have h := brownianSoftTopBlockCompactKernel_eq_nearestLower m 0 σ hT H r mr
    (p.1,fun _ : Fin 1 ↦ p.2)
  simp only [r,extendBridgeEndpoints,Fin.append_left] at h
  rw [← h,brownianSoftTopBlockCompactKernel_apply,brownianSoftTopBlockStateKernel_apply]
  rfl

/-- The actual compact nearest-lower soft kernel tends weakly to the
hard avoiding kernel when the limiting endpoint data are strict. -/
theorem tendsto_brownianSoftNearestLowerCompactKernel_hard {m : ℕ} {σ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < T)
    {c : ℕ → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) atTop atTop)
    {P : ℕ → BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)}
    {P₀ : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)}
    (hP : Tendsto P atTop (𝓝 P₀)) (h₀ : StrictAnti P₀.1.1) (h₁ : StrictAnti P₀.1.2)
    (hL₀ : P₀.2 ⟨0,by change (0:ℝ) ≤ (T:ℝ); exact T.property⟩ < P₀.1.1 (Fin.last m))
    (hL₁ : P₀.2 ⟨T,le_rfl⟩ < P₀.1.2 (Fin.last m)) :
    Tendsto (fun i ↦
      letI := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT
        (scaledPrefactorExponentialBridgeHamiltonian κ (c i))
        (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _)
      (brownianSoftNearestLowerCompactKernel m σ hT (scaledPrefactorExponentialBridgeHamiltonian κ (c i))
        (P i)).toProbabilityMeasure) atTop (𝓝 (brownianHardNearestLowerCompactProbability m σ hT P₀)) := by
  let B := brownianCompactOneLowerBandParameters m T
  have hB : Tendsto (B ∘ P) atTop (𝓝 (B P₀)) :=
    (continuous_brownianCompactOneLowerBandParameters m T).continuousAt.tendsto.comp hP
  have hL₀' : (B P₀).2.2.1 0 0 < (B P₀).1 (Fin.last m) := by
    simpa only [B,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le)] using hL₀
  have hL₁' : (B P₀).2.2.1 0 T < (B P₀).2.1 (Fin.last m) := by
    simpa only [B,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,min_self] using hL₁
  have h := tendsto_brownianSoftBridgeBandTopProbability_hard hσ hκ hT hc hB h₀ h₁ hL₀' hL₁'
  have hK := (ProbabilityMeasure.continuous_map
    (continuous_brownianBridgeWindowRestrict_finite (n := m+1) T)).continuousAt.tendsto.comp h
  rw [brownianHardNearestLowerCompactProbability_eq_map]
  refine hK.congr fun i ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact (brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map m σ hT _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _) (P i)).symm

/-- The compact soft-to-hard convergence is joint in the scale index and
the full endpoint and barrier data. -/
theorem tendsto_brownianSoftNearestLowerCompactKernel_hard_atTop_prod_nhds {m : ℕ} {σ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < T)
    {c : ℕ → ℝ≥0} (hc : Tendsto (fun i ↦ (c i:ℝ)) atTop atTop)
    (P₀ : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (h₀ : StrictAnti P₀.1.1) (h₁ : StrictAnti P₀.1.2)
    (hL₀ : P₀.2 ⟨0,by change (0:ℝ) ≤ (T:ℝ); exact T.property⟩ < P₀.1.1 (Fin.last m))
    (hL₁ : P₀.2 ⟨T,le_rfl⟩ < P₀.1.2 (Fin.last m)) :
    Tendsto (fun p : ℕ × (BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) ↦
      letI := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT
        (scaledPrefactorExponentialBridgeHamiltonian κ (c p.1))
        (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ.le _)
      (brownianSoftNearestLowerCompactKernel m σ hT (scaledPrefactorExponentialBridgeHamiltonian κ (c p.1))
        p.2).toProbabilityMeasure) (atTop ×ˢ 𝓝 P₀) (𝓝 (brownianHardNearestLowerCompactProbability m σ hT P₀)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  obtain ⟨hN,hP⟩ := tendsto_prod_iff'.mp hq
  exact tendsto_brownianSoftNearestLowerCompactKernel_hard hσ hκ hT (hc.comp hN) hP h₀ h₁ hL₀ hL₁

end HalfSpaceKPZ
