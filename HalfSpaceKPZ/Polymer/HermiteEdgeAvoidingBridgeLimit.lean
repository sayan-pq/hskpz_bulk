module

public import HalfSpaceKPZ.Polymer.HermiteEdgeFreeBridgeBundle
public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeContinuity
public import HalfSpaceKPZ.Probability.ConditionedPathLimit

/-! # Hard-conditioned convergence of the exact independent Hermite bridge blocks -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev CompactBridgeFamily (k : ℕ) (T : ℝ≥0) := Fin k → C(Icc (0:ℝ) (T:ℝ),ℝ)

private def bridgeWindowToTime (T : ℝ≥0) : C(Icc (0:ℝ) (T:ℝ),ℝ≥0) :=
  ⟨fun t ↦ (t:ℝ).toNNReal,continuous_real_toNNReal.comp continuous_subtypeVal⟩

private def clampBridgeTime (T : ℝ≥0) : C(ℝ≥0,Icc (0:ℝ) (T:ℝ)) where
  toFun t := ⟨(min t T : ℝ≥0),NNReal.zero_le_coe,by exact_mod_cast min_le_right t T⟩
  continuous_toFun := (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).subtype_mk _

/-- Read the bridges only on the compact interval where avoidance is imposed. -/
def restrictBridgeFamily {k : ℕ} (T : ℝ≥0) (f : BrownianBridgeFamily k) : CompactBridgeFamily k T :=
  fun i ↦ (f i).comp (bridgeWindowToTime T)

theorem restrictBridgeFamily_apply {k : ℕ} (T : ℝ≥0) (f : BrownianBridgeFamily k)
    (i : Fin k) (t : Icc (0:ℝ) (T:ℝ)) : restrictBridgeFamily T f i t = f i ((t:ℝ).toNNReal) := by
  unfold restrictBridgeFamily
  rfl

theorem continuous_restrictBridgeFamily {k : ℕ} (T : ℝ≥0) :
    Continuous (restrictBridgeFamily (k := k) T) :=
  continuous_pi fun i ↦ (ContinuousMap.continuous_precomp (bridgeWindowToTime T)).comp (continuous_apply i)

private def extendCompactBridgeFamily {k : ℕ} (T : ℝ≥0) (f : CompactBridgeFamily k T) : BrownianBridgeFamily k :=
  fun i ↦ (f i).comp (clampBridgeTime T)

private theorem continuous_extendCompactBridgeFamily {k : ℕ} (T : ℝ≥0) :
    Continuous (extendCompactBridgeFamily (k := k) T) :=
  continuous_pi fun i ↦ (ContinuousMap.continuous_precomp (clampBridgeTime T)).comp (continuous_apply i)

private theorem extend_restrict_apply_of_le {k : ℕ} (T : ℝ≥0) (f : BrownianBridgeFamily k)
    (i : Fin k) (t : ℝ≥0) (ht : t ≤ T) :
    extendCompactBridgeFamily T (restrictBridgeFamily T f) i t = f i t := by
  change f i (((min t T:ℝ≥0):ℝ).toNNReal) = f i t
  rw [min_eq_left ht,Real.toNNReal_coe]

/-- Hard order and avoidance for bridges on the compact resampling interval. -/
def compactBridgeBandEvent {k l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) : Set (CompactBridgeFamily k T) :=
  extendCompactBridgeFamily T ⁻¹' brownianBridgeBandEvent T lower upper

private def compactBridgeWeakBandEvent {k l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) : Set (CompactBridgeFamily k T) :=
  extendCompactBridgeFamily T ⁻¹' brownianBridgeWeakBandEvent T lower upper

theorem restrictBridgeFamily_mem_compactBand_iff {k l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) (f : BrownianBridgeFamily k) :
    restrictBridgeFamily T f ∈ compactBridgeBandEvent T lower upper ↔ f ∈ brownianBridgeBandEvent T lower upper := by
  change extendCompactBridgeFamily T (restrictBridgeFamily T f) ∈ brownianBridgeBandEvent T lower upper ↔ _
  simp only [brownianBridgeBandEvent,mem_ofPred_eq]
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun hij ↦
    forall_congr' fun t ↦ forall_congr' fun ht ↦ by rw [extend_restrict_apply_of_le _ _ _ _ ht,
      extend_restrict_apply_of_le _ _ _ _ ht])
    (and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun t ↦
      forall_congr' fun ht ↦ by rw [extend_restrict_apply_of_le _ _ _ _ ht])
      (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun t ↦
        forall_congr' fun ht ↦ by rw [extend_restrict_apply_of_le _ _ _ _ ht]))

private theorem restrictBridgeFamily_mem_compactWeakBand_iff {k l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) (f : BrownianBridgeFamily k) :
    restrictBridgeFamily T f ∈ compactBridgeWeakBandEvent T lower upper ↔
      f ∈ brownianBridgeWeakBandEvent T lower upper := by
  change extendCompactBridgeFamily T (restrictBridgeFamily T f) ∈ brownianBridgeWeakBandEvent T lower upper ↔ _
  simp only [brownianBridgeWeakBandEvent,mem_ofPred_eq]
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun hij ↦
    forall_congr' fun t ↦ forall_congr' fun ht ↦ by rw [extend_restrict_apply_of_le _ _ _ _ ht,
      extend_restrict_apply_of_le _ _ _ _ ht])
    (and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun t ↦
      forall_congr' fun ht ↦ by rw [extend_restrict_apply_of_le _ _ _ _ ht])
      (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun t ↦
        forall_congr' fun ht ↦ by rw [extend_restrict_apply_of_le _ _ _ _ ht]))

private theorem varianceTwoBrownianBridgeBundle_eq_restriction {k l u : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters k l u) (ω : BrownianBridgeFamily k) :
    (fun i ↦ varianceTwoBrownianBridgePath T (p.1 i) (p.2.1 i) (ω i)) =
      restrictBridgeFamily T (continuousBridgeFamilyReferenceMap (√2) hT (p,ω)) := by
  funext i
  ext t
  exact varianceTwoBrownianBridgePath_apply_eq_scaled T (p.1 i) (p.2.1 i) (ω i) t

/-- The hard-conditioned finite Hermite block, as a law of paths on its
compact interval. Boundary data and barriers are in parabolic coordinates. -/
@[expose] def hermiteEdgeAvoidingBridgeLaw {k l u : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ)
    (p : BrownianBridgeBandParameters k l u) : ProbabilityMeasure (CompactBridgeFamily k T) :=
  ((hermiteEdgeFreeParabolicBridgeBundleLaw a T n p.1 p.2.1).toFiniteMeasure.restrict
    (compactBridgeBandEvent T p.2.2.1 p.2.2.2)).normalize

theorem isOpen_jointCompactBridgeBand {k l u : ℕ} (T : ℝ≥0) :
    IsOpen {z : BrownianBridgeBandParameters k l u × CompactBridgeFamily k T |
      z.2 ∈ compactBridgeBandEvent T z.1.2.2.1 z.1.2.2.2} :=
  (isOpen_jointBrownianBridgeBandEvent T).preimage
    (continuous_fst.prodMk ((continuous_extendCompactBridgeFamily T).comp continuous_snd))

private theorem isClosed_jointCompactBridgeWeakBand {k l u : ℕ} (T : ℝ≥0) :
    IsClosed {z : BrownianBridgeBandParameters k l u × CompactBridgeFamily k T |
      z.2 ∈ compactBridgeWeakBandEvent T z.1.2.2.1 z.1.2.2.2} :=
  (isClosed_jointBrownianBridgeWeakBandEvent T).preimage
    (continuous_fst.prodMk ((continuous_extendCompactBridgeFamily T).comp continuous_snd))

private theorem compactBridgeBand_subset_weak {k l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) :
    (compactBridgeBandEvent T lower upper : Set (CompactBridgeFamily k T)) ⊆ compactBridgeWeakBandEvent T lower upper :=
  fun _ ⟨h₁,h₂,h₃⟩ ↦ ⟨fun _ _ hij _ ht ↦ (h₁ _ _ hij _ ht).le,
    fun _ _ _ ht ↦ (h₂ _ _ _ ht).le,fun _ _ _ ht ↦ (h₃ _ _ _ ht).le⟩

/-- The exact hard-conditioned Hermite block converges to the variance-two
Brownian resampling kernel restricted to its compact interval. The limiting
reference accepts with positive probability and has no boundary-only paths. -/
theorem tendsto_hermiteEdgeAvoidingBridgeLaw_along {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (p : ℕ → BrownianBridgeBandParameters k l u) (p₀ : BrownianBridgeBandParameters k l u)
    (hp : Tendsto p atTop (𝓝 p₀))
    (hAccept : 0 < brownianBridgeFamilyReferenceKernel (√2) hT p₀
      (brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2))
    (hReg : ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel (√2) hT p₀,
      f ∈ brownianBridgeWeakBandEvent T p₀.2.2.1 p₀.2.2.2 →
        f ∈ brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2) :
    Tendsto (fun n ↦ hermiteEdgeAvoidingBridgeLaw a T (N n) (p n)) atTop
      (𝓝 (((brownianAvoidingBridgeFamilyKernel (√2) hT p₀).toProbabilityMeasure).map
        (restrictBridgeFamily T))) := by
  let ν := brownianBridgeDriverLaw k
  let R := continuousBridgeFamilyReferenceMap (n := k) (l := l) (u := u) (√2) hT
  let G₀ (ω : BrownianBridgeFamily k) := R (p₀,ω)
  let F₀ (ω : BrownianBridgeFamily k) := restrictBridgeFamily T (G₀ ω)
  let b (n : ℕ) := hermiteSoftEdgeTimeMesh (N n+1)
  let F (n : ℕ) := ouEdgeParabolicBridgeBundle a T (b n) (p n).1 (p n).2.1
  let E (q : BrownianBridgeBandParameters k l u) : Set (CompactBridgeFamily k T) :=
    compactBridgeBandEvent T q.2.2.1 q.2.2.2
  let W (q : BrownianBridgeBandParameters k l u) : Set (CompactBridgeFamily k T) :=
    compactBridgeWeakBandEvent T q.2.2.1 q.2.2.2
  let B : Set (BrownianBridgeFamily k) := brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2
  let ref := brownianBridgeFamilyReferenceKernel (√2) hT p₀
  let A (n : ℕ) := F n ⁻¹' E (p n)
  let A₀ := F₀ ⁻¹' E p₀
  have mG₀ : Measurable G₀ :=
    ((continuous_continuousBridgeFamilyReferenceMap (n := k) (l := l) (u := u) (√2) hT).comp
      (continuous_const.prodMk continuous_id : Continuous (fun ω : BrownianBridgeFamily k ↦ (p₀,ω)))).measurable
  have mF₀ : Measurable F₀ := (continuous_restrictBridgeFamily T).measurable.comp mG₀
  have mF (n : ℕ) : Measurable (F n) := measurable_ouEdgeParabolicBridgeBundle a hT _ _ _
  have mE (q : BrownianBridgeBandParameters k l u) : MeasurableSet (E q) :=
    (measurableSet_brownianBridgeBandEvent T _ _).preimage (continuous_extendCompactBridgeFamily T).measurable
  have mB : MeasurableSet B := measurableSet_brownianBridgeBandEvent T _ _
  have hRef : ref = ν.map G₀ := brownianBridgeFamilyReferenceKernel_apply (√2) hT p₀
  have hA₀ : A₀ = G₀ ⁻¹' B := by
    ext ω
    exact restrictBridgeFamily_mem_compactBand_iff T _ _ (G₀ ω)
  have hMass : ν A₀ = ref B := by
    rw [hA₀,hRef,Measure.map_apply mG₀ mB]
  have hMass₀ : 0 < ν A₀ := by rw [hMass]; exact hAccept
  have hBoundary : ∀ᵐ ω ∂ν, F₀ ω ∈ W p₀ → F₀ ω ∈ E p₀ := by
    change ∀ᵐ f ∂ref, _ at hReg
    rw [hRef] at hReg
    filter_upwards [ae_of_ae_map mG₀.aemeasurable hReg] with ω hω hW
    exact (restrictBridgeFamily_mem_compactBand_iff T _ _ (G₀ ω)).mpr
      (hω ((restrictBridgeFamily_mem_compactWeakBand_iff T _ _ (G₀ ω)).mp hW))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_one,b,Function.comp_def] using (tendsto_hermiteSoftEdgeTimeMesh_mul (1:ℝ)).comp hN
  have hF (ω : BrownianBridgeFamily k) : Tendsto (fun n ↦ F n ω) atTop (𝓝 (F₀ ω)) := by
    rw [show F₀ ω = fun i ↦ varianceTwoBrownianBridgePath T (p₀.1 i) (p₀.2.1 i) (ω i) from
      (varianceTwoBrownianBridgeBundle_eq_restriction hT p₀ ω).symm]
    have hX : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hp
    have hY : Tendsto (fun n ↦ (p n).2.1) atTop (𝓝 p₀.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto p₀).comp hp
    exact tendsto_ouEdgeParabolicBridgeBundle a hT hb hX hY ω
  have hStable : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ A₀ := by
    filter_upwards [hBoundary] with ω hω
    have hP := hp.prodMk_nhds (hF ω)
    by_cases hMem : ω ∈ A₀
    · filter_upwards [hP ((isOpen_jointCompactBridgeBand T).mem_nhds hMem)] with n hn
      exact iff_of_true hn hMem
    · have hNot : F₀ ω ∉ W p₀ := fun hh ↦ hMem (hω hh)
      filter_upwards [hP ((isClosed_jointCompactBridgeWeakBand T).isOpen_compl.mem_nhds hNot)] with n hn
      exact iff_of_false (fun ha ↦ hn (compactBridgeBand_subset_weak T _ _ ha)) hMem
  have lim := tendsto_restrictedMappedPathMeasure_normalize ν A A₀ F F₀
    (fun n ↦ (mE (p n)).preimage (mF n)) ((mE p₀).preimage mF₀) mF mF₀ hMass₀ hStable
    (ae_of_all _ hF)
  have hExact (n : ℕ) :
      restrictedMappedPathMeasure ν (A n) (F n) =
        (hermiteEdgeFreeParabolicBridgeBundleLaw a T (N n) (p n).1 (p n).2.1).toFiniteMeasure.restrict
          (E (p n)) := by
    apply FiniteMeasure.toMeasure_injective
    change (ν.restrict (A n)).map (F n) =
      (hermiteEdgeFreeParabolicBridgeBundleLaw a T (N n) (p n).1 (p n).2.1 : Measure _).restrict (E (p n))
    rw [hermiteEdgeFreeParabolicBridgeBundleLaw_eq_map_common a hT,
      Measure.restrict_map (mF n) (mE (p n))]
  have hLim : (restrictedMappedPathMeasure ν A₀ F₀).normalize =
      (((brownianAvoidingBridgeFamilyKernel (√2) hT p₀).toProbabilityMeasure).map (restrictBridgeFamily T)) := by
    apply ProbabilityMeasure.toMeasure_injective
    let Q := restrictedMappedPathMeasure ν A₀ F₀
    have hMassQ : (Q : Measure (CompactBridgeFamily k T)) univ = ref B := by
      change ((ν.restrict A₀).map F₀) univ = ref B
      rw [Measure.map_apply mF₀ MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,hMass]
    have hNZ : Q ≠ 0 := by
      intro hQ
      have hz : (Q : Measure (CompactBridgeFamily k T)) univ = 0 := by simp [hQ]
      rw [hz] at hMassQ
      exact (ne_of_gt hAccept) hMassQ.symm
    change (Q.normalize : Measure (CompactBridgeFamily k T)) =
      (brownianAvoidingBridgeFamilyLaw (√2) hT p₀).map (restrictBridgeFamily T)
    rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero Q hNZ,brownianAvoidingBridgeFamilyLaw]
    change Q.mass⁻¹ • (Q : Measure (CompactBridgeFamily k T)) =
      (if ref B = 0 then ref else (ref B)⁻¹ • ref.restrict B).map (restrictBridgeFamily T)
    rw [ite_eq_right (ne_of_gt hAccept),Measure.map_smul _ (continuous_restrictBridgeFamily T).measurable.aemeasurable]
    change ((Q.mass⁻¹ : ℝ≥0) : ℝ≥0∞) • (Q : Measure (CompactBridgeFamily k T)) =
      (ref B)⁻¹ • (ref.restrict B).map (restrictBridgeFamily T)
    have hQM : Q.mass ≠ 0 := by
      intro h
      have hz : (Q : Measure (CompactBridgeFamily k T)) univ = 0 := by
        rw [← FiniteMeasure.ennreal_mass,h,ENNReal.coe_zero]
      exact (ne_of_gt hAccept) (hMassQ.symm.trans hz)
    rw [ENNReal.coe_inv hQM,FiniteMeasure.ennreal_mass,hMassQ]
    congr 1
    change (ν.restrict A₀).map F₀ = (ref.restrict B).map (restrictBridgeFamily T)
    rw [hRef,Measure.restrict_map mG₀ mB,
      Measure.map_map (continuous_restrictBridgeFamily T).measurable mG₀,hA₀]
    rfl
  simpa only [hExact,hLim,hermiteEdgeAvoidingBridgeLaw,E] using lim

end HalfSpaceKPZ.Polymer
