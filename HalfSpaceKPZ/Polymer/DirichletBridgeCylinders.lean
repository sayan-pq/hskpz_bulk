module

public import HalfSpaceKPZ.Polymer.DirichletBridgeRestriction

/-! # Cylinder laws of the bridge restricted above the wall -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

private theorem ae_killedSpaceTimeKernel_le_full
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ a b, killedSpaceTimeKernel D ω a b ≤
      quenchedSpaceTimeKernel F ω a b := by
  obtain ⟨R⟩ := nonempty_continuousSHEVersion_robin 0
  filter_upwards [Polymer.ae_continuousSHEVersion_order (show (0:ℝ) ≤ 0 from le_rfl) D F R R]
    with ω hO a b
  classical
  by_cases h : 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2
  · let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),h.1.le,h.2.1.le,h.2.2⟩
    simp only [killedSpaceTimeKernel, quenchedSpaceTimeKernel, dite_eq_left h, dite_eq_left h.2.2]
    simpa [Polymer.fullSHEEndpointOfHalfLine,e] using ENNReal.ofReal_le_ofReal (hO e).2.1
  · simp [killedSpaceTimeKernel, h]

private theorem bridgeChain_le_of_le
    {K L : SpaceTime → SpaceTime → ℝ≥0∞} (h : ∀ a b, K a b ≤ L a b)
    (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime) :
    bridgeChain K n a b z ≤ bridgeChain L n a b z := by
  induction n generalizing a with
  | zero => exact h a b
  | succ n ih =>
    exact mul_le_mul' (h a (z 0)) (ih (z 0) (z ∘ Fin.succ))

private theorem bridgeChain_eq_zero_of_nonpositive {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (h : ∀ a b, b.1 ≤ 0 → K a b = 0) (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime)
    (hz : ∃ i, (z i).1 ≤ 0) : bridgeChain K n a b z = 0 := by
  induction n generalizing a with
  | zero => exact (hz.choose).elim0
  | succ n ih =>
    rcases hz with ⟨i,hi⟩
    induction i using Fin.cases with
    | zero => rw [bridgeChain, h a (z 0) hi, zero_mul]
    | succ i => rw [bridgeChain, ih (z 0) (z ∘ Fin.succ) ⟨i,hi⟩, mul_zero]

private theorem markedSkeletonLaw_domination {K L : SpaceTime → SpaceTime → ℝ≥0∞}
    (hKm : Measurable (Function.uncurry K)) (hLm : Measurable (Function.uncurry L))
    (hKL : ∀ a b, K a b ≤ L a b) (hZero : ∀ a b, b.1 ≤ 0 → K a b = 0)
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) (hk : K a b ≠ 0) (hk' : K a b ≠ ⊤)
    (hl : L a b ≠ 0) (hl' : L a b ≠ ⊤)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    K a b * inhomogeneousBridgeSkeletonLaw K a b τ A ≤
      L a b * inhomogeneousBridgeSkeletonLaw L a b τ (A ∩ {z | ∀ i, 0 ≤ z i}) := by
  let S : Set (Fin n → ℝ) := {z | ∀ i, 0 ≤ z i}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {z : Fin n → ℝ | 0 ≤ z i} by ext z; simp [S]]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (measurable_pi_apply _)
  rw [inhomogeneousBridgeSkeletonLaw, withDensity_apply _ hA,
    ← lintegral_const_mul _ (measurable_inhomogeneousBridgeDensity_section hKm a b τ),
    inhomogeneousBridgeSkeletonLaw, withDensity_apply _ (hA.inter hS),
    ← lintegral_const_mul _ (measurable_inhomogeneousBridgeDensity_section hLm a b τ),
    ← lintegral_indicator hA, ← lintegral_indicator (hA.inter hS)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ A ∩ S
  · rw [indicator_of_mem hz.1, indicator_of_mem hz]
    simp only [inhomogeneousBridgeDensity, mul_comm (K a b), mul_comm (L a b),
      ENNReal.div_mul_cancel hk hk', ENNReal.div_mul_cancel hl hl']
    exact bridgeChain_le_of_le hKL n a b _
  · rw [indicator_of_notMem hz]
    by_cases hza : z ∈ A
    · rw [indicator_of_mem hza, inhomogeneousBridgeDensity, mul_comm, ENNReal.div_mul_cancel hk hk']
      have hnS : ¬ ∀ i, 0 ≤ z i := fun hh ↦ hz ⟨hza,hh⟩
      push Not at hnS
      obtain ⟨i,hi⟩ := hnS
      rw [bridgeChain_eq_zero_of_nonpositive hZero n a b _ ⟨i,hi.le⟩]
    · rw [indicator_of_notMem hza]

private theorem markedFiniteLaw_domination
    {I : Type*} [LinearOrder I] {K L : SpaceTime → SpaceTime → ℝ≥0∞}
    (hKm : Measurable (Function.uncurry K)) (hLm : Measurable (Function.uncurry L))
    (hKL : ∀ a b, K a b ≤ L a b) (hZero : ∀ a b, b.1 ≤ 0 → K a b = 0)
    (a b : SpaceTime) (time : I → ℝ) (J : Finset I) (hk : K a b ≠ 0) (hk' : K a b ≠ ⊤)
    (hl : L a b ≠ 0) (hl' : L a b ≠ ⊤)
    (A : Set (J → ℝ)) (hA : MeasurableSet A) :
    K a b * inhomogeneousBridgeFiniteLaw K a b time J A ≤
      L a b * inhomogeneousBridgeFiniteLaw L a b time J (A ∩ {z | ∀ i, 0 ≤ z i}) := by
  let e := inhomogeneousBridgeCoordinates J
  let S : Set (J → ℝ) := {z | ∀ i, 0 ≤ z i}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {z : J → ℝ | 0 ≤ z i} by ext z; simp [S]]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (measurable_pi_apply _)
  have hE : e ⁻¹' S = {z : Fin J.card → ℝ | ∀ i, 0 ≤ z i} := by
    let j : Fin J.card ≃o J := J.orderIsoOfFin rfl
    ext z
    simp only [mem_preimage, S, mem_ofPred_eq]
    have h (i : Fin J.card) : e z (j i) = z i :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) j.toEquiv z i
    constructor
    · intro he i
      exact h i ▸ he (j i)
    · intro hz i
      obtain ⟨i,rfl⟩ := j.surjective i
      rw [h]
      exact hz i
  unfold inhomogeneousBridgeFiniteLaw
  rw [Measure.map_apply e.measurable hA, Measure.map_apply e.measurable (hA.inter hS), preimage_inter,
    show (⇑(inhomogeneousBridgeCoordinates J)) ⁻¹' S = _ from hE]
  exact markedSkeletonLaw_domination hKm hLm hKL hZero a b _ hk hk' hl hl' _ (hA.preimage e.measurable)

private theorem ae_quenchedBridgeFiniteLaw_on_path
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (a b : SpaceTime)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ))
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    (J : Finset (Ioo a.2 b.2)) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f (i : J) ↦ f (bridgeInteriorTime i.val)) =
        inhomogeneousBridgeFiniteLaw (quenchedSpaceTimeKernel F ω) a b Subtype.val J := by
  let j : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let r (f : C(Icc a.2 b.2, ℝ)) (i : Fin J.card) := f (bridgeInteriorTime (j i).val)
  have hr : Measurable r := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  let e := inhomogeneousBridgeCoordinates J
  have hEq : (fun f (i : J) ↦ f (bridgeInteriorTime i.val)) = e ∘ r := by
    funext f i
    obtain ⟨i,rfl⟩ := j.surjective i
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) j.toEquiv (r f) i).symm
  filter_upwards [hP (fun i ↦ (j i).val) j.strictMono] with ω hω
  rw [hEq, ← Measure.map_map e.measurable hr]
  change ((P ω).map r).map e = _
  rw [show (P ω).map r = _ from hω]
  rfl

private theorem weightedBridgeMass_apply
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (hF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ))
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (A : Set C(Icc a.2 b.2, ℝ)) (hA : MeasurableSet A) :
    (∫⁻ ω, quenchedSpaceTimeKernel F ω a b * P ω A ∂whiteNoiseLaw) =
      heatBridgeSpaceTimeKernel a b * brownianClosedBridgeLaw a b A := by
  have hm : Measurable (fun ω ↦ quenchedSpaceTimeKernel F ω a b) :=
    (measurable_quenchedSpaceTimeKernel F hF).comp
      (measurable_id.prodMk (measurable_const (a := (a,b))))
  have hP : Measurable (fun ω ↦ P ω A) := (Measure.measurable_coe hA).comp P.measurable
  have h := congrArg (fun μ : Measure C(Icc a.2 b.2, ℝ) ↦ μ A) hLaw
  change ((bridgeWeightedNoise F a b).bind P) A = _ at h
  rw [Measure.bind_apply hA P.measurable.aemeasurable, bridgeWeightedNoise,
    lintegral_withDensity_eq_lintegral_mul whiteNoiseLaw hm hP] at h
  exact h

/-- On any deterministic set of marked interior dates, the full-space bridge
restricted to strictly positive paths has the Dirichlet cylinder law after
restoring the endpoint partition-function factors. -/
theorem ae_quenchedBridge_restrictPositive_finiteLaw
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hD : Measurable (Function.uncurry D.kernel)) (hF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    (J : Finset (Ioo a.2 b.2)) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      killedSpaceTimeKernel D ω a b •
        inhomogeneousBridgeFiniteLaw (killedSpaceTimeKernel D ω) a b Subtype.val J =
      quenchedSpaceTimeKernel F ω a b •
        ((P ω).restrict (bridgeStrictlyPositive a b)).map
          (fun f (j : J) ↦ f (bridgeInteriorTime j.val)) := by
  classical
  let I := Ioo a.2 b.2
  let _ : Nonempty I := ⟨⟨(a.2+b.2)/2, by constructor <;> linarith⟩⟩
  let u := TopologicalSpace.denseSeq I
  have hu : DenseRange (bridgeInteriorTime ∘ u) := (denseRange_bridgeInteriorTime hab).comp
    (TopologicalSpace.denseRange_denseSeq I) (continuous_subtypeVal.subtype_mk _)
  let W (n : ℕ) := J ∪ (Finset.range n).image u
  have hJW (n : ℕ) : J ⊆ W n := Finset.subset_union_left
  have hW : Monotone W := by
    intro n m h i hi
    simp only [W, Finset.mem_union] at hi ⊢
    exact hi.imp id fun h' ↦ Finset.image_subset_image (Finset.range_mono h) h'
  let A (n : ℕ) : Set C(Icc a.2 b.2, ℝ) := ⋂ i : W n, {f | 0 ≤ f (bridgeInteriorTime i.val)}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  have hAnti : Antitone A := by
    intro n m h f hf
    simp only [A, mem_iInter, mem_ofPred_eq] at hf ⊢
    exact fun i ↦ hf ⟨i.val,hW h i.property⟩
  let B := bridgeAboveLevel a b 0
  let C := bridgeStrictlyPositive a b
  have hB : MeasurableSet B := measurableSet_bridgeAboveLevel a b 0
  have hC : MeasurableSet C := measurableSet_bridgeStrictlyPositive a b hab
  have hCB : C ⊆ B := fun _ hf t ↦ (hf t).le
  have hInter : B = ⋂ n, A n := by
    ext f
    simp only [B, A, bridgeAboveLevel, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h _ i ↦ h _, fun h t ↦ ?_⟩
    have hc : IsClosed {t : Icc a.2 b.2 | 0 ≤ f t} := isClosed_le continuous_const f.continuous
    have hr : range (bridgeInteriorTime ∘ u) ⊆ {t : Icc a.2 b.2 | 0 ≤ f t} := by
      rintro _ ⟨j,rfl⟩
      exact h (j+1) ⟨u j,Finset.mem_union_right _
        (Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_self j)))⟩
    exact (closure_minimal hr hc) (hu t)
  let r (f : C(Icc a.2 b.2, ℝ)) (i : J) := f (bridgeInteriorTime i.val)
  have hr : Measurable r := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  let g (S : Set C(Icc a.2 b.2, ℝ)) (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω a b * P ω S
  have hg (S : Set C(Icc a.2 b.2, ℝ)) (hS : MeasurableSet S) : Measurable (g S) :=
    ((measurable_quenchedSpaceTimeKernel F hF).comp
      (measurable_id.prodMk (measurable_const (a := (a,b))))).mul
      ((Measure.measurable_coe hS).comp P.measurable)
  have hMassC := weightedBridgeMass_apply F hF a b P hLaw C hC
  have hMassB := weightedBridgeMass_apply F hF a b P hLaw B hB
  have hMass : (∫⁻ ω, g C ω ∂whiteNoiseLaw) = ∫⁻ ω, g B ω ∂whiteNoiseLaw := by
    rw [hMassC, hMassB, show brownianClosedBridgeLaw a b C = brownianClosedBridgeLaw a b B from
      brownianClosedBridgeLaw_strictlyPositive_eq_nonnegative a b hab ha hb]
  have hCBae : g C =ᵐ[whiteNoiseLaw] g B :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω ↦ mul_le_mul' le_rfl (measure_mono hCB))
      (hMassC.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)))
      (hg B hB).aemeasurable hMass.ge
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_quenchedBridgeFiniteLaw_on_path F a b P hP (W n),
      ae_killedSpaceTimeKernel_composes D, ae_quenchedSpaceTimeKernel_composes F,
      ae_killedSpaceTimeKernel_le_full D F, hCBae,
      ae_killedSpaceTimeKernel_eq_quenchedBridgeStrictlyPositive D F hD hF a b ha hb hab P hLaw hP]
    with ω hGrid hK hFpos hKL hCBω hTotal
  let K := killedSpaceTimeKernel D ω
  let L := quenchedSpaceTimeKernel F ω
  have hmK : Measurable (Function.uncurry K) :=
    (measurable_killedSpaceTimeKernel D hD).comp (measurable_const.prodMk measurable_id)
  have hmL : Measurable (Function.uncurry L) :=
    (measurable_quenchedSpaceTimeKernel F hF).comp (measurable_const.prodMk measurable_id)
  have hK₀ : K a b ≠ 0 := hK.2 a b ha hb hab
  have hKTop : K a b ≠ ⊤ := killedSpaceTimeKernel_ne_top D ω a b
  have hL₀ : L a b ≠ 0 := hFpos.2 a b hab
  have hLTop : L a b ≠ ⊤ := quenchedSpaceTimeKernel_ne_top F ω a b
  have hZ (a b : SpaceTime) (hb : b.1 ≤ 0) : K a b = 0 := by simp [K, killedSpaceTimeKernel, hb.not_gt]
  let Q (J : Finset I) := inhomogeneousBridgeFiniteLaw K a b Subtype.val J
  let _ : IsProbabilityMeasure (Q J) :=
    isProbabilityMeasure_inhomogeneousBridgeFiniteLaw hK.1 hmK a b hK₀ hKTop
      Subtype.val (fun _ _ h ↦ h) Subtype.property J
  have hQ : IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) Q :=
    isProjectiveMeasureFamily_inhomogeneousBridgeFiniteLaw hK.1 hmK a b
      Subtype.val (fun _ _ h ↦ h) Subtype.property
  let μ := K a b • Q J
  let ν (S : Set C(Icc a.2 b.2, ℝ)) := L a b • ((P ω).restrict S).map r
  let _ : IsFiniteMeasure μ := ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hKTop)
    (measure_lt_top _ _)⟩
  have hTotal' : μ univ = ν C univ := by
    simp only [μ, ν, smul_apply, smul_eq_mul, measure_univ, mul_one, Measure.map_apply hr
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hTotal
  have hνCB : ν C ≤ ν B := by
    intro V
    exact mul_le_mul' le_rfl (Measure.map_mono
      (Measure.restrict_mono hCB (le_rfl : P ω ≤ P ω)) hr V)
  have hνC : IsFiniteMeasure (ν C) :=
    ⟨by rw [← hTotal']; exact measure_lt_top _ _⟩
  let _ := hνC
  have hνEq : ν C = ν B := by
    apply Measure.eq_of_le_of_measure_univ_eq hνCB
    simp only [ν, smul_apply, smul_eq_mul, Measure.map_apply hr MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hCBω
  change μ = ν C
  rw [hνEq]
  apply Measure.eq_of_le_of_measure_univ_eq _ (hTotal'.trans (congrArg (· univ) hνEq))
  apply Measure.le_intro
  intro V hV _
  let T (n : ℕ) := r ⁻¹' V ∩ A n
  have hTAs : Antitone T := fun _ _ h ↦ inter_subset_inter_right _ (hAnti h)
  have hTm (n : ℕ) : MeasurableSet (T n) := (hV.preimage hr).inter (hAm n)
  have hTe : r ⁻¹' V ∩ B = ⋂ n, T n := by
    rw [hInter]
    exact inter_iInter (r ⁻¹' V) A
  rw [show (ν B) V = L a b * P ω (r ⁻¹' V ∩ B) from by
    change (L a b • ((P ω).restrict B).map r) V = _
    rw [smul_apply, smul_eq_mul, Measure.map_apply hr hV, Measure.restrict_apply (hV.preimage hr)],
    hTe, hTAs.measure_iInter (fun n ↦ (hTm n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,
    ENNReal.mul_iInf_of_ne hL₀ hLTop]
  apply le_iInf
  intro n
  let s := Finset.restrict₂ (π := fun _ : I ↦ ℝ) (hJW n)
  have hs : Measurable s := Finset.measurable_restrict₂ (hJW n)
  let f (p : C(Icc a.2 b.2, ℝ)) (i : W n) := p (bridgeInteriorTime i.val)
  have hf : Measurable f := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  let U : Set (W n → ℝ) := s ⁻¹' V
  let Vpos : Set (W n → ℝ) := {z | ∀ i, 0 ≤ z i}
  have hVpos : MeasurableSet Vpos := by
    rw [show Vpos = ⋂ i, {z : W n → ℝ | 0 ≤ z i} by ext z; simp [Vpos]]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (measurable_pi_apply _)
  have hU : MeasurableSet U := hV.preimage hs
  have he : T n = f ⁻¹' (U ∩ Vpos) := by
    have hfs (p : C(Icc a.2 b.2, ℝ)) : s (f p) = r p := rfl
    ext p
    simp only [T,A,U,Vpos, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq, hfs]
    rfl
  have hQR : (Q (W n)).map s = Q J := (hQ _ _ (hJW n)).symm
  rw [he, ← Measure.map_apply hf (hU.inter hVpos), show (P ω).map f = _ from hGrid n,
    show μ V = K a b * Q J V by rfl, ← hQR, Measure.map_apply hs hV]
  exact markedFiniteLaw_domination hmK hmL hKL hZ a b Subtype.val (W n) hK₀ hKTop hL₀ hLTop U hU

private theorem map_inhomogeneousBridgeFiniteLaw_ordered
    {I : Type*} [LinearOrder I] (K : SpaceTime → SpaceTime → ℝ≥0∞) (a b : SpaceTime)
    (time : I → ℝ) (J : Finset I) {n : ℕ} (e : Fin n ≃o J) :
    (inhomogeneousBridgeFiniteLaw K a b time J).map (fun z i ↦ z (e i)) =
      inhomogeneousBridgeSkeletonLaw K a b (fun i ↦ time (e i).val) := by
  have hn : n = J.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e.toEquiv
  subst n
  let j : Fin J.card ≃o J := J.orderIsoOfFin rfl
  have he : e = j := by
    have h := (j.symm.strictMono.comp e.strictMono).eq_id
    exact DFunLike.ext _ _ fun i ↦ (j.apply_symm_apply (e i)).symm.trans (congrArg j (congrFun h i))
  subst e
  have hm : Measurable (fun z : J → ℝ ↦ fun i ↦ z (j i)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [inhomogeneousBridgeFiniteLaw, Measure.map_map hm (inhomogeneousBridgeCoordinates J).measurable]
  have hid : (fun z : J → ℝ ↦ fun i ↦ z (j i)) ∘ inhomogeneousBridgeCoordinates J = id := by
    funext z i
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) j.toEquiv z i
  rw [hid, Measure.map_id]

/-- The unnormalized finite density of the positive-path restriction is
the product of Dirichlet kernels along the marked times. -/
theorem ae_quenchedBridge_restrictPositive_skeletonLaw
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hD : Measurable (Function.uncurry D.kernel)) (hF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    {n : ℕ} (τ : Fin n → Ioo a.2 b.2) (hτ : StrictMono τ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    ∀ᵐ ω ∂whiteNoiseLaw, quenchedSpaceTimeKernel F ω a b *
        P ω (bridgeStrictlyPositive a b ∩ (fun f i ↦ f (bridgeInteriorTime (τ i))) ⁻¹' A) =
      ∫⁻ z in A, bridgeChain (killedSpaceTimeKernel D ω) n a b (fun i ↦ (z i,(τ i).val)) := by
  classical
  let I := Ioo a.2 b.2
  let J : Finset I := Finset.univ.image τ
  let j (i : Fin n) : J := ⟨τ i,Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩
  have hj : StrictMono j := hτ
  have hsurj : Function.Surjective j := by
    intro p
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp p.property
    exact ⟨i,Subtype.ext hi⟩
  let e : Fin n ≃o J := ⟨Equiv.ofBijective j ⟨hj.injective,hsurj⟩,hj.le_iff_le⟩
  let G (p : C(Icc a.2 b.2, ℝ)) (i : J) := p (bridgeInteriorTime i.val)
  let R (z : J → ℝ) (i : Fin n) := z (e i)
  have hG : Measurable G := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hR : Measurable R := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hEval : R ∘ G = fun f i ↦ f (bridgeInteriorTime (τ i)) := rfl
  filter_upwards [ae_quenchedBridge_restrictPositive_finiteLaw D F hD hF a b ha hb hab P hLaw hP J,
    ae_killedSpaceTimeKernel_composes D] with ω hω hK
  let K := killedSpaceTimeKernel D ω
  let L := quenchedSpaceTimeKernel F ω
  let C := bridgeStrictlyPositive a b
  change (K a b • inhomogeneousBridgeFiniteLaw K a b Subtype.val J) =
    L a b • ((P ω).restrict C).map G at hω
  have he := congrArg (Measure.map R) hω
  rw [Measure.map_smul _ hR.aemeasurable, Measure.map_smul _ hR.aemeasurable,
    Measure.map_map hR hG, hEval] at he
  have hFin := map_inhomogeneousBridgeFiniteLaw_ordered K a b Subtype.val J e
  change (inhomogeneousBridgeFiniteLaw K a b Subtype.val J).map R =
    inhomogeneousBridgeSkeletonLaw K a b (Subtype.val ∘ τ) at hFin
  rw [hFin] at he
  have h := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ A) he
  simp only [smul_apply, smul_eq_mul] at h
  have hf : Measurable (fun (p : C(Icc a.2 b.2, ℝ)) i ↦ p (bridgeInteriorTime (τ i))) :=
    Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hA.preimage hf), inter_comm] at h
  have hm : Measurable (Function.uncurry K) :=
    (measurable_killedSpaceTimeKernel D hD).comp (measurable_const.prodMk measurable_id)
  rw [inhomogeneousBridgeSkeletonLaw, withDensity_apply _ hA,
    ← lintegral_const_mul _ (measurable_inhomogeneousBridgeDensity_section hm a b (Subtype.val ∘ τ))] at h
  refine h.symm.trans (lintegral_congr fun z ↦ ?_)
  rw [inhomogeneousBridgeDensity, mul_comm,
    ENNReal.div_mul_cancel (hK.2 a b ha hb hab) (killedSpaceTimeKernel_ne_top D ω a b)]
  rfl

/-- Equation (4.14), with the two marked positions in `(0,c)`. -/
theorem ae_quenchedBridge_two_cut_restriction
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hD : Measurable (Function.uncurry D.kernel)) (hF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    (s t : Ioo a.2 b.2) (hst : s < t) (c : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw, quenchedSpaceTimeKernel F ω a b *
        P ω (bridgeStrictlyPositive a b ∩
          {f | f (bridgeInteriorTime s) < c ∧ f (bridgeInteriorTime t) < c}) =
      ∫⁻ z : Fin 2 → ℝ in {z | z 0 ∈ Ioo 0 c ∧ z 1 ∈ Ioo 0 c},
        killedSpaceTimeKernel D ω a (z 0,s.val) *
          killedSpaceTimeKernel D ω (z 0,s.val) (z 1,t.val) *
          killedSpaceTimeKernel D ω (z 1,t.val) b := by
  let τ : Fin 2 → Ioo a.2 b.2 := ![s,t]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hst
  let A : Set (Fin 2 → ℝ) := {z | z 0 < c ∧ z 1 < c}
  have hA : MeasurableSet A := (measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_lt (measurable_pi_apply 1) measurable_const)
  let B : Set (Fin 2 → ℝ) := {z | z 0 ∈ Ioo 0 c ∧ z 1 ∈ Ioo 0 c}
  have hB : MeasurableSet B := (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Ioo.preimage (measurable_pi_apply 1))
  filter_upwards [ae_quenchedBridge_restrictPositive_skeletonLaw D F hD hF a b ha hb hab P
    hLaw hP τ hτ A hA] with ω hω
  let K := killedSpaceTimeKernel D ω
  refine hω.trans ?_
  rw [← lintegral_indicator hA, ← lintegral_indicator hB]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ B
  · have hz' : z ∈ A := ⟨hz.1.2,hz.2.2⟩
    rw [indicator_of_mem hz, indicator_of_mem hz']
    simp [bridgeChain, τ, mul_assoc]
  · rw [indicator_of_notMem hz]
    by_cases hza : z ∈ A
    · rw [indicator_of_mem hza]
      have hBad : z 0 ≤ 0 ∨ z 1 ≤ 0 := by
        by_contra! h
        exact hz ⟨⟨h.1,hza.1⟩,⟨h.2,hza.2⟩⟩
      have hZero (a b : SpaceTime) (hb : b.1 ≤ 0) : K a b = 0 := by
        simp [K, killedSpaceTimeKernel, hb.not_gt]
      apply bridgeChain_eq_zero_of_nonpositive hZero
      rcases hBad with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rw [indicator_of_notMem hza]

end HalfSpaceKPZ
