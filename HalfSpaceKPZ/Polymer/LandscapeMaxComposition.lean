module

public import HalfSpaceKPZ.Polymer.LandscapeCompositionTruncation
public import HalfSpaceKPZ.Polymer.BulkRescaledFields
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Max composition of a given compact-open subsequential limit -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Transfer an upper bound on a varying open-threshold event to the limit.
The local product-filter limit gives open neighborhoods on which the threshold
holds for every sufficiently late map. -/
theorem measure_openThreshold_le_of_tendstoInDistribution {E Ω Ω' : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : Ω' → E} (h : TendstoInDistribution X atTop Y (fun _ => μ) ν)
    {g : E → ℝ} {G : ℕ → E → ℝ}
    (hG : ∀ x, Tendsto (fun p : ℕ × E => G p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)))
    {a : ℝ} {c : ℝ≥0∞} (hBound : ∀ᶠ n in atTop, μ {ω | a < G n (X n ω)} ≤ c) :
    ν {ω | a < g (Y ω)} ≤ c := by
  let U (n : ℕ) : Set E := interior {x | ∀ k ≥ n, a < G k x}
  have hmono : Monotone U := fun n m hnm => interior_mono (fun x hx k hk => hx k (hnm.trans hk))
  have hcover : {ω | a < g (Y ω)} ⊆ ⋃ n, Y ⁻¹' U n := by
    intro ω hω
    have hloc := (hG (Y ω)).eventually_const_lt (show a < g (Y ω) from hω)
    obtain ⟨A,hA,B,hB,hloc⟩ := eventually_prod_iff.mp hloc
    obtain ⟨n,hn⟩ := eventually_atTop.mp hA
    apply mem_iUnion.mpr
    refine ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hB] with y hy
    intro k hk
    exact hloc (hn k hk) hy
  have hmass (n : ℕ) : ν (Y ⁻¹' U n) ≤ c := by
    have hopen : IsOpen (U n) := isOpen_interior
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hopen
    change (ν.map Y) (U n) ≤ liminf (fun k => μ.map (X k) (U n)) atTop at hp
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hopen.measurableSet] at hp
    apply hp.trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop n,hBound] with k hk hb
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hopen.measurableSet]
    have hx : X k ⁻¹' U n ⊆ {ω | a < G k (X k ω)} := by
      intro ω hω
      have hy : X k ω ∈ interior {x | ∀ m ≥ n, a < G m x} := hω
      exact (interior_subset hy) k hk
    exact (measure_mono hx).trans hb
  apply (measure_mono hcover).trans
  have hm : Monotone (fun n => Y ⁻¹' U n) := fun _ _ hij => preimage_mono (hmono hij)
  rw [hm.measure_iUnion]
  exact iSup_le hmass

/-- The two terms of the max-composition integrand at a full-space cut. -/
@[expose] def landscapeCutSlice (L : C(SHEEndpointDomain univ,ℝ)) (u : SHECutDomain univ) (z : ℝ) : ℝ :=
  L ⟨(u.val.1.1,(z,u.val.2)),mem_univ _,mem_univ _,u.property.2.2.1⟩ +
    L ⟨((z,u.val.2),u.val.1.2),mem_univ _,mem_univ _,u.property.2.2.2⟩

private def cutSliceLeft (u : SHECutDomain univ) (z : ℝ) : SHEEndpointDomain univ :=
  ⟨(u.val.1.1,(z,u.val.2)),mem_univ _,mem_univ _,u.property.2.2.1⟩

private def cutSliceRight (u : SHECutDomain univ) (z : ℝ) : SHEEndpointDomain univ :=
  ⟨((z,u.val.2),u.val.1.2),mem_univ _,mem_univ _,u.property.2.2.2⟩

private theorem continuous_cutSliceLeft :
    Continuous (fun q : SHECutDomain univ × ℝ => cutSliceLeft q.1 q.2) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem continuous_cutSliceRight :
    Continuous (fun q : SHECutDomain univ × ℝ => cutSliceRight q.1 q.2) := by
  apply Continuous.subtype_mk
  fun_prop

theorem continuous_landscapeCutSlice (L : C(SHEEndpointDomain univ,ℝ)) :
    Continuous (fun q : SHECutDomain univ × ℝ => landscapeCutSlice L q.1 q.2) :=
  (L.continuous.comp continuous_cutSliceLeft).add (L.continuous.comp continuous_cutSliceRight)

theorem continuous_landscapeCutCompactMax (u : SHECutDomain univ) (a b : ℝ) :
    Continuous (fun L : C(SHEEndpointDomain univ,ℝ) => sSup (landscapeCutSlice L u '' Icc a b)) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  apply isCompact_Icc.continuous_sSup
  change Continuous (fun q : C(SHEEndpointDomain univ,ℝ) × ℝ =>
    q.1 (cutSliceLeft u q.2)+q.1 (cutSliceRight u q.2))
  apply (continuous_eval.comp (continuous_fst.prodMk ?_)).add (continuous_eval.comp (continuous_fst.prodMk ?_))
  · exact continuous_cutSliceLeft.comp (continuous_const.prodMk continuous_snd)
  · exact continuous_cutSliceRight.comp (continuous_const.prodMk continuous_snd)

private theorem tendsto_landscapeCutSoftError {β σ : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (hσ : Tendsto (fun n => Real.log (σ n)/β n) atTop (𝓝 0))
    (u : SHECutDomain univ) {a b : ℝ} (hab : a < b) (L : C(SHEEndpointDomain univ,ℝ)) :
    Tendsto (fun q : ℕ × C(SHEEndpointDomain univ,ℝ) =>
      |q.2 (SHECutDomain.endpoints u)-(compactLaplaceValue (β q.1) a b (landscapeCutSlice q.2 u)+
        Real.log (σ q.1)/β q.1)|) (atTop ×ˢ 𝓝 L)
      (𝓝 |L (SHECutDomain.endpoints u)-sSup (landscapeCutSlice L u '' Icc a b)|) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 L
  have hL : Tendsto (Prod.snd : ℕ × C(SHEEndpointDomain univ,ℝ) → _) l (𝓝 L) := tendsto_snd
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hL
  have hcu : Continuous (fun z : ℝ => (u,z)) := continuous_const.prodMk continuous_id
  have hcl : Continuous (cutSliceLeft u) := continuous_cutSliceLeft.comp hcu
  have hcr : Continuous (cutSliceRight u) := continuous_cutSliceRight.comp hcu
  have huL := (hU (cutSliceLeft u '' Icc a b) (isCompact_Icc.image hcl)).comp (cutSliceLeft u)
  have huR := (hU (cutSliceRight u '' Icc a b) (isCompact_Icc.image hcr)).comp (cutSliceRight u)
  have hU' : TendstoUniformlyOn (fun q : ℕ × C(SHEEndpointDomain univ,ℝ) => landscapeCutSlice q.2 u)
      (landscapeCutSlice L u) l (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huL (ε/2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp huR (ε/2) (half_pos hε)] with q hqL hqR
    intro z hz
    have h₁ := hqL z (mem_image_of_mem _ hz)
    have h₂ := hqR z (mem_image_of_mem _ hz)
    change dist (L (cutSliceLeft u z)+L (cutSliceRight u z))
      (q.2 (cutSliceLeft u z)+q.2 (cutSliceRight u z)) < ε
    rw [Real.dist_eq] at h₁ h₂ ⊢
    simp only [Function.comp_apply] at h₁ h₂
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith only [h₁,h₂])
  have hc (A : C(SHEEndpointDomain univ,ℝ)) : Continuous (landscapeCutSlice A u) :=
    (continuous_landscapeCutSlice A).comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) (hc L).continuousOn
  have hSup : sSup (landscapeCutSlice L u '' Icc a b) = landscapeCutSlice L u z :=
    (show IsGreatest (landscapeCutSlice L u '' Icc a b) (landscapeCutSlice L u z) from
      ⟨mem_image_of_mem _ hz,by rintro _ ⟨x,hx,rfl⟩; exact hmax hx⟩).csSup_eq
  have hsoft := tendsto_compactLaplaceValue hab (hβ.comp (tendsto_fst : Tendsto Prod.fst l atTop))
    (.of_forall fun q => (hc q.2).continuousOn) (hc L).continuousOn hU' hz hmax
  rw [hSup]
  simpa only [add_zero,Function.comp_apply] using
    (((continuous_eval_const (SHECutDomain.endpoints u)).continuousAt.tendsto.comp hL).sub
      (hsoft.add (hσ.comp (tendsto_fst : Tendsto Prod.fst l atTop)))).abs

/-- The compact maxima of a four-parameter subsequential limit converge in probability
to its value at the endpoint pair. This uses the exact large-window polymer bound. -/
theorem tendstoInMeasure_landscapeCutCompactMax_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (u : SHECutDomain univ) :
    let a := u.val.1.1
    let b := u.val.1.2
    let r := u.val.2
    let d := a.1+(b.1-a.1)/(b.2-a.2)*(r-a.2)
    let q := (b.2-a.2)^(2/3:ℝ)/2^(1/3:ℝ)
    TendstoInMeasure ν (fun n : ℕ => fun ω => sSup (landscapeCutSlice (L ω) u ''
      Icc (d-((n:ℝ)+1)*q) (d+((n:ℝ)+1)*q))) atTop (fun ω => L ω (SHECutDomain.endpoints u)) := by
  intro a b r d q
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let : MetricSpace C(SHEEndpointDomain univ,ℝ) := UniformSpace.metricSpace _
  let e := SHECutDomain.endpoints u
  have har : a.2 < r := u.property.2.2.1
  have hrb : r < b.2 := u.property.2.2.2
  have hq : 0 < q := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr (har.trans hrb)) _)
    (Real.rpow_pos_of_pos two_pos _)
  let ρ (n : ℕ) : ℝ := (n:ℝ)+1
  have hρ : Tendsto ρ atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let β (n : ℕ) := landscapeSHEInverseTemperature (T n)
  let σ (n : ℕ) := landscapeSHESpatialScale (T n)
  have hβ : Tendsto β atTop atTop := tendsto_landscapeSHEInverseTemperature.comp hScale
  have hσ : Tendsto (fun N => Real.log (σ N)/β N) atTop (𝓝 0) :=
    tendsto_landscapeSHE_logSpatialScale_div_inverseTemperature.comp hScale
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [tendsto_order]
  constructor
  · intro η hη
    exact (not_lt_of_ge bot_le hη).elim
  · intro η hη
    obtain ⟨η₀,hη₀,hηle⟩ := exists_between hη
    have htr := eventually_measure_landscapeSHE_compactComposition_error_lt
      Z mZ hLaw T hT hScale a b r har hrb (half_pos hε) hη₀
    filter_upwards [hρ.eventually htr] with k hk
    let lo := d-ρ k*q
    let hi := d+ρ k*q
    have hwidth : 0 < ρ k*q := mul_pos hk.1 hq
    have hab : lo < hi := by unfold lo hi; linarith only [hwidth]
    let g (F : C(SHEEndpointDomain univ,ℝ)) := |F e-sSup (landscapeCutSlice F u '' Icc lo hi)|
    let G (n : ℕ) (F : C(SHEEndpointDomain univ,ℝ)) :=
      |F e-(compactLaplaceValue (β n) lo hi (landscapeCutSlice F u)+Real.log (σ n)/β n)|
    have hB : ∀ᶠ n in atTop, whiteNoiseLaw {ω | ε/2 < G n (X n ω)} ≤ η₀ := by
      filter_upwards [hk.2] with n hn
      apply le_trans (measure_mono_ae ?_) hn.le
      filter_upwards [hX n] with ω hx hω
      have hcut : landscapeCutSlice (X n ω) u = fun z =>
          landscapeSHEHeight Z (hT n) ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω +
            landscapeSHEHeight Z (hT n) ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω := by
        funext z
        unfold landscapeCutSlice
        rw [hx,hx]
      change ε/2 < G n (X n ω) at hω
      unfold G at hω
      rw [hcut,hx] at hω
      exact hω
    have hp : ν {ω | ε/2 < g (L ω)} ≤ η₀ :=
      measure_openThreshold_le_of_tendstoInDistribution hL (tendsto_landscapeCutSoftError hβ hσ u hab) hB
    apply lt_of_le_of_lt (le_trans (measure_mono ?_) hp) hηle
    intro ω hω
    change ε ≤ dist (sSup (landscapeCutSlice (L ω) u '' Icc lo hi)) (L ω e) at hω
    change ε/2 < g (L ω)
    rw [dist_comm,Real.dist_eq] at hω
    exact (half_lt_self hε).trans_le hω

/-- At each deterministic cut a compact-open subsequential limit satisfies max composition,
with a finite supremum over the full intermediate spatial line. -/
theorem ae_landscapeMaxComposition_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (u : SHECutDomain univ) :
    ∀ᵐ ω ∂ν, BddAbove (range (landscapeCutSlice (L ω) u)) ∧
      L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)) := by
  let e := SHECutDomain.endpoints u
  let a := u.val.1.1
  let b := u.val.1.2
  let r := u.val.2
  let d := a.1+(b.1-a.1)/(b.2-a.2)*(r-a.2)
  let q := (b.2-a.2)^(2/3:ℝ)/2^(1/3:ℝ)
  have hq : 0 < q := div_pos
    (Real.rpow_pos_of_pos (sub_pos.mpr (u.property.2.2.1.trans u.property.2.2.2)) _)
    (Real.rpow_pos_of_pos two_pos _)
  let W (n : ℕ) := ((n:ℝ)+1)*q
  let J (n : ℕ) := Icc (d-W n) (d+W n)
  have hW : Tendsto W atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hq
  have hW₀ (n : ℕ) : 0 < W n := mul_pos (by positivity) hq
  have hd (n : ℕ) : d ∈ J n := ⟨by linarith [hW₀ n],by linarith [hW₀ n]⟩
  have h := tendstoInMeasure_landscapeCutCompactMax_of_tendstoInDistribution Z mZ hLaw T hT hScale X hX L hL u
  change TendstoInMeasure ν (fun n ω => sSup (landscapeCutSlice (L ω) u '' J n)) atTop
    (fun ω => L ω e) at h
  obtain ⟨ns,hns,hLim⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hLim] with ω hω
  let f := landscapeCutSlice (L ω) u
  have hc : Continuous f := (continuous_landscapeCutSlice (L ω)).comp (continuous_const.prodMk continuous_id)
  have hle (z : ℝ) : f z ≤ L ω e := by
    apply ge_of_tendsto hω
    filter_upwards [(hW.comp hns.tendsto_atTop).eventually_ge_atTop (|z-d|:ℝ)] with n hn
    change |z-d| ≤ W (ns n) at hn
    have hz : z ∈ J (ns n) := ⟨by linarith [(abs_le.mp hn).1],by linarith [(abs_le.mp hn).2]⟩
    exact le_csSup ((isCompact_Icc.image hc).bddAbove) (mem_image_of_mem _ hz)
  have hB : BddAbove (range f) := ⟨L ω e,by rintro _ ⟨z,rfl⟩; exact hle z⟩
  refine ⟨hB,le_antisymm ?_ (csSup_le (range_nonempty f) (by rintro _ ⟨z,rfl⟩; exact hle z))⟩
  apply le_of_tendsto hω
  exact Eventually.of_forall fun n => csSup_le ⟨f d,mem_image_of_mem _ (hd _)⟩
    (by rintro _ ⟨z,_,rfl⟩; exact le_csSup hB (mem_range_self z))

/-- A single full-probability event gives equality on a countable dense family of cuts
and the composition lower bound for every cut and every intermediate point. -/
theorem exists_dense_ae_landscapeMaxComposition_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν) :
    ∃ D : Set (SHECutDomain univ), D.Countable ∧ Dense D ∧ ∀ᵐ ω ∂ν,
      (∀ u ∈ D, L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u))) ∧
      (∀ (u : SHECutDomain univ) (z : ℝ), landscapeCutSlice (L ω) u z ≤ L ω (SHECutDomain.endpoints u)) := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (SHECutDomain univ)
  let _ : Countable D := hDc.to_subtype
  refine ⟨D,hDc,hDd,?_⟩
  have h : ∀ᵐ ω ∂ν, ∀ u : D, BddAbove (range (landscapeCutSlice (L ω) u.val)) ∧
      L ω (SHECutDomain.endpoints u.val) = sSup (range (landscapeCutSlice (L ω) u.val)) :=
    ae_all_iff.mpr fun u => ae_landscapeMaxComposition_of_tendstoInDistribution Z mZ hLaw T hT hScale X hX L hL u.val
  filter_upwards [h] with ω hω
  refine ⟨fun u hu => (hω ⟨u,hu⟩).2,?_⟩
  intro u z
  have hc : Continuous (fun u : SHECutDomain univ => L ω (SHECutDomain.endpoints u)) :=
    (L ω).continuous.comp (continuous_subtypeVal.fst.subtype_mk _)
  have hs : Continuous (fun u : SHECutDomain univ => landscapeCutSlice (L ω) u z) :=
    (continuous_landscapeCutSlice (L ω)).comp (continuous_id.prodMk continuous_const)
  refine closure_minimal ?_ (isClosed_le hs hc) (hDd u)
  intro v hv
  exact (le_csSup (hω ⟨v,hv⟩).1 (mem_range_self z)).trans_eq (hω ⟨v,hv⟩).2.symm

/-- A local uniform upper bound outside a compact spatial window upgrades composition
on dense cuts to every cut. -/
theorem landscapeMaxComposition_of_dense_of_localSpatialBound
    (L : C(SHEEndpointDomain univ,ℝ)) {D : Set (SHECutDomain univ)} (hD : Dense D)
    (hEq : ∀ u ∈ D, L (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice L u)))
    (hLe : ∀ (u : SHECutDomain univ) (z : ℝ), landscapeCutSlice L u z ≤ L (SHECutDomain.endpoints u))
    (hTail : ∀ u : SHECutDomain univ, ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ v in 𝓝 u,
      ∀ z ∉ K, landscapeCutSlice L v z ≤ L (SHECutDomain.endpoints v)-1) :
    ∀ u : SHECutDomain univ, L (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice L u)) := by
  intro u
  obtain ⟨K,hK,hU⟩ := hTail u
  let A : Set (SHECutDomain univ) := {v | ∀ z ∉ K,
    landscapeCutSlice L v z ≤ L (SHECutDomain.endpoints v)-1}
  have hA : A ∈ 𝓝 u := hU
  have hclose : u ∈ closure (D ∩ A) := mem_closure_iff_nhds.mpr fun V hV => by
    obtain ⟨v,hv,hvD⟩ := mem_closure_iff_nhds.mp (hD u) (V ∩ A) (inter_mem hV hA)
    exact ⟨v,hv.1,hvD,hv.2⟩
  let H (v : SHECutDomain univ) := L (SHECutDomain.endpoints v)
  let Cmax (v : SHECutDomain univ) := sSup (landscapeCutSlice L v '' K)
  have hH : Continuous H := L.continuous.comp (continuous_subtypeVal.fst.subtype_mk _)
  have hC : Continuous Cmax := hK.continuous_sSup (continuous_landscapeCutSlice L)
  have hbound (v : SHECutDomain univ) : BddAbove (range (landscapeCutSlice L v)) :=
    ⟨H v,by rintro _ ⟨z,rfl⟩; exact hLe v z⟩
  have hInverse {v : SHECutDomain univ} (hv : v ∈ D ∩ A) : H v ≤ Cmax v := by
    by_contra! hlt
    have hSup (z : ℝ) : landscapeCutSlice L v z ≤ max (Cmax v) (H v-1) := by
      by_cases hz : z ∈ K
      · have hc : Continuous (landscapeCutSlice L v) :=
          (continuous_landscapeCutSlice L).comp (continuous_const.prodMk continuous_id)
        exact (le_csSup (hK.image hc).bddAbove (mem_image_of_mem _ hz)).trans (le_max_left _ _)
      · exact (hv.2 z hz).trans (le_max_right _ _)
    have h := csSup_le (range_nonempty (landscapeCutSlice L v)) (by rintro _ ⟨z,rfl⟩; exact hSup z)
    rw [← hEq v hv.1] at h
    exact (not_le_of_gt (max_lt hlt (by linarith : H v-1 < H v))) h
  have hku : H u ≤ Cmax u := closure_minimal (fun _ hv => hInverse hv) (isClosed_le hH hC) hclose
  have hKn : K.Nonempty := by
    obtain ⟨v,hvA,hvD⟩ := mem_closure_iff_nhds.mp (hD u) A hA
    by_contra hn
    have h := csSup_le (range_nonempty (landscapeCutSlice L v))
      (show ∀ y ∈ range (landscapeCutSlice L v), y ≤ H v-1 from by
        rintro _ ⟨z,rfl⟩
        exact hvA z (by intro hz; exact hn ⟨z,hz⟩))
    rw [← hEq v hvD] at h
    linarith
  refine le_antisymm (hku.trans ?_) (csSup_le (range_nonempty _) ?_)
  · exact csSup_le (hKn.image _) (by rintro _ ⟨z,_,rfl⟩; exact le_csSup (hbound u) (mem_range_self z))
  · rintro _ ⟨z,rfl⟩
    exact hLe u z

end HalfSpaceKPZ.Polymer
