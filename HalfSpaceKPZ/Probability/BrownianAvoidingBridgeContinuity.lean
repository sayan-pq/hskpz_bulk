module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgePositivity

/-! # Continuity of a normalized hard Gibbs resampling kernel -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The closed counterpart of the strict ordered bridge event. -/
@[expose] def brownianBridgeWeakBandEvent {n l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) : Set (BrownianBridgeFamily n) :=
  {p | (∀ i j : Fin n, i < j → ∀ t ≤ T, p j t ≤ p i t) ∧
    (∀ i j, ∀ t ≤ T, lower j t ≤ p i t) ∧ (∀ i j, ∀ t ≤ T, p i t ≤ upper j t)}

theorem isClosed_jointBrownianBridgeWeakBandEvent {n l u : ℕ} (T : ℝ≥0) :
    IsClosed {p : BrownianBridgeBandParameters n l u × BrownianBridgeFamily n |
      p.2 ∈ brownianBridgeWeakBandEvent T p.1.2.2.1 p.1.2.2.2} := by
  let P := BrownianBridgeBandParameters n l u × BrownianBridgeFamily n
  let A (i j : Fin n) (t : ℝ≥0) : Set P := {p | p.2 j t ≤ p.2 i t}
  let B (i : Fin n) (j : Fin l) (t : ℝ≥0) : Set P := {p | p.1.2.2.1 j t ≤ p.2 i t}
  let C (i : Fin n) (j : Fin u) (t : ℝ≥0) : Set P := {p | p.2 i t ≤ p.1.2.2.2 j t}
  have hEq : {p : P | p.2 ∈ brownianBridgeWeakBandEvent T p.1.2.2.1 p.1.2.2.2} =
      (⋂ i, ⋂ j, ⋂ _ : i<j, ⋂ t : Iic T, A i j t) ∩
        ((⋂ i, ⋂ j, ⋂ t : Iic T,B i j t) ∩ (⋂ i, ⋂ j, ⋂ t : Iic T,C i j t)) := by
    ext p
    simp only [brownianBridgeWeakBandEvent,mem_ofPred_eq,mem_inter_iff,mem_iInter,Subtype.forall,A,B,C,mem_Iic]
  rw [hEq]
  have c (i : Fin n) (t : ℝ≥0) : Continuous (fun p : P ↦ p.2 i t) :=
    (continuous_eval_const t).comp ((continuous_apply i).comp continuous_snd)
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun t : Iic T ↦ isClosed_le (c j t.val) (c i t.val)).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun t : Iic T ↦ isClosed_le ?_ (c i t.val)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun t : Iic T ↦ isClosed_le (c i t.val) ?_))
  · exact (continuous_eval_const t.val).comp ((continuous_apply j).comp continuous_fst.snd.snd.fst)
  · exact (continuous_eval_const t.val).comp ((continuous_apply j).comp continuous_fst.snd.snd.snd)

theorem measurableSet_brownianBridgeWeakBandEvent {n l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) :
    MeasurableSet (brownianBridgeWeakBandEvent T lower upper : Set (BrownianBridgeFamily n)) := by
  let p : BrownianBridgeBandParameters n l u := (fun _ ↦ 0,fun _ ↦ 0,lower,upper)
  exact (isClosed_jointBrownianBridgeWeakBandEvent T).measurableSet.preimage
    (measurable_prodMk_left (x := p))

/-- At positive acceptance and no boundary-only samples, the normalized
hard Gibbs kernel depends weakly continuously on endpoints and walls. -/
theorem continuousAt_brownianAvoidingBridgeFamilyKernel_of_no_boundary {n l u : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p₀ : BrownianBridgeBandParameters n l u)
    (hAccept : 0 < brownianBridgeFamilyReferenceKernel σ hT p₀
      (brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2))
    (hReg : ∀ᵐ x ∂brownianBridgeFamilyReferenceKernel σ hT p₀,
      x ∈ brownianBridgeWeakBandEvent T p₀.2.2.1 p₀.2.2.2 →
        x ∈ brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2) :
    ContinuousAt (fun p ↦ (brownianAvoidingBridgeFamilyKernel σ hT p).toProbabilityMeasure) p₀ := by
  let P := BrownianBridgeBandParameters n l u
  let μ := Measure.pi (fun _ : Fin n ↦ brownianPathLaw)
  let B := continuousBridgeFamilyReferenceMap (n := n) (l := l) (u := u) σ hT
  have cB : Continuous B := continuous_continuousBridgeFamilyReferenceMap σ hT
  have cP (x : BrownianBridgeFamily n) : Continuous (fun p : P ↦ (p,B (p,x))) :=
    continuous_id.prodMk (cB.comp (continuous_id.prodMk continuous_const))
  let W (p : P) : Set (BrownianBridgeFamily n) := (fun x ↦ B (p,x)) ⁻¹'
    brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  have cX (p : P) : Continuous (fun x : BrownianBridgeFamily n ↦ B (p,x)) :=
    cB.comp (continuous_const.prodMk continuous_id)
  have mW (p : P) : MeasurableSet (W p) :=
    (measurableSet_brownianBridgeBandEvent T _ _).preimage (cX p).measurable
  have hRef (p : P) : brownianBridgeFamilyReferenceKernel σ hT p = μ.map (fun x ↦ B (p,x)) :=
    brownianBridgeFamilyReferenceKernel_apply σ hT p
  have hAccept₀ : 0 < μ (W p₀) := by
    rw [hRef p₀, Measure.map_apply (cX p₀).measurable (measurableSet_brownianBridgeBandEvent T _ _)] at hAccept
    exact hAccept
  have hStable : ∀ᵐ x ∂μ, ∀ᶠ p in 𝓝 p₀, x ∈ W p ↔ x ∈ W p₀ := by
    rw [hRef p₀] at hReg
    filter_upwards [ae_of_ae_map (cX p₀).measurable.aemeasurable hReg] with x hx
    by_cases hA : x ∈ W p₀
    · have hO := (isOpen_jointBrownianBridgeBandEvent T).preimage (cP x)
      have h : ∀ᶠ p in 𝓝 p₀, x ∈ W p := hO.mem_nhds hA
      exact h.mono (fun p hp ↦ iff_of_true hp hA)
    · have hO := (isClosed_jointBrownianBridgeWeakBandEvent (n := n) (l := l) (u := u) T).isOpen_compl.preimage (cP x)
      have hn : B (p₀,x) ∉ brownianBridgeWeakBandEvent T p₀.2.2.1 p₀.2.2.2 := fun hh ↦ hA (hx hh)
      have h : ∀ᶠ p in 𝓝 p₀, B (p,x) ∉ brownianBridgeWeakBandEvent T p.2.2.1 p.2.2.2 := hO.mem_nhds hn
      exact h.mono fun p hp ↦ iff_of_false (fun ha ↦ hp (by
        obtain ⟨h₁,h₂,h₃⟩ := ha
        exact ⟨fun i j hij t ht ↦ (h₁ i j hij t ht).le,fun i j t ht ↦ (h₂ i j t ht).le,
          fun i j t ht ↦ (h₃ i j t ht).le⟩)) hA
  let I (G : BoundedContinuousFunction (BrownianBridgeFamily n) ℝ) (p : P) : ℝ :=
    ∫ x, (W p).indicator (fun x ↦ G (B (p,x))) x ∂μ
  have hI (G : BoundedContinuousFunction (BrownianBridgeFamily n) ℝ) : ContinuousAt (I G) p₀ := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖G‖)
    · exact Eventually.of_forall fun p ↦ (G.continuous.measurable.comp (cX p).measurable |>.indicator (mW p)).aestronglyMeasurable
    · exact Eventually.of_forall fun p ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ W p
        · rw [indicator_of_mem hx]
          exact G.norm_coe_le_norm _
        · rw [indicator_of_notMem hx,norm_zero]
          exact norm_nonneg _
    · exact integrable_const _
    · filter_upwards [hStable] with x hx
      have h : Tendsto (fun p ↦ G (B (p,x))) (𝓝 p₀) (𝓝 (G (B (p₀,x)))) :=
        (G.continuous.comp (cB.comp (continuous_id.prodMk continuous_const))).continuousAt
      by_cases hA : x ∈ W p₀
      · rw [indicator_of_mem hA]
        exact h.congr' (hx.mono fun p hp ↦ (indicator_of_mem (hp.mpr hA) _).symm)
      · rw [indicator_of_notMem hA]
        exact tendsto_const_nhds.congr' (hx.mono fun p hp ↦ (indicator_of_notMem (fun ha ↦ hA (hp.mp ha)) _).symm)
  have hD (p : P) : I 1 p = μ.real (W p) := integral_indicator_one (mW p)
  have hPos : 0 < I 1 p₀ := by
    rw [hD,Measure.real]
    exact ENNReal.toReal_pos hAccept₀.ne' (measure_ne_top _ _)
  have hEventually : ∀ᶠ p in 𝓝 p₀, 0 < I 1 p := (hI 1).eventually_const_lt hPos
  rw [ContinuousAt,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro G
  have hFormula (p : P) (hp : 0 < I 1 p) :
      (∫ y, G y ∂brownianAvoidingBridgeFamilyKernel σ hT p) = I G p / I 1 p := by
    let V : Set (BrownianBridgeFamily n) := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
    have mV : MeasurableSet V := measurableSet_brownianBridgeBandEvent T _ _
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    have hν : ν V = μ (W p) := by
      dsimp only [ν]
      rw [hRef,Measure.map_apply (cX p).measurable mV]
    have hNZ : ν V ≠ 0 := by
      rw [hD,Measure.real,← hν] at hp
      exact fun h ↦ by simp [h] at hp
    change (∫ y, G y ∂brownianAvoidingBridgeFamilyLaw σ hT p) = _
    unfold brownianAvoidingBridgeFamilyLaw
    change (∫ y, G y ∂(if ν V=0 then ν else (ν V)⁻¹ • ν.restrict V)) = _
    rw [ite_eq_right hNZ,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,hν,hD,div_eq_inv_mul]
    congr 1
    rw [← integral_indicator mV]
    change (∫ y, V.indicator G y ∂ν) = _
    dsimp only [ν]
    rw [hRef,integral_map (cX p).measurable.aemeasurable
      (G.continuous.measurable.indicator mV).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      change V.indicator G (B (p,x)) = (W p).indicator (fun x ↦ G (B (p,x))) x
      by_cases hx : x ∈ W p
      · rw [indicator_of_mem hx,indicator_of_mem (show B (p,x) ∈ V from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show B (p,x) ∉ V from hx)])
  have hLim := (hI G).div (hI 1) hPos.ne'
  change Tendsto (fun p ↦ ∫ y, G y ∂brownianAvoidingBridgeFamilyKernel σ hT p) (𝓝 p₀)
    (𝓝 (∫ y, G y ∂brownianAvoidingBridgeFamilyKernel σ hT p₀))
  rw [hFormula p₀ hPos]
  refine hLim.congr' ?_
  exact hEventually.mono fun p hp ↦ (hFormula p hp).symm

end HalfSpaceKPZ
