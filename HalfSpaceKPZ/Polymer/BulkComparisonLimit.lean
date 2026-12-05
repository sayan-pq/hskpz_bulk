module

public import HalfSpaceKPZ.Polymer.BulkRescaledFields
public import HalfSpaceKPZ.Polymer.CompactOpenDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Reduction of the compact bulk comparison to the reference bridge -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The lower endpoint of the reference bridge in (5.6). -/
@[expose] noncomputable def bulkReferenceStart (T β B : ℝ) : SpaceTime :=
  (β*T^(2/3:ℝ)/2,-(B+1)*T)

/-- The upper endpoint of the reference bridge in (5.6). -/
@[expose] noncomputable def bulkReferenceEnd (T β B : ℝ) : SpaceTime :=
  (β*T^(2/3:ℝ)/2,(B+1)*T)

/-- The upper spatial barrier in (5.6). -/
@[expose] noncomputable def bulkReferenceBarrier (T β : ℝ) : ℝ := 3*β*T^(2/3:ℝ)/4

theorem bulkReference_time_lt {T B : ℝ} (β : ℝ) (hT : 0 < T) (hB : 1 < B) :
    (bulkReferenceStart T β B).2 < (bulkReferenceEnd T β B).2 :=
  mul_lt_mul_of_pos_right (by linarith) hT

theorem bulkReference_space_pos {T β : ℝ} (B : ℝ) (hT : 0 < T) (hβ : 0 < β) :
    0 < (bulkReferenceStart T β B).1 := half_pos (mul_pos hβ (rpow_pos_of_pos hT _))

/-- The two reference estimates consumed by the bulk comparison, stated on
one realization of the full-space quenched bridge at each row. -/
structure BulkReferenceLimits (T β α : ℕ → ℝ) (B : ℝ) (hT : ∀ N, 0 < T N)
    (hβ : ∀ N, 0 < β N) (hB : 1 < B)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (α N)) (Ici 0)) where
  pathKernel (N : ℕ) : Kernel (NoiseTests → ℝ)
    C(Icc (bulkReferenceStart (T N) (β N) B).2 (bulkReferenceEnd (T N) (β N) B).2,ℝ)
  markov (N : ℕ) : IsMarkovKernel (pathKernel N)
  weightedLaw (N : ℕ) :
    let a := bulkReferenceStart (T N) (β N) B
    let b := bulkReferenceEnd (T N) (β N) B
    (bridgeWeightedNoise F a b).bind (pathKernel N) =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b
  skeletonLaw (N : ℕ) {n : ℕ}
    (τ : Fin n → Ioo (bulkReferenceStart (T N) (β N) B).2 (bulkReferenceEnd (T N) (β N) B).2)
    (hτ : StrictMono τ) : ∀ᵐ ω ∂whiteNoiseLaw,
      (pathKernel N ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω (bulkReferenceStart (T N) (β N) B)
          (bulkReferenceEnd (T N) (β N) B) (Subtype.val ∘ τ)
  confinement : TendstoInMeasure whiteNoiseLaw
    (fun N ↦ bridgeStripProbability (pathKernel N) (bulkReferenceBarrier (T N) (β N))) atTop (fun _ ↦ 1)
  touchingRatio : TendstoInMeasure whiteNoiseLaw
    (fun N ω ↦
      let a := bulkReferenceStart (T N) (β N) B
      let b := bulkReferenceEnd (T N) (β N) B
      let ha := (bulkReference_space_pos B (hT N) (hβ N)).le
      let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha,ha,bulkReference_time_lt (β N) (hT N) hB⟩
      ((R N).kernel e ω-D.kernel e ω)/F.kernel (fullSHEEndpointOfHalfLine e) ω) atTop 0

private theorem log_comparison_small_at_one_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p γ : ℝ, |p-1| < δ → |γ| < δ → 0 < p ∧ log (1+γ/p)-log p < ε := by
  let f (z : ℝ × ℝ) := log (1+z.2/z.1)-log z.1
  have hf : ContinuousAt f ((1,0) : ℝ × ℝ) := by
    unfold f
    exact ((continuousAt_const.add (continuous_snd.continuousAt.div continuous_fst.continuousAt (by norm_num))).log
      (by norm_num)).sub (continuous_fst.continuousAt.log (by norm_num))
  have h₀ : f (1,0) < ε := by simpa [f]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hf.eventually_lt continuousAt_const h₀)
  refine ⟨min r (1/2),lt_min hr (by norm_num),?_⟩
  intro p γ hp hγ
  have hp₀ : 0 < p := by linarith [(abs_lt.mp (hp.trans_le (min_le_right r (1/2)))).1]
  have hmem : (p,γ) ∈ Metric.ball ((1,0):ℝ × ℝ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    exact ⟨hp.trans_le (min_le_left _ _),hγ.trans_le (min_le_left _ _)⟩
  exact ⟨hp₀,hr' hmem⟩

/-- The reference estimates imply uniform closeness on each compact of
rescaled directed endpoints, for the coupled Robin and full-space fields. -/
theorem tendsto_measure_bulkFieldError_of_reference (T β α : ℕ → ℝ)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (α N)) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ N, Measurable (Function.uncurry (R N).kernel))
    (X Y : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
      X N ω e = 2^(1/3:ℝ)/(T N)^(1/3:ℝ)*
        (log ((R N).kernel (bulkClippedEndpoints (hT₀ N) (β N) e) ω)+T N*(e.val.2.2-e.val.1.2)/24))
    (hY : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
      Y N ω e = 2^(1/3:ℝ)/(T N)^(1/3:ℝ)*
        (log (F.kernel (bulkRescaledEndpoints (hT₀ N) (β N) e) ω)+T N*(e.val.2.2-e.val.1.2)/24))
    (hRef : ∀ B (hB : 1 < B), Nonempty (BulkReferenceLimits T β α B hT₀ hβ₀ hB F D R))
    {K : Set (SHEEndpointDomain univ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ whiteNoiseLaw {ω | ∃ e ∈ K, ε ≤ |X N ω e-Y N ω e|}) atTop (𝓝 0) := by
  obtain ⟨B,hB,hChamber⟩ := eventually_bulkRescaledEndpoints_in_chamber hT₀ hβ hK
  obtain ⟨J⟩ := hRef B hB
  let a (N : ℕ) := bulkReferenceStart (T N) (β N) B
  let b (N : ℕ) := bulkReferenceEnd (T N) (β N) B
  let c (N : ℕ) := bulkReferenceBarrier (T N) (β N)
  let e₀ (N : ℕ) : SHEEndpointDomain (Ici (0:ℝ)) :=
    ⟨(a N,b N),(bulkReference_space_pos B (hT₀ N) (hβ₀ N)).le,
      (bulkReference_space_pos B (hT₀ N) (hβ₀ N)).le,bulkReference_time_lt (β N) (hT₀ N) hB⟩
  let p (N : ℕ) := bridgeStripProbability (J.pathKernel N) (c N)
  let γ (N : ℕ) (ω : NoiseTests → ℝ) :=
    ((R N).kernel (e₀ N) ω-D.kernel (e₀ N) ω)/F.kernel (fullSHEEndpointOfHalfLine (e₀ N)) ω
  have cmp (N : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, 0 < p N ω →
      bridgeLogDiscrepancy F (R N) (a N) (b N) (c N) ω ≤
        ENNReal.ofReal (log (1+γ N ω/p N ω)-log (p N ω)) := by
    have hc : 0 < c N := div_pos
      (mul_pos (mul_pos (by norm_num) (hβ₀ N)) (rpow_pos_of_pos (hT₀ N) _)) (by norm_num)
    have : IsMarkovKernel (J.pathKernel N) := J.markov N
    exact ae_quenchedBridge_logComparison (α N) D F (R N) mD mF (mR N) (a N) (b N)
      (bulkReference_space_pos B (hT₀ N) (hβ₀ N)) (bulkReference_space_pos B (hT₀ N) (hβ₀ N))
      (bulkReference_time_lt (β N) (hT₀ N) hB) (J.pathKernel N) (J.weightedLaw N) (J.skeletonLaw N) hc
  obtain ⟨δ,hδ,hδgood⟩ := log_comparison_small_at_one_zero hε
  have hp := (tendstoInMeasure_iff_norm.mp J.confinement) δ hδ
  have hγ := (tendstoInMeasure_iff_norm.mp J.touchingRatio) δ hδ
  have hsmall := hp.add hγ
  simp only [Pi.zero_apply,sub_zero,add_zero,Real.norm_eq_abs] at hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  have hroot : Tendsto (fun N ↦ (T N)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  filter_upwards [hChamber,hroot.eventually_ge_atTop (2^(1/3:ℝ))] with N hN hrootN
  let badP := {ω | δ ≤ |p N ω-1|}
  let badG := {ω | δ ≤ |γ N ω|}
  have hs : 2^(1/3:ℝ)/(T N)^(1/3:ℝ) ≤ 1 := (div_le_one (rpow_pos_of_pos (hT₀ N) _)).mpr hrootN
  have hs₀ : 0 ≤ 2^(1/3:ℝ)/(T N)^(1/3:ℝ) := div_nonneg (rpow_nonneg (by norm_num) _) (rpow_nonneg (hT₀ N).le _)
  refine (measure_mono_ae (t := badP ∪ badG) ?_).trans (measure_union_le _ _)
  filter_upwards [hX N,hY N,cmp N] with ω hxω hyω hcmp hω
  by_contra hn
  have hp' : |p N ω-1| < δ := lt_of_not_ge fun hh ↦ hn (Or.inl hh)
  have hγ' : |γ N ω| < δ := lt_of_not_ge fun hh ↦ hn (Or.inr hh)
  obtain ⟨hp₀,hlog⟩ := hδgood _ _ hp' hγ'
  obtain ⟨e,he,hle⟩ := hω
  obtain ⟨v,hv₁,hv₂⟩ := hN e he
  have hdiff : X N ω e-Y N ω e = 2^(1/3:ℝ)/(T N)^(1/3:ℝ)*
      (log ((R N).kernel v.val ω)-log (F.kernel (fullSHEEndpointOfHalfLine v.val) ω)) := by
    rw [hxω e,hyω e,← hv₁,← hv₂]
    ring
  rw [hdiff,abs_mul,abs_of_nonneg hs₀] at hle
  have hε' := hle.trans (mul_le_of_le_one_left (abs_nonneg _) hs)
  have hsup : ENNReal.ofReal |log ((R N).kernel v.val ω)-log (F.kernel (fullSHEEndpointOfHalfLine v.val) ω)| ≤
      bridgeLogDiscrepancy F (R N) (a N) (b N) (c N) ω := by
    let φ (w : bridgeComparisonDomain (a N) (b N) (c N)) : ℝ≥0∞ := ENNReal.ofReal
      |log ((R N).kernel w.val ω)-log (F.kernel (fullSHEEndpointOfHalfLine w.val) ω)|
    change φ v ≤ iSup φ
    exact le_iSup φ v
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlog))
    ((ENNReal.ofReal_le_ofReal hε').trans (hsup.trans (hcmp hp₀)))

/-- Compact-open bulk convergence in the scaling of Theorem 1.3 follows
from the reference bridge estimates and the untranslated full-space
sheet limit. -/
theorem exists_tendstoInDistribution_bulk_of_reference_limits
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Z : Ω' → C(SHEEndpointDomain univ,ℝ)) (T β μ : ℕ → ℝ)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (μ N/(T N)^(1/3:ℝ))) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ N, Measurable (Function.uncurry (R N).kernel))
    (Y₀ : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hY₀ : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
      Y₀ N ω e = 2^(1/3:ℝ)/(T N)^(1/3:ℝ)*
        (log (F.kernel (bulkRescaledEndpoints (hT₀ N) 0 e) ω)+T N*(e.val.2.2-e.val.1.2)/24))
    (hFull : TendstoInDistribution Y₀ atTop Z (fun _ ↦ whiteNoiseLaw) ν)
    (hRef : ∀ B (hB : 1 < B), Nonempty (BulkReferenceLimits T β
      (fun N ↦ μ N/(T N)^(1/3:ℝ)) B hT₀ hβ₀ hB F D R)) :
    ∃ X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ),
      (∀ N, Measurable (X N)) ∧
      (∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        X N ω e = 2^(1/3:ℝ)/(T N)^(1/3:ℝ)*
          (log ((R N).kernel (bulkClippedEndpoints (hT₀ N) (β N) e) ω)+T N*(e.val.2.2-e.val.1.2)/24)) ∧
      TendstoInDistribution X atTop Z (fun _ ↦ whiteNoiseLaw) ν := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  choose X mX hX using fun N ↦ exists_measurable_bulkRobinField (hT₀ N) (β N) (R N) (mR N)
  choose Y mY hY using fun N ↦ exists_measurable_bulkFullField (hT₀ N) (β N) F mF
  have hY' : TendstoInDistribution Y atTop Z (fun _ ↦ whiteNoiseLaw) ν := by
    refine ⟨fun N ↦ (mY N).aemeasurable,hFull.aemeasurable_limit,hFull.tendsto.congr' ?_⟩
    exact Eventually.of_forall fun N ↦ Subtype.ext
      (map_bulkFullField_eq_untranslated (hT₀ N) (β N) F (Y N) (Y₀ N) (mY N) (hY N) (hY₀ N)).symm
  refine ⟨X,mX,hX,tendstoInDistribution_of_compactOpen_close hY' mX mY ?_⟩
  intro K hK ε hε
  exact tendsto_measure_bulkFieldError_of_reference T β _ hT₀ hT hβ₀ hβ D F R mD mF mR X Y hX hY hRef hK hε

end HalfSpaceKPZ.Polymer
