module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterMarginals
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
public import HalfSpaceKPZ.Polymer.KPZHardAiryIdentification
public import HalfSpaceKPZ.Probability.ConvolutionNoInvariantShift
import HalfSpaceKPZ.Polymer.AiryEntranceDirectionalGrowth

/-! # The application of the Aggarwal–Huang characterization to scaled KPZ -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The parabolic probability envelope of Aggarwal–Huang, Assumption 2.8,
in the variance-two chart with parabola `-x²`. -/
@[expose] def HasAHParabolicTopBound (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 < C ∧ ∀ x : ℝ,
    μ {f | ε*x^2+C < |f 0 x+x^2|} ≤ ENNReal.ofReal ε

/-- An affine shift common to all ranks, with slope and intercept as
the two coordinates of the shift parameter. -/
@[expose] def rankedAiryAffineShift (p : (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  p.1 i+⟨fun x ↦ p.2.1*x+p.2.2,by fun_prop⟩

theorem measurable_rankedAiryAffineShift : Measurable rankedAiryAffineShift := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun p : (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ) ↦ p.1 i x+(p.2.1*x+p.2.2))
  fun_prop

/-- Theorem 2.9 of Aggarwal–Huang in the variance-two chart. This
proposition states the characterization and carries no proof assumption
about the top curve's finite-dimensional distributions. -/
@[expose] def AggarwalHuangParabolicCharacterization : Prop :=
  ∀ μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)),
    (∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) →
    HasVarianceTwoConsecutiveBlockGibbs μ.toMeasure →
    HasAHParabolicTopBound μ.toMeasure →
    ∃ ρ : ProbabilityMeasure (ℝ × ℝ), μ.toMeasure =
      (parabolicAiryRankedPathLaw.prod ρ.toMeasure).map rankedAiryAffineShift

/-- Uniform tightness of the top curve after adding back the parabola. -/
@[expose] def HasTightParabolicTop (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ,
    μ.real {f | M < |f 0 t+t^2|} ≤ ε

/-- The tight centered top specialization of Aggarwal–Huang, Corollary 2.11,
in the same variance-two chart as the KPZ limits. -/
@[expose] def AggarwalHuangTightTopCharacterization : Prop :=
  ∀ μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)),
    (∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) →
    HasVarianceTwoNearestBlockGibbs μ.toMeasure →
    HasTightParabolicTop μ.toMeasure →
    ∃ ρ : ProbabilityMeasure ℝ, μ.toMeasure = (parabolicAiryRankedPathLaw.prod ρ.toMeasure).map
      (fun p ↦ rankedAiryAffineShift (p.1,(0,p.2)))

private theorem exists_uniform_restored_top_measure_tail
    (μ : Measure (ℕ → C(ℝ,ℝ))) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ x : ℝ, μ.map (fun f ↦ f 0 x+x^2) = ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 < C ∧ ∀ x : ℝ,
      μ {f | C < |f 0 x+x^2|} ≤ ENNReal.ofReal ε := by
  let U (n : ℕ) : Set ℝ := {t | (n:ℝ)+2 < |t|}
  have mU (n : ℕ) : MeasurableSet (U n) := measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (fun t : ℝ ↦ |t|))
  have hAnti : Antitone U := by
    intro n m hnm x hx
    change (m:ℝ)+2 < |x| at hx
    change (n:ℝ)+2 < |x|
    exact (add_le_add_left (Nat.cast_le.mpr hnm) 2).trans_lt hx
  have hEmpty : (⋂ n, U n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    exact (not_lt_of_ge (hn.trans (le_add_of_nonneg_right (by norm_num)))) (mem_iInter.mp hx n)
  have hLim := tendsto_measure_iInter_atTop (μ := ν) (fun n ↦ (mU n).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at hLim
  obtain ⟨n,hn⟩ := (hLim.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨(n:ℝ)+2,by linarith only [Nat.cast_nonneg (α := ℝ) n],fun x ↦ ?_⟩
  let E (f : ℕ → C(ℝ,ℝ)) := f 0 x+x^2
  have mE : Measurable E := ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply (0 : ℕ))).add_const (x^2)
  change μ (E ⁻¹' U n) ≤ ENNReal.ofReal ε
  rw [← Measure.map_apply mE (mU n),h x]
  exact hn.le

/-- Common parabolically restored one-point marginals imply the
parabolic-growth hypothesis in the strong characterization. -/
theorem hasAHParabolicTopBound_of_restored_marginals
    (μ : Measure (ℕ → C(ℝ,ℝ))) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ x : ℝ, μ.map (fun f ↦ f 0 x+x^2) = ν) : HasAHParabolicTopBound μ := by
  intro ε hε
  obtain ⟨C,hC,hTail⟩ := exists_uniform_restored_top_measure_tail μ ν h hε
  refine ⟨C,hC,fun x ↦ (measure_mono ?_).trans (hTail x)⟩
  intro f hf
  change ε*x^2+C < |f 0 x+x^2| at hf
  exact (le_add_of_nonneg_left (mul_nonneg hε.le (sq_nonneg x))).trans_lt hf

/-- Common one-point marginals also give the uniform tightness used in the
zero-slope characterization. -/
theorem hasTightParabolicTop_of_restored_marginals
    (μ : Measure (ℕ → C(ℝ,ℝ))) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ x : ℝ, μ.map (fun f ↦ f 0 x+x^2) = ν) : HasTightParabolicTop μ := by
  intro ε hε
  obtain ⟨C,_,hC⟩ := exists_uniform_restored_top_measure_tail μ ν h hε
  exact ⟨C,fun x ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC x)).trans_eq
    (ENNReal.toReal_ofReal hε.le)⟩

private theorem map_parabolicAiryRankedPathLaw_restored_top (x : ℝ) :
    parabolicAiryRankedPathLaw.map (fun f ↦ f 0 x+x^2) = gueTracyWidomMeasure := by
  rw [map_parabolicAiryRankedPathLaw_add_square_eq_at_zero]
  let A (f : ℕ → C(ℝ,ℝ)) := f 0
  let E (g : C(ℝ,ℝ)) := g 0
  change parabolicAiryRankedPathLaw.map (E ∘ A) = _
  have mA : Measurable A := measurable_pi_apply (0 : ℕ)
  have mE : Measurable E := ContinuousMap.measurable_eval 0
  rw [← Measure.map_map mE mA]
  have hTop := congrArg ProbabilityMeasure.toMeasure map_parabolicAiryRankedProbabilityLaw_top
  rw [ProbabilityMeasure.toMeasure_map] at hTop
  change parabolicAiryRankedPathLaw.map A = (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)) at hTop
  rw [hTop]
  exact parabolicAiryTopLinePathLaw_map_eval_zero map_parabolicAiryTopLinePathProbability_coe

private theorem ae_rankedAiryAffineShift_parameter_zero
    (ρ : ProbabilityMeasure (ℝ × ℝ)) (μ : Measure (ℕ → C(ℝ,ℝ)))
    (hμ : μ = (parabolicAiryRankedPathLaw.prod ρ.toMeasure).map rankedAiryAffineShift)
    (hTop : ∀ x : ℝ, μ.map (fun f ↦ f 0 x+x^2) = gueTracyWidomMeasure) :
    ∀ᵐ p ∂ρ.toMeasure, p = 0 := by
  let M (x : ℝ) (p : ℝ × ℝ) := p.1*x+p.2
  have hM (x : ℝ) : ∀ᵐ p ∂ρ.toMeasure, M x p = 0 := by
    let E (f : ℕ → C(ℝ,ℝ)) := f 0 x+x^2
    let A (p : ℝ × ℝ) := p.1+p.2
    have mE : Measurable E := ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply (0 : ℕ))).add_const (x^2)
    have mM : Measurable (M x) := by dsimp [M]; fun_prop
    have mA : Measurable A := measurable_fst.add measurable_snd
    have hE : E ∘ rankedAiryAffineShift = A ∘ Prod.map E (M x) := by
      funext p
      change p.1 0 x+(p.2.1*x+p.2.2)+x^2 = p.1 0 x+x^2+(p.2.1*x+p.2.2)
      ring
    have h := hTop x
    change μ.map E = _ at h
    rw [hμ,Measure.map_map mE measurable_rankedAiryAffineShift,hE,
      ← Measure.map_map mA (mE.prodMap mM),← Measure.map_prod_map _ _ mE mM,
      map_parabolicAiryRankedPathLaw_restored_top x] at h
    have : IsProbabilityMeasure (ρ.toMeasure.map (M x)) :=
      (Measure.isProbabilityMeasure_map_iff mM.aemeasurable).mpr inferInstance
    have hFix : gueTracyWidomMeasure ∗ (ρ.toMeasure.map (M x)) = gueTracyWidomMeasure := h
    have hDirac := eq_dirac_zero_of_convolution_fix _ _ hFix
    apply (ae_map_iff (p := fun z : ℝ ↦ z = 0) mM.aemeasurable (measurableSet_singleton 0)).mp
    rw [hDirac]
    exact ae_eq_dirac id
  filter_upwards [hM 0,hM 1] with p h0 h1
  have he : p.2 = 0 := by simpa [M] using h0
  have hl : p.1 = 0 := by simpa [M,he] using h1
  exact Prod.ext hl he

/-- The exact one-point laws remove both affine parameters of the
characterization. The origin removes the height shift and the point at
one removes the slope. -/
theorem eq_parabolicAiryRankedPathLaw_of_affineShift_of_restored_top
    (ρ : ProbabilityMeasure (ℝ × ℝ)) (μ : Measure (ℕ → C(ℝ,ℝ)))
    (hμ : μ = (parabolicAiryRankedPathLaw.prod ρ.toMeasure).map rankedAiryAffineShift)
    (hTop : ∀ x : ℝ, μ.map (fun f ↦ f 0 x+x^2) = gueTracyWidomMeasure) :
    μ = parabolicAiryRankedPathLaw := by
  have hShift : rankedAiryAffineShift =ᵐ[parabolicAiryRankedPathLaw.prod ρ.toMeasure] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_rankedAiryAffineShift_parameter_zero ρ μ hμ hTop)] with p hp
    ext i x
    change p.1 i x+(p.2.1*x+p.2.2) = p.1 i x
    simp [hp]
  rw [hμ,Measure.map_congr hShift,Measure.map_fst_prod,measure_univ,one_smul]

/-- Every weak limit satisfies the parabolic top bound and has the
exact restored GUE Tracy–Widom top marginal at each deterministic point. -/
theorem oyLargeDurationRankedProbabilityLaw_cluster_parabolicTop
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    HasAHParabolicTopBound μ.toMeasure ∧
      ∀ x : ℝ, μ.toMeasure.map (fun f ↦ f 0 x+x^2) = gueTracyWidomMeasure := by
  have hTop (x : ℝ) : μ.toMeasure.map (fun f ↦ f 0 x+x^2) = gueTracyWidomMeasure := by
    let E (f : ℕ → C(ℝ,ℝ)) := f 0 x
    let R (z : ℝ) := z+x^2
    have mE : Measurable E := (ContinuousMap.measurable_eval x).comp (measurable_pi_apply 0)
    have mR : Measurable R := measurable_id.add_const _
    have hE := map_oyLargeDurationRankedProbabilityLaw_cluster_top_onePoint Z mZ
      τ hτ hScale G hμ x
    change μ.toMeasure.map (R ∘ E) = _
    have mSub : Measurable (fun z : ℝ ↦ z-x^2) := measurable_id.sub_const _
    rw [← Measure.map_map mR mE,hE,Measure.map_map mR mSub]
    have he : R ∘ (fun z : ℝ ↦ z-x^2) = id := funext fun _ ↦ sub_add_cancel _ _
    rw [he,Measure.map_id]
  exact ⟨hasAHParabolicTopBound_of_restored_marginals _ _ hTop,hTop⟩

private theorem tendsto_oyLargeDurationRankedProbabilityLaw_of_identification
    (hIdentify : ∀ μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)),
      (∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) →
      HasVarianceTwoConsecutiveBlockGibbs μ.toMeasure →
      (∀ x : ℝ, μ.toMeasure.map (fun f ↦ f 0 x+x^2) = gueTracyWidomMeasure) →
      μ.toMeasure = parabolicAiryRankedPathLaw)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 parabolicAiryRankedProbabilityLaw) := by
  let P (n : ℕ) := oyLargeDurationRankedProbabilityLaw (G n)
  have hCompact : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range P)
    rw [← Set.range_comp]
    exact isTightMeasureSet_oyLargeDurationRankedProbabilityLaws τ hτ hScale G
  apply hCompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))
  intro μ _ hμ
  obtain ⟨u,hu,hU⟩ := hμ.tendsto_subseq
  have hτ' := hScale.comp hu.tendsto_atTop
  obtain ⟨hOrder,hG⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs Z mZ
    (τ ∘ u) (fun n ↦ hτ (u n)) hτ' (fun n ↦ G (u n)) hU
  obtain ⟨_,hTop⟩ := oyLargeDurationRankedProbabilityLaw_cluster_parabolicTop Z mZ
    (τ ∘ u) (fun n ↦ hτ (u n)) hτ' (fun n ↦ G (u n)) hU
  have hHard := hasVarianceTwoConsecutiveBlockGibbs_of_top hOrder
    (hasVarianceTwoTopBlockGibbs_of_kpzHardGibbs hG)
  exact ProbabilityMeasure.toMeasure_injective (hIdentify μ hOrder hHard hTop)

/-- Corollary 25.1 follows from the strong characterization, the
checked KPZ compact-open tightness and Gibbs limit, and the one-point law. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_of_aggarwalHuang
    (hAH : AggarwalHuangParabolicCharacterization)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 parabolicAiryRankedProbabilityLaw) := by
  refine tendsto_oyLargeDurationRankedProbabilityLaw_of_identification ?_ Z mZ τ hτ hScale G
  intro μ hOrder hGibbs hTop
  obtain ⟨ρ,hρ⟩ := hAH μ hOrder hGibbs (hasAHParabolicTopBound_of_restored_marginals _ _ hTop)
  exact eq_parabolicAiryRankedPathLaw_of_affineShift_of_restored_top ρ _ hρ hTop

/-- The Aggarwal–Huang characterization supplies the Wu convergence input. -/
theorem wuKPZLineEnsembleConvergence_of_aggarwalHuang
    (hAH : AggarwalHuangParabolicCharacterization) : WuKPZLineEnsembleConvergence := by
  obtain ⟨Z,mZ,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  exact tendsto_oyLargeDurationRankedProbabilityLaw_of_aggarwalHuang hAH Z mZ

/-- The tight centered top characterization suffices for the ranked KPZ limit. -/
theorem wuKPZLineEnsembleConvergence_of_aggarwalHuang_tightTop
    (hAH : AggarwalHuangTightTopCharacterization) : WuKPZLineEnsembleConvergence := by
  obtain ⟨Z,mZ,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  refine tendsto_oyLargeDurationRankedProbabilityLaw_of_identification ?_ Z mZ
  intro μ hOrder hGibbs hTop
  obtain ⟨ρ,hρ⟩ := hAH μ hOrder (hasVarianceTwoNearestBlockGibbs_of_consecutive hOrder hGibbs)
    (hasTightParabolicTop_of_restored_marginals _ _ hTop)
  have mShift : Measurable (fun b : ℝ ↦ ((0:ℝ),b)) := measurable_const.prodMk measurable_id
  let ρ' := ρ.map (fun b : ℝ ↦ ((0:ℝ),b))
  have hProd : parabolicAiryRankedPathLaw.prod ρ'.toMeasure =
      (parabolicAiryRankedPathLaw.prod ρ.toMeasure).map (Prod.map id (fun b : ℝ ↦ ((0:ℝ),b))) := by
    rw [ProbabilityMeasure.toMeasure_map,← Measure.map_prod_map _ _ measurable_id mShift,Measure.map_id]
  apply eq_parabolicAiryRankedPathLaw_of_affineShift_of_restored_top ρ' _ ?_ hTop
  rwa [hProd,Measure.map_map measurable_rankedAiryAffineShift (measurable_id.prodMap mShift)]

/-- The narrow-wedge KPZ top path converges to the canonical parabolic
Airy top path under the Aggarwal–Huang characterization. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_top_of_aggarwalHuang
    (hAH : AggarwalHuangParabolicCharacterization)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n)) :
    Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0))
      atTop (𝓝 parabolicAiryTopLinePathProbability) := by
  rw [← map_parabolicAiryRankedProbabilityLaw_top]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (wuKPZLineEnsembleConvergence_of_aggarwalHuang hAH τ hτ hScale G) (continuous_apply (0 : ℕ))

end HalfSpaceKPZ.Polymer
