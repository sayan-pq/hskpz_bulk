module

public import HalfSpaceKPZ.Polymer.KPZHardGibbsShiftLimit
public import HalfSpaceKPZ.Polymer.KPZRankedClusterPathMixing
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
import Mathlib.Topology.Sequences

/-! # Mixing of the full ranked hard Gibbs path law -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

private theorem kpzRankedParabolicShift_zero_eq_id : kpzRankedParabolicShift 0 = id := by
  funext f i
  ext x
  change f i (x+0)+(x+0)^2-x^2 = f i x
  simp

private theorem map_swap_kpzRankedShiftPair (μ : ProbabilityMeasure Paths)
    (hPres : ∀ a, MeasurePreserving (kpzRankedParabolicShift a) μ.toMeasure μ.toMeasure) (a : ℝ) :
    (μ.map (fun f ↦ (f,kpzRankedParabolicShift a f))).map Prod.swap =
      μ.map (fun f ↦ (f,kpzRankedParabolicShift (-a) f)) := by
  let J (b : ℝ) (f : Paths) := (f,kpzRankedParabolicShift b f)
  have mJ b : Measurable (J b) := measurable_id.prodMk (measurable_kpzRankedParabolicShift b)
  have hInv : kpzRankedParabolicShift (-a) ∘ kpzRankedParabolicShift a = id := by
    rw [kpzRankedParabolicShift_comp,neg_add_cancel,kpzRankedParabolicShift_zero_eq_id]
  have hF : Prod.swap ∘ J a = J (-a) ∘ kpzRankedParabolicShift a := by
    funext f
    exact Prod.ext rfl (congrFun hInv f).symm
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (μ.toMeasure.map (J a)).map Prod.swap = μ.toMeasure.map (J (-a))
  rw [Measure.map_map measurable_swap (mJ a), hF,
    ← Measure.map_map (mJ (-a)) (hPres a).measurable, (hPres a).map_eq]

private theorem map_swap_cond_snd (π : ProbabilityMeasure (Paths × Paths))
    {S : Set Paths} (mS : MeasurableSet S) :
    (((π.map Prod.swap).toMeasure)[|Prod.snd ⁻¹' S]).map Prod.fst =
      (π.toMeasure[|Prod.fst ⁻¹' S]).map Prod.snd := by
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.map_apply measurable_swap (measurable_snd mS),
    Measure.restrict_map measurable_swap (measurable_snd mS),
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_fst measurable_swap]
  rfl

/-- For a stationary, strictly ordered hard Gibbs ensemble, weak mixing of
the top path implies weak mixing of the full ranked path. -/
theorem tendsto_kpzHardRanked_pair_of_top_pair
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hGibbs : IsKPZHardGibbsLaw μ.toMeasure)
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hPres : ∀ a, MeasurePreserving (kpzRankedParabolicShift a) μ.toMeasure μ.toMeasure)
    (hTop : Tendsto (fun a ↦ μ.map (fun f ↦ (f 0,kpzRankedParabolicShift a f 0))) atTop
      (𝓝 ((μ.map (fun f ↦ f 0)).prod (μ.map (fun f ↦ f 0))))) :
    Tendsto (fun a ↦ μ.map (fun f ↦ (f,kpzRankedParabolicShift a f))) atTop (𝓝 (μ.prod μ)) := by
  let J (a : ℝ) (f : Paths) := (f,kpzRankedParabolicShift a f)
  let Q (a : ℝ) := μ.map (J a)
  let V (p : Paths × Paths) := (p.1 0,p.2 0)
  have cV : Continuous V := ((continuous_apply (0:ℕ)).comp continuous_fst).prodMk
    ((continuous_apply (0:ℕ)).comp continuous_snd)
  have mJ a : Measurable (J a) := measurable_id.prodMk (measurable_kpzRankedParabolicShift a)
  have hF (a : ℝ) : (Q a).toMeasure.map Prod.fst = μ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (mJ a)]
    exact Measure.map_id
  have hS (a : ℝ) : (Q a).toMeasure.map Prod.snd = μ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd (mJ a)]
    exact (hPres a).map_eq
  have hCompact : IsCompact (closure (range Q)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    have hT := isTightMeasureSet_pair_of_fixed_marginals isTightMeasureSet_singleton
      isTightMeasureSet_singleton hF hS
    convert hT using 1
    ext p
    constructor
    · rintro ⟨q,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨Q a,mem_range_self a,rfl⟩
  have hIdentify (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (π : ProbabilityMeasure (Paths × Paths))
      (hπ : Tendsto (Q ∘ d) atTop (𝓝 π)) : π = μ.prod μ := by
    have hπF : π.map Prod.fst = μ := by
      apply tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_fst)
      exact tendsto_const_nhds.congr (fun n ↦
        (ProbabilityMeasure.toMeasure_injective (by
          rw [ProbabilityMeasure.toMeasure_map]
          exact hF (d n))).symm)
    have hπS : π.map Prod.snd = μ := by
      apply tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_snd)
      exact tendsto_const_nhds.congr (fun n ↦
        (ProbabilityMeasure.toMeasure_injective (by
          rw [ProbabilityMeasure.toMeasure_map]
          exact hS (d n))).symm)
    have hπV : π.map V = (μ.map (fun f ↦ f 0)).prod (μ.map (fun f ↦ f 0)) := by
      apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ cV)
      refine (hTop.comp hd).congr fun n ↦ ?_
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      change _ = (μ.toMeasure.map (J (d n))).map V
      rw [Measure.map_map cV.measurable (mJ (d n))]
      rfl
    have hπF' : π.toMeasure.map Prod.fst = μ.toMeasure := by rw [← ProbabilityMeasure.toMeasure_map, hπF]
    have hπS' : π.toMeasure.map Prod.snd = μ.toMeasure := by rw [← ProbabilityMeasure.toMeasure_map, hπS]
    have hSwap : Tendsto (fun n ↦ Q (-(d n))) atTop (𝓝 (π.map Prod.swap)) := by
      refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_swap).congr ?_
      exact fun n ↦ map_swap_kpzRankedShiftPair μ hPres (d n)
    have hSwapF : (π.map Prod.swap).toMeasure.map Prod.fst = μ.toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst measurable_swap]
      exact hπS'
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_prod]
    apply eq_prod_of_kpzHardGibbs_conditioned_marginals μ π.toMeasure hπF' hπS' hOrder hGibbs
    · intro S mS _
      rw [← map_swap_cond_snd π mS]
      exact isKPZHardGibbsLaw_cond_partner_of_shifted_pair_limit μ hGibbs hOrder
        (Or.inr (tendsto_neg_atTop_atBot.comp hd)) hSwap hSwapF mS
    · intro S mS _
      exact isKPZHardGibbsLaw_cond_partner_of_shifted_pair_limit μ hGibbs hOrder (Or.inl hd) hπ hπF' mS
    · rw [← ProbabilityMeasure.toMeasure_map, hπV, ProbabilityMeasure.toMeasure_prod]
      simp only [ProbabilityMeasure.toMeasure_map]
  change Tendsto Q atTop (𝓝 (μ.prod μ))
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨π,_,v,hv,hvπ⟩ := hCompact.tendsto_subseq (x := Q ∘ s ∘ u)
    (fun n ↦ subset_closure (mem_range_self (s (u n))))
  have he := hIdentify (s ∘ u ∘ v) (hs.comp (hu.comp hv.tendsto_atTop)) π hvπ
  exact ⟨v,he ▸ hvπ⟩

/-- Two spatially distant full ranked copies of every actual large-duration
cluster become independent in the ranked compact-open topology. -/
theorem tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_ranked_path_pair_atTop
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    Tendsto (fun a ↦ μ.map (fun f ↦ (f,kpzRankedParabolicShift a f))) atTop (𝓝 (μ.prod μ)) := by
  obtain ⟨hOrder,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  apply tendsto_kpzHardRanked_pair_of_top_pair μ hGibbs
    (fun x ↦ hOrder.mono fun _ hp ↦ hp x)
    (fun a ↦ measurePreserving_kpzRankedParabolicShift_of_restoredStationary μ
      (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ a))
  let R := kpzRankedRestoredTopCurve 0
  let P := μ.map R
  let U (g : C(ℝ,ℝ)) := g - ⟨fun x ↦ x^2,continuous_id.pow 2⟩
  let M := Prod.map U U
  have cU : Continuous U := continuous_id.sub continuous_const
  have cM : Continuous M := (cU.comp continuous_fst).prodMk (cU.comp continuous_snd)
  have mR := (continuous_kpzRankedRestoredTopCurve 0).measurable
  have hU (a : ℝ) (f : Paths) : U (spatialPathShift a (R f)) = kpzRankedParabolicShift a f 0 := by
    rw [show R f = kpzRankedRestoredTopCurve 0 f from rfl, spatialPathShift_restoredTopCurve]
    rfl
  have h₀ (f : Paths) : U (R f) = f 0 := by
    ext x
    change f 0 (x+0)+(x+0)^2-x^2 = f 0 x
    simp
  have hP : P.map U = μ.map (fun f ↦ f 0) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [P, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map cU.measurable mR]
    exact congrArg (Measure.map · μ.toMeasure) (funext h₀)
  have hProd : (P.prod P).map M = (P.map U).prod (P.map U) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    exact (Measure.map_prod_map P.toMeasure P.toMeasure cU.measurable cU.measurable).symm
  have hWeak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_path_pair_atTop F mF hLaw τ hτ hScale G hμ) cM
  rw [hProd,hP] at hWeak
  refine hWeak.congr fun a ↦ ?_
  have mS : Measurable (fun g : C(ℝ,ℝ) ↦ (g,spatialPathShift a g)) :=
    measurable_id.prodMk (continuous_spatialPathShift a).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mS mR, Measure.map_map cM.measurable (mS.comp mR)]
  exact congrArg (Measure.map · μ.toMeasure) (funext fun f ↦ Prod.ext (h₀ f) (hU a f))

end HalfSpaceKPZ.Polymer
