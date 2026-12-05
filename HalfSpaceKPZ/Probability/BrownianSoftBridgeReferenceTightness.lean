module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact

/-! # Soft block tightness from pinned endpoints and conditional acceptances -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def compactBridgeFromBrownian (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (q : BrownianBridgeEndpointPair (m+1) × BrownianBridgeFamily (m+1)) : Fin (m+1) → C(Iic T,ℝ) :=
  brownianBridgeWindowRestrict T (continuousBridgeFamilyReferenceMap σ hT
    (((q.1.1,q.1.2,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters (m+1) 0 0),q.2))

private theorem continuous_compactBridgeFromBrownian (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Continuous (compactBridgeFromBrownian m σ hT) := by
  have hR : Continuous (brownianBridgeWindowRestrict (ι := Fin (m+1)) T) := continuous_pi fun i ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply i)
  have hP : Continuous (fun q : BrownianBridgeEndpointPair (m+1) × BrownianBridgeFamily (m+1) ↦
      (((q.1.1,q.1.2,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters (m+1) 0 0),q.2)) := by fun_prop
  exact hR.comp ((continuous_continuousBridgeFamilyReferenceMap σ hT).comp hP)

private theorem map_compProd_brownianCompactOneLowerReference_eq_of_endpoints (m : ℕ) (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (ν : Measure (BrownianCompactOneLowerParameters m T)) [IsProbabilityMeasure ν] :
    ((ν.compProd (brownianCompactOneLowerReference m σ hT)).map Prod.snd).map (brownianBridgeWindowRestrict T) =
      ((ν.map Prod.fst).prod (Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw))).map
        (compactBridgeFromBrownian m σ hT) := by
  let μ : Measure (BrownianBridgeFamily (m+1)) := Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw
  let F := compactBridgeFromBrownian m σ hT
  let R := brownianCompactOneLowerReference m σ hT
  let r := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  have mF : Measurable F := (continuous_compactBridgeFromBrownian m σ hT).measurable
  have mr : Measurable r := measurable_brownianBridgeWindowRestrict T
  change ((ν.compProd R).map Prod.snd).map r = ((ν.map Prod.fst).prod μ).map F
  have hProd : (ν.map Prod.fst).prod μ = (ν.prod μ).map (Prod.map Prod.fst id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν μ measurable_fst measurable_id
  rw [hProd,Measure.map_map mF (measurable_fst.prodMap measurable_id)]
  ext S mS
  rw [Measure.map_apply mr mS,Measure.map_apply measurable_snd (mr mS),
    Measure.compProd_apply (measurable_snd (mr mS)),
    Measure.map_apply (mF.comp (measurable_fst.prodMap measurable_id)) mS,
    Measure.prod_apply ((mF.comp (measurable_fst.prodMap measurable_id)) mS)]
  apply lintegral_congr
  intro p
  unfold R
  rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply]
  let G (f : BrownianBridgeFamily (m+1)) (i : Fin (m+1)) := scaledBrownianBridgePath σ T (p.1.1 i) (p.1.2 i) (f i)
  have mG : Measurable G := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath T (p.1.1 i/σ) (p.1.2 i/σ)).const_smul σ).comp (measurable_pi_apply i)
  change (μ.map G) (r ⁻¹' S) = μ ((fun z ↦ F (p.1,z)) ⁻¹' S)
  rw [Measure.map_apply mG (mr mS)]
  rfl

/-- Tight endpoint vectors suffice for tight independent compact bridge
references, without a tightness assumption on the lower wall readout. -/
theorem isTightMeasureSet_brownianCompactOneLowerReference_of_endpoints {m : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T)
    (ν : ℕ → ProbabilityMeasure (BrownianCompactOneLowerParameters m T))
    (hEnd : IsTightMeasureSet (range fun n ↦ (ν n).toMeasure.map Prod.fst)) :
    IsTightMeasureSet (range fun n ↦ (((ν n).toMeasure.compProd (brownianCompactOneLowerReference m σ hT)).map
      Prod.snd).map (brownianBridgeWindowRestrict T)) := by
  let μ : Measure (BrownianBridgeFamily (m+1)) := Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw
  let D (n : ℕ) := (ν n).toMeasure.map Prod.fst
  let _ (n : ℕ) : IsProbabilityMeasure (D n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hμ : IsTightMeasureSet (range fun _ : ℕ ↦ μ) :=
    isTightMeasureSet_singleton.subset (fun _ ⟨_,hx⟩ ↦ mem_singleton_iff.mpr hx.symm)
  have hProd := isTightMeasureSet_prod_of_tight D (fun _ ↦ μ) hEnd hμ
  have hMap := hProd.map (continuous_compactBridgeFromBrownian m σ hT)
  apply hMap.subset
  rintro _ ⟨n,rfl⟩
  refine ⟨(D n).prod μ,mem_range_self n,?_⟩
  exact (map_compProd_brownianCompactOneLowerReference_eq_of_endpoints m σ hT (ν n).toMeasure).symm

/-- For the actual soft top-block kernels, tight endpoint vectors and a
uniform lower tail on the conditional acceptance give compact path tightness.
Only eventual control of acceptance is needed. -/
theorem isTightMeasureSet_softNearestLowerCompact_of_endpoints_acceptance {m : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (H : ℕ → C(ℝ,ℝ)) (hH : ∀ n x, 0 ≤ H n x)
    (ν : ℕ → ProbabilityMeasure (BrownianCompactOneLowerParameters m T))
    (hEnd : IsTightMeasureSet (range fun n ↦ (ν n).toMeasure.map Prod.fst))
    (hAcceptance : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ᶠ n in atTop,
      (ν n).toMeasure {p | brownianSoftNearestLowerAcceptance m σ hT (H n) p < δ} ≤ η) :
    IsTightMeasureSet (range fun n ↦ ((ν n).toMeasure.compProd
      (brownianSoftNearestLowerCompactKernel m σ hT (H n))).map Prod.snd) := by
  let U := Fin (m+1) → C(Iic T,ℝ)
  let M (n : ℕ) := ((ν n).toMeasure.compProd (brownianSoftNearestLowerCompactKernel m σ hT (H n))).map Prod.snd
  have hTight := isTightMeasureSet_brownianCompactOneLowerReference_of_endpoints σ hT ν hEnd
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight ⊢
  intro ε hε
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ,hδ,hδfin,hZ⟩ := hAcceptance (ε/2) hHalf
  obtain ⟨K,hK,hMass⟩ := hTight (δ*(ε/2)) (ENNReal.mul_pos hδ hHalf.ne')
  have hLate : ∀ᶠ n in atTop, M n Kᶜ ≤ ε := by
    filter_upwards [hZ] with n hn
    have h := measure_compProd_brownianSoftNearestLowerCompactKernel_le (σ := σ) hT
      (H n) (hH n) (ν n).toMeasure hδ hK.measurableSet.compl
    have hp := hMass _ (mem_range_self n)
    rw [Measure.map_apply (measurable_brownianBridgeWindowRestrict T) hK.measurableSet.compl] at hp
    refine h.trans ((add_le_add hn (mul_le_mul' le_rfl hp)).trans_eq ?_)
    rw [← mul_assoc,ENNReal.inv_mul_cancel hδ hδfin,one_mul,ENNReal.add_halves]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hLate
  let _ (n : ℕ) : IsFiniteMeasure (M n) := by
    let _ := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT (H n) (hH n)
    unfold M
    infer_instance
  have hEarly (i : Fin N) : ∃ A : Set U, IsCompact A ∧ M i.val Aᶜ ≤ ε := by
    obtain ⟨A,hA,hAM⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := M i.val)) ε hε
    exact ⟨A,hA,hAM _ (mem_singleton _)⟩
  choose A hA hAM using hEarly
  let V := K ∪ ⋃ i, A i
  have hV : IsCompact V := hK.union (isCompact_iUnion hA)
  refine ⟨V,hV,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr (subset_union_left : K ⊆ V))).trans (hN n hn)
  · let i : Fin N := ⟨n,lt_of_not_ge hn⟩
    have hSub : A i ⊆ V := fun x hx ↦ Or.inr (mem_iUnion.mpr ⟨i,hx⟩)
    exact (measure_mono (compl_subset_compl.mpr hSub)).trans (hAM i)

end HalfSpaceKPZ
