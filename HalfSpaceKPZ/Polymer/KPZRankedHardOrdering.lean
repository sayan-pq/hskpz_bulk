module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity

/-! # Strict ordering on every time of a hard Gibbs ensemble -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def strictlyOrderedCompactBridgePaths (m : ℕ) (T : ℝ≥0) : Set (Fin (m+1) → C(Iic T,ℝ)) :=
  {f | ∀ s : Iic T, StrictAnti (fun i ↦ f i s)}

private theorem measurableSet_strictlyOrderedCompactBridgePaths (m : ℕ) (T : ℝ≥0) :
    MeasurableSet (strictlyOrderedCompactBridgePaths m T) := by
  have hEq : strictlyOrderedCompactBridgePaths m T = (brownianBridgeWindowExtend T) ⁻¹'
      brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0) := by
    ext f
    change (∀ s : Iic T, StrictAnti (fun i ↦ f i s)) ↔
      brownianBridgeWindowExtend T f ∈ brownianBridgeBandEvent T Fin.elim0 Fin.elim0
    simp only [brownianBridgeBandEvent,mem_ofPred_eq,Fin.forall_fin_zero]
    constructor
    · intro h
      refine ⟨?_,fun _ ↦ trivial,fun _ ↦ trivial⟩
      intro i j hij s hs
      simp only [brownianBridgeWindowExtend,ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_eq_left hs]
      exact h ⟨s,hs⟩ hij
    · intro h s i j hij
      have h' := h.1 i j hij s.val s.property
      have hs : (⟨min s.val T,min_le_right _ _⟩ : Iic T) = s := Subtype.ext (min_eq_left s.property)
      simp only [brownianBridgeWindowExtend,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hs] at h'
      exact h'
  rw [hEq]
  exact (measurableSet_brownianBridgeBandEvent T _ _).preimage (measurable_brownianBridgeWindowExtend T)

private theorem ae_strictlyOrdered_brownianHardNearestLowerCompactKernel (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (h₀ : StrictAnti p.1.1) (h₁ : StrictAnti p.1.2)
    (hL₀ : p.2 ⟨0,by change (0:ℝ) ≤ (T:ℝ); exact T.property⟩ < p.1.1 (Fin.last m))
    (hL₁ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)) :
    ∀ᵐ f ∂brownianHardNearestLowerCompactKernel m σ hT p, f ∈ strictlyOrderedCompactBridgePaths m T := by
  let q := brownianCompactOneLowerBandParameters m T p
  let ν := brownianBridgeFamilyReferenceKernel σ hT q
  let V : Set (BrownianBridgeFamily (m+1)) := brownianBridgeBandEvent T q.2.2.1 q.2.2.2
  have hV : 0 < ν V := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT q h₀ h₁
    · intro i j
      have h : q.2.2.1 j 0 = p.2 ⟨0,by change (0:ℝ) ≤ (T:ℝ); exact T.property⟩ := by
        simp only [q,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le)]
      rw [h]
      exact hL₀.trans_le (h₀.antitone (Fin.le_last i))
    · intro i j
      have h : q.2.2.1 j T = p.2 ⟨T,le_rfl⟩ := by
        simp only [q,brownianCompactOneLowerBandParameters,brownianBridgeWindowExtend,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,min_self]
      rw [h]
      exact hL₁.trans_le (h₁.antitone (Fin.le_last i))
  have hRef : brownianAvoidingBridgeFamilyKernel σ hT q = (ν V)⁻¹ • ν.restrict V := by
    unfold brownianAvoidingBridgeFamilyKernel brownianAvoidingBridgeFamilyLaw
    change (if ν V = 0 then ν else (ν V)⁻¹ • ν.restrict V) = _
    rw [ite_eq_right hV.ne']
  have hMap : brownianHardNearestLowerCompactKernel m σ hT p =
      ((ν V)⁻¹ • ν.restrict V).map (brownianBridgeWindowRestrict T) := by
    have h := congrArg ProbabilityMeasure.toMeasure (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
    rw [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at h
    exact h.trans (congrArg (Measure.map (brownianBridgeWindowRestrict T)) hRef)
  rw [hMap]
  have mA : MeasurableSet {f | f ∈ strictlyOrderedCompactBridgePaths m T} :=
    measurableSet_strictlyOrderedCompactBridgePaths m T
  apply (ae_map_iff (measurable_brownianBridgeWindowRestrict T).aemeasurable mA).mpr
  have hMem : ∀ᵐ f ∂(ν V)⁻¹ • ν.restrict V, f ∈ V :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (measurableSet_brownianBridgeBandEvent T _ _))
  exact hMem.mono fun f hf s i j hij ↦ hf.1 i j hij s.val s.property

/-- For a hard Gibbs ensemble, strict order at deterministic endpoints
upgrades to strict ordering simultaneously at all spatial points. -/
theorem ae_strictAnti_paths_of_kpzHardGibbs {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT)) :
    ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x) := by
  have hLocal (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
      ∀ᵐ f ∂μ.toMeasure, oySpatialTopBlockWindow m a T f ∈ strictlyOrderedCompactBridgePaths m T := by
    let E := oySpatialTopBlockExterior m a T
    let I := oySpatialTopBlockWindow m a T
    let K := kpzHardKernel m a hT
    let J (f : ℕ → C(ℝ,ℝ)) := (E f,I f)
    have mE := measurable_oySpatialTopBlockExterior m a T
    have mI := (continuous_oySpatialTopBlockWindow m a T).measurable
    have mA := measurableSet_strictlyOrderedCompactBridgePaths m T
    have hJ : μ.toMeasure.map J = (μ.toMeasure.map E).compProd K := hGibbs m a T hT
    have hPi : ∀ᵐ p ∂μ.toMeasure.map E, ∀ᵐ g ∂K p, g ∈ strictlyOrderedCompactBridgePaths m T := by
      have mP : MeasurableSet {p | ∀ᵐ g ∂K p, g ∈ strictlyOrderedCompactBridgePaths m T} := by
        simp only [ae_iff]
        change MeasurableSet {p | K p (strictlyOrderedCompactBridgePaths m T)ᶜ = 0}
        exact measurableSet_eq_fun (K.measurable_coe mA.compl) measurable_const
      rw [ae_map_iff mE.aemeasurable mP]
      filter_upwards [hOrdered a,hOrdered (a+(T:ℝ))] with f h₀ h₁
      let p := oySpatialPrefixParameters m 0 a T (prefixProductProjection 1 (E f))
      have hc : K (E f) = brownianHardNearestLowerCompactKernel m (√2) hT p := by
        rw [kpzHardKernel_apply_eq_prefix m 0 a hT,kpzHardPrefixKernel_apply]
      rw [hc]
      apply ae_strictlyOrdered_brownianHardNearestLowerCompactKernel m (by positivity) hT p
      · exact fun i j hij ↦ h₀ (by exact_mod_cast hij)
      · exact fun i j hij ↦ h₁ (by exact_mod_cast hij)
      · change f (m+1+0) (a+((0:ℝ≥0):ℝ)) < f m a
        simpa only [NNReal.coe_zero,add_zero] using h₀ (Nat.lt_succ_self m)
      · exact h₁ (Nat.lt_succ_self m)
    have hAE := (Measure.ae_compProd_iff (mA.preimage measurable_snd)).mpr hPi
    rw [← hJ,ae_map_iff (mE.prodMk mI).aemeasurable (mA.preimage measurable_snd)] at hAE
    exact hAE
  have hPatch (m n : ℕ) := hLocal m (-(n:ℝ)) (2*(n+1):ℝ≥0) (by positivity)
  filter_upwards [ae_all_iff.mpr (fun m ↦ ae_all_iff.mpr (hPatch m))] with f h x i j hij
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  have hNear := abs_lt.mp hn
  let s : Iic (2*(n+1):ℝ≥0) := ⟨(x+(n:ℝ)).toNNReal,by
    apply Real.toNNReal_le_iff_le_coe.mpr
    push_cast
    linarith only [hNear.2]⟩
  have hS : -(n:ℝ)+(s.val:ℝ) = x := by
    change -(n:ℝ)+(((x+(n:ℝ)).toNNReal:ℝ≥0):ℝ) = x
    rw [Real.coe_toNNReal _ (by linarith only [hNear.1])]
    ring
  let i' : Fin (j+1) := ⟨i,by omega⟩
  have hm := h j n s (show i' < Fin.last j from hij)
  change f j (-(n:ℝ)+(s.val:ℝ)) < f i (-(n:ℝ)+(s.val:ℝ)) at hm
  rwa [hS] at hm

end HalfSpaceKPZ.Polymer
