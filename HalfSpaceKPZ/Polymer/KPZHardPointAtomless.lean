module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
public import HalfSpaceKPZ.Probability.BrownianBridgeGapSmallBall

/-! # Atomless fixed-time coordinates of a hard Gibbs ensemble -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

theorem ae_hardWindow_ne_at {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {s T : ℝ≥0}
    (hs : 0 < s) (hsT : s < T) (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ))
    (i : Fin (m+1)) (v : ℝ) :
    ∀ᵐ f ∂brownianHardNearestLowerCompactKernel m σ (hs.trans hsT) p, f i ⟨s,hsT.le⟩ ≠ v := by
  let b := brownianCompactOneLowerBandParameters m T p
  let hT := hs.trans hsT
  let ν := brownianBridgeFamilyReferenceKernel σ hT b
  let U := BrownianBridgeFamily (m+1)
  let A : Set U := brownianBridgeBandEvent T b.2.2.1 b.2.2.2
  let σn : Measure U := Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw
  let B (z : U) (k : Fin (m+1)) := scaledBrownianBridgePath σ T (b.1 k) (b.2.1 k) (z k)
  have mB : Measurable B := Measurable.of_eval fun k ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply k)
  have hν : ν = σn.map B := brownianBridgeFamilyReferenceKernel_apply σ hT b
  let variance : ℝ≥0 := ⟨σ^2,sq_nonneg σ⟩ * brownianBridgeInteriorVariance T s
  have hVariance : variance ≠ 0 := (mul_pos (by exact_mod_cast pow_pos hσ 2)
    (brownianBridgeInteriorVariance_pos hs hsT)).ne'
  have hπ : HasLaw (fun z : U ↦ z i) brownianPathLaw σn :=
    ⟨(measurable_pi_apply i).aemeasurable,by unfold σn; rw [Measure.pi_map_eval]; simp⟩
  have hLaw := (hasLaw_scaledBrownianBridgePath_eval hT hsT.le σ (b.1 i) (b.2.1 i)).comp hπ
  have mA₀ : MeasurableSet {z : U | z i s ≠ v} :=
    (((measurableSet_singleton v).compl).preimage
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)))
  have hRef : ∀ᵐ f ∂ν, f i s ≠ v := by
    rw [hν, ae_map_iff mB.aemeasurable mA₀, ae_iff]
    simp only [not_not]
    change σn (((fun ω ↦ scaledBrownianBridgePath σ T (b.1 i) (b.2.1 i) ω s) ∘
      fun z : U ↦ z i) ⁻¹' {v}) = 0
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable (measurableSet_singleton v), hLaw.map_eq]
    exact gaussianReal_absolutelyContinuous _ hVariance (measure_singleton v)
  have hMap := congrArg ProbabilityMeasure.toMeasure
    (brownianHardNearestLowerCompactProbability_eq_map m σ hT p)
  rw [brownianHardNearestLowerCompactProbability_toMeasure, ProbabilityMeasure.toMeasure_map] at hMap
  rw [hMap]
  have mC : MeasurableSet {f : Fin (m+1) → C(Iic T,ℝ) | f i ⟨s,hsT.le⟩ ≠ v} :=
    ((measurableSet_singleton v).compl).preimage
      ((ContinuousMap.measurable_eval (⟨s,hsT.le⟩ : Iic T)).comp (measurable_pi_apply i))
  rw [ae_map_iff (measurable_brownianBridgeWindowRestrict T).aemeasurable mC]
  change ∀ᵐ f ∂brownianAvoidingBridgeFamilyKernel σ hT b, f i s ≠ v
  have hAbs : brownianAvoidingBridgeFamilyKernel σ hT b ≪ ν := by
    unfold brownianAvoidingBridgeFamilyKernel brownianAvoidingBridgeFamilyLaw
    change (if ν A = 0 then ν else (ν A)⁻¹ • ν.restrict A) ≪ ν
    split
    · exact Measure.AbsolutelyContinuous.rfl
    · exact Measure.smul_absolutelyContinuous.trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  exact hAbs.ae_le hRef

/-- Every fixed-time rank value of a hard Gibbs law avoids each prescribed point. -/
theorem ae_kpzHardGibbs_eval_ne {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (j : ℕ) (x r : ℝ) : ∀ᵐ f ∂μ.toMeasure, f j x ≠ r := by
  let a : ℝ := x-1
  let T : ℝ≥0 := 2
  let s : ℝ≥0 := 1
  have hs : 0 < s := by norm_num [s]
  have hsT : s < T := by norm_num [s,T]
  let hT := hs.trans hsT
  let E := oySpatialTopBlockExterior j a T
  let I := oySpatialTopBlockWindow j a T
  let K := kpzHardKernel j a hT
  let J (f : ℕ → C(ℝ,ℝ)) := (E f,I f)
  let A := {f : Fin (j+1) → C(Iic T,ℝ) | f (Fin.last j) ⟨s,hsT.le⟩ ≠ r}
  have mA : MeasurableSet A := ((measurableSet_singleton r).compl).preimage
    ((ContinuousMap.measurable_eval (⟨s,hsT.le⟩ : Iic T)).comp (measurable_pi_apply (Fin.last j)))
  have mE := measurable_oySpatialTopBlockExterior j a T
  have mI := (continuous_oySpatialTopBlockWindow j a T).measurable
  have hJ : μ.toMeasure.map J = (μ.toMeasure.map E).compProd K := hGibbs j a T hT
  have hPi : ∀ᵐ p ∂μ.toMeasure.map E, ∀ᵐ f ∂K p, f ∈ A := Eventually.of_forall fun p ↦ by
    unfold K
    rw [kpzHardKernel_apply_eq_prefix j 0 a hT,kpzHardPrefixKernel_apply]
    exact ae_hardWindow_ne_at (by positivity) hs hsT _ (Fin.last j) r
  have hAE := (Measure.ae_compProd_iff (mA.preimage measurable_snd)).mpr hPi
  rw [← hJ,ae_map_iff (mE.prodMk mI).aemeasurable (mA.preimage measurable_snd)] at hAE
  filter_upwards [hAE] with f hf
  change f j (a+(s:ℝ)) ≠ r at hf
  simpa [a,s] using hf

end HalfSpaceKPZ.Polymer
