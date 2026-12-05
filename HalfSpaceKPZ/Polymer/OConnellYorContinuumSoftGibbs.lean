module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingGibbsPrefix
public import HalfSpaceKPZ.Polymer.OConnellYorMovingRankedUniform
public import HalfSpaceKPZ.Probability.RankedPathLawFromCompactConvergence
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Passing the finite soft bridge identities to the continuum ranked law -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The full exterior of the top block, including every lower curve on the
closed window and every path outside the open window. -/
abbrev OYSpatialTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) :=
  (ℕ → C(OYSpatialOutsideTime a T,ℝ) × C(Iic T,ℝ)) × OYSpatialOutside m a T

@[expose] def oySpatialTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : OYSpatialTopBlockExterior m a T :=
  (fun i ↦ ((f (m+1+i)).restrict _,(f (m+1+i)).comp ⟨fun s ↦ a+(s.val:ℝ),by fun_prop⟩),
    fun i ↦ (f i.val).restrict _)

theorem measurable_oySpatialTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (oySpatialTopBlockExterior m a T) := by
  let _ : MeasurableSpace C(OYSpatialOutsideTime a T,ℝ) := inferInstance
  refine (Measurable.of_eval fun i ↦ ?_).prodMk ?_
  · exact ((ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      (measurable_pi_apply (m+1+i))).prodMk
        ((ContinuousMap.continuous_precomp
          (⟨fun s : Iic T ↦ a+(s.val:ℝ),by fun_prop⟩ : C(Iic T,ℝ))).measurable.comp
            (measurable_pi_apply (m+1+i)))
  · exact Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp
      ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp (measurable_pi_apply i.val)

/-- The soft kernel on the full exterior is already read from the prefix
with one lower curve. -/
def oySpatialSoftKernel (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (OYSpatialTopBlockExterior m a T) (Fin (m+1) → C(Iic T,ℝ)) :=
  (oySpatialPrefixSoftKernel m 0 a hT).comap (prefixProductProjection 1)
    (measurable_prefixProductProjection 1)

instance (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (oySpatialSoftKernel m a hT) := by
  unfold oySpatialSoftKernel
  infer_instance

theorem oySpatialSoftKernel_apply_eq_prefix (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : OYSpatialTopBlockExterior m a T) :
    oySpatialSoftKernel m a hT p = oySpatialPrefixSoftKernel m k a hT (prefixProductProjection (k+1) p) := by
  rw [oySpatialSoftKernel,Kernel.comap_apply,oySpatialPrefixSoftKernel_apply,oySpatialPrefixSoftKernel_apply]
  rfl

/-- The continuum soft Brownian Gibbs identity for each finite top block
on each deterministic interval, conditional on the whole exterior. -/
@[expose] def OYContinuumTopBlockSoftGibbs (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    let E := oySpatialTopBlockExterior m a T
    μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
      (μ.map E).compProd (oySpatialSoftKernel m a hT)

/-- The full resampling identity follows from its finite exterior projections
when those projections retain the parameters of the full kernel. -/
theorem oySpatialTopBlockLaw_of_prefix (μ : Measure (ℕ → C(ℝ,ℝ))) [IsProbabilityMeasure μ]
    (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (K : Kernel (OYSpatialTopBlockExterior m a T) (Fin (m+1) → C(Iic T,ℝ)))
    (K' : ∀ k, Kernel (OYSpatialTopBlockPrefixExterior m k a T) (Fin (m+1) → C(Iic T,ℝ)))
    [IsMarkovKernel K] [∀ k, IsMarkovKernel (K' k)]
    (hFactor : ∀ k p, K p = K' k (prefixProductProjection (k+1) p))
    (h : ∀ k,
      let E := oySpatialTopBlockPrefixExterior m k a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.map E).compProd (K' k)) :
    let E := oySpatialTopBlockExterior m a T
    μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) = (μ.map E).compProd K := by
  let E := oySpatialTopBlockExterior m a T
  let I := oySpatialTopBlockWindow m a T
  let D : OYSpatialTopBlockExterior m a T × (Fin (m+1) → C(Iic T,ℝ)) ≃ᵐ _ := MeasurableEquiv.prodAssoc
  let L := μ.map (fun f ↦ (E f,I f))
  let R := (μ.map E).compProd K
  change L = R
  have mE := measurable_oySpatialTopBlockExterior m a T
  have mI := (continuous_oySpatialTopBlockWindow m a T).measurable
  let _ : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff (mE.prodMk mI).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ.map E) := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  apply D.map_measurableEquiv_injective
  apply measure_eq_of_map_prefixProductProjection
  intro n
  have hSucc (k : ℕ) : (L.map D).map (prefixProductProjection (k+1)) =
      (R.map D).map (prefixProductProjection (k+1)) := by
    let P : OYSpatialTopBlockExterior m a T → OYSpatialTopBlockPrefixExterior m k a T := prefixProductProjection (k+1)
    let D' : OYSpatialTopBlockPrefixExterior m k a T × (Fin (m+1) → C(Iic T,ℝ)) ≃ᵐ _ := MeasurableEquiv.prodAssoc
    have mP : Measurable P := measurable_prefixProductProjection (k+1)
    have hProj : prefixProductProjection (k+1) ∘ D =
        D' ∘ (fun p : OYSpatialTopBlockExterior m a T × (Fin (m+1) → C(Iic T,ℝ)) ↦ (P p.1,p.2)) := rfl
    have mProj : Measurable (fun p : OYSpatialTopBlockExterior m a T × (Fin (m+1) → C(Iic T,ℝ)) ↦
        (P p.1,p.2)) := (mP.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map (measurable_prefixProductProjection (k+1)) D.measurable,
      Measure.map_map (measurable_prefixProductProjection (k+1)) D.measurable,hProj,
      ← Measure.map_map D'.measurable mProj,← Measure.map_map D'.measurable mProj]
    congr 1
    unfold L R
    rw [Measure.map_map mProj (mE.prodMk mI),map_compProd_keep_interior_of_factor (μ.map E) mP K
      (K' k) (hFactor k),Measure.map_map mP mE]
    exact h k
  cases n with
  | succ k => exact hSucc k
  | zero =>
    let A := C(OYSpatialOutsideTime a T,ℝ) × C(Iic T,ℝ)
    let B := OYSpatialOutside m a T × (Fin (m+1) → C(Iic T,ℝ))
    let F (p : (Fin 1 → A) × B) : (Fin 0 → A) × B := (Fin.elim0,p.2)
    have mF : Measurable F := measurable_const.prodMk measurable_snd
    have hF : F ∘ prefixProductProjection 1 = prefixProductProjection 0 :=
      funext fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
    rw [← hF,← Measure.map_map mF (measurable_prefixProductProjection 1),
      ← Measure.map_map mF (measurable_prefixProductProjection 1),hSucc 0]

theorem oyContinuumTopBlockSoftGibbs_of_prefix (μ : Measure (ℕ → C(ℝ,ℝ))) [IsProbabilityMeasure μ]
    (h : ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m k a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.map E).compProd (oySpatialPrefixSoftKernel m k a hT)) :
    OYContinuumTopBlockSoftGibbs μ := by
  intro m a T hT
  exact oySpatialTopBlockLaw_of_prefix μ m a T (oySpatialSoftKernel m a hT)
    (fun k ↦ oySpatialPrefixSoftKernel m k a hT) (fun k ↦ oySpatialSoftKernel_apply_eq_prefix m k a hT)
    (fun k ↦ h m k a T hT)

/-- The exact finite Toda input yields continuum soft resampling for every
canonical fixed-duration ranked version. -/
theorem oyGaussianRankedPathVersion_topBlockSoftGibbs_of_todaBridge
    (hToda : ActualOYRankedTodaBridgeLaw) {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) :
    OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map G.paths) := by
  obtain ⟨n,hn,hx⟩ := exists_oyGaussianReferencePin ht 0
  let X (N : ℕ) (ω : NoiseTests → ℝ) (m : ℕ) := oyMovingCenteredRankedPath m (n N) N ht ω
  have mX (N : ℕ) : Measurable (X N) := Measurable.of_eval fun m ↦
    measurable_oyMovingCenteredRankedPath m (n N) N ht
  let P (N : ℕ) := rankedPathLaw whiteNoiseLaw (X N) (mX N)
  let Q := rankedPathLaw whiteNoiseLaw G.paths G.measurable_paths
  have hTendsto : Tendsto P atTop (𝓝 Q) := by
    apply tendsto_probabilityRankedPathLaw_of_compactUniformInMeasure
    intro m R ε hε
    have h := tendsto_uniform_oyMovingCenteredRankedPath m ht (Nat.cast_nonneg R) G hn hx hε
    simpa only [X,sub_zero,Subtype.exists,exists_prop] using h
  let _ : IsProbabilityMeasure (whiteNoiseLaw.map G.paths) := Q.prop
  apply oyContinuumTopBlockSoftGibbs_of_prefix
  intro m k a T hT
  let E := oySpatialTopBlockPrefixExterior m k a T
  let I := oySpatialTopBlockWindow m a T
  let K := oySpatialPrefixSoftKernel m k a hT
  have hK (f : ℕ → C(ℝ,ℝ)) : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ (K (E p.2)).toProbabilityMeasure)
      (atTop ×ˢ 𝓝 f) (𝓝 ((K (E f)).toProbabilityMeasure)) :=
    ((continuous_probability_oySpatialPrefixSoftKernel m k a hT).comp
      (continuous_oySpatialTopBlockPrefixExterior m k a T)).continuousAt.tendsto.comp tendsto_snd
  have hResample : ∀ᶠ N in atTop, (P N).toMeasure.map (fun f ↦ (E f,I f)) =
      ((P N).toMeasure.map E).compProd K := by
    filter_upwards [eventually_gt_atTop (0:ℕ),eventually_rank_le_ambient ht hn (m+1+k),
      eventually_oyMovingRankedTime_apply ht |a|] with N hN hWidth hTime
    let l := n N-(m+1)
    have hnEq : (m+1)+l = n N := by unfold l; omega
    have hkl : k ≤ l := by unfold l; omega
    have ha : t/2 ≤ t+a/√(N:ℝ) := by
      have h := hTime a le_rfl
      exact h ▸ le_max_left _ _
    have h := oyMovingCenteredRankedPath_prefixSoftGibbs_of_todaBridge hToda m k l hkl hN ht a ha hT
    dsimp only at h
    rw [hnEq] at h
    exact h
  exact map_eq_compProd_of_ae_varying_kernel hTendsto (continuous_oySpatialTopBlockPrefixExterior m k a T)
    (continuous_oySpatialTopBlockWindow m a T) (fun _ ↦ K) K (ae_of_all _ hK) hResample

end HalfSpaceKPZ.Polymer
