module

public import HalfSpaceKPZ.Polymer.KPZActualSoftGibbs
public import HalfSpaceKPZ.Polymer.KPZScaledTopPairTightness
public import HalfSpaceKPZ.Polymer.KPZRankedSubsequentialIdentification

/-! # Tight pinned endpoint data for the actual first two KPZ curves -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The endpoint-vector tightness required by the Gibbs acceptance criterion
is unconditional for the top block of width one or two. -/
theorem isTightMeasureSet_oyLargeDurationRanked_endpoints_topTwo
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {m : ℕ} (hm : m ≤ 1) (a : ℝ) (L : ℝ≥0) :
    IsTightMeasureSet (range fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).toMeasure.map
      (fun f ↦ (kpzScaledGibbsAcceptanceParameters m a L f).1)) := by
  let x (b : Bool) : ℝ := if b then a+(L:ℝ) else a
  let Q (n : ℕ) (ω : NoiseTests → ℝ) (b : Bool) :=
    kpzTopPairAt (x b) (oyLargeDurationRankedPaths (G n) ω)
  let E (p : Bool → ℝ × ℝ) : BrownianBridgeEndpointPair (m+1) :=
    (fun i ↦ if i.val=0 then (p false).1 else (p false).2,
     fun i ↦ if i.val=0 then (p true).1 else (p true).2)
  have hE : Continuous E := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> split_ifs
    · exact continuous_fst.comp (continuous_apply false)
    · exact continuous_snd.comp (continuous_apply false)
    · exact continuous_fst.comp (continuous_apply true)
    · exact continuous_snd.comp (continuous_apply true)
  have hQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval fun b ↦
    (continuous_kpzTopPairAt (x b)).measurable.comp (measurable_oyLargeDurationRankedPaths (G n))
  have hTight : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (Q n)) :=
    isTightMeasureSet_oyLargeDurationTopPair_queries x Z mZ τ hτ hScale G
      (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n))
  apply (hTight.map hE).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨whiteNoiseLaw.map (Q n),mem_range_self n,?_⟩
  change (whiteNoiseLaw.map (Q n)).map E =
    (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map
      (fun f ↦ (kpzScaledGibbsAcceptanceParameters m a L f).1)
  rw [Measure.map_map hE.measurable (hQ n),Measure.map_map
    (continuous_kpzScaledGibbsAcceptanceParameters m a L).fst.measurable
    (measurable_oyLargeDurationRankedPaths (G n))]
  congr 1
  funext ω
  apply Prod.ext <;> funext i
  all_goals
    have hi := i.isLt
    have hRank : i.val = 0 ∨ i.val = 1 := by omega
    rcases hRank with hRank | hRank
    · have hZero : i = 0 := Fin.ext hRank
      simp [E,Q,x,kpzTopPairAt,kpzScaledGibbsAcceptanceParameters,oySpatialPrefixParameters,
        oySpatialWindowEndpoints,oySpatialTopBlockPrefixExterior,hZero]
    · have hNonzero : i ≠ 0 := by intro he; subst i; simp at hRank
      simp [E,Q,x,kpzTopPairAt,kpzScaledGibbsAcceptanceParameters,oySpatialPrefixParameters,
        oySpatialWindowEndpoints,oySpatialTopBlockPrefixExterior,hRank,hNonzero]

end HalfSpaceKPZ.Polymer
