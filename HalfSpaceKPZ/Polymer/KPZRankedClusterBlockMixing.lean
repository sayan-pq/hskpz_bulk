module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterPairDecay
public import HalfSpaceKPZ.Polymer.FullSpaceDivergingBlocks
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Tactic.Linarith

/-! # Finite evaluation mixing for the restored top curve of every cluster law -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The restored top curve in compact-open coordinates. -/
@[expose] def kpzRankedRestoredTopCurve (a : ℝ) (f : ℕ → C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  kpzRestoredRankedPathShift a f 0

theorem continuous_kpzRankedRestoredTopCurve (a : ℝ) : Continuous (kpzRankedRestoredTopCurve a) :=
  (continuous_apply 0).comp (continuous_kpzRestoredRankedPathShift a)

/-- A finite block of the restored top curve, translated by `a`. -/
@[expose] def kpzRankedRestoredTopBlock {I : Type*} (x : I → ℝ) (a : ℝ)
    (f : ℕ → C(ℝ,ℝ)) (i : I) : ℝ :=
  kpzRankedRestoredTopCurve a f (x i)

theorem continuous_kpzRankedRestoredTopBlock {I : Type*} (x : I → ℝ) (a : ℝ) :
    Continuous (kpzRankedRestoredTopBlock x a) :=
  continuous_pi fun i ↦ (continuous_eval_const (x i)).comp (continuous_kpzRankedRestoredTopCurve a)

private theorem map_oyLargeDurationRankedProbabilityLaw_top_block_shift {I : Type*} [Fintype I]
    {τ : ℝ} {hτ : 0 < τ} (G : OYGaussianRankedPathVersion τ hτ) (x : I → ℝ) (a : ℝ) :
    (oyLargeDurationRankedProbabilityLaw G).map (kpzRankedRestoredTopBlock x a) =
      (oyLargeDurationRankedProbabilityLaw G).map (kpzRankedRestoredTopBlock x 0) := by
  apply ProbabilityMeasure.toMeasure_injective
  let E (f : ℕ → C(ℝ,ℝ)) (i : I) : ℝ := f 0 (x i)
  have mE : Measurable E := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (x i)).comp (measurable_pi_apply 0)
  change (whiteNoiseLaw.map (oyLargeDurationRankedPaths G)).map (kpzRankedRestoredTopBlock x a) =
    (whiteNoiseLaw.map (oyLargeDurationRankedPaths G)).map (kpzRankedRestoredTopBlock x 0)
  rw [Measure.map_map (continuous_kpzRankedRestoredTopBlock x a).measurable
      (measurable_oyLargeDurationRankedPaths G),
    Measure.map_map (continuous_kpzRankedRestoredTopBlock x 0).measurable
      (measurable_oyLargeDurationRankedPaths G)]
  change whiteNoiseLaw.map (E ∘ oyLargeDurationRestoredRankedPaths G a) =
    whiteNoiseLaw.map (E ∘ oyLargeDurationRestoredRankedPaths G 0)
  have he (b : ℝ) : (whiteNoiseLaw.map (oyLargeDurationRestoredRankedPaths G b)).map E =
      whiteNoiseLaw.map (E ∘ oyLargeDurationRestoredRankedPaths G b) :=
    Measure.map_map mE ((continuous_kpzRestoredRankedPathShift b).measurable.comp
      (measurable_oyLargeDurationRankedPaths G))
  rw [← he a,← he 0,map_oyLargeDurationRestoredRankedPaths_spatial_shift G a]

private theorem ae_kpzRankedRestoredTopBlock_eq_fullSHE {I : Type*}
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {τ : ℝ} {hτ : 0 < τ} (G : OYGaussianRankedPathVersion τ hτ) (x : I → ℝ) (a : ℝ) :
    (fun ω ↦ kpzRankedRestoredTopBlock x a (oyLargeDurationRankedPaths G ω)) =ᵐ[whiteNoiseLaw]
      (fun ω i ↦ fullSHEParabolicHeightAfterCut F hτ 0 (x i+a) zero_lt_one ω) := by
  filter_upwards [ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight G F] with ω hω
  funext i
  change oyLargeDurationRankedPaths G ω 0 (x i+a)+(x i+a)^2 = _
  rw [hω (x i+a)]
  simp [fullSHEParabolicHeightAfterCut,narrowWedgeStartCutEndpoint,landscapeParabolicSHEHeight,
    landscapeParabolicCost]

/-- Two finite evaluation blocks of any stationary restored cluster top
curve become independent as their relative spatial translation diverges. -/
theorem tendsto_map_oyLargeDurationRankedProbabilityLaw_cluster_top_blocks_atTop
    {I J : Type*} [Fintype I] [Fintype J]
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (x : I → ℝ) (y : J → ℝ) :
    Tendsto (fun a ↦ μ.map (fun f ↦ (kpzRankedRestoredTopBlock x 0 f,kpzRankedRestoredTopBlock y a f)))
      atTop (𝓝 ((μ.map (kpzRankedRestoredTopBlock x 0)).prod (μ.map (kpzRankedRestoredTopBlock y 0)))) := by
  let C : ℝ := (∑ i, |x i|) + (∑ j, |y j|)
  have hC (i : I) (j : J) : x i - y j ≤ C := by
    have hx : |x i| ≤ ∑ i', |x i'| :=
      Finset.single_le_sum (fun i' (_ : i' ∈ Finset.univ) ↦ abs_nonneg (x i')) (Finset.mem_univ i)
    have hy : |y j| ≤ ∑ j', |y j'| :=
      Finset.single_le_sum (fun j' (_ : j' ∈ Finset.univ) ↦ abs_nonneg (y j')) (Finset.mem_univ j)
    unfold C
    linarith only [hx,hy,le_abs_self (x i),neg_le_abs (y j)]
  let A := kpzRankedRestoredTopBlock x 0
  let B (s : ℝ) := kpzRankedRestoredTopBlock y s
  let E (s : ℝ) (f : ℕ → C(ℝ,ℝ)) := (A f,B s f)
  have cA : Continuous A := continuous_kpzRankedRestoredTopBlock x 0
  have cB (s : ℝ) : Continuous (B s) := continuous_kpzRankedRestoredTopBlock y s
  have cE (s : ℝ) : Continuous (E s) := cA.prodMk (cB s)
  have hShifted : Tendsto (fun a ↦ μ.map (E (a+C))) atTop
      (𝓝 ((μ.map A).prod (μ.map (B 0)))) := by
    apply tendsto_atTop_of_moving_diagonals
      (fun n a ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (E (a+C)))
    · intro a
      exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ (cE (a+C))
    · intro n a hn ha hFar
      let L (k : ℕ) (ω : NoiseTests → ℝ) (i : I) :=
        fullSHEParabolicHeightAfterCut F (hτ (n k)) 0 (x i) zero_lt_one ω
      let R (k : ℕ) (ω : NoiseTests → ℝ) (j : J) :=
        fullSHEParabolicHeightAfterCut F (hτ (n k)) 0 (y j+(a k+C)) zero_lt_one ω
      have hLm k :
          (whiteNoiseLaw.map (L k)).toProbabilityMeasure =
            (oyLargeDurationRankedProbabilityLaw (G (n k))).map A := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        change _ = (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G (n k)))).map A
        rw [Measure.map_map cA.measurable (measurable_oyLargeDurationRankedPaths _)]
        apply Measure.map_congr
        filter_upwards [ae_kpzRankedRestoredTopBlock_eq_fullSHE F (G (n k)) x 0] with ω hw
        change L k ω = kpzRankedRestoredTopBlock x 0 (oyLargeDurationRankedPaths (G (n k)) ω)
        simpa only [L,add_zero] using hw.symm
      have hRm k :
          (whiteNoiseLaw.map (R k)).toProbabilityMeasure =
            (oyLargeDurationRankedProbabilityLaw (G (n k))).map (B 0) := by
        rw [← map_oyLargeDurationRankedProbabilityLaw_top_block_shift _ y (a k+C)]
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        change _ = (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G (n k)))).map (B (a k+C))
        rw [Measure.map_map (cB (a k+C)).measurable (measurable_oyLargeDurationRankedPaths _)]
        exact Measure.map_congr (ae_kpzRankedRestoredTopBlock_eq_fullSHE F (G (n k)) y (a k+C)).symm
      have hL : TendstoInDistribution L atTop A (fun _ ↦ whiteNoiseLaw) μ.toMeasure := by
        refine ⟨fun k ↦ (Measurable.of_eval fun i ↦ (measurable_fullSHEParabolicHeightAfterCut
          F mF (hτ (n k)) 0 (x i) zero_lt_one)).aemeasurable,cA.measurable.aemeasurable,?_⟩
        change Tendsto (fun k ↦ (whiteNoiseLaw.map (L k)).toProbabilityMeasure) atTop (𝓝 (μ.map A))
        exact ((ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ cA).comp hn).congr
          (fun k ↦ (hLm k).symm)
      have hR : TendstoInDistribution R atTop (B 0) (fun _ ↦ whiteNoiseLaw) μ.toMeasure := by
        refine ⟨fun k ↦ (Measurable.of_eval fun j ↦ (measurable_fullSHEParabolicHeightAfterCut
          F mF (hτ (n k)) 0 (y j+(a k+C)) zero_lt_one)).aemeasurable,(cB 0).measurable.aemeasurable,?_⟩
        change Tendsto (fun k ↦ (whiteNoiseLaw.map (R k)).toProbabilityMeasure) atTop (𝓝 (μ.map (B 0)))
        exact ((ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ (cB 0)).comp hn).congr
          (fun k ↦ (hRm k).symm)
      have hJoint := tendstoInDistribution_fullSHEParabolicHeight_blocks_of_divergingGap
        F mF hLaw (τ ∘ n) a (fun _ ↦ x) (fun k j ↦ y j+(a k+C))
        (fun k ↦ hτ (n k)) ha (hScale.comp hn) hFar
        (fun _ i j ↦ by linarith only [hC i j]) cA.measurable (cB 0).measurable hL hR
      have hP := hJoint.tendsto
      have hLimit : ((μ.toMeasure.prod μ.toMeasure).map (fun p ↦ (A p.1,B 0 p.2))).toProbabilityMeasure =
          (μ.map A).prod (μ.map (B 0)) := by
        apply ProbabilityMeasure.toMeasure_injective
        exact (Measure.map_prod_map μ.toMeasure μ.toMeasure cA.measurable (cB 0).measurable).symm
      rw [hLimit] at hP
      refine hP.congr fun k ↦ ?_
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      change _ = (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G (n k)))).map (E (a k+C))
      rw [Measure.map_map (cE (a k+C)).measurable (measurable_oyLargeDurationRankedPaths _)]
      apply Measure.map_congr
      filter_upwards [ae_kpzRankedRestoredTopBlock_eq_fullSHE F (G (n k)) x 0,
        ae_kpzRankedRestoredTopBlock_eq_fullSHE F (G (n k)) y (a k+C)] with ω hLw hRw
      change (L k ω,R k ω) =
        (kpzRankedRestoredTopBlock x 0 (oyLargeDurationRankedPaths (G (n k)) ω),
          kpzRankedRestoredTopBlock y (a k+C) (oyLargeDurationRankedPaths (G (n k)) ω))
      exact Prod.ext (by simpa only [L,add_zero] using hLw.symm) hRw.symm
  have hMove : Tendsto (fun a : ℝ ↦ a-C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def,sub_add_cancel] using hShifted.comp hMove

end HalfSpaceKPZ.Polymer
