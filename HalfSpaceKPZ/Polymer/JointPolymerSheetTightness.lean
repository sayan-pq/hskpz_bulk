module

public import HalfSpaceKPZ.Polymer.InterpolatedPolymerModulus
public import HalfSpaceKPZ.Polymer.PolymerEndpointCharts
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Compact-open tightness and the joint continuum polymer sheet limit -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem logGammaPolymerSheet_point_tail (kind : WalkKind) (α : ℝ)
    (e : PolymerSheetEndpoint kind) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ N : ℕ, (environmentLaw (latticeTheta N))
      {ω | B < |logGammaPolymerSheet N kind α ω e|} ≤ ε := by
  let d (_ : Unit) := polymerSheetEvaluationInput kind α e
  have h := (tendstoInDistribution_jointInterpolatedLogGammaPolymer d).continuous_comp
    (continuous_apply ())
  let X (N : ℕ) (ω : Environment) := logGammaPolymerSheet N kind α ω e
  let Y (ω : NoiseTests → ℝ) := (d ()).she ω
  let μ (N : ℕ) := ((environmentLaw (latticeTheta N)).map (X N)).toProbabilityMeasure
  let ν := (whiteNoiseLaw.map Y).toProbabilityMeasure
  have hμ : Tendsto μ atTop (𝓝 ν) := h.tendsto
  let S := insert ν (range μ)
  have hS : IsCompact S := hμ.isCompact_insert_range
  have hT := isTightMeasureSet_of_isCompact_closure (S := S) (by rwa [hS.isClosed.closure_eq])
  obtain ⟨K,hK,hMass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT ε hε
  obtain ⟨B,hB⟩ := (hK.image continuous_abs).bddAbove
  refine ⟨B,fun N ↦ ?_⟩
  have hTail := hMass (μ N : Measure ℝ) ⟨μ N,mem_insert_of_mem _ (mem_range_self N),rfl⟩
  change ((environmentLaw (latticeTheta N)).map (X N)) Kᶜ ≤ ε at hTail
  have mX : Measurable (X N) := (continuous_eval_const e).measurable.comp (measurable_logGammaPolymerSheet N kind α)
  rw [Measure.map_apply mX hK.isClosed.measurableSet.compl] at hTail
  refine (measure_mono (t := X N ⁻¹' Kᶜ) ?_).trans hTail
  intro ω hω
  change B < |X N ω| at hω
  change X N ω ∉ K
  exact fun hKω ↦ (not_lt_of_ge (hB (mem_image_of_mem _ hKω))) hω

private theorem logGammaPolymerSheet_chart_modulus (kind : WalkKind) (α : ℝ)
    (b : PolymerEndpointChart kind) (r : ℝ) (hr : 0 < r) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, (environmentLaw (latticeTheta N))
      {ω | ∃ u v, dist u v < δ ∧
        r < |logGammaPolymerSheet N kind α ω (b.point u)-logGammaPolymerSheet N kind α ω (b.point v)|} ≤ ε := by
  let μ (N : ℕ) := environmentLaw (latticeTheta N)
  let X (N : ℕ) (ω : Environment) : C(UnitCube (Fin 4),ℝ) := (logGammaPolymerSheet N kind α ω).comp b.point
  have mX (N : ℕ) : Measurable (X N) := (ContinuousMap.continuous_precomp b.point).measurable.comp
    (measurable_logGammaPolymerSheet N kind α)
  obtain ⟨A,q,hA,hq,hq₁,hMod⟩ := exists_interpolatedLogGammaPartition_chart_modulus b.val kind α b.property
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hMod
  have hrate : Tendsto (fun m : ℕ ↦ A*q^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul A
  have hprob : Tendsto (fun m : ℕ ↦ 2592*(1/2:ℝ≥0∞)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ℝ≥0∞) < 1))
      (a := 2592) (Or.inr (by norm_num))
  obtain ⟨m,hm,hp⟩ := ((hrate.eventually_lt_const hr).and (hprob.eventually_lt_const hε)).exists
  have hCompact (N : ℕ) : ∃ K : Set C(UnitCube (Fin 4),ℝ), IsCompact K ∧ μ N (X N ⁻¹' Kᶜ) ≤ ε := by
    let ρ := (μ N).map (X N)
    have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (mX N).aemeasurable).mpr inferInstance
    obtain ⟨K,hK,hK'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := ρ)) ε hε
    specialize hK' ρ rfl
    exact ⟨K,hK,(Measure.map_apply (mX N) hK.isClosed.measurableSet.compl).symm.trans_le hK'⟩
  choose K hK hMass using hCompact
  let L := ⋃ i : Fin N₀, K i.val
  have hL : IsCompact L := isCompact_iUnion fun i ↦ hK i.val
  have hEval : Continuous (fun p : C(UnitCube (Fin 4),ℝ) × UnitCube (Fin 4) ↦ p.1 p.2) :=
    continuous_fst.eval continuous_snd
  have hUC := (hL.prod (isCompact_univ : IsCompact (univ : Set (UnitCube (Fin 4))))).uniformContinuousOn_of_continuous
    hEval.continuousOn
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuousOn_iff.mp hUC r hr
  refine ⟨min η (1/(2:ℝ)^m),lt_min hη (by positivity),?_⟩
  intro N
  rcases le_or_gt N₀ N with hN|hN
  · refine (measure_mono ?_).trans ((hN₀ N hN m).trans hp.le)
    intro ω hω
    obtain ⟨u,v,huv,hrv⟩ := hω
    refine ⟨u,v,fun i ↦ ?_,hm.trans hrv⟩
    exact (show |(u i:ℝ)-(v i:ℝ)| ≤ dist u v from dist_le_pi_dist u v i).trans
      (huv.le.trans (min_le_right ..))
  · refine (measure_mono ?_).trans (hMass N)
    intro ω hω hMem
    obtain ⟨u,v,huv,hrv⟩ := hω
    have hIn : X N ω ∈ L := mem_iUnion.mpr ⟨⟨N,hN⟩,hMem⟩
    have hClose : dist (X N ω,u) (X N ω,v) < η := by
      rw [Prod.dist_eq,max_lt_iff,dist_self]
      exact ⟨hη,huv.trans_le (min_le_left ..)⟩
    have h := hη' (x := (X N ω,u)) ⟨hIn,mem_univ _⟩ (y := (X N ω,v)) ⟨hIn,mem_univ _⟩ hClose
    rw [Real.dist_eq] at h
    exact (not_lt_of_ge h.le) hrv

/-- The actual interpolated lattice sheets are tight in the compact-open
topology, including on compact sets that meet the wall. -/
theorem isTightMeasureSet_logGammaPolymerSheet (kind : WalkKind) (α : ℝ) :
    IsTightMeasureSet (range fun N : ℕ ↦
      (environmentLaw (latticeTheta N)).map (logGammaPolymerSheet N kind α)) := by
  obtain ⟨B,hB,hCover⟩ := exists_countable_polymerEndpointChart_cover kind
  let _ : Countable B := hB.to_subtype
  let P (b : B) := PolymerEndpointChart.point b.val
  exact isTightMeasureSet_range_map_continuousMap_of_chart_moduli P
    (fun b ↦ PolymerEndpointChart.injective_point b.val)
    (fun e ↦ by obtain ⟨b,hb,he⟩ := hCover e; exact ⟨⟨b,hb⟩,he⟩)
    (fun N ↦ environmentLaw (latticeTheta N)) (fun N ↦ logGammaPolymerSheet N kind α)
    (fun N ↦ measurable_logGammaPolymerSheet N kind α)
    (logGammaPolymerSheet_point_tail kind α) (fun b ↦ logGammaPolymerSheet_chart_modulus kind α b.val)

/-- Equation (2.8) of Theorem 2.1. Every finite mixed collection of
interpolated sheets converges jointly on compact sets. Its limiting
continuum kernels use the same white noise. -/
theorem exists_jointLogGammaPolymerSheetLimit
    {I : Type*} [Fintype I] (kind : I → WalkKind) (α : I → ℝ) :
    ∃ (R : ∀ i, ContinuousSHEVersion (walkModelKernelBound (kind i) (α i))
        (polymerSheetSpatialDomain (kind i)))
      (cR : ∀ i ω, Continuous (fun e ↦ (R i).kernel e ω)),
      TendstoInDistribution (fun N ω i ↦ logGammaPolymerSheet N (kind i) (α i) ω) atTop
        (fun ω i ↦ (⟨fun e ↦ (R i).kernel e ω,cR i ω⟩ : C(PolymerSheetEndpoint (kind i),ℝ)))
        (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
  exists_jointLogGammaPolymerSheetLimit_of_tight kind α fun i ↦ isTightMeasureSet_logGammaPolymerSheet (kind i) (α i)

end HalfSpaceKPZ.Polymer
