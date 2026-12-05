module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetGeometricLimit
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles

/-! # Joint subsequential limits of the actual SHE sheet and ranked ensemble -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private abbrev RankedPaths := ℕ → C(ℝ,ℝ)
private abbrev SheetPaths := C(ℝ × ℝ,ℝ)

/-- Joint laws with the actual sheet and ranked ensemble defined on the
same white noise are tight. Any prescribed sheet cluster law occurs in a
joint cluster whose zero-source row is the top ranked path. -/
theorem exists_subseq_oyLargeDurationUnitSheet_jointLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hτ n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (hσ : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure) :
    ∃ (u : ℕ → ℕ) (π : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))), StrictMono u ∧
      Tendsto (fun n ↦ whiteNoiseLaw.toProbabilityMeasure.map
        (fun ω ↦ (oyLargeDurationRankedPaths (G (u n)) ω,Y (u n) ω))) atTop (𝓝 π) ∧
      π.map Prod.snd = σ ∧ ∀ᵐ p ∂π.toMeasure, ∀ x : ℝ, p.2 (0,x) = p.1 0 x := by
  let X (n : ℕ) := oyLargeDurationRankedPaths (G n)
  have mX (n : ℕ) : Measurable (X n) := measurable_oyLargeDurationRankedPaths (G n)
  let Q (n : ℕ) (ω : NoiseTests → ℝ) := (X n ω,Y n ω)
  have mQ (n : ℕ) : Measurable (Q n) := (mX n).prodMk (mY n)
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (Q n)
  have hF (n : ℕ) : (μ n).toMeasure.fst = whiteNoiseLaw.map (X n) :=
    Measure.map_map measurable_fst (mQ n)
  have hS (n : ℕ) : (μ n).toMeasure.snd = whiteNoiseLaw.map (Y n) :=
    Measure.map_map measurable_snd (mQ n)
  have hTight : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure) := by
    apply IsTightMeasureSet.prodMk
    · rw [← Set.range_comp]
      change IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.fst)
      simp_rw [hF]
      exact isTightMeasureSet_oyLargeDurationRankedPaths Z mZ τ hτ hScale G
        (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n))
    · rw [← Set.range_comp]
      change IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.snd)
      simp_rw [hS]
      exact isTightMeasureSet_landscapeUnitSheet_of_crossoverLaw Z mZ (fullSHEAiryCrossoverLaw Z) τ hτ hScale Y hY
  have hCompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,mem_range_self n,rfl⟩
  obtain ⟨π,_,u,hu,hπ⟩ := hCompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨u,π,hu,hπ,?_,?_⟩
  · have hProj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ continuous_snd
    have hSheet : Tendsto (fun n ↦ (μ n).map Prod.snd) atTop (𝓝 σ) := by
      have hEq : (σ.toMeasure.map id).toProbabilityMeasure = σ := by
        apply ProbabilityMeasure.toMeasure_injective
        exact Measure.map_id
      have h := hσ.tendsto
      rw [hEq] at h
      exact h.congr (fun n ↦ by
        apply ProbabilityMeasure.toMeasure_injective
        change whiteNoiseLaw.map (Y n) = _
        exact (hS n).symm)
    exact tendsto_nhds_unique hProj (hSheet.comp hu.tendsto_atTop)
  · let Row : C(ℝ,ℝ × ℝ) := ⟨fun x ↦ (0,x),continuous_const.prodMk continuous_id⟩
    let E : Set (RankedPaths × SheetPaths) := {p | p.2.comp Row = p.1 0}
    have cRow : Continuous (fun p : RankedPaths × SheetPaths ↦ p.2.comp Row) :=
      (ContinuousMap.continuous_precomp Row).comp continuous_snd
    have hClosed : IsClosed E := isClosed_eq cRow ((continuous_apply 0).comp continuous_fst)
    have hZero (n : ℕ) : (μ n).toMeasure Eᶜ = 0 := by
      change (whiteNoiseLaw.map (Q n)) Eᶜ = 0
      rw [Measure.map_apply (mQ n) hClosed.measurableSet.compl]
      have hAE : ∀ᵐ ω ∂whiteNoiseLaw, Q n ω ∈ E := by
        filter_upwards [ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G n) Z,hY n] with ω hXω hYω
        apply ContinuousMap.ext
        intro x
        exact (hYω (0,x)).trans (hXω x).symm
      exact ae_iff.mp hAE
    have hZeroπ : π.toMeasure Eᶜ = 0 := by
      refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ hClosed.isOpen_compl).trans ?_) zero_le
      exact liminf_le_of_frequently_le' (Eventually.of_forall (fun n ↦ (hZero (u n)).le)).frequently
    have hE : ∀ᵐ p ∂π.toMeasure, p ∈ E := ae_iff.mpr hZeroπ
    filter_upwards [hE] with p hp x
    exact congrArg (fun f : C(ℝ,ℝ) ↦ f x) hp

/-- Ranked convergence identifies the ranked marginal of a joint cluster
that realizes the prescribed sheet marginal. -/
theorem exists_subseq_oyLargeDurationUnitSheet_AiryRankedJointLimit_of_rankedConvergence
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hRanked : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
      (𝓝 parabolicAiryRankedProbabilityLaw))
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hτ n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (hσ : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure) :
    ∃ (u : ℕ → ℕ) (π : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))), StrictMono u ∧
      Tendsto (fun n ↦ whiteNoiseLaw.toProbabilityMeasure.map
        (fun ω ↦ (oyLargeDurationRankedPaths (G (u n)) ω,Y (u n) ω))) atTop (𝓝 π) ∧
      π.map Prod.fst = parabolicAiryRankedProbabilityLaw ∧ π.map Prod.snd = σ ∧
      ∀ᵐ p ∂π.toMeasure, ∀ x : ℝ, p.2 (0,x) = p.1 0 x := by
  obtain ⟨u,π,hu,hπ,hSheet,hRow⟩ := exists_subseq_oyLargeDurationUnitSheet_jointLimit
    Z mZ τ hτ hScale G Y mY hY σ hσ
  refine ⟨u,π,hu,hπ,?_,hSheet,hRow⟩
  have hProj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ continuous_fst
  have he (n : ℕ) : ((whiteNoiseLaw.toProbabilityMeasure.map
      (fun ω ↦ (oyLargeDurationRankedPaths (G (u n)) ω,Y (u n) ω))).map Prod.fst) =
      oyLargeDurationRankedProbabilityLaw (G (u n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_fst ((measurable_oyLargeDurationRankedPaths _).prodMk (mY (u n)))
  simp_rw [he] at hProj
  exact tendsto_nhds_unique hProj (hRanked.comp hu.tendsto_atTop)

end HalfSpaceKPZ.Polymer
