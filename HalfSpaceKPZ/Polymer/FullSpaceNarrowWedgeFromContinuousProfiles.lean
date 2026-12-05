module

public import HalfSpaceKPZ.Polymer.FullSpaceBlockLimitFromContinuousProfiles
import HalfSpaceKPZ.Polymer.AiryTopLinePathLaw

/-! # A connected-support initial-data criterion for the entire narrow-wedge limit -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scalar source theorem need only handle continuous finite log
profiles on one compact interval. The profile is truncated to zero
physical density outside that interval. -/
@[expose] def FullSHECompactLipschitzInitialProfileLaw (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) : Prop :=
  ∀ (L R : ℝ), L < R → ∀ (h : C(ℝ,ℝ)), (∃ K : NNReal, LipschitzWith K h) →
    FullSHEInitialContinuousProfileLimit Z T hT L R h

/-- The scalar fixed-point tests needed for finite atoms are the upper
envelopes of finitely many equal-width plateaus with linear penalties
away from each plateau, restricted to their enclosing interval. -/
@[expose] def FullSHEPenalizedBlockProfileLaw (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) : Prop :=
  ∀ (s : Finset ℝ) (hs : s.Nonempty) (b : s → ℝ) (j k : ℕ),
    let δ := 1/((j:ℝ)+1)
    FullSHEInitialContinuousProfileLimit Z T hT (s.min' hs-δ) (s.max' hs+δ)
      (@penalizedBlockProfile (↑s : Type) inferInstance hs.to_subtype δ k (fun i : s ↦ (i:ℝ)) b)

/-- For every finite atomic test, enclose its positive-width blocks
in one interval and use the scalar initial-profile limits at fixed integer
penalties. -/
theorem fullSHENarrowWedgeAtomicLimit_of_penalizedBlockProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hScale : Tendsto T atTop atTop) (hProfiles : FullSHEPenalizedBlockProfileLaw Z T hT) :
    FullSHENarrowWedgeAtomicLimit Z T hT := by
  intro s inst b
  let y (i : s) : ℝ := i
  let δ (j : ℕ) : ℝ := 1/((j : ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hs : s.Nonempty := ⟨y (Classical.choice inst),(Classical.choice inst).property⟩
  let L (j : ℕ) := s.min' hs-δ j
  let R (j : ℕ) := s.max' hs+δ j
  have hLR (j : ℕ) : L j < R j := by
    dsimp only [L,R]
    linarith only [hpos j,s.min'_le _ (s.max'_mem hs)]
  have hInto (j : ℕ) (i : s) : Icc (y i-δ j) (y i+δ j) ⊆ Icc (L j) (R j) := by
    intro x hx
    exact ⟨(sub_le_sub_right (s.min'_le _ i.property) _).trans hx.1,
      hx.2.trans (add_le_add_left (s.le_max' _ i.property) _)⟩
  apply tendstoInDistribution_fullSHEAtomicTerminalReward_of_initialBlocks Z mZ hLaw T hT hScale hδ hpos y b
  refine fullSHEInitialBlockLimit_of_continuousProfiles Z mZ hLaw T hT hScale δ hpos y b L R hLR hInto ?_
  intro j k
  exact hProfiles s hs b j k

/-- Compact Lipschitz initial-profile limits imply all the explicit
penalized scalar tests. -/
theorem fullSHEPenalizedBlockProfileLaw_of_compactLipschitzInitialProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hProfiles : FullSHECompactLipschitzInitialProfileLaw Z T hT) : FullSHEPenalizedBlockProfileLaw Z T hT := by
  intro s hs b j k δ
  have hδ : 0 < δ := by unfold δ; positivity
  have hLR : s.min' hs-δ < s.max' hs+δ := by
    linarith only [hδ,s.min'_le _ (s.max'_mem hs)]
  have : Nonempty (↑s : Type) := hs.to_subtype
  exact hProfiles _ _ hLR _
    ⟨_,lipschitzWith_penalizedBlockProfile _ (Nat.cast_nonneg k) (fun i : s ↦ (i:ℝ)) b⟩

theorem fullSHENarrowWedgeAtomicLimit_of_compactLipschitzInitialProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hScale : Tendsto T atTop atTop) (hProfiles : FullSHECompactLipschitzInitialProfileLaw Z T hT) :
    FullSHENarrowWedgeAtomicLimit Z T hT :=
  fullSHENarrowWedgeAtomicLimit_of_penalizedBlockProfiles Z mZ hLaw T hT hScale
    (fullSHEPenalizedBlockProfileLaw_of_compactLipschitzInitialProfiles Z T hT hProfiles)

/-- The scalar connected-support source law yields compact-open
convergence to the exact continuous parabolic Airy top-line law. -/
theorem exists_tendstoInDistribution_narrowWedgeProfile_of_penalizedBlockProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hScale : Tendsto T atTop atTop) (hProfiles : FullSHEPenalizedBlockProfileLaw Z T hT) :
    ∃ X : ℕ → (NoiseTests → ℝ) → C(ℝ,ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
        landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω) ∧
      TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw)
        (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)) := by
  obtain ⟨X,mX,hX,ν,hν,hD⟩ := exists_tendstoInDistribution_narrowWedgeProfile_of_atomicLimit Z mZ hLaw T hT hScale
    (fullSHENarrowWedgeAtomicLimit_of_penalizedBlockProfiles Z mZ hLaw T hT hScale hProfiles)
  have hEq : (ν : Measure C(ℝ,ℝ)) = (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)) :=
    existsUnique_parabolicAiryTopLinePathLaw.unique ⟨inferInstance,hν⟩
      ⟨inferInstance,map_parabolicAiryTopLinePathProbability_coe⟩
  have hEq' : ν = parabolicAiryTopLinePathProbability := ProbabilityMeasure.toMeasure_injective hEq
  subst ν
  exact ⟨X,mX,hX,hD⟩

theorem exists_tendstoInDistribution_narrowWedgeProfile_of_compactLipschitzInitialProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hScale : Tendsto T atTop atTop) (hProfiles : FullSHECompactLipschitzInitialProfileLaw Z T hT) :
    ∃ X : ℕ → (NoiseTests → ℝ) → C(ℝ,ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
        landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω) ∧
      TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw)
        (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)) :=
  exists_tendstoInDistribution_narrowWedgeProfile_of_penalizedBlockProfiles Z mZ hLaw T hT hScale
    (fullSHEPenalizedBlockProfileLaw_of_compactLipschitzInitialProfiles Z T hT hProfiles)

/-- With the exact top-line limit, the time-reflected physical scalar
tests converge for every continuous finite profile on a compact interval. -/
theorem fullSHEInitialContinuousProfileLimit_of_narrowWedgeProfile
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(ℝ,ℝ)) (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
      landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω)
    (hD : TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw)
      (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)))
    {L R : ℝ} (hLR : L < R) (h : C(ℝ,ℝ)) : FullSHEInitialContinuousProfileLimit Z T hT L R h := by
  let μ (n : ℕ) := (whiteNoiseLaw.map (X n)).toProbabilityMeasure
  let ν := parabolicAiryTopLinePathProbability
  have hμ : Tendsto μ atTop (𝓝 ν) := by
    convert hD.tendsto using 2
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id.symm
  have hβ : Tendsto (fun n ↦ landscapeSHEInverseTemperature (T n)) atTop atTop :=
    tendsto_landscapeSHEInverseTemperature.comp hScale
  have hV := tendsto_probabilityMeasure_map_terminalProfileLogPartition hβ hLR h hμ
  refine ⟨fun n ↦ (measurable_fullSHEContinuousInitialReward Z mZ (hT n) L R h).aemeasurable,
    (continuous_terminalProfileMaximum L R h).measurable.aemeasurable,?_⟩
  convert hV using 2 with n
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_fullSHEContinuousInitialReward_eq_map_terminalProfileLogPartition Z mZ (hT n) hLR h (X n) (mX n) (hX n)
  · rfl

/-- The explicit plateau tests are equivalent to convergence for all
compact Lipschitz initial profiles. -/
theorem fullSHECompactLipschitzInitialProfileLaw_iff_penalizedBlockProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hScale : Tendsto T atTop atTop) :
    FullSHECompactLipschitzInitialProfileLaw Z T hT ↔ FullSHEPenalizedBlockProfileLaw Z T hT := by
  refine ⟨fullSHEPenalizedBlockProfileLaw_of_compactLipschitzInitialProfiles Z T hT,?_⟩
  intro hProfiles L R hLR h _
  obtain ⟨X,mX,hX,hD⟩ := exists_tendstoInDistribution_narrowWedgeProfile_of_penalizedBlockProfiles Z mZ hLaw T hT hScale hProfiles
  exact fullSHEInitialContinuousProfileLimit_of_narrowWedgeProfile Z mZ T hT hScale X mX hX hD hLR h

end HalfSpaceKPZ.Polymer
