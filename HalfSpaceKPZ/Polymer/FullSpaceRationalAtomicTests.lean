module

public import HalfSpaceKPZ.Polymer.FullSpaceNarrowWedgeFromContinuousProfiles
public import HalfSpaceKPZ.Polymer.KPZRankedLargeDuration
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Countable evaluation tests for the narrow-wedge fixed-point input -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Scalar fixed-point tests with rational terminal coordinates and rational
log rewards. Finite indexing also permits repeated terminal coordinates. -/
@[expose] def FullSHENarrowWedgeRationalAtomicLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y b : ι → ℚ),
    TendstoInDistribution
      (fun n ↦ fullSHEAtomicTerminalReward Z (hτ n) (fun i ↦ (y i:ℝ)) (fun i ↦ (b i:ℝ))) atTop
      (fun f : ℝ → ℝ ↦ finiteTerminalMaximum (fun i ↦ f (y i:ℝ)-(b i:ℝ)))
      (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw

private theorem exists_tendsto_rationalArray {ι : Type*} (y : ι → ℝ) :
    ∃ q : ℕ → ι → ℚ, ∀ i, Tendsto (fun n ↦ (q n i:ℝ)) atTop (𝓝 (y i)) := by
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have h (n : ℕ) (i : ι) : ∃ q : ℚ, y i-r n < (q:ℝ) ∧ (q:ℝ) < y i+r n :=
    exists_rat_btwn (by linarith only [hr n])
  choose q hLow hUp using h
  have hR : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨q,fun i ↦ ?_⟩
  have hL : Tendsto (fun n ↦ y i-r n) atTop (𝓝 (y i)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hR
  have hU : Tendsto (fun n ↦ y i+r n) atTop (𝓝 (y i)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun n ↦ (hLow n i).le) (fun n ↦ (hUp n i).le)

private def narrowWedgePathAtomMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (y b : ι → ℝ) (f : C(ℝ,ℝ)) : ℝ := finiteTerminalMaximum (fun i ↦ f (y i)-b i)

private theorem measurable_narrowWedgePathAtomMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (y b : ι → ℝ) :
    Measurable (narrowWedgePathAtomMaximum y b) :=
  continuous_finiteTerminalMaximum.measurable.comp
    (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (y i)).sub_const (b i))

private theorem map_narrowWedgePathAtomMaximum_eq_of_rational {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν₀ ν₁ : ProbabilityMeasure C(ℝ,ℝ))
    (h : ∀ y b : ι → ℚ, ν₀.toMeasure.map (narrowWedgePathAtomMaximum (fun i ↦ (y i:ℝ)) (fun i ↦ (b i:ℝ))) =
      ν₁.toMeasure.map (narrowWedgePathAtomMaximum (fun i ↦ (y i:ℝ)) (fun i ↦ (b i:ℝ)))) (y b : ι → ℝ) :
    ν₀.toMeasure.map (narrowWedgePathAtomMaximum y b) = ν₁.toMeasure.map (narrowWedgePathAtomMaximum y b) := by
  obtain ⟨q,hq⟩ := exists_tendsto_rationalArray y
  obtain ⟨r,hr⟩ := exists_tendsto_rationalArray b
  let A (n : ℕ) := narrowWedgePathAtomMaximum (fun i ↦ (q n i:ℝ)) (fun i ↦ (r n i:ℝ))
  let B := narrowWedgePathAtomMaximum y b
  have hLim (ν : ProbabilityMeasure C(ℝ,ℝ)) : TendstoInDistribution A atTop B (fun _ ↦ ν.toMeasure) ν.toMeasure := by
    apply tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (measurable_narrowWedgePathAtomMaximum _ _).aemeasurable)
      (measurable_narrowWedgePathAtomMaximum _ _).aemeasurable
    apply ae_of_all
    intro f
    exact continuous_finiteTerminalMaximum.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i ↦
      (f.continuous.continuousAt.tendsto.comp (hq i)).sub (hr i))
  have hD₀ := (hLim ν₀).tendsto
  have hD₁ := (hLim ν₁).tendsto
  have he (n : ℕ) : (ν₀.toMeasure.map (A n)).toProbabilityMeasure = (ν₁.toMeasure.map (A n)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    exact h (q n) (r n)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hD₀.congr he) hD₁)

/-- Compact-open tightness transfers the scalar limit from rational
queries and rewards to every finite real terminal test. -/
theorem fullSHENarrowWedgeAtomicLimit_of_rationalAtomicLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (hAtomic : FullSHENarrowWedgeRationalAtomicLimit Z τ hτ) : FullSHENarrowWedgeAtomicLimit Z τ hτ := by
  intro s iNe b
  let G (n : ℕ) := Classical.choice (nonempty_oyGaussianRankedPathVersion (hτ n))
  let X (n : ℕ) (ω : NoiseTests → ℝ) := oyLargeDurationRankedPaths (G n) ω 0
  have mX (n : ℕ) : Measurable (X n) := (measurable_pi_apply 0).comp (measurable_oyLargeDurationRankedPaths _)
  have hX (n : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
      landscapeSHEHeight Z (hτ n) (narrowWedgeLandscapeEndpoint y) ω :=
    ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G n) Z
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (X n)
  have hTight := isTightMeasureSet_oyLargeDurationRankedPaths_top Z mZ τ hτ hScale G
  have hCompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,mem_range_self n,rfl⟩
  let y (i : s) : ℝ := i
  let Φ (y' b' : s → ℝ) (f : ℝ → ℝ) := finiteTerminalMaximum (fun i ↦ f (y' i)-b' i)
  have mΦ (y' b' : s → ℝ) : Measurable (Φ y' b') := continuous_finiteTerminalMaximum.measurable.comp
    (Measurable.of_eval fun i ↦ (show Measurable (fun f : ℝ → ℝ ↦ f (y' i)) from
      measurable_pi_apply (y' i)).sub_const (b' i))
  have hAiry (y' b' : s → ℝ) : parabolicAiryTopLineProcessLaw.map (Φ y' b') =
      parabolicAiryTopLinePathProbability.toMeasure.map (narrowWedgePathAtomMaximum y' b') := by
    rw [← map_parabolicAiryTopLinePathProbability_coe,Measure.map_map (mΦ y' b')
      (Measurable.of_eval ContinuousMap.measurable_eval)]
    rfl
  refine ⟨fun n ↦ (measurable_fullSHEAtomicTerminalReward Z mZ (hτ n) y b).aemeasurable,(mΦ y b).aemeasurable,?_⟩
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨ν,_,v,hv,hν⟩ := hCompact.tendsto_subseq (x := μ ∘ u)
    (fun n ↦ subset_closure (mem_range_self (u n)))
  let w := u ∘ v
  have hw := hu.comp hv.tendsto_atTop
  have hWeak : TendstoInDistribution (X ∘ w) atTop id (fun _ ↦ whiteNoiseLaw) ν.toMeasure := by
    refine ⟨fun n ↦ (mX (w n)).aemeasurable,measurable_id.aemeasurable,?_⟩
    have hId : (ν.toMeasure.map id).toProbabilityMeasure = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    rw [hId]
    exact hν
  have hAtom (y' b' : s → ℝ) := tendstoInDistribution_fullSHEAtomicTerminalReward_of_profile
    Z mZ (τ ∘ w) (fun n ↦ hτ (w n)) (hScale.comp hw) (fun n ↦ hX (w n)) hWeak y' b'
  have hRational (y' b' : s → ℚ) : ν.toMeasure.map (narrowWedgePathAtomMaximum (fun i ↦ (y' i:ℝ)) (fun i ↦ (b' i:ℝ))) =
      parabolicAiryTopLinePathProbability.toMeasure.map (narrowWedgePathAtomMaximum (fun i ↦ (y' i:ℝ)) (fun i ↦ (b' i:ℝ))) := by
    have h := hAtomic (↑s : Type) y' b'
    have hR : TendstoInDistribution
        (fun n ↦ fullSHEAtomicTerminalReward Z (hτ (w n)) (fun i ↦ (y' i:ℝ)) (fun i ↦ (b' i:ℝ))) atTop
        (Φ (fun i ↦ (y' i:ℝ)) (fun i ↦ (b' i:ℝ))) (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw :=
      ⟨fun n ↦ h.forall_aemeasurable (w n),h.aemeasurable_limit,h.tendsto.comp hw⟩
    rw [← hAiry]
    exact tendstoInDistribution_unique _ (hAtom (fun i ↦ (y' i:ℝ)) (fun i ↦ (b' i:ℝ))) hR
  have he := map_narrowWedgePathAtomMaximum_eq_of_rational ν parabolicAiryTopLinePathProbability hRational y b
  rw [← hAiry] at he
  refine ⟨v,?_⟩
  have hLim := (hAtom y b).tendsto
  have hEq : ((ν.toMeasure.map (narrowWedgePathAtomMaximum y b)).toProbabilityMeasure) =
      (parabolicAiryTopLineProcessLaw.map (Φ y b)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    exact he
  change Tendsto _ atTop (𝓝 (ν.toMeasure.map (narrowWedgePathAtomMaximum y b)).toProbabilityMeasure) at hLim
  rw [hEq] at hLim
  exact hLim

/-- It suffices to establish the positive-width scalar source tests with
rational block centers, rewards, radii and enclosing supports. -/
@[expose] def FullSHERationalPenalizedBlockProfileLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y b : ι → ℚ) (j k : ℕ),
    let δ : ℚ := 1/((j:ℚ)+1)
    FullSHEInitialContinuousProfileLimit Z τ hτ
      ((Finset.univ.inf' Finset.univ_nonempty y-δ:ℚ):ℝ)
      ((Finset.univ.sup' Finset.univ_nonempty y+δ:ℚ):ℝ)
      (penalizedBlockProfile (δ:ℝ) k (fun i ↦ (y i:ℝ)) (fun i ↦ (b i:ℝ)))

/-- Rational finite block profiles suffice to compute the rational atomic
terminal tests by shrinking the initial blocks after the duration limit. -/
theorem fullSHENarrowWedgeRationalAtomicLimit_of_rationalPenalizedBlockProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (hLaw : FullSHEAiryCrossoverLaw Z) (hProfiles : FullSHERationalPenalizedBlockProfileLaw Z τ hτ) :
    FullSHENarrowWedgeRationalAtomicLimit Z τ hτ := by
  intro ι iF iN y b
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (j : ℕ) : 0 < δ j := by unfold δ; positivity
  let lo : ℚ := Finset.univ.inf' Finset.univ_nonempty y
  let hi : ℚ := Finset.univ.sup' Finset.univ_nonempty y
  have hLo (i : ι) : (lo:ℝ) ≤ (y i:ℝ) := by exact_mod_cast Finset.inf'_le y (Finset.mem_univ i)
  have hHi (i : ι) : (y i:ℝ) ≤ (hi:ℝ) := by exact_mod_cast Finset.le_sup' y (Finset.mem_univ i)
  let L (j : ℕ) := (lo:ℝ)-δ j
  let R (j : ℕ) := (hi:ℝ)+δ j
  have hLR (j : ℕ) : L j < R j := by
    let i := Classical.choice iN
    dsimp only [L,R]
    linarith only [hLo i,hHi i,hpos j]
  have hInto (j : ℕ) (i : ι) : Icc ((y i:ℝ)-δ j) ((y i:ℝ)+δ j) ⊆ Icc (L j) (R j) :=
    Icc_subset_Icc (sub_le_sub_right (hLo i) _) (add_le_add (hHi i) le_rfl)
  apply tendstoInDistribution_fullSHEAtomicTerminalReward_of_initialBlocks Z mZ hLaw τ hτ hScale hδ hpos
  refine fullSHEInitialBlockLimit_of_continuousProfiles Z mZ hLaw τ hτ hScale δ hpos _ _ L R hLR hInto ?_
  intro j k
  simpa only [L,R,lo,hi,δ,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hProfiles ι y b j k

/-- The countable family of rational scalar block data suffices for the
usual compact Lipschitz initial-profile source limit. -/
theorem fullSHECompactLipschitzInitialProfileLaw_of_rationalPenalizedBlockProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (hLaw : FullSHEAiryCrossoverLaw Z) (hProfiles : FullSHERationalPenalizedBlockProfileLaw Z τ hτ) :
    FullSHECompactLipschitzInitialProfileLaw Z τ hτ := by
  have h := fullSHENarrowWedgeAtomicLimit_of_rationalAtomicLimit Z mZ τ hτ hScale
    (fullSHENarrowWedgeRationalAtomicLimit_of_rationalPenalizedBlockProfiles Z mZ τ hτ hScale hLaw hProfiles)
  obtain ⟨X,mX,hX,ν,hν,hD⟩ := exists_tendstoInDistribution_narrowWedgeProfile_of_atomicLimit
    Z mZ hLaw τ hτ hScale h
  have he : ν = parabolicAiryTopLinePathProbability := by
    apply ProbabilityMeasure.toMeasure_injective
    exact existsUnique_parabolicAiryTopLinePathLaw.unique ⟨inferInstance,hν⟩
      ⟨inferInstance,map_parabolicAiryTopLinePathProbability_coe⟩
  subst ν
  intro L R hLR h _
  exact fullSHEInitialContinuousProfileLimit_of_narrowWedgeProfile Z mZ τ hτ hScale X mX hX hD hLR h

/-- The rational block-profile tests and the compact Lipschitz initial-data
limit are equivalent for the actual full-space SHE. -/
theorem fullSHECompactLipschitzInitialProfileLaw_iff_rationalPenalizedBlockProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    FullSHECompactLipschitzInitialProfileLaw Z τ hτ ↔ FullSHERationalPenalizedBlockProfileLaw Z τ hτ := by
  refine ⟨?_,fullSHECompactLipschitzInitialProfileLaw_of_rationalPenalizedBlockProfiles Z mZ τ hτ hScale hLaw⟩
  intro h ι iF iN y b j k δ
  let lo : ℚ := Finset.univ.inf' Finset.univ_nonempty y
  let hi : ℚ := Finset.univ.sup' Finset.univ_nonempty y
  let i := Classical.choice iN
  have hLo : lo ≤ y i := Finset.inf'_le y (Finset.mem_univ i)
  have hHi : y i ≤ hi := Finset.le_sup' y (Finset.mem_univ i)
  have hδ : 0 < δ := by unfold δ; positivity
  have hLR : ((lo-δ:ℚ):ℝ) < ((hi+δ:ℚ):ℝ) := by
    exact_mod_cast (show lo-δ < hi+δ by linarith only [hLo,hHi,hδ])
  exact h _ _ hLR _ ⟨_,lipschitzWith_penalizedBlockProfile _ (Nat.cast_nonneg k)
    (fun i ↦ (y i:ℝ)) (fun i ↦ (b i:ℝ))⟩

end HalfSpaceKPZ.Polymer
