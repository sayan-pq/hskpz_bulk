module

public import HalfSpaceKPZ.Polymer.FullSpaceInitialContinuousProfile
public import HalfSpaceKPZ.Polymer.FullSpaceAtomicFromInitialBlocks
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Reduction of exact two-block initial limits to continuous profiles -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_probabilityMeasure_map_terminalProfileMaximum_penalized
    {ι : Type*} [Fintype ι] [Nonempty ι] {δ L R : ℝ} (hδ : 0 ≤ δ)
    (y b : ι → ℝ) (hLR : L ≤ R) (hInto : ∀ i, Icc (y i-δ) (y i+δ) ⊆ Icc L R)
    (ν : ProbabilityMeasure C(ℝ,ℝ)) :
    Tendsto (fun j : ℕ ↦ ν.map (terminalProfileMaximum L R (penalizedBlockProfile δ j y b))) atTop
      (𝓝 (ν.map (terminalBlockMaximum δ y b))) := by
  let H (j : ℕ) := terminalProfileMaximum L R (penalizedBlockProfile δ j y b)
  let A := terminalBlockMaximum δ y b
  have mH (j : ℕ) : Measurable (H j) := (continuous_terminalProfileMaximum ..).measurable
  have mA : Measurable A := (continuous_terminalBlockMaximum δ y b).measurable
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h₁ (n) : (∫ z, g z ∂(ν.map (H n) : Measure ℝ)) = ∫ f, g (H n f) ∂(ν : Measure C(ℝ,ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (mH n).aemeasurable g.continuous.aestronglyMeasurable]
  have h₂ : (∫ z, g z ∂(ν.map A : Measure ℝ)) = ∫ f, g (A f) ∂(ν : Measure C(ℝ,ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map mA.aemeasurable g.continuous.aestronglyMeasurable]
  change Tendsto (fun n ↦ ∫ z, g z ∂(ν.map (H n) : Measure ℝ)) atTop (𝓝 (∫ z, g z ∂(ν.map A : Measure ℝ)))
  simp_rw [h₁,h₂]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖g‖) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n ↦ (g.measurable.comp (mH n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ ae_of_all _ fun f ↦ g.norm_coe_le_norm (H n f)
  · exact ae_of_all _ fun f ↦ g.continuous.continuousAt.tendsto.comp
      ((tendsto_terminalProfileMaximum_penalizedBlocks hδ y b hLR hInto f).comp tendsto_natCast_atTop_atTop)

/-- Compact-open precompactness turns scalar tests of the continuous
penalized profiles into the exact fixed-width block test. -/
theorem tendsto_probabilityMeasure_map_terminalBlockLogPartition_of_penalizedProfiles
    {ι : Type*} [Fintype ι] [Nonempty ι] {δ L R : ℝ} (hδ : 0 < δ)
    (y b : ι → ℝ) (hLR : L < R) (hInto : ∀ i, Icc (y i-δ) (y i+δ) ⊆ Icc L R)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {μ : ℕ → ProbabilityMeasure C(ℝ,ℝ)} {ν : ProbabilityMeasure C(ℝ,ℝ)}
    (hC : IsCompact (closure (range μ)))
    (hProfiles : ∀ j : ℕ, Tendsto (fun n ↦ (μ n).map
      (terminalProfileLogPartition (β n) L R (penalizedBlockProfile δ j y b))) atTop
        (𝓝 (ν.map (terminalProfileMaximum L R (penalizedBlockProfile δ j y b))))) :
    Tendsto (fun n ↦ (μ n).map (terminalBlockLogPartition (β n) δ y b)) atTop
      (𝓝 (ν.map (terminalBlockMaximum δ y b))) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ,_,ms,hms,hρ⟩ := hC.tendsto_subseq (x := μ ∘ ns) (fun n ↦ subset_closure (mem_range_self (ns n)))
  let u := ns ∘ ms
  have hu : Tendsto u atTop atTop := hns.comp hms.tendsto_atTop
  have hU : Tendsto (fun n ↦ μ (u n)) atTop (𝓝 ρ) := hρ
  let H (j : ℕ) := terminalProfileMaximum L R (penalizedBlockProfile δ j y b)
  have hHard (j : ℕ) : ρ.map (H j) = ν.map (H j) :=
    tendsto_nhds_unique
      (tendsto_probabilityMeasure_map_terminalProfileLogPartition (hβ.comp hu) hLR
        (penalizedBlockProfile δ j y b) hU) ((hProfiles j).comp hu)
  have hR := tendsto_probabilityMeasure_map_terminalProfileMaximum_penalized hδ.le y b hLR.le hInto ρ
  have hN := tendsto_probabilityMeasure_map_terminalProfileMaximum_penalized hδ.le y b hLR.le hInto ν
  have hEq : ρ.map (terminalBlockMaximum δ y b) = ν.map (terminalBlockMaximum δ y b) :=
    tendsto_nhds_unique (hR.congr hHard) hN
  refine ⟨ms,?_⟩
  change Tendsto (fun n ↦ (μ (u n)).map (terminalBlockLogPartition (β (u n)) δ y b)) atTop _
  rw [← hEq]
  exact tendsto_probabilityMeasure_map_terminalBlockLogPartition (hβ.comp hu) hδ y b hU

/-- Exact connected-support source test: the physical scalar SHE
started from a compact interval carrying the prescribed logarithmic
profile converges to the corresponding Airy variational value. -/
@[expose] def FullSHEInitialContinuousProfileLimit (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (L R : ℝ) (h : C(ℝ,ℝ)) : Prop :=
  TendstoInDistribution (fun n ↦ fullSHEContinuousInitialReward Z (hT n) L R h) atTop
    (terminalProfileMaximum L R h) (fun _ ↦ whiteNoiseLaw)
      (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ))

/-- On any prescribed sequence of positive block widths, it suffices
to prove the connected-support test at integer penalty strengths. -/
theorem fullSHEInitialBlockLimit_of_continuousProfiles
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (y b : ι → ℝ) (L R : ℕ → ℝ)
    (hLR : ∀ j, L j < R j) (hInto : ∀ j i, Icc (y i-δ j) (y i+δ j) ⊆ Icc (L j) (R j))
    (hProfiles : ∀ j k : ℕ, FullSHEInitialContinuousProfileLimit Z T hT (L j) (R j)
      (penalizedBlockProfile (δ j) k y b)) : FullSHEInitialBlockLimit Z T hT δ y b := by
  choose Y mY hY using fun n ↦ exists_measurable_landscapeSHEHeight Z mZ (hT n)
  let C₀ : C(ℝ,SHEEndpointDomain univ) := ⟨narrowWedgeLandscapeEndpoint,by unfold narrowWedgeLandscapeEndpoint; fun_prop⟩
  let E (f : C(SHEEndpointDomain univ,ℝ)) := f.comp C₀
  have hE : Continuous E := ContinuousMap.continuous_precomp C₀
  let X (n : ℕ) := E ∘ Y n
  have mX (n) : Measurable (X n) := hE.measurable.comp (mY n)
  have hX (n) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z, X n ω z = landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint z) ω :=
    (hY n).mono fun _ hω z ↦ hω (C₀ z)
  have hTight : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (X n)) := by
    apply ((isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw Z mZ hLaw T hT hScale Y mY hY).map hE).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨whiteNoiseLaw.map (Y n),mem_range_self n,Measure.map_map hE.measurable (mY n)⟩
  let P (n : ℕ) : ProbabilityMeasure C(ℝ,ℝ) :=
    ⟨whiteNoiseLaw.map (X n),(Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).mpr inferInstance⟩
  have hC : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  let β (n : ℕ) := landscapeSHEInverseTemperature (T n)
  let ν := parabolicAiryTopLinePathProbability
  have hβ : Tendsto β atTop atTop := tendsto_landscapeSHEInverseTemperature.comp hScale
  unfold FullSHEInitialBlockLimit
  intro j
  have hB (k : ℕ) : Tendsto (fun n ↦ (P n).map
      (terminalProfileLogPartition (β n) (L j) (R j) (penalizedBlockProfile (δ j) k y b))) atTop
      (𝓝 (ν.map (terminalProfileMaximum (L j) (R j) (penalizedBlockProfile (δ j) k y b)))) := by
    have h := (hProfiles j k).tendsto
    convert h using 2 with n
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact (map_fullSHEContinuousInitialReward_eq_map_terminalProfileLogPartition Z mZ (hT n) (hLR j)
        (penalizedBlockProfile (δ j) k y b) (X n) (mX n) (hX n)).symm
    · rfl
  have hL := tendsto_probabilityMeasure_map_terminalBlockLogPartition_of_penalizedProfiles
    (hδ j) y b (hLR j) (hInto j) hβ hC hB
  refine ⟨fun n ↦ (measurable_fullSHEInitialBlockReward Z mZ (hT n) (δ j) y b).aemeasurable,
    (continuous_terminalBlockMaximum (δ j) y b).measurable.aemeasurable,?_⟩
  convert hL using 2 with n
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_fullSHEInitialBlockReward_eq_map_terminalBlockLogPartition Z mZ (hT n) (hδ j) y b
      (X n) (mX n) (hX n)
  · rfl

/-- The two-terminal covariance needs only deterministic continuous
profiles on the one enclosing interval. Two limits are taken in their
stated order: first duration at fixed width and penalty, then penalty
strength and block width. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_of_penalizedProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (y b : Fin 2 → ℝ) (hy : y 0 < y 1)
    (hProfiles : ∀ j k : ℕ, FullSHEInitialContinuousProfileLimit Z T hT
      (y 0-twoBlockRadius y j) (y 1+twoBlockRadius y j)
      (penalizedBlockProfile (twoBlockRadius y j) k y b)) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i)) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
  apply tendsto_fullSHEAtomicLaplace_two_covariance_of_disjoint_initialBlocks Z mZ hLaw T hT hScale y b hy
  refine fullSHEInitialBlockLimit_of_continuousProfiles Z mZ hLaw T hT hScale
    (twoBlockRadius y) (twoBlockRadius_pos hy) y b (fun j ↦ y 0-twoBlockRadius y j)
    (fun j ↦ y 1+twoBlockRadius y j) ?_ ?_ hProfiles
  · intro j
    linarith [twoBlockRadius_pos hy j]
  · intro j i x hx
    fin_cases i
    · change x ∈ Icc (y 0-twoBlockRadius y j) (y 0+twoBlockRadius y j) at hx
      exact ⟨hx.1,hx.2.trans (by linarith)⟩
    · change x ∈ Icc (y 1-twoBlockRadius y j) (y 1+twoBlockRadius y j) at hx
      exact ⟨(by linarith : y 0-twoBlockRadius y j ≤ y 1-twoBlockRadius y j).trans hx.1,hx.2⟩

end HalfSpaceKPZ.Polymer
