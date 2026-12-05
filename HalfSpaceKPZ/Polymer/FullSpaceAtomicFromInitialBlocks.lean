module

public import HalfSpaceKPZ.Polymer.FullSpaceInitialBlockReward
public import HalfSpaceKPZ.Polymer.FullSpaceAtomicLaplaceEquivalence
public import HalfSpaceKPZ.Polymer.AiryTopLinePathLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Atomic narrow-wedge tests from one-point deterministic initial data -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_probabilityMeasure_map_terminalBlockMaximum_shrinking
    {ι : Type*} [Fintype ι] [Nonempty ι] {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hpos : ∀ n, 0<δ n) (y b : ι → ℝ) (ν : ProbabilityMeasure C(ℝ,ℝ)) :
    Tendsto (fun n ↦ ν.map (terminalBlockMaximum (δ n) y b)) atTop
      (𝓝 (ν.map (fun f ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i)))) := by
  let H (n : ℕ) := terminalBlockMaximum (δ n) y b
  let A (f : C(ℝ,ℝ)) := finiteTerminalMaximum (fun i ↦ f (y i)-b i)
  have mH (n) : Measurable (H n) := (continuous_terminalBlockMaximum (δ n) y b).measurable
  have hA : Continuous A := continuous_finiteTerminalMaximum.comp
    (continuous_pi fun i ↦ (continuous_eval_const (y i)).sub continuous_const)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h₁ (n) : (∫ z, g z ∂(ν.map (H n) : Measure ℝ)) = ∫ f, g (H n f) ∂(ν : Measure C(ℝ,ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (mH n).aemeasurable g.continuous.aestronglyMeasurable]
  have h₂ : (∫ z, g z ∂(ν.map A : Measure ℝ)) = ∫ f, g (A f) ∂(ν : Measure C(ℝ,ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hA.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  change Tendsto (fun n ↦ ∫ z, g z ∂(ν.map (H n) : Measure ℝ)) atTop
    (𝓝 (∫ z, g z ∂(ν.map A : Measure ℝ)))
  simp_rw [h₁,h₂]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖g‖) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n ↦ (g.measurable.comp (mH n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ ae_of_all _ fun f ↦ g.norm_coe_le_norm (H n f)
  · exact ae_of_all _ fun f ↦ g.continuous.continuousAt.tendsto.comp
      (tendsto_terminalBlockMaximum_shrinking hδ (Eventually.of_forall fun n ↦ (hpos n).le) y b f)

/-- Compact-open relative compactness and scalar tests at shrinking
positive-width intervals determine the limit of the corresponding
point-atom maximum. The duration limit is taken at each fixed width. -/
theorem tendsto_probabilityMeasure_map_terminalAtomMaximum_of_blocks
    {ι : Type*} [Fintype ι] [Nonempty ι] (y b : ι → ℝ)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0<δ j)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {μ : ℕ → ProbabilityMeasure C(ℝ,ℝ)} {ν : ProbabilityMeasure C(ℝ,ℝ)}
    (hC : IsCompact (closure (range μ)))
    (hBlocks : ∀ j, Tendsto (fun n ↦ (μ n).map (terminalBlockLogPartition (β n) (δ j) y b))
      atTop (𝓝 (ν.map (terminalBlockMaximum (δ j) y b)))) :
    Tendsto (fun n ↦ (μ n).map (fun f ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i))) atTop
      (𝓝 (ν.map (fun f ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i)))) := by
  let A (f : C(ℝ,ℝ)) := finiteTerminalMaximum (fun i ↦ f (y i)-b i)
  have hA : Continuous A := continuous_finiteTerminalMaximum.comp
    (continuous_pi fun i ↦ (continuous_eval_const (y i)).sub continuous_const)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ,_,ms,hms,hρ⟩ := hC.tendsto_subseq (x := μ ∘ ns) (fun n ↦ subset_closure (mem_range_self (ns n)))
  let u := ns ∘ ms
  have hu : Tendsto u atTop atTop := hns.comp hms.tendsto_atTop
  have hU : Tendsto (fun n ↦ μ (u n)) atTop (𝓝 ρ) := hρ
  have hHard (j) : ρ.map (terminalBlockMaximum (δ j) y b)=ν.map (terminalBlockMaximum (δ j) y b) :=
    tendsto_nhds_unique (tendsto_probabilityMeasure_map_terminalBlockLogPartition (hβ.comp hu) (hpos j) y b hU)
      ((hBlocks j).comp hu)
  have hR := tendsto_probabilityMeasure_map_terminalBlockMaximum_shrinking hδ hpos y b ρ
  have hN := tendsto_probabilityMeasure_map_terminalBlockMaximum_shrinking hδ hpos y b ν
  have hEq : ρ.map A = ν.map A := tendsto_nhds_unique (hR.congr hHard) hN
  refine ⟨ms,?_⟩
  change Tendsto (fun n ↦ (μ (u n)).map A) atTop (𝓝 (ν.map A))
  rw [← hEq]
  exact (ProbabilityMeasure.continuous_map hA).continuousAt.tendsto.comp hU

/-- The exact continuous parabolic Airy top-line probability law. -/
def parabolicAiryTopLinePathProbability : ProbabilityMeasure C(ℝ,ℝ) :=
  ⟨Classical.choose existsUnique_parabolicAiryTopLinePathLaw.exists,
    (Classical.choose_spec existsUnique_parabolicAiryTopLinePathLaw.exists).1⟩

theorem map_parabolicAiryTopLinePathProbability_coe :
    (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ)).map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) =
      parabolicAiryTopLineProcessLaw :=
  (Classical.choose_spec existsUnique_parabolicAiryTopLinePathLaw.exists).2

/-- The scalar fixed-width initial-data tests sufficient for a given
finite atomic limit. All source intervals have deterministic heights and
their finite-temperature spatial Jacobian has been removed. -/
@[expose] def FullSHEInitialBlockLimit {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (δ : ℕ → ℝ) (y b : ι → ℝ) : Prop :=
  ∀ j, TendstoInDistribution (fun n ↦ fullSHEInitialBlockReward Z (hT n) (δ j) y b) atTop
    (terminalBlockMaximum (δ j) y b) (fun _ ↦ whiteNoiseLaw)
      (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ))

/-- Initial-data limits on positive-width intervals imply the actual
atomic terminal reward limit, including at two distinct terminals. -/
theorem tendstoInDistribution_fullSHEAtomicTerminalReward_of_initialBlocks
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0<δ j)
    (y b : ι → ℝ) (hBlocks : FullSHEInitialBlockLimit Z T hT δ y b) :
    TendstoInDistribution (fun n ↦ fullSHEAtomicTerminalReward Z (hT n) y b) atTop
      (fun f : ℝ → ℝ ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i))
      (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw := by
  choose Y mY hY using fun n ↦ exists_measurable_landscapeSHEHeight Z mZ (hT n)
  let C₀ : C(ℝ,SHEEndpointDomain univ) := ⟨narrowWedgeLandscapeEndpoint,by unfold narrowWedgeLandscapeEndpoint; fun_prop⟩
  let E (f : C(SHEEndpointDomain univ,ℝ)) := f.comp C₀
  have hE : Continuous E := ContinuousMap.continuous_precomp C₀
  let X (n : ℕ) := E ∘ Y n
  have mX (n) : Measurable (X n) := hE.measurable.comp (mY n)
  have hX (n) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y = landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω :=
    (hY n).mono fun _ hω y ↦ hω (C₀ y)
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
  have hB (j) : Tendsto (fun n ↦ (P n).map (terminalBlockLogPartition (β n) (δ j) y b))
      atTop (𝓝 (ν.map (terminalBlockMaximum (δ j) y b))) := by
    have h := (hBlocks j).tendsto
    convert h using 2 with n
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact (map_fullSHEInitialBlockReward_eq_map_terminalBlockLogPartition Z mZ (hT n) (hpos j) y b
        (X n) (mX n) (hX n)).symm
    · rfl
  let G (f : ℝ → ℝ) := finiteTerminalMaximum (fun i ↦ f (y i)-b i)
  let A (f : C(ℝ,ℝ)) := G f
  have mG : Measurable G := continuous_finiteTerminalMaximum.measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (y i)).sub_const _)
  have hA : Continuous A := continuous_finiteTerminalMaximum.comp
    (continuous_pi fun i ↦ (continuous_eval_const (y i)).sub continuous_const)
  have hLimit := tendsto_probabilityMeasure_map_terminalAtomMaximum_of_blocks y b hδ hpos hβ hC hB
  have hDist : TendstoInDistribution (fun n ↦ A ∘ X n) atTop G (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw := by
    refine ⟨fun n ↦ (hA.measurable.comp (mX n)).aemeasurable,mG.aemeasurable,?_⟩
    convert hLimit using 2 with n
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact (Measure.map_map hA.measurable (mX n)).symm
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change parabolicAiryTopLineProcessLaw.map G = (ν : Measure C(ℝ,ℝ)).map A
      rw [← map_parabolicAiryTopLinePathProbability_coe,
        Measure.map_map mG (Measurable.of_eval ContinuousMap.measurable_eval)]
      rfl
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ G hDist _
    (fun n ↦ (measurable_fullSHEAtomicTerminalReward Z mZ (hT n) y b).aemeasurable)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hErr : Tendsto (fun n ↦ log (Fintype.card ι)/β n) atTop (𝓝 0) := hβ.const_div_atTop _
  apply tendsto_const_nhds.congr'
  filter_upwards [hErr.eventually_lt_const hε] with n hn
  let D (ω : NoiseTests → ℝ) := dist (fullSHEAtomicTerminalReward Z (hT n) y b ω-A (X n ω)) 0
  change 0=whiteNoiseLaw {ω | ε≤D ω}
  symm
  rw [show {ω | ε≤D ω} = {ω | ¬D ω<ε} from by simp only [not_lt],← ae_iff]
  filter_upwards [hX n,fullSHEAtomicTerminalReward_eq_logPartition Z (hT n) y b] with ω hw hLog
  have hF : (fun i ↦ X n ω (y i)-b i) =
      (fun i ↦ landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint (y i)) ω-b i) :=
    funext fun i ↦ congrArg (fun a ↦ a-b i) (hw (y i))
  have h := finiteTerminalMaximum_le_logPartition_le (landscapeSHEInverseTemperature_pos (hT n))
    (fun i ↦ X n ω (y i)-b i)
  simp only [D,Real.dist_eq,sub_zero]
  rw [hLog,← hF,show A (X n ω) = finiteTerminalMaximum (fun i ↦ X n ω (y i)-b i) from rfl,
    abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact (sub_le_iff_le_add'.mpr h.2).trans_lt hn

/-- Exact sufficient scalar initial-data input for the actual two-atom
mixed covariance. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_of_initialBlocks
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0<δ j)
    (y b : Fin 2 → ℝ) (hy : Function.Injective y) (hBlocks : FullSHEInitialBlockLimit Z T hT δ y b) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      (∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i))) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) :=
  (tendsto_fullSHEAtomicLaplace_two_iff_covariance Z mZ hLaw T hT hScale y b).mp
    (tendsto_fullSHEAtomicLaplace_of_terminalReward Z mZ T hT hScale y b hy
      (tendstoInDistribution_fullSHEAtomicTerminalReward_of_initialBlocks Z mZ hLaw T hT hScale hδ hpos y b hBlocks))

/-- A prescribed positive radius sequence keeps two ordered test
intervals disjoint at every width. -/
@[expose] def twoBlockRadius (y : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  (y 1-y 0)/(4*((j:ℝ)+1))

theorem twoBlockRadius_pos {y : Fin 2 → ℝ} (hy : y 0<y 1) (j : ℕ) : 0<twoBlockRadius y j := by
  exact div_pos (sub_pos.mpr hy) (by positivity)

theorem twoBlockRadius_disjoint {y : Fin 2 → ℝ} (hy : y 0<y 1) (j : ℕ) :
    y 0+twoBlockRadius y j<y 1-twoBlockRadius y j := by
  have hd : 0<y 1-y 0 := sub_pos.mpr hy
  have he : (1:ℝ)≤(j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hb : twoBlockRadius y j ≤ (y 1-y 0)/4 := by
    unfold twoBlockRadius
    exact div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  linarith only [hb,hd]

theorem tendsto_twoBlockRadius (y : Fin 2 → ℝ) : Tendsto (twoBlockRadius y) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ ↦ 4*((j:ℝ)+1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  exact h.const_div_atTop _

/-- For ordered distinct terminals it is enough to have the scalar
one-point limit for two disjoint deterministic intervals at the
prescribed sequence of widths. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_of_disjoint_initialBlocks
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop)
    (y b : Fin 2 → ℝ) (hy : y 0<y 1) (hBlocks : FullSHEInitialBlockLimit Z T hT (twoBlockRadius y) y b) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      (∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i))) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
  apply tendsto_fullSHEAtomicLaplace_two_covariance_of_initialBlocks Z mZ hLaw T hT hScale
    (tendsto_twoBlockRadius y) (twoBlockRadius_pos hy) y b _ hBlocks
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hy.ne hij).elim
  · exact (hy.ne hij.symm).elim
  · rfl

end HalfSpaceKPZ.Polymer
