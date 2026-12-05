module

public import HalfSpaceKPZ.Polymer.FullSpaceAtomicLaplaceEquivalence
import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
import HalfSpaceKPZ.Polymer.LandscapeUnitSheetOnePoint
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Coalescing terminal atoms need only the one-point law -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The reward that survives when finitely many terminal atoms coalesce. -/
@[expose] def coalescingAtomReward {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → ℝ) : ℝ :=
  finiteTerminalMaximum (fun i ↦ -b i)

private theorem finiteTerminalMaximum_const_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ℝ) (b : ι → ℝ) :
    finiteTerminalMaximum (fun i ↦ v-b i) = v+coalescingAtomReward b := by
  obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_eq_sup' (f := fun i ↦ -b i) Finset.univ_nonempty
  have hiE : coalescingAtomReward b = -b i := hi'
  apply le_antisymm
  · unfold finiteTerminalMaximum
    apply Finset.sup'_le
    intro j _
    have hj : -b j≤coalescingAtomReward b := Finset.le_sup' (fun k ↦ -b k) (mem_univ j)
    linarith
  · rw [hiE,← sub_eq_add_neg]
    exact Finset.le_sup' (fun j ↦ v-b j) hi

private theorem tendsto_moving_coalescing_soft_max {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (y : ℕ → ι → ℝ) (x : ℝ)
    (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 x))
    (b : ι → ℝ) (f : C(ℝ,ℝ)) :
    Tendsto (fun p : ℕ × C(ℝ,ℝ) ↦
      finiteTerminalLogPartition (β p.1) (fun i ↦ p.2 (y p.1 i)-b i))
      (atTop ×ˢ 𝓝 f) (𝓝 (f x+coalescingAtomReward b)) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 f
  let U (p : ℕ × C(ℝ,ℝ)) (i : ι) := p.2 (y p.1 i)-b i
  have hU : Tendsto U l (𝓝 (fun i ↦ f x-b i)) := tendsto_pi_nhds.mpr fun i ↦
    (continuous_eval.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds ((hy i).comp tendsto_fst))).sub_const _
  have hM := continuous_finiteTerminalMaximum.continuousAt.tendsto.comp hU
  rw [finiteTerminalMaximum_const_sub] at hM
  have hβ' : Tendsto (fun p : ℕ × C(ℝ,ℝ) ↦ β p.1) l atTop := hβ.comp tendsto_fst
  have hE : Tendsto (fun p : ℕ × C(ℝ,ℝ) ↦ log (Fintype.card ι)/β p.1) l (𝓝 0) := hβ'.const_div_atTop _
  have hBounds : ∀ᶠ p in l, finiteTerminalMaximum (U p)≤finiteTerminalLogPartition (β p.1) (U p) ∧
      finiteTerminalLogPartition (β p.1) (U p)≤finiteTerminalMaximum (U p)+log (Fintype.card ι)/β p.1 := by
    filter_upwards [hβ'.eventually (eventually_gt_atTop (0:ℝ))] with p hp
    exact finiteTerminalMaximum_le_logPartition_le hp (U p)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hM
    (show Tendsto (fun p : ℕ × C(ℝ,ℝ) ↦ finiteTerminalMaximum (U p)+log (Fintype.card ι)/β p.1)
      l (𝓝 (f x+coalescingAtomReward b)) by simpa only [Function.comp_apply,add_zero] using hM.add hE)
  exacts [hBounds.mono (fun _ h ↦ h.1),hBounds.mono (fun _ h ↦ h.2)]

/-- Even when the terminals are distinct at every finite duration,
coalescence in the macroscopic coordinates reduces the joint reward
to a single narrow-wedge height. -/
theorem tendstoInDistribution_fullSHEAtomicTerminalReward_coalescing
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop)
    (y : ℕ → ι → ℝ) (x : ℝ) (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 x)) (b : ι → ℝ) :
    TendstoInDistribution (fun n ↦ fullSHEAtomicTerminalReward Z (hT n) (y n) b) atTop
      (fun z : ℝ ↦ z-x^2+coalescingAtomReward b) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  choose Y mY hY using fun n ↦ exists_measurable_landscapeSHEHeight Z mZ (hT n)
  let C₀ : C(ℝ,SHEEndpointDomain univ) := ⟨narrowWedgeLandscapeEndpoint,by unfold narrowWedgeLandscapeEndpoint; fun_prop⟩
  let E (f : C(SHEEndpointDomain univ,ℝ)) := f.comp C₀
  have hE : Continuous E := ContinuousMap.continuous_precomp C₀
  let X (n : ℕ) := E ∘ Y n
  have mX (n) : Measurable (X n) := hE.measurable.comp (mY n)
  have hX (n) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ u, X n ω u = landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint u) ω :=
    (hY n).mono fun _ hω u ↦ hω (C₀ u)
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
  let S (n : ℕ) (f : C(ℝ,ℝ)) := finiteTerminalLogPartition (β n) (fun i ↦ f (y n i)-b i)
  let A (f : C(ℝ,ℝ)) := f x+coalescingAtomReward b
  let G (z : ℝ) := z-x^2+coalescingAtomReward b
  have mS (n) : Measurable (S n) := by
    unfold S finiteTerminalLogPartition
    apply Measurable.div_const _ _
    exact (Finset.measurable_sum _ fun i _ ↦
      (((ContinuousMap.measurable_eval (y n i)).sub_const (b i)).const_mul (β n)).exp).log
  have hA : Continuous A := (continuous_eval_const x).add continuous_const
  have hG : Continuous G := (continuous_id.sub continuous_const).add continuous_const
  let ν : ProbabilityMeasure ℝ := gueTracyWidomMeasure.toProbabilityMeasure.map G
  have hOne := tendstoInDistribution_landscapeUnitSheet_onePoint_of_crossoverLaw Z mZ hLaw T hT hScale 0 x
  have hAOne : TendstoInDistribution (fun n ↦ A ∘ X n) atTop G (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
    have hEq (n) : (fun ω ↦ landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint x) ω+
        coalescingAtomReward b) =ᵐ[whiteNoiseLaw] A ∘ X n :=
      (hX n).mono fun ω hω ↦ congrArg (fun z ↦ z+coalescingAtomReward b) (hω x).symm
    let F (z : ℝ) := z+coalescingAtomReward b
    have hF : Continuous F := continuous_id.add continuous_const
    have h := hOne.continuous_comp hF
    have hSame : (F ∘ fun z : ℝ ↦ z-(x-0)^2)=G := by
      funext z
      simp [F,G]
    rw [hSame] at h
    exact h.congr hEq EventuallyEq.rfl
  have hOneMap : Tendsto (fun n ↦ (P n).map A) atTop (𝓝 ν) := by
    convert hAOne.tendsto using 2 with n
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map hA.measurable (mX n)
    · rfl
  have hSMap : Tendsto (fun n ↦ (P n).map (S n)) atTop (𝓝 ν) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ρ,_,ms,hms,hρ⟩ := hC.tendsto_subseq (x := P ∘ ns) (fun n ↦ subset_closure (mem_range_self (ns n)))
    let u := ns ∘ ms
    have hu : Tendsto u atTop atTop := hns.comp hms.tendsto_atTop
    have hU : Tendsto (fun n ↦ P (u n)) atTop (𝓝 ρ) := hρ
    have hρA : ρ.map A=ν := tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_map hA).continuousAt.tendsto.comp hU) (hOneMap.comp hu)
    refine ⟨ms,?_⟩
    change Tendsto (fun n ↦ (P (u n)).map (S (u n))) atTop (𝓝 ν)
    rw [← hρA]
    apply HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous hU
      (fun n ↦ S (u n)) A (fun n ↦ mS (u n)) hA.measurable
    exact ae_of_all _ fun f ↦ tendsto_moving_coalescing_soft_max
      ((tendsto_landscapeSHEInverseTemperature.comp hScale).comp hu) (fun n ↦ y (u n)) x
      (fun i ↦ (hy i).comp hu) b f
  have hDist : TendstoInDistribution (fun n ↦ S n ∘ X n) atTop G (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
    refine ⟨fun n ↦ ((mS n).comp (mX n)).aemeasurable,hG.measurable.aemeasurable,?_⟩
    convert hSMap using 2 with n
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact (Measure.map_map (mS n) (mX n)).symm
    · rfl
  apply hDist.congr _ EventuallyEq.rfl
  intro n
  filter_upwards [hX n,fullSHEAtomicTerminalReward_eq_logPartition Z (hT n) (y n) b] with ω hω hL
  change S n (X n ω) = _
  rw [hL]
  have hh : (fun i ↦ X n ω (y n i)-b i) =
      (fun i ↦ landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint (y n i)) ω-b i) :=
    funext fun i ↦ congrArg (fun z ↦ z-b i) (hω (y n i))
  unfold S β
  rw [hh]

/-- The joint soft response of coalescing terminal atoms has the
one-point Tracy–Widom CDF with the surviving reward. -/
theorem tendsto_fullSHEAtomicLaplace_coalescing
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop)
    (y : ℕ → ι → ℝ) (x : ℝ) (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 x)) (b : ι → ℝ) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) (y n) b) atTop
      (𝓝 (cdf gueTracyWidomMeasure (x^2-coalescingAtomReward b))) := by
  let A (n : ℕ) := fullSHEAtomicTerminalReward Z (hT n) (y n) b
  let G (z : ℝ) := z-x^2+coalescingAtomReward b
  have mG : Measurable G := (measurable_id.sub_const _).add_const _
  have h := tendstoInDistribution_fullSHEAtomicTerminalReward_coalescing Z mZ hLaw T hT hScale y x hy b
  have hμ (n : ℕ) : IsProbabilityMeasure (whiteNoiseLaw.map (A n)) :=
    (Measure.isProbabilityMeasure_map_iff (h.forall_aemeasurable n)).mpr inferInstance
  have hν : IsProbabilityMeasure (gueTracyWidomMeasure.map G) :=
    (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).mpr inferInstance
  let μ (n : ℕ) := (whiteNoiseLaw.map (A n)).toProbabilityMeasure
  let ν := (gueTracyWidomMeasure.map G).toProbabilityMeasure
  have hCDF (s : ℝ) : cdf (ν : Measure ℝ) s = cdf gueTracyWidomMeasure (s+x^2-coalescingAtomReward b) := by
    change cdf (gueTracyWidomMeasure.map G) s = _
    rw [cdf_eq_real,cdf_eq_real,Measure.real,Measure.real,Measure.map_apply mG measurableSet_Iic]
    congr 2
    ext z
    change G z≤s ↔ z≤s+x^2-coalescingAtomReward b
    unfold G
    constructor <;> intro hz <;> linarith only [hz]
  have hc : Continuous (cdf (ν : Measure ℝ) : ℝ → ℝ) := by
    rw [show (cdf (ν : Measure ℝ) : ℝ → ℝ) = (fun s ↦ airyFredholmFunction (s+x^2-coalescingAtomReward b))
      from funext fun s ↦ (hCDF s).trans (cdf_gueTracyWidomMeasure _)]
    exact continuous_airyFredholmFunction.comp ((continuous_id.add continuous_const).sub continuous_const)
  have hSoft := tendsto_gumbelSmoothedCDF_of_probabilityMeasure_tendsto
    (tendsto_landscapeSHEInverseTemperature.comp hScale) hc (show Tendsto μ atTop (𝓝 ν) from h.tendsto) 0
  change Tendsto (fun n ↦ gumbelSmoothedCDF (whiteNoiseLaw.map (A n)) (landscapeSHEInverseTemperature (T n)) 0)
    atTop (𝓝 (cdf (ν : Measure ℝ) 0)) at hSoft
  simpa only [A,gumbelSmoothedCDF_fullSHEAtomicTerminalReward_eq_laplace Z mZ,add_zero,hCDF,zero_add] using hSoft

/-- The covariance of two actual mixed Laplace responses at moving
terminals that coalesce tends to the comonotone Tracy–Widom covariance. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_coalescing
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop)
    (y : ℕ → Fin 2 → ℝ) (x : ℝ) (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 x)) (b : Fin 2 → ℝ) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) (y n) b -
      ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y n i) (fun _ ↦ b i)) atTop
      (𝓝 (cdf gueTracyWidomMeasure (x^2-coalescingAtomReward b) -
        ∏ i : Fin 2, cdf gueTracyWidomMeasure (x^2+b i))) := by
  have hOne (i : Fin 2) := tendsto_fullSHEAtomicLaplace_coalescing Z mZ hLaw T hT hScale
    (fun n (_ : Fin 1) ↦ y n i) x (fun _ ↦ hy i) (fun _ ↦ b i)
  have hProd : Tendsto (fun n ↦ ∏ i : Fin 2,
      fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y n i) (fun _ ↦ b i)) atTop
      (𝓝 (∏ i : Fin 2, cdf gueTracyWidomMeasure (x^2+b i))) := by
    simpa [Fin.prod_univ_two,coalescingAtomReward,finiteTerminalMaximum] using (hOne 0).mul (hOne 1)
  exact (tendsto_fullSHEAtomicLaplace_coalescing Z mZ hLaw T hT hScale y x hy b).sub hProd

/-- The actual mixed covariance approaches the diagonal limit jointly
in the duration index and the two terminal coordinates. This gives
uniform control over terminals in a sufficiently small neighborhood
of the common terminal, even at distinct points. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_near_diagonal
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0<T n) (hScale : Tendsto T atTop atTop) (x : ℝ) (b : Fin 2 → ℝ) :
    Tendsto (fun p : ℕ × (Fin 2 → ℝ) ↦ fullSHEAtomicLaplace Z (hT p.1) p.2 b -
      ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT p.1) (fun _ : Fin 1 ↦ p.2 i) (fun _ ↦ b i))
      (atTop ×ˢ 𝓝 (fun _ : Fin 2 ↦ x))
      (𝓝 (cdf gueTracyWidomMeasure (x^2-coalescingAtomReward b) -
        ∏ i : Fin 2, cdf gueTracyWidomMeasure (x^2+b i))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hF : Tendsto (fun n ↦ (u n).1) atTop atTop := tendsto_fst.comp hu
  have hS : Tendsto (fun n ↦ (u n).2) atTop (𝓝 (fun _ : Fin 2 ↦ x)) := tendsto_snd.comp hu
  exact tendsto_fullSHEAtomicLaplace_two_covariance_coalescing Z mZ hLaw
    (fun n ↦ T (u n).1) (fun n ↦ hT (u n).1) (hScale.comp hF)
    (fun n ↦ (u n).2) x (fun i ↦ tendsto_pi_nhds.mp hS i) b

end HalfSpaceKPZ.Polymer
