module

public import HalfSpaceKPZ.Polymer.KPZRankedSubsequentialIdentification
public import HalfSpaceKPZ.Polymer.LandscapeParabolicTails

/-! # Exact spatial symmetries and point laws of ranked cluster limits -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Add the unit parabola and shift the spatial origin for every curve. -/
@[expose] def kpzRestoredRankedPathShift (a : ℝ) (f : ℕ → C(ℝ,ℝ)) (m : ℕ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ f m (x+a)+(x+a)^2,by fun_prop⟩

theorem continuous_kpzRestoredRankedPathShift (a : ℝ) : Continuous (kpzRestoredRankedPathShift a) := by
  apply continuous_pi
  intro m
  let A : C(ℝ,ℝ) := ⟨fun x ↦ x+a,continuous_id.add continuous_const⟩
  let B : C(ℝ,ℝ) := ⟨fun x ↦ (x+a)^2,by fun_prop⟩
  change Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ (f m).comp A+B)
  exact ((ContinuousMap.continuous_precomp A).comp (continuous_apply m)).add continuous_const

/-- The full ranked law of every weak cluster limit is spatially stationary
after restoring the parabola. -/
theorem map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) (a : ℝ) :
    μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0) := by
  have he (n : ℕ) : (oyLargeDurationRankedProbabilityLaw (G n)).map (kpzRestoredRankedPathShift a) =
      (oyLargeDurationRankedProbabilityLaw (G n)).map (kpzRestoredRankedPathShift 0) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map (kpzRestoredRankedPathShift a) =
      (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map (kpzRestoredRankedPathShift 0)
    rw [Measure.map_map (continuous_kpzRestoredRankedPathShift a).measurable
      (measurable_oyLargeDurationRankedPaths _),Measure.map_map (continuous_kpzRestoredRankedPathShift 0).measurable
      (measurable_oyLargeDurationRankedPaths _)]
    exact map_oyLargeDurationRestoredRankedPaths_spatial_shift (G n) a
  have hA := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ
    (continuous_kpzRestoredRankedPathShift a)
  have h₀ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ
    (continuous_kpzRestoredRankedPathShift 0)
  exact tendsto_nhds_unique (hA.congr he) h₀

/-- All weak cluster limits have the shifted GUE Tracy–Widom top marginal
at each deterministic spatial point. -/
theorem map_oyLargeDurationRankedProbabilityLaw_cluster_top_onePoint
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) (x : ℝ) :
    μ.toMeasure.map (fun p ↦ p 0 x) = gueTracyWidomMeasure.map (fun v ↦ v-x^2) := by
  let E (p : ℕ → C(ℝ,ℝ)) := p 0 x
  have cE : Continuous E := (continuous_eval_const x).comp (continuous_apply 0)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ cE
  have hTW := tendstoInDistribution_oyLargeDurationRankedPaths_top_onePoint Z mZ τ hτ hScale G x
  have he (n : ℕ) : ((oyLargeDurationRankedProbabilityLaw (G n)).map E).toMeasure =
      whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 0 x) := by
    rw [ProbabilityMeasure.toMeasure_map]
    change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map E = _
    exact Measure.map_map cE.measurable (measurable_oyLargeDurationRankedPaths (G n))
  have hLimit := hTW.tendsto
  have hLimit' := hLimit.congr (f₂ := fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map E)
    (fun n ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      change whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 0 x) = _
      exact (he n).symm)
  have hEq := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h hLimit')
  rw [ProbabilityMeasure.toMeasure_map] at hEq
  exact hEq

/-- Every ranked cluster limit inherits the exponential absolute tail for
the restored top path on the unit interval. -/
theorem exists_eventually_oyLargeDurationRankedProbabilityLaw_cluster_top_unit_tail
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ N : ℕ in atTop,
      μ.toMeasure {f | ∃ x ∈ Icc (0:ℝ) 1, B*((N:ℝ)+1) < |f 0 x+x^2|} ≤ C*(1/2:ℝ≥0∞)^N := by
  let a : Fin 4 → ℝ := ![0,0,0,1]
  let w : Fin 4 → ℝ := ![0,0,1,0]
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by intro i; fin_cases i <;> norm_num [w]
  have hs : a 1+w 1 < a 3 := by norm_num [a,w]
  obtain ⟨B,hB,C,hC,hTail⟩ := exists_landscapeParabolicSHEHeight_box_exp_tail_of_crossoverLaw
    Z mZ (fullSHEAiryCrossoverLaw Z) a w hw hs
  have hLarge : ∀ᶠ k in atTop, 1 ≤ τ k ∧ 4 ≤ (τ k*(a 3-(a 1+w 1))/2)^(1/3:ℝ) := by
    have hD : Tendsto (fun k ↦ (τ k/2)^(1/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp (hScale.atTop_div_const (by norm_num))
    filter_upwards [hScale.eventually_ge_atTop 1,hD.eventually_ge_atTop 4] with k hk hk'
    exact ⟨hk,by simpa [a,w] using hk'⟩
  refine ⟨B,hB,C,hC,?_⟩
  filter_upwards [hTail] with N hN
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | ∃ x ∈ Icc (0:ℝ) 1, B*((N:ℝ)+1) < |f 0 x+x^2|}
  have hOpen : IsOpen V := by
    have he : V = ⋃ x : Icc (0:ℝ) 1, {f : ℕ → C(ℝ,ℝ) | B*((N:ℝ)+1) < |f 0 x.val+x.val^2|} := by
      ext f
      simp [V]
    rw [he]
    exact isOpen_iUnion fun x ↦ isOpen_lt continuous_const
      (((continuous_eval_const x.val).comp (continuous_apply 0)).add continuous_const).abs
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hOpen).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hLarge] with k hk
  change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G k))) V ≤ _
  rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G k)) hOpen.measurableSet]
  refine (measure_mono_ae ?_).trans (hN (hτ k) hk.1 hk.2)
  filter_upwards [ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G k) Z] with ω hω hV
  obtain ⟨x,hx,hx'⟩ := hV
  let z : UnitCube (Fin 4) := ![⟨0,by norm_num⟩,⟨0,by norm_num⟩,⟨x,hx⟩,⟨0,by norm_num⟩]
  refine ⟨z,?_⟩
  let e : SHEEndpointDomain univ := ⟨((0,0),(x,1)),mem_univ _,mem_univ _,zero_lt_one⟩
  have he : landscapeEndpointBox a w hw hs z = e := by
    apply Subtype.ext
    simp [landscapeEndpointBox,a,w,z,e]
  rw [he]
  change B*((N:ℝ)+1) < |landscapeSHEHeight Z (hτ k) e ω+landscapeParabolicCost e|
  have hc : landscapeParabolicCost e = x^2 := by norm_num [landscapeParabolicCost,e]
  rw [hc,← hω x]
  exact hx'

end HalfSpaceKPZ.Polymer
