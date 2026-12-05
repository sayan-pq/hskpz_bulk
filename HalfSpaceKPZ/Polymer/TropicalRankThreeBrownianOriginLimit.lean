module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeBrownianPathLimit
public import HalfSpaceKPZ.Polymer.BrownianDysonRankThreeEntranceDensity

/-! # Collapsing the real initial fiber to the zero rank-three path start -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- The strictly ordered Brownian sweep with spacings `ε`, extended at
zero and negative spacings by the zero initial state. -/
@[expose] def tropicalRankThreeBrownianInitialLaw (ε : ℝ) : ProbabilityMeasure TropicalRankThreeCoordinates :=
  if hε : 0 < ε then
    (rankThreeContinuumHiddenLaw (show ε < 2*ε from by linarith) hε).map
      (tropicalRankThreeCoordinatesFromHidden ![2*ε,ε,0])
  else ⟨Measure.dirac 0,inferInstance⟩

private theorem abs_rankThreeFiber_coordinate_le {ε : ℝ} (hz : (z : RankThreeHidden) ∈ rankThreeHiddenFiber (2*ε) ε 0) :
    |z.1| ≤ 2*ε ∧ |z.2.1| ≤ 2*ε ∧ |z.2.2| ≤ 2*ε := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hz
  have hz₁ : 0 ≤ z.1 := h₀.trans (h₁.trans h₂)
  have hz₃ : 0 ≤ z.2.2 := h₀.trans h₄
  rw [abs_of_nonneg hz₁,abs_of_nonneg h₀,abs_of_nonneg hz₃]
  exact ⟨h₃,h₁.trans (h₂.trans h₃),h₅.trans h₃⟩

/-- The real uniform initial fibers collapse weakly to the Dirac law at
the zero array. -/
theorem tendsto_tropicalRankThreeBrownianInitialLaw_zero :
    Tendsto tropicalRankThreeBrownianInitialLaw (𝓝[>] 0)
      (𝓝 (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure TropicalRankThreeCoordinates)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  change Tendsto _ (𝓝[>] 0) (𝓝 (∫ z, F z ∂Measure.dirac 0))
  rw [integral_dirac]
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η,hη,hF⟩ := Metric.continuousAt_iff.mp F.continuous.continuousAt (δ/2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η/2 by positivity)] with ε hε
  have hε0 : 0 < ε := hε.1
  let S := rankThreeHiddenFiber (2*ε) ε 0
  let g : C(RankThreeHidden,TropicalRankThreeCoordinates) :=
    ⟨tropicalRankThreeCoordinatesFromHidden ![2*ε,ε,0],
      continuous_tropicalRankThreeCoordinatesFromHidden.comp (continuous_const.prodMk continuous_id)⟩
  let ν := rankThreeContinuumHiddenLaw (show ε < 2*ε from by linarith [hε.1]) hε.1
  have hG : ∀ z ∈ S, |F (g z)-F 0| ≤ δ/2 := by
    intro z hz
    apply le_of_lt
    rw [← Real.dist_eq]
    apply hF
    have hCoord (r : ℝ) (hr : |r| ≤ 2*ε) : dist r 0 < η := by
      rw [Real.dist_eq,sub_zero]
      exact hr.trans_lt (by linarith [hε.2])
    have hAbs := abs_rankThreeFiber_coordinate_le hz
    change dist ((![2*ε,ε,0] : Fin 3 → ℝ),(![z.1,z.2.1] : Fin 2 → ℝ),z.2.2) 0 < η
    rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
    refine ⟨(dist_pi_lt_iff hη).mpr ?_,(dist_pi_lt_iff hη).mpr ?_,hCoord _ hAbs.2.2⟩
    · intro j
      fin_cases j
      · exact hCoord _ (show |2*ε| ≤ 2*ε by rw [abs_of_nonneg (by positivity)])
      · exact hCoord _ (show |ε| ≤ 2*ε by rw [abs_of_nonneg hε0.le]; linarith)
      · exact hCoord _ (show |(0:ℝ)| ≤ 2*ε by rw [abs_zero]; positivity)
    · intro j
      fin_cases j
      · exact hCoord _ hAbs.1
      · exact hCoord _ hAbs.2.1
  have hv : 0 < volume.real S := by
    have he := volume_real_rankThreeHiddenFiber (show ε < 2*ε from by linarith [hε.1]) hε.1
    change 0 < volume.real (rankThreeHiddenFiber (2*ε) ε 0)
    rw [he]
    have hGap : 0 < 2*ε-ε := by linarith
    have hTop : 0 < 2*ε-0 := by linarith
    have hMid : 0 < ε-0 := by linarith
    positivity
  have hfin : volume S ≠ ⊤ := by
    intro he
    have hz : volume.real S = 0 := by simp [measureReal_def,he]
    linarith
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfin
  let F' := F.compContinuous g - BoundedContinuousFunction.const _ (F 0)
  have hInt : IntegrableOn F' S := BoundedContinuousFunction.integrable _ F'
  have ht : (∫ f, F f ∂(tropicalRankThreeBrownianInitialLaw ε : Measure _))-F 0 = ∫ z, F' z ∂(ν : Measure _) := by
    have hLaw : tropicalRankThreeBrownianInitialLaw ε = ν.map g := by
      unfold tropicalRankThreeBrownianInitialLaw
      exact dite_eq_left hε0
    rw [hLaw,ProbabilityMeasure.toMeasure_map,
      integral_map g.continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    change _ = ∫ z, F (g z) - F 0 ∂(ν : Measure _)
    have hI : Integrable (fun z ↦ F (g z)) (ν : Measure _) := (F.compContinuous g).integrable _
    rw [integral_sub hI (integrable_const _)]
    simp
  rw [Real.dist_eq,ht,integral_rankThreeContinuumHiddenLaw,
    abs_div,abs_of_nonneg hv.le]
  apply lt_of_le_of_lt _ (half_lt_self hδ)
  apply (div_le_iff₀ hv).mpr
  have hδBound : (∫ z in S, ‖F' z‖) ≤ δ/2*volume.real S := by
    calc
      _ ≤ ∫ _ in S, δ/2 := integral_mono_ae hInt.norm (integrable_const _)
        ((ae_restrict_iff' (measurableSet_rankThreeHiddenFiber _ _ _)).mpr
          (ae_of_all _ fun z hz ↦ by simpa [F',Real.norm_eq_abs] using hG z hz))
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact (by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := volume.restrict S) F').trans hδBound)

/-- The zero-start Brownian tropical path law is the compact-open limit of
the strictly started Brownian paths with the corresponding uniform fibers. -/
theorem tendsto_tropicalRankThreeBrownianPathLaw_zero :
    Tendsto (fun ε : ℝ ↦ ((tropicalRankThreeBrownianInitialLaw ε).prod
      (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath) (𝓝[>] 0)
      (𝓝 (((show ProbabilityMeasure TropicalRankThreeCoordinates from ⟨Measure.dirac 0,inferInstance⟩).prod
        (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath)) :=
  ((ProbabilityMeasure.continuous_map continuous_tropicalRankThreePackedPath).comp
    ProbabilityMeasure.continuous_prod).continuousAt.tendsto.comp
    (tendsto_tropicalRankThreeBrownianInitialLaw_zero.prodMk_nhds tendsto_const_nhds)

end HalfSpaceKPZ.Polymer
