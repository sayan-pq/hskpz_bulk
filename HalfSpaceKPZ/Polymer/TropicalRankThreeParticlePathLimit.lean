module

public import HalfSpaceKPZ.Polymer.TropicalRankThreePathMarkedReadout
public import HalfSpaceKPZ.Polymer.RankThreeDysonMarkedLimit

/-! # The exact particle-fiber entrance law for the chronological paths -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Classical ENNReal Topology

namespace HalfSpaceKPZ.Polymer

instance : MeasurableSpace RankThreeIntegralArray := ⊤
instance : DiscreteMeasurableSpace RankThreeIntegralArray := ⟨fun _ ↦ trivial⟩

/-- Every strictly ordered particle configuration has a nonempty integral fiber. -/
theorem rankThreeParticleFiber_nonempty (a : OYParticleConfiguration 3) :
    (rankThreeParticleFiber a).Nonempty := by
  let z := rankThreeShapeOfLevels a.level
  have h21 : z.x₂ ≤ z.x₁ := by
    have h := a.strictMono (show (0:Fin 3) < 1 by decide)
    change (a.level 0:ℤ) ≤ (a.level 1:ℤ)-1
    omega
  have h10 : z.x₁ ≤ z.x₀ := by
    have h := a.strictMono (show (1:Fin 3) < 2 by decide)
    change (a.level 1:ℤ)-1 ≤ (a.level 2:ℤ)-2
    omega
  refine ⟨⟨z.x₀,z.x₁,z.x₂,z.x₁,z.x₁,z.x₁⟩,?_⟩
  exact RankThreeIntegralArray.mem_fiber_iff.mpr ⟨⟨h21,le_rfl,le_rfl,h10,le_rfl,le_rfl⟩,rfl,rfl,rfl⟩

/-- Exact support facts required by the marked readout theorem. -/
theorem rankThreeParticleFiber_interlaces_nonnegative (a : OYParticleConfiguration 3)
    {q : RankThreeIntegralArray} (hq : q ∈ rankThreeParticleFiber a) :
    q.Interlaces ∧ ∀ i : Fin 3, 0 ≤ q.upper i.rev+(i.val:ℤ) := by
  obtain ⟨hi,h₀,h₁,h₂⟩ := RankThreeIntegralArray.mem_fiber_iff.mp hq
  refine ⟨hi,?_⟩
  intro i
  fin_cases i <;> simp [RankThreeIntegralArray.upper,h₀,h₁,h₂,rankThreeShapeOfLevels,Fin.rev]

/-- The normalized counting measure on the exact initial integer array. -/
@[expose] def rankThreeInitialArrayLaw (a : OYParticleConfiguration 3) : ProbabilityMeasure RankThreeIntegralArray :=
  let S := rankThreeParticleFiber a
  ⟨(S.card:ℝ≥0∞)⁻¹ • ∑ q ∈ S, Measure.dirac q,⟨by
    have h : (S.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.mpr (rankThreeParticleFiber_nonempty a)).ne'
    simp [ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)]⟩⟩

/-- Uniform initial sampling represents exactly the fiber-mean operator. -/
theorem integral_rankThreeInitialArrayLaw (a : OYParticleConfiguration 3)
    (F : RankThreeIntegralArray → ℝ) :
    (∫ q, F q ∂(rankThreeInitialArrayLaw a : Measure RankThreeIntegralArray)) = rankThreeFiberMean a F := by
  rw [rankThreeInitialArrayLaw,rankThreeFiberMean]
  change (∫ q, F q ∂( _ • ∑ q ∈ rankThreeParticleFiber a, Measure.dirac q)) = _
  rw [integral_smul_measure,integral_finsetSum_measure]
  · simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]
  · intro q _
    exact integrable_dirac (by finiteness)

/-- Pack the sampled initial array after height scaling. -/
@[expose] def rankThreeScaledInitialCoordinates (h s : ℝ) (q : RankThreeIntegralArray) : TropicalRankThreeCoordinates :=
  (tropicalRankThreeAffineState h s q.toTropicalState).coordinates

private theorem rankThreeScaledInitialCoordinates_eq {a b c : ℤ} {q : RankThreeIntegralArray}
    (hq : q ∈ RankThreeIntegralArray.fiber a b c) (h s : ℝ) :
    rankThreeScaledInitialCoordinates h s q = tropicalRankThreeCoordinatesFromHidden
      ![rankThreeAffineCoordinate h s a,rankThreeAffineCoordinate h s b,rankThreeAffineCoordinate h s c]
      (rankThreeAffineHidden h s q) := by
  obtain ⟨_,h₀,h₁,h₂⟩ := RankThreeIntegralArray.mem_fiber_iff.mp hq
  rw [rankThreeScaledInitialCoordinates,TropicalRankThreeState.coordinates,tropicalRankThreeAffineState,
    rankThreeAffineHidden,tropicalRankThreeCoordinatesFromHidden]
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [RankThreeIntegralArray.toTropicalState,rankThreeAffineCoordinate,h₀,h₁,h₂,add_comm]
  · apply Prod.ext
    · funext i
      fin_cases i <;> simp [RankThreeIntegralArray.toTropicalState,rankThreeAffineCoordinate,add_comm]
    · simp [RankThreeIntegralArray.toTropicalState,rankThreeAffineCoordinate,add_comm]

/-- Scaling the actual uniform integer array samples the same initial
law as adjoining the upper row to the affine hidden-lattice law. -/
theorem rankThreeInitialArrayLaw_map_scaledCoordinates (a : OYParticleConfiguration 3) (h s : ℝ) :
    let z := rankThreeShapeOfLevels a.level
    (rankThreeInitialArrayLaw a).map (rankThreeScaledInitialCoordinates h s) =
      (rankThreeDiscreteHiddenLaw h s z.x₀ z.x₁ z.x₂).map
        (tropicalRankThreeCoordinatesFromHidden ![rankThreeAffineCoordinate h s z.x₀,
          rankThreeAffineCoordinate h s z.x₁,rankThreeAffineCoordinate h s z.x₂]) := by
  intro z
  apply ProbabilityMeasure.toMeasure_injective
  refine congrArg FiniteMeasure.toMeasure (show
    ((rankThreeInitialArrayLaw a).map (rankThreeScaledInitialCoordinates h s)).toFiniteMeasure =
      ((rankThreeDiscreteHiddenLaw h s z.x₀ z.x₁ z.x₂).map
        (tropicalRankThreeCoordinatesFromHidden ![rankThreeAffineCoordinate h s z.x₀,
          rankThreeAffineCoordinate h s z.x₁,rankThreeAffineCoordinate h s z.x₂])).toFiniteMeasure from
    FiniteMeasure.ext_of_forall_integral_eq ?_)
  intro f
  let m := rankThreeScaledInitialCoordinates h s
  let g : C(RankThreeHidden,TropicalRankThreeCoordinates) :=
    ⟨tropicalRankThreeCoordinatesFromHidden ![rankThreeAffineCoordinate h s z.x₀,
      rankThreeAffineCoordinate h s z.x₁,rankThreeAffineCoordinate h s z.x₂],
      continuous_tropicalRankThreeCoordinatesFromHidden.comp (continuous_const.prodMk continuous_id)⟩
  have hm : Measurable m := Measurable.of_discrete
  change (∫ x, f x ∂((rankThreeInitialArrayLaw a).map m : Measure _)) =
    ∫ x, f x ∂((rankThreeDiscreteHiddenLaw h s z.x₀ z.x₁ z.x₂).map g : Measure _)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map g.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hS : (RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂).Nonempty := rankThreeParticleFiber_nonempty a
  change (∫ x, f (m x) ∂(rankThreeInitialArrayLaw a : Measure _)) =
    ∫ x, f.compContinuous g x ∂(rankThreeDiscreteHiddenLaw h s z.x₀ z.x₁ z.x₂ : Measure _)
  rw [integral_rankThreeInitialArrayLaw,integral_rankThreeDiscreteHiddenLaw_of_nonempty _ _ _ _ _ hS]
  unfold rankThreeFiberMean rankThreeParticleFiber
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [m,BoundedContinuousFunction.compContinuous_apply]
  rw [rankThreeScaledInitialCoordinates_eq hq h s]
  rfl

/-- The law of the actual independently sampled integral array and words
under common diffusive scaling and finite-start chronological insertion. -/
@[expose] def tropicalRankThreeParticlePathLaw (N m : ℕ) (a : OYParticleConfiguration 3) :
    ProbabilityMeasure C(ℝ,TropicalRankThreeCoordinates) :=
  ((rankThreeInitialArrayLaw a).prod rankThreePoissonClockProductLaw).map fun p ↦
    tropicalRankThreePackedPath (rankThreeScaledInitialCoordinates (rankThreeMesh N) 0 p.1,
      rankThreeCenteredChronologicalDriver N m p.2)

/-- Any moving strictly ordered initial particle row converges to the
Brownian sweep started from the real uniform interlacing fiber. -/
theorem tendsto_tropicalRankThreeParticlePathLaw {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R < m N) (a : ℕ → OYParticleConfiguration 3)
    (y : Fin 3 → ℝ) (hy : StrictMono y)
    (hY : Tendsto (fun N ↦ poissonDysonCenter N 0 (a N)) atTop (𝓝 y)) :
    Tendsto (fun N ↦ tropicalRankThreeParticlePathLaw N (m N) (a N)) atTop
      (𝓝 ((((rankThreeContinuumHiddenLaw (hy (by decide : (1:Fin 3)<2))
        (hy (by decide : (0:Fin 3)<1))).map (tropicalRankThreeCoordinatesFromHidden (fun i ↦ y i.rev))).prod
        (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath)) := by
  let h := rankThreeMesh
  let z (N : ℕ) := rankThreeShapeOfLevels (a N).level
  have hpos (N : ℕ) : 0 < h N := by
    unfold h rankThreeMesh
    positivity
  have hzero : Tendsto h atTop (𝓝 0) := by
    have h₀ := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact h₀.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by simp [h,rankThreeMesh,max_eq_left hN])
  have hC (i : Fin 3) : Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) 0 ((a N).level i-(i.val:ℤ)))
      atTop (𝓝 (y i)) := by
    have hh := (tendsto_pi_nhds.mp hY i).sub (hzero.mul_const (i.val:ℝ))
    rw [zero_mul,sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [rankThreeAffineCoordinate,h,rankThreeMesh,max_eq_left hN,poissonDysonCenter,div_eq_mul_inv]
    ring
  have h0 : Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) 0 (z N).x₀) atTop (𝓝 (y 2)) := hC 2
  have h1 : Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) 0 (z N).x₁) atTop (𝓝 (y 1)) := hC 1
  have h2 : Tendsto (fun N ↦ rankThreeAffineCoordinate (h N) 0 (z N).x₂) atTop (𝓝 (y 0)) := by
    simpa [z,rankThreeShapeOfLevels] using hC 0
  have hT := tendsto_tropicalRankThreeChronologicalPathLaw_uniformFiber hpos hzero h0 h1 h2
    (hy (by decide : (1:Fin 3)<2)) (hy (by decide : (0:Fin 3)<1)) hm
  have hyRev : (fun i : Fin 3 ↦ y i.rev) = ![y 2,y 1,y 0] := by funext i; fin_cases i <;> rfl
  rw [hyRev]
  apply hT.congr
  intro N
  have hLaw : (rankThreeInitialArrayLaw (a N)).map (rankThreeScaledInitialCoordinates (h N) 0) =
      (rankThreeDiscreteHiddenLaw (h N) 0 (z N).x₀ (z N).x₁ (z N).x₂).map
        (tropicalRankThreeCoordinatesFromHidden ![rankThreeAffineCoordinate (h N) 0 (z N).x₀,
          rankThreeAffineCoordinate (h N) 0 (z N).x₁,rankThreeAffineCoordinate (h N) 0 (z N).x₂]) :=
    rankThreeInitialArrayLaw_map_scaledCoordinates (a N) (h N) 0
  dsimp only
  rw [← hLaw,ProbabilityMeasure.map_prod_map (rankThreeInitialArrayLaw (a N)) rankThreePoissonClockProductLaw
    (Measurable.of_discrete : Measurable (rankThreeScaledInitialCoordinates (h N) 0))
    (measurable_rankThreeCenteredChronologicalDriver _ _)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map continuous_tropicalRankThreePackedPath.measurable
      (Measurable.of_discrete.prodMap (measurable_rankThreeCenteredChronologicalDriver _ _))]
  rfl

end HalfSpaceKPZ.Polymer
