module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeParticlePathLimit
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Exact finite-grid tests of the chronological rank-three path law -/

noncomputable section
public section

open Filter Finset MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- The finite-grid observation represented by a chronological path. -/
@[expose] def tropicalRankThreeMarkedGridReadout {J : Type*} (N : ℕ) (t : J → ℝ)
    (f : C(ℝ,TropicalRankThreeCoordinates)) (j : J) : (Fin 3 → ℝ) × RankThreeHidden :=
  rankThreePathMarkedCoordinates (f (rankThreeFloorEdge N (t j))) +
    rankThreePathMarkedCoordinates_correction N (t j)

/-- At every observed physical time, read the actual scaled upper particle
levels and all three hidden coordinates after the completed microscopic words. -/
@[expose] def tropicalRankThreeMarkedGridArray {J : Type*} (N : ℕ) (t : J → ℝ)
    (x : RankThreeIntegralArray) (ω : ℕ → RankThreeWord) (j : J) : (Fin 3 → ℝ) × RankThreeHidden :=
  let q := rankThreeInsertWord x (rankThreeChronologicalLetters ω (⌊(N:ℝ)*t j⌋ : ℤ).toNat)
  let c := (Real.sqrt (N:ℝ))⁻¹
  (fun i ↦ ((rankThreeUpperParticleLevels q i:ℝ)-(N:ℝ)*t j)*c,
    rankThreeAffineHidden c (-(N:ℝ)*t j*c) q)

/-- The exact finite-grid tests of the sampled chronological path are the
fiber mean of the independent word expectation of the same array tests. -/
theorem integral_tropicalRankThreeParticlePathLaw_markedGrid {J : Type*} [Fintype J]
    {N m : ℕ} (hN : 0 < N) (a : OYParticleConfiguration 3) (t : J → ℝ)
    (ht : ∀ j, (⌊(N:ℝ)*t j⌋ : ℤ).toNat ≤ m)
    (F : (J → (Fin 3 → ℝ) × RankThreeHidden) →ᵇ ℝ) :
    (∫ f, F (tropicalRankThreeMarkedGridReadout N t f) ∂(tropicalRankThreeParticlePathLaw N m a : Measure _)) =
      rankThreeFiberMean a (fun x ↦ ∫ ω, F (tropicalRankThreeMarkedGridArray N t x ω)
        ∂(rankThreePoissonClockProductLaw : Measure _)) := by
  let A := RankThreeIntegralArray
  let W := ℕ → RankThreeWord
  let P : Measure A := rankThreeInitialArrayLaw a
  let Q : Measure W := rankThreePoissonClockProductLaw
  let M (p : A × W) := tropicalRankThreePackedPath (rankThreeScaledInitialCoordinates (rankThreeMesh N) 0 p.1,
    rankThreeCenteredChronologicalDriver N m p.2)
  let G (f : C(ℝ,TropicalRankThreeCoordinates)) := F (tropicalRankThreeMarkedGridReadout N t f)
  have mM : Measurable M := continuous_tropicalRankThreePackedPath.measurable.comp
    ((Measurable.of_discrete : Measurable (rankThreeScaledInitialCoordinates (rankThreeMesh N) 0)).prodMap
      (measurable_rankThreeCenteredChronologicalDriver N m))
  have mR : Measurable (tropicalRankThreeMarkedGridReadout N t) := Measurable.of_eval fun j ↦
    (continuous_rankThreePathMarkedCoordinates.measurable.comp (ContinuousMap.measurable_eval _)).add measurable_const
  have mG : Measurable G := F.continuous.measurable.comp mR
  have hInt : Integrable (G ∘ M) (P.prod Q) := by
    apply (integrable_const ‖F‖).mono' (mG.comp mM).aestronglyMeasurable
    exact ae_of_all _ fun _ ↦ F.norm_coe_le_norm _
  change (∫ f, G f ∂(((rankThreeInitialArrayLaw a).prod rankThreePoissonClockProductLaw).map M : Measure _)) = _
  rw [ProbabilityMeasure.toMeasure_map,integral_map mM.aemeasurable mG.aestronglyMeasurable]
  change (∫ p, (G ∘ M) p ∂P.prod Q) = _
  rw [integral_prod _ hInt]
  change (∫ x, (∫ ω, G (M (x,ω)) ∂Q) ∂(rankThreeInitialArrayLaw a : Measure _)) = _
  rw [integral_rankThreeInitialArrayLaw]
  unfold rankThreeFiberMean
  congr 1
  apply sum_congr rfl
  intro x hx
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  apply congrArg F
  funext j
  have hx' := rankThreeParticleFiber_interlaces_nonnegative a hx
  have hc : rankThreeMesh N = (Real.sqrt (N:ℝ))⁻¹ := by
    simp [rankThreeMesh,max_eq_left (Nat.succ_le_of_lt hN)]
  simpa only [G,M,rankThreeScaledInitialCoordinates,hc,tropicalRankThreeMarkedGridReadout,
    tropicalRankThreeMarkedGridArray] using
    tropicalRankThreePackedPath_chronological_markedFloorEdge hN ω x hx'.1 hx'.2 (t j) (ht j)

end HalfSpaceKPZ.Polymer
