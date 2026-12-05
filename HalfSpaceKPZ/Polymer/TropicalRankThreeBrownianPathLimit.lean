module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeChronologicalLimit
public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberProbabilityLimit
public import HalfSpaceKPZ.Polymer.TropicalRankThreeContinuousMap
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Finite-start Brownian rank-three paths from chronological words -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Adjoin the upper row to the three hidden coordinates. -/
@[expose] def tropicalRankThreeCoordinatesFromHidden (u : Fin 3 → ℝ) (z : RankThreeHidden) :
    TropicalRankThreeCoordinates := (u,![z.1,z.2.1],z.2.2)

theorem continuous_tropicalRankThreeCoordinatesFromHidden :
    Continuous (fun p : (Fin 3 → ℝ) × RankThreeHidden ↦ tropicalRankThreeCoordinatesFromHidden p.1 p.2) := by
  unfold tropicalRankThreeCoordinatesFromHidden
  have h : Continuous (fun p : (Fin 3 → ℝ) × RankThreeHidden ↦ (![p.2.1,p.2.2.1] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  exact continuous_fst.prodMk (h.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))

/-- Weak convergence for independent initial states and chronological
microscopic words, carried through the actual finite-start tropical sweep. -/
theorem tendsto_tropicalRankThreeChronologicalPathLaw
    {ρ : ℕ → ProbabilityMeasure TropicalRankThreeCoordinates} {ρ₀ : ProbabilityMeasure TropicalRankThreeCoordinates}
    (hρ : Tendsto ρ atTop (𝓝 ρ₀)) {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R < m N) :
    Tendsto (fun N : ℕ ↦ ((ρ N).prod (rankThreePoissonClockProductLaw.map
      (rankThreeCenteredChronologicalDriver N (m N)))).map tropicalRankThreePackedPath) atTop
      (𝓝 ((ρ₀.prod (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath)) := by
  have h := hρ.prodMk_nhds (tendsto_rankThreeCenteredChronologicalDriver hm)
  exact ((ProbabilityMeasure.continuous_map continuous_tropicalRankThreePackedPath).comp
    ProbabilityMeasure.continuous_prod).continuousAt.tendsto.comp h

/-- The canonical finite-start Brownian sweep starts at the real uniform GT
fiber. The microscopic path starts at the corresponding uniform lattice fiber. -/
theorem tendsto_tropicalRankThreeChronologicalPathLaw_uniformFiber
    {h s : ℕ → ℝ} {a b c : ℕ → ℤ} {A B C : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (b n)) atTop (𝓝 B))
    (hC : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (c n)) atTop (𝓝 C))
    (hBA : B < A) (hCB : C < B) {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R < m N) :
    let u (N : ℕ) : Fin 3 → ℝ := ![rankThreeAffineCoordinate (h N) (s N) (a N),
      rankThreeAffineCoordinate (h N) (s N) (b N),rankThreeAffineCoordinate (h N) (s N) (c N)]
    let ρ (N : ℕ) := (rankThreeDiscreteHiddenLaw (h N) (s N) (a N) (b N) (c N)).map
      (tropicalRankThreeCoordinatesFromHidden (u N))
    let ρ₀ := (rankThreeContinuumHiddenLaw hBA hCB).map (tropicalRankThreeCoordinatesFromHidden ![A,B,C])
    Tendsto (fun N : ℕ ↦ ((ρ N).prod (rankThreePoissonClockProductLaw.map
      (rankThreeCenteredChronologicalDriver N (m N)))).map tropicalRankThreePackedPath) atTop
      (𝓝 ((ρ₀.prod (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath)) := by
  dsimp only
  apply tendsto_tropicalRankThreeChronologicalPathLaw _ hm
  have hu : Tendsto (fun N : ℕ ↦ (![rankThreeAffineCoordinate (h N) (s N) (a N),
      rankThreeAffineCoordinate (h N) (s N) (b N),rankThreeAffineCoordinate (h N) (s N) (c N)] : Fin 3 → ℝ))
      atTop (𝓝 ![A,B,C]) := by
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact hA
    · exact hB
    · exact hC
  let F (p : (Fin 3 → ℝ) × RankThreeHidden) := tropicalRankThreeCoordinatesFromHidden p.1 p.2
  have hF : Continuous F := continuous_tropicalRankThreeCoordinatesFromHidden
  have hP := tendsto_rankThreeDiscreteHiddenLaw hpos hzero hA hB hC hBA hCB
  have hMap := tendsto_probabilityMeasure_map_of_ae_varying_continuous hP
    (fun N z ↦ F (![rankThreeAffineCoordinate (h N) (s N) (a N),
      rankThreeAffineCoordinate (h N) (s N) (b N),rankThreeAffineCoordinate (h N) (s N) (c N)],z))
    (fun z ↦ F (![A,B,C],z))
    (fun N ↦ hF.measurable.comp (measurable_const.prodMk measurable_id))
    (hF.measurable.comp (measurable_const.prodMk measurable_id)) ?_
  · exact hMap
  · apply ae_of_all
    intro z
    exact hF.continuousAt.tendsto.comp ((hu.comp tendsto_fst).prodMk_nhds tendsto_snd)

/-- The chronological path's microscopic edge is the exactly centered and
scaled array produced by the insertion algorithm. -/
theorem tropicalRankThreePackedPath_chronological_edge {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → RankThreeWord) (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (d : ℝ) (k : Fin (m+1)) :
    tropicalRankThreePackedPath
      ((tropicalRankThreeAffineState (Real.sqrt (N:ℝ))⁻¹ d x.toTropicalState).coordinates,
        rankThreeCenteredChronologicalDriver N m ω) (rankThreeMicroEdge N k.val) =
      (tropicalRankThreeAffineState (Real.sqrt (N:ℝ))⁻¹ (d-(Real.sqrt (N:ℝ))⁻¹*k.val)
        (rankThreeInsertWord x (rankThreeChronologicalLetters ω k.val)).toTropicalState).coordinates := by
  let c : ℝ := (Real.sqrt (N:ℝ))⁻¹
  let drift : C(ℝ,ℝ) := ⟨fun t ↦ -c*(N:ℝ)*max 0 t,by fun_prop⟩
  let g (j : ℕ) := rankThreeChronologicalDriver N m ω j
  let y := tropicalRankThreeAffineState c d x.toTropicalState
  let t := rankThreeMicroEdge N k.val
  have hz (j : ℕ) (hj : j < 3) :
      tropicalRankThreeDriverSlices (rankThreeCenteredChronologicalDriver N m ω) ⟨j%3,Nat.mod_lt _ (by decide)⟩ =
        c • g j + drift := by
    ext v
    change (g (j%3) v - (N:ℝ)*max 0 v)/Real.sqrt N = c*g j v+(-c*(N:ℝ)*max 0 v)
    rw [Nat.mod_eq_of_lt hj]
    unfold c
    ring
  have hTop : tropicalRankThreePackedPath (y.coordinates,rankThreeCenteredChronologicalDriver N m ω) t =
      (tropicalRankThreeUpdate y (fun j ↦ c • g j + drift) t).coordinates := by
    unfold tropicalRankThreePackedPath
    rw [tropicalRankThreePath_apply]
    unfold tropicalRankThreePathValue
    have h0 : tropicalRankThreeDriverSlices (rankThreeCenteredChronologicalDriver N m ω) 0 = c • g 0+drift :=
      hz 0 (by decide)
    have h1 : tropicalRankThreeDriverSlices (rankThreeCenteredChronologicalDriver N m ω) 1 = c • g 1+drift :=
      hz 1 (by decide)
    have h2 : tropicalRankThreeDriverSlices (rankThreeCenteredChronologicalDriver N m ω) 2 = c • g 2+drift :=
      hz 2 (by decide)
    cases y
    simp [TropicalRankThreeState.ofCoordinates,TropicalRankThreeState.coordinates,tropicalRankThreeUpdate,
      tropicalPitmanPairFromMaximum,h0,h1,h2]
  have hCalc : d+drift t = d-c*k.val := by
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have ht : 0 ≤ t := by unfold t rankThreeMicroEdge; positivity
    change d + (-c*(N:ℝ)*max 0 t) = _
    rw [max_eq_right ht]
    unfold t rankThreeMicroEdge
    field_simp
    ring
  rw [hTop,tropicalRankThreeUpdate_affine _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)),hCalc,
    tropicalRankThreeUpdate_chronological_edge hN ω x hx]

end HalfSpaceKPZ.Polymer
