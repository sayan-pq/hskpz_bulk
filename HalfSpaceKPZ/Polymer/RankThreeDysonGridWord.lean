module

public import HalfSpaceKPZ.Polymer.RankThreeDysonGridLimit
public import HalfSpaceKPZ.Polymer.TropicalRankThreePoissonClocks

/-! # Observing the actual inserted word on a finite floor grid -/

noncomputable section
public section

open MeasureTheory Set
open scoped Classical NNReal

namespace HalfSpaceKPZ.Polymer

/-- The increasing centered row read from an actual integer array, with
the three deterministic particle offsets included. -/
@[expose] def rankThreeCenteredParticleReadout (N : ℕ) (t : ℝ) (q : RankThreeIntegralArray) : Fin 3 → ℝ :=
  fun i ↦ ((rankThreeUpperParticleLevels q i:ℝ)-(N:ℝ)*t)/Real.sqrt N

/-- Recursively insert one independent Poisson word per time block, test
the observed upper rows, and retain a terminal test of the hidden rows. -/
@[expose] def rankThreePoissonGridWordTest (N : ℕ) (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ) → ℝ≥0 → RankThreeIntegralArray → ℝ
  | [],s,q => F (rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*(s:ℝ))*rankThreeMesh N) q)
  | (t,G)::rest,s,q => if s<t then
    rankThreePoissonWordStep (3*(poissonDriverVertex N t-poissonDriverVertex N s:ℕ))
      (fun p ↦ G (rankThreeCenteredParticleReadout N (t:ℝ) p)*rankThreePoissonGridWordTest N F rest t p) q
    else 0

private theorem rankThreeCenteredParticleReadout_eq {N : ℕ} (t : ℝ)
    (a : OYParticleConfiguration 3) {q : RankThreeIntegralArray} (hq : q ∈ rankThreeParticleFiber a) :
    rankThreeCenteredParticleReadout N t q = poissonDysonCenter N t a := by
  unfold rankThreeCenteredParticleReadout poissonDysonCenter
  rw [rankThreeUpperParticleLevels_eq_of_mem_fiber a hq]

private theorem unit_range_mul {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem rankThreePoissonGridWordTest_mem_Icc (N : ℕ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (q : RankThreeIntegralArray) :
    rankThreePoissonGridWordTest N F grid s q ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing s q with
  | nil => exact hF _
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    rw [rankThreePoissonGridWordTest]
    split
    · have hU (p : RankThreeIntegralArray) :
          G (rankThreeCenteredParticleReadout N (t:ℝ) p)*rankThreePoissonGridWordTest N F rest t p ∈ Icc (0:ℝ) 1 :=
        unit_range_mul (hG _ List.mem_cons_self _) (ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t p)
      rw [rankThreePoissonWordStep_eq_integral _ _ hU]
      have hMeas : Measurable (fun (w : RankThreeWord) ↦
          G (rankThreeCenteredParticleReadout N (t:ℝ) (rankThreeInsertWord q (List.ofFn w.letters)))*
            rankThreePoissonGridWordTest N F rest t (rankThreeInsertWord q (List.ofFn w.letters))) :=
        Measurable.of_discrete
      have hI : Integrable _ (rankThreePoissonWordLaw (3*(poissonDriverVertex N t-poissonDriverVertex N s:ℕ))) :=
        (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs,abs_of_nonneg (hU _).1]
            exact (hU _).2)
      refine ⟨integral_nonneg (fun w ↦ (hU _).1),?_⟩
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono hI (integrable_const (1:ℝ)) (fun w ↦ (hU _).2)
    · exact ⟨le_rfl,zero_le_one⟩

/-- Exact finite-grid equality of the inserted-word test and the
Doob endpoint/terminal-fiber integrals. -/
theorem rankThreeFiberMean_poissonGridWordTest {N : ℕ} (hN : 0<N)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (s : ℝ≥0) (a : OYParticleConfiguration 3) :
    rankThreeFiberMean a (rankThreePoissonGridWordTest N F grid s) =
      rankThreePoissonGridFiberTest N F grid s a := by
  induction grid generalizing s a with
  | nil =>
    rw [rankThreePoissonGridFiberTest,integral_rankThreePoissonHiddenLaw_center hN]
    rfl
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    by_cases hst : s<t
    · let H (b : OYParticleConfiguration 3) := rankThreePoissonGridFiberTest N F rest t b
      have hGR : ∀ p ∈ rest, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 :=
        fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
      have hU (q : RankThreeIntegralArray) :
          G (rankThreeCenteredParticleReadout N (t:ℝ) q)*rankThreePoissonGridWordTest N F rest t q ∈ Icc (0:ℝ) 1 :=
        unit_range_mul (hG _ List.mem_cons_self _) (rankThreePoissonGridWordTest_mem_Icc N F hF rest hGR t q)
      let V (y : Fin 3 → ℝ) := G y*H (rankThreeCeilingConfiguration N (t:ℝ) y)
      have hM : Measurable V := G.measurable.mul (measurable_rankThreeCeilingConfiguration_test N (t:ℝ) H)
      have hV (y) : V y ∈ Icc (0:ℝ) 1 :=
        unit_range_mul (hG _ List.mem_cons_self _) (rankThreePoissonGridFiberTest_mem_Icc N F hF rest hGR t _)
      have hRate : (poissonDysonFloorEndpointLaw (by decide) N hst a : Measure (Fin 3 → ℝ)) =
          poissonDysonEndpointMeasure_atRate N (poissonDysonFloorRate N s t) (s:ℝ) (t:ℝ) a := by
        rw [coe_poissonDysonFloorEndpointLaw,poissonDysonEndpointMeasure_atRate]
        simp_rw [oyPoissonDysonTransition_floorRate N hst]
      have hDiff : ((t:ℝ)-(s:ℝ)).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))).ne'
      have hClock : (3:ℝ≥0)*poissonDysonFloorRate N s t*((t:ℝ)-(s:ℝ)).toNNReal =
          3*(poissonDriverVertex N t-poissonDriverVertex N s:ℕ) := by
        rw [poissonDysonFloorRate,mul_assoc,div_mul_cancel₀ _ hDiff]
      simp only [rankThreePoissonGridWordTest,ite_eq_left hst,rankThreePoissonGridFiberTest,dite_eq_left hst,hRate]
      change _ = ∫ y, V y ∂poissonDysonEndpointMeasure_atRate N (poissonDysonFloorRate N s t) (s:ℝ) (t:ℝ) a
      rw [rankThreeFiberMean_poissonWordStep _ _ _ hU,
        integral_poissonDysonEndpointMeasure_atRate (by decide) N _ (NNReal.coe_le_coe.mpr hst.le) a V hM hV]
      change _ = oyPoissonizedDyson ((3:ℝ≥0)*poissonDysonFloorRate N s t*((t:ℝ)-(s:ℝ)).toNNReal) _ a
      rw [hClock]
      congr 1
      funext b
      unfold V H
      rw [rankThreeCeilingConfiguration_center hN,← ih hGR t b]
      unfold rankThreeFiberMean
      rw [← mul_div_assoc,Finset.mul_sum]
      refine congrArg (fun u : ℝ ↦ u / ((rankThreeParticleFiber b).card:ℝ)) (Finset.sum_congr rfl ?_)
      intro q hq
      exact congrArg (fun y ↦ G y*rankThreePoissonGridWordTest N F rest t q)
        (rankThreeCenteredParticleReadout_eq (t:ℝ) b hq)
    · simp [rankThreePoissonGridWordTest,rankThreePoissonGridFiberTest,hst,rankThreeFiberMean]

end HalfSpaceKPZ.Polymer
