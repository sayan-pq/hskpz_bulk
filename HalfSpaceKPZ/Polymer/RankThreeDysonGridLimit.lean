module

public import HalfSpaceKPZ.Polymer.RankThreeDysonMarkedLimit
public import HalfSpaceKPZ.Polymer.PoissonDysonVaryingTest
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Finite rank-three Dyson tests with a terminal hidden fiber -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped Classical ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def rankThreeCeilingOfIndices (l : Fin 3 → ℤ) : OYParticleConfiguration 3 :=
  if h : (∀ i, 0≤l i) ∧ StrictMono (fun i ↦ (l i).toNat) then ⟨_,h.2⟩
  else oyConsecutiveParticleConfiguration 3 0

/-- Recover the particle configuration selected by ceiling, with a
default used only outside valid cells. -/
@[expose] def rankThreeCeilingConfiguration (N : ℕ) (t : ℝ) (y : Fin 3 → ℝ) : OYParticleConfiguration 3 :=
  rankThreeCeilingOfIndices (fun i ↦ oyPoissonSpatialGridRank N t (y i))

theorem measurable_rankThreeCeilingConfiguration_test (N : ℕ) (t : ℝ) (F : OYParticleConfiguration 3 → ℝ) :
    Measurable (fun y ↦ F (rankThreeCeilingConfiguration N t y)) :=
  (measurable_of_countable (F ∘ rankThreeCeilingOfIndices)).comp
    (Measurable.of_eval (measurable_poissonSpatialGridRank N t))

theorem rankThreeCeilingConfiguration_center {N : ℕ} (hN : 0<N) (t : ℝ)
    (b : OYParticleConfiguration 3) : rankThreeCeilingConfiguration N t (poissonDysonCenter N t b) = b := by
  simp only [rankThreeCeilingConfiguration,poissonSpatialGridRank_center hN,rankThreeCeilingOfIndices,
    Int.natCast_nonneg,Int.toNat_natCast,forall_const,true_and]
  rw [dite_eq_left b.strictMono]

private theorem rankThreeCeilingConfiguration_round {N : ℕ} (hN : 0<N) (t : ℝ) (y : Fin 3 → ℝ) :
    rankThreeCeilingConfiguration N t (poissonDysonRound N t y) = rankThreeCeilingConfiguration N t y := by
  have hs := (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  unfold rankThreeCeilingConfiguration
  congr 1
  funext i
  unfold poissonDysonRound
  unfold oyPoissonSpatialGridRank
  rw [mul_div_cancel₀ _ hs,show (N:ℝ)*t+(((⌈(N:ℝ)*t+√(N:ℝ)*y i⌉ : ℤ):ℝ)-(N:ℝ)*t)=
    (((⌈(N:ℝ)*t+√(N:ℝ)*y i⌉ : ℤ):ℝ)) by ring,Int.ceil_intCast]

theorem tendsto_poissonDysonCenter_rankThreeCeilingConfiguration {t : ℝ} (ht : 0<t)
    (y : Fin 3 → ℝ) (hy : StrictMono y) :
    Tendsto (fun N ↦ poissonDysonCenter N t (rankThreeCeilingConfiguration N t y)) atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply (tendsto_oyPoissonSpatialGridRank_center t (y i)).congr'
  filter_upwards [eventually_poissonDysonCell_valid ht y hy] with N hN
  unfold rankThreeCeilingConfiguration rankThreeCeilingOfIndices
  rw [dite_eq_left hN]
  unfold poissonDysonCenter
  rw [show (((oyPoissonSpatialGridRank N t (y i)).toNat:ℕ):ℝ) =
    (oyPoissonSpatialGridRank N t (y i):ℝ) by exact_mod_cast Int.toNat_of_nonneg (hN.1 i)]

/-- Successive visible endpoint tests, with a hidden test at the last
time (or at the start for an empty schedule), evaluated backward on the
lattice. -/
@[expose] def rankThreePoissonGridFiberTest (N : ℕ) (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ) → ℝ≥0 → OYParticleConfiguration 3 → ℝ
  | [],s,a => ∫ z, F z ∂(rankThreePoissonHiddenLaw N (s:ℝ) (poissonDysonCenter N (s:ℝ) a) : Measure RankThreeHidden)
  | (t,G)::rest,s,a => if hs : s<t then
      ∫ y, G y * rankThreePoissonGridFiberTest N F rest t (rankThreeCeilingConfiguration N (t:ℝ) y)
        ∂(poissonDysonFloorEndpointLaw (by decide) N hs a : Measure (Fin 3 → ℝ))
    else 0

/-- Brownian Dyson backward testing with the uniform hidden fiber at the
last observed upper row. -/
@[expose] def rankThreeBrownianGridFiberTest (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ) → ℝ≥0 → (Fin 3 → ℝ) → ℝ
  | [],_,x => rankThreeContinuumFiberTest F x
  | (t,G)::rest,s,x => if s<t then
      ∫ y, G y * rankThreeBrownianGridFiberTest F rest t y ∂brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal x
    else 0

private theorem integral_mem_Icc_zero_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (mg : Measurable g) (hg : ∀ y, g y ∈ Icc (0:ℝ) 1) :
    (∫ y, g y ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun y ↦ (hg y).1),?_⟩
  have hI : Integrable g μ := (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hg y).1]; exact (hg y).2)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hI (integrable_const (1:ℝ)) (fun y ↦ (hg y).2)

private theorem unit_test_mul {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem rankThreePoissonGridFiberTest_mem_Icc (N : ℕ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (a : OYParticleConfiguration 3) :
    rankThreePoissonGridFiberTest N F grid s a ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing s a with
  | nil =>
    rw [rankThreePoissonGridFiberTest]
    exact integral_mem_Icc_zero_one F.measurable hF
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    rw [rankThreePoissonGridFiberTest]
    split
    · apply integral_mem_Icc_zero_one (G.measurable.mul
        (measurable_rankThreeCeilingConfiguration_test N (t:ℝ) (rankThreePoissonGridFiberTest N F rest t)))
      exact fun y ↦ unit_test_mul (hG _ (List.mem_cons_self) y)
        (ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t _)
    · exact ⟨le_rfl,zero_le_one⟩

/-- The marked finite-grid tests converge from any diffusive moving
strictly ordered start, including an empty grid testing the initial fiber. -/
theorem tendsto_rankThreeDysonGridFiberTest
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hGrid : grid.Pairwise (fun u v ↦ u.1<v.1)) (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (s : ℝ≥0) (hs : ∀ p ∈ grid, s<p.1) (a : ℕ → OYParticleConfiguration 3)
    (x : Fin 3 → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N (s:ℝ) (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ rankThreePoissonGridFiberTest N F grid s (a N)) atTop
      (𝓝 (rankThreeBrownianGridFiberTest F grid s x)) := by
  induction grid generalizing s a x with
  | nil =>
    simp only [rankThreePoissonGridFiberTest,rankThreeBrownianGridFiberTest,rankThreeContinuumFiberTest_eq F x hx]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_rankThreePoissonHiddenLaw tendsto_id (s:ℝ) _ x hx ha) F
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    have hst := hs (t,G) (List.mem_cons_self)
    have hst' : (s:ℝ)<(t:ℝ) := NNReal.coe_lt_coe.mpr hst
    have ht : 0<(t:ℝ) := lt_of_le_of_lt s.2 hst'
    have hNext := List.pairwise_cons.mp hGrid
    have hGR : ∀ p ∈ rest, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 :=
      fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    have hRate (N) : (poissonDysonFloorEndpointLaw (by decide) N hst (a N) : Measure (Fin 3 → ℝ)) =
        poissonDysonEndpointMeasure_atRate N (poissonDysonFloorRate N s t) (s:ℝ) (t:ℝ) (a N) := by
      rw [coe_poissonDysonFloorEndpointLaw,poissonDysonEndpointMeasure_atRate]
      simp_rw [oyPoissonDysonTransition_floorRate N hst]
    let V (N : ℕ) (y : Fin 3 → ℝ) := G y*rankThreePoissonGridFiberTest N F rest t
      (rankThreeCeilingConfiguration N (t:ℝ) y)
    simp only [rankThreePoissonGridFiberTest,dite_eq_left hst,rankThreeBrownianGridFiberTest,ite_eq_left hst,hRate]
    apply tendsto_integral_poissonDysonEndpointMeasure_varying_atRate (by decide)
      hst' ht (fun N ↦ poissonDysonFloorRate N s t)
      (Eventually.of_forall fun N ↦ poissonDysonFloorRate_clock_bound N hst) a x hx ha V
      (fun y ↦ G y*rankThreeBrownianGridFiberTest F rest t y)
      (C:=1)
    · intro N
      exact G.measurable.mul
        (measurable_rankThreeCeilingConfiguration_test N (t:ℝ) (rankThreePoissonGridFiberTest N F rest t))
    · intro N y
      have h := unit_test_mul (hG _ (List.mem_cons_self) y)
        (rankThreePoissonGridFiberTest_mem_Icc N F hF rest hGR t (rankThreeCeilingConfiguration N (t:ℝ) y))
      change ‖V N y‖≤1
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    · intro y hy
      have hRound : Tendsto (fun N ↦ poissonDysonRound N (t:ℝ) y) atTop (𝓝 y) := by
        exact tendsto_pi_nhds.mpr fun i ↦ tendsto_oyPoissonSpatialGridRank_center (t:ℝ) (y i)
      have hRest := ih hNext.2 hGR t hNext.1 (fun N ↦ rankThreeCeilingConfiguration N (t:ℝ) y)
        y hy (tendsto_poissonDysonCenter_rankThreeCeilingConfiguration ht y hy)
      apply ((G.continuous.continuousAt.tendsto.comp hRound).mul hRest).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      unfold V
      rw [rankThreeCeilingConfiguration_round hN]
      rfl

end HalfSpaceKPZ.Polymer
