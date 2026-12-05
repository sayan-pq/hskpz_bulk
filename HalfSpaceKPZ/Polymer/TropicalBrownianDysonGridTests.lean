module

public import HalfSpaceKPZ.Polymer.TropicalDysonPhysicalGrid
public import HalfSpaceKPZ.Polymer.PoissonDysonVisibleGridLimit

/-! # Matching the actual native melon and Dyson on visible grid tests -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

theorem dysonGridBackward_physical_eq_visibleGridTest {d N : ℕ} (hN : 0 < N)
    (grid : TropicalDysonPhysicalGrid d) (hGrid : grid.Pairwise (fun u v ↦ u.1 < v.1))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (hs : ∀ p ∈ grid, s < p.1)
    (a : OYParticleConfiguration (d+1)) :
    IntegralTropicalTriangle.dysonGridBackward (tropicalDysonPhysicalWordGrid N grid s) a =
      poissonDysonVisibleGridTest (Nat.succ_pos d) N grid s a := by
  induction grid generalizing s a with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    have hst := hs (t,G) List.mem_cons_self
    have hNext := List.pairwise_cons.mp hGrid
    have hRest : ∀ p ∈ rest, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 :=
      fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    let V (y : Fin (d+1) → ℝ) := G y*poissonDysonVisibleGridTest (Nat.succ_pos d) N rest t
      (poissonDysonCeilingConfiguration N (t:ℝ) y)
    have hMeas : Measurable V := G.measurable.mul (measurable_poissonDysonCeilingConfiguration_test _ _ _)
    have hUnit (y : Fin (d+1) → ℝ) : V y ∈ Icc (0:ℝ) 1 := by
      have h₁ := hG (t,G) List.mem_cons_self y
      have h₂ := poissonDysonVisibleGridTest_mem_Icc (Nat.succ_pos d) N rest hRest t
        (poissonDysonCeilingConfiguration N (t:ℝ) y)
      exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩
    rw [tropicalDysonPhysicalWordGrid,IntegralTropicalTriangle.dysonGridBackward,
      poissonDysonVisibleGridTest,dite_eq_left hst]
    change _ = ∫ y, V y ∂(poissonDysonFloorEndpointLaw (Nat.succ_pos d) N hst a : Measure _)
    rw [integral_poissonDysonFloorEndpointLaw_eq_poissonized _ _ hst _ V hMeas hUnit]
    congr 1
    funext b
    rw [ih hNext.2 hRest t hNext.1 b]
    simp only [V,poissonDysonCeilingConfiguration_center hN]
    rfl

theorem integral_tropicalChronologicalDysonReadout_eq_visibleGridTest {d N : ℕ} (hN : 0 < N)
    (grid : TropicalDysonPhysicalGrid d) (hGrid : grid.Pairwise (fun u v ↦ u.1 < v.1))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (hs : ∀ p ∈ grid, 0 < p.1) :
    (∫ ω, (grid.map (fun p ↦ p.2 (tropicalChronologicalDysonReadout N p.1 ω))).prod
        ∂(tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d))) =
      poissonDysonVisibleGridTest (Nat.succ_pos d) N grid 0 (oyConsecutiveParticleConfiguration (d+1) 0) := by
  rw [integral_tropicalChronologicalDysonReadout_product N grid hG (hGrid.imp (fun h ↦ h.le)),
    dysonGridBackward_physical_eq_visibleGridTest hN grid hGrid hG 0 hs]

/-- Product observables on a finite vector of visible evaluations. -/
private def tropicalDysonGridTestProduct {d r : ℕ}
    (G : Fin r → ((Fin (d+1) → ℝ) →ᵇ ℝ)) : (Fin r → Fin (d+1) → ℝ) →ᵇ ℝ :=
  ∏ j, (G j).compContinuous ⟨fun x ↦ x j,continuous_apply j⟩

private theorem tropicalDysonGridTestProduct_apply {d r : ℕ}
    (G : Fin r → ((Fin (d+1) → ℝ) →ᵇ ℝ)) (x : Fin r → Fin (d+1) → ℝ) :
    tropicalDysonGridTestProduct G x = ∏ j, G j (x j) := by
  simp [tropicalDysonGridTestProduct]

/-- The actual native Brownian melon agrees with the exact Dyson entrance
and transitions on every product of bounded continuous tests at a positive grid. -/
theorem integral_tropicalBrownianMelonLaw_dysonVisibleGrid {d r : ℕ} (t : Fin (r+1) → ℝ≥0)
    (ht : StrictMono t) (hPos : ∀ j, 0 < t j)
    (G : Fin (r+1) → ((Fin (d+1) → ℝ) →ᵇ ℝ)) (hG : ∀ j y, G j y ∈ Icc (0:ℝ) 1) :
    (∫ f, (∏ j, G j (fun i ↦ f (i.rev,(t j:ℝ))))
        ∂(tropicalBrownianMelonLaw d : Measure C(Fin (d+1) × ℝ,ℝ))) =
      ∫ y, G 0 y * brownianDysonVisibleGridTest (List.ofFn (fun j : Fin r ↦ (t j.succ,G j.succ))) (t 0) y
        ∂(brownianDysonOrderedEntranceLaw (n := d+1) (hPos 0) : Measure (Fin (d+1) → ℝ)) := by
  let grid : TropicalDysonPhysicalGrid d := List.ofFn (fun j ↦ (t j,G j))
  have hGrid : grid.Pairwise (fun u v ↦ u.1<v.1) := by
    rw [show grid = List.ofFn (fun j ↦ (t j,G j)) from rfl,List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_ofFn]
    exact ht (show Fin.cast List.length_ofFn i < Fin.cast List.length_ofFn j from hij)
  have hGood : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 := by
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact hG j
  have hTimes : ∀ p ∈ grid, 0 < p.1 := by
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact hPos j
  let m (N : ℕ) := N*N
  have hm (R : ℕ) : ∀ᶠ N : ℕ in atTop, N*R<m N := by
    filter_upwards [eventually_gt_atTop R] with N hN
    exact Nat.mul_lt_mul_of_pos_left hN (Nat.zero_lt_of_lt hN)
  let Q := tropicalDysonGridTestProduct G
  have hLaw := tendsto_tropicalChronologicalDysonReadout d hm t
  have hExpect := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaw Q
  let rest := List.ofFn (fun j : Fin r ↦ (t j.succ,G j.succ))
  have hFirst : grid = (t 0,G 0)::rest := List.ofFn_succ
  have hLimit := tendsto_poissonDysonVisibleGridTest_staircase (Nat.succ_pos d) (hPos 0) (G 0) rest
    (hFirst ▸ hGrid) (hFirst ▸ hGood) (oyConsecutiveParticleConfiguration (d+1) 0)
    (by funext i; simp [oyConsecutiveParticleConfiguration])
  rw [← hFirst] at hLimit
  have hEq : ∀ᶠ N : ℕ in atTop, (∫ x, Q x ∂((tropicalPoissonClockLaw d).map
      (fun ω j ↦ tropicalChronologicalDysonReadout N (t j) ω) : Measure (Fin (r+1) → Fin (d+1) → ℝ))) =
      poissonDysonVisibleGridTest (Nat.succ_pos d) N grid 0 (oyConsecutiveParticleConfiguration (d+1) 0) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have mRead : Measurable (fun ω j ↦ tropicalChronologicalDysonReadout N (t j) ω
        : (ℕ → TropicalWord d) → Fin (r+1) → Fin (d+1) → ℝ) :=
      Measurable.of_eval fun j ↦ measurable_tropicalChronologicalDysonReadout N (t j)
    rw [ProbabilityMeasure.toMeasure_map,integral_map mRead.aemeasurable Q.continuous.aestronglyMeasurable,
      ← integral_tropicalChronologicalDysonReadout_eq_visibleGridTest hN grid hGrid hGood hTimes]
    apply integral_congr_ae
    exact ae_of_all _ fun ω ↦ by
      simp [Q,tropicalDysonGridTestProduct_apply,grid,List.map_ofFn,List.prod_ofFn,Fin.prod_univ_succ]
  have h := tendsto_nhds_unique (hExpect.congr' hEq) hLimit
  have mEval : Measurable (fun f (j : Fin (r+1)) (i : Fin (d+1)) ↦ f (i.rev,(t j:ℝ))
      : C(Fin (d+1) × ℝ,ℝ) → Fin (r+1) → Fin (d+1) → ℝ) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
  rw [ProbabilityMeasure.toMeasure_map,integral_map mEval.aemeasurable Q.continuous.aestronglyMeasurable] at h
  simpa only [Q,tropicalDysonGridTestProduct_apply,rest] using h

end HalfSpaceKPZ.Polymer
