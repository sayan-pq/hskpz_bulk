module

public import HalfSpaceKPZ.Polymer.TropicalDysonChronologicalGrid
public import HalfSpaceKPZ.Polymer.TropicalChronologicalDysonReadout
public import HalfSpaceKPZ.Polymer.PoissonDysonEndpointExpectation

/-! # Exact physical-time grid tests for the scaled chronological melon -/

noncomputable section
public section

open Finset MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- A finite list of macroscopic observation times and their centered tests. -/
abbrev TropicalDysonPhysicalGrid (d : ℕ) :=
  List (ℝ≥0 × BoundedContinuousFunction (Fin (d+1) → ℝ) ℝ)

/-- The physical grid becomes a grid of floor-clock blocks with affine
readouts of the visible particle positions. -/
@[expose] def tropicalDysonPhysicalWordGrid {d : ℕ} (N : ℕ) :
    TropicalDysonPhysicalGrid d → ℝ≥0 → IntegralTropicalTriangle.WordGrid d
  | [],_ => []
  | (t,G)::rest,s =>
    (poissonDriverVertex N t-poissonDriverVertex N s,
      fun a ↦ G (fun i ↦ ((a i:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N)) ::
      tropicalDysonPhysicalWordGrid N rest t

theorem tropicalDysonPhysicalWordGrid_unit {d : ℕ} (N : ℕ) (grid : TropicalDysonPhysicalGrid d)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (s : ℝ≥0) :
    ∀ p ∈ tropicalDysonPhysicalWordGrid N grid s, ∀ a, p.2 a ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing s with
  | nil => simp [tropicalDysonPhysicalWordGrid]
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    intro r hr a
    rw [tropicalDysonPhysicalWordGrid,List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hG _ List.mem_cons_self _
    · exact ih (fun u hu ↦ hG u (List.mem_cons_of_mem _ hu)) t r hr a

private theorem monotone_tropicalDysonDriverVertex (N : ℕ) : Monotone (poissonDriverVertex N) := by
  intro s t hst
  exact Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr hst) (Nat.cast_nonneg N)))

theorem chronologicalWordGridValue_eq_physical_product {d : ℕ} (N : ℕ) (ω : ℕ → TropicalWord d)
    (grid : TropicalDysonPhysicalGrid d) (s : ℝ≥0)
    (hGrid : grid.Pairwise (fun a b ↦ a.1 ≤ b.1)) (hs : ∀ p ∈ grid, s ≤ p.1) :
    IntegralTropicalTriangle.chronologicalWordGridValue (IntegralTropicalTriangle.zero (d+1)) ω
      (tropicalDysonPhysicalWordGrid N grid s) (poissonDriverVertex N s) =
      (grid.map (fun p ↦ p.2 (tropicalChronologicalDysonReadout N p.1 ω))).prod := by
  induction grid generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    have hGrid' := List.pairwise_cons.mp hGrid
    have hk : poissonDriverVertex N s+(poissonDriverVertex N t-poissonDriverVertex N s) =
        poissonDriverVertex N t :=
      Nat.add_sub_of_le (monotone_tropicalDysonDriverVertex N (hs _ List.mem_cons_self))
    rw [tropicalDysonPhysicalWordGrid,IntegralTropicalTriangle.chronologicalWordGridValue,hk,
      ih t hGrid'.2 hGrid'.1]
    rfl

/-- The exact joint expectation of the physical floor-grid readout under the
actual independent chronological Poisson word law. -/
theorem integral_tropicalChronologicalDysonReadout_product {d : ℕ} (N : ℕ)
    (grid : TropicalDysonPhysicalGrid d) (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1)
    (hGrid : grid.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (∫ ω, (grid.map (fun p ↦ p.2 (tropicalChronologicalDysonReadout N p.1 ω))).prod
        ∂(tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d))) =
      IntegralTropicalTriangle.dysonGridBackward (tropicalDysonPhysicalWordGrid N grid 0)
        (oyConsecutiveParticleConfiguration (d+1) 0) := by
  have hZero : poissonDriverVertex N 0 = 0 := by simp [poissonDriverVertex]
  have he (ω : ℕ → TropicalWord d) :=
    chronologicalWordGridValue_eq_physical_product N ω grid 0 hGrid (fun _ _ ↦ zero_le)
  simp only [hZero] at he
  simp_rw [← he]
  exact IntegralTropicalTriangle.integral_chronologicalWordGridValue_zero _
    (tropicalDysonPhysicalWordGrid_unit N grid hG 0)

/-- On a positive macroscopic interval, the exact floor-grid kernel integral
is the microscopic Poisson Dyson operator after grouping bins. -/
theorem integral_poissonDysonFloorEndpointLaw_eq_poissonized {m : ℕ} (hm : 0 < m) (N : ℕ)
    {s t : ℝ≥0} (hst : s<t) (a : OYParticleConfiguration m)
    (f : (Fin m → ℝ) → ℝ) (hf : Measurable f) (hU : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    (∫ y, f y ∂(poissonDysonFloorEndpointLaw hm N hst a : Measure (Fin m → ℝ))) =
      oyPoissonizedDyson ((m:ℝ≥0)*((poissonDriverVertex N t-poissonDriverVertex N s:ℕ):ℝ≥0))
        (fun b ↦ f (poissonDysonCenter N (t:ℝ) b)) a := by
  have hRate : (poissonDysonFloorEndpointLaw hm N hst a : Measure (Fin m → ℝ)) =
      poissonDysonEndpointMeasure_atRate N (poissonDysonFloorRate N s t) (s:ℝ) (t:ℝ) a := by
    rw [coe_poissonDysonFloorEndpointLaw,poissonDysonEndpointMeasure_atRate]
    simp_rw [oyPoissonDysonTransition_floorRate N hst]
  rw [hRate,integral_poissonDysonEndpointMeasure_atRate hm _ _ (NNReal.coe_le_coe.mpr hst.le) a f hf hU]
  have hDiff : ((t:ℝ)-(s:ℝ)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))).ne'
  rw [poissonDysonFloorRate,mul_assoc,div_mul_cancel₀ _ hDiff]

end HalfSpaceKPZ.Polymer
