module

public import HalfSpaceKPZ.Polymer.TropicalPoissonTerminalFiber
public import HalfSpaceKPZ.Polymer.TropicalDysonMarkedWordGrid
public import HalfSpaceKPZ.Polymer.TropicalDysonPhysicalGrid

/-! # Exact terminal fiber averaging on the physical Poisson grid -/

noncomputable section
public section

open MeasureTheory Set HalfSpaceKPZ
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

open IntegralTropicalTriangle

/-- The terminal time of a grid, with the start used for an empty grid. -/
@[expose] def tropicalDysonPhysicalTerminal {d : ℕ} :
    TropicalDysonPhysicalGrid d → ℝ≥0 → ℝ≥0
  | [],s => s
  | (t,_)::rest,_ => tropicalDysonPhysicalTerminal rest t

/-- The actual insertion array at the selected physical clock. -/
@[expose] def tropicalChronologicalTerminalTriangle {d : ℕ} (N : ℕ) (t : ℝ≥0)
    (ω : ℕ → TropicalWord d) : IntegralTropicalTriangle (d+1) :=
  (zero (d+1)).insertWord (tropicalChronologicalLetters ω (poissonDriverVertex N t))

private theorem markedChronologicalWordGridValue_eq_physical {d : ℕ} (N : ℕ)
    (F : IntegralTropicalTriangle (d+1) → ℝ) (ω : ℕ → TropicalWord d)
    (grid : TropicalDysonPhysicalGrid d) (s : ℝ≥0)
    (hGrid : grid.Pairwise (fun a b ↦ a.1 ≤ b.1)) (hs : ∀ p ∈ grid, s ≤ p.1) :
    markedChronologicalWordGridValue F (zero (d+1)) ω
      (tropicalDysonPhysicalWordGrid N grid s) (poissonDriverVertex N s) =
      (grid.map (fun p ↦ p.2 (tropicalChronologicalDysonReadout N p.1 ω))).prod *
        F (tropicalChronologicalTerminalTriangle N (tropicalDysonPhysicalTerminal grid s) ω) := by
  induction grid generalizing s with
  | nil => simp [markedChronologicalWordGridValue,tropicalDysonPhysicalWordGrid,
      tropicalDysonPhysicalTerminal,tropicalChronologicalTerminalTriangle]
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    have hGrid' := List.pairwise_cons.mp hGrid
    have hst := hs _ List.mem_cons_self
    have hk : poissonDriverVertex N s+(poissonDriverVertex N t-poissonDriverVertex N s) =
        poissonDriverVertex N t := by
      apply Nat.add_sub_of_le
      exact Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hst) (Nat.cast_nonneg N)))
    rw [tropicalDysonPhysicalWordGrid,markedChronologicalWordGridValue,hk,
      ih t hGrid'.2 hGrid'.1,List.map_cons,List.prod_cons,mul_assoc]
    rfl

theorem tropicalPoissonTerminalFiberMean_unit {m : ℕ} (N : ℕ) (t : ℝ)
    (f : (TropicalHiddenIndex m → ℝ) → ℝ) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (y : Fin m → ℝ) : tropicalPoissonTerminalFiberMean N t f y ∈ Icc (0:ℝ) 1 := by
  unfold tropicalPoissonTerminalFiberMean
  let S := fiber m (tropicalPoissonTopChart N t y)
  have hB : (∑ q ∈ S, f (affineLatticePoint (rankThreeMesh N)
      (-((N:ℝ)*t)*rankThreeMesh N) q.hiddenCoordinates)) ≤ (S.card:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := Finset.sum_le_sum fun q _ ↦ (hf _).2
      _ = _ := by simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun q _ ↦ (hf _).1) (Nat.cast_nonneg _),?_⟩
  by_cases he : S.card = 0
  · change _ / (S.card:ℝ) ≤ _
    simp [he]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))).mpr hB

theorem tropicalPoissonTerminalFiberMean_center {m N : ℕ} (hN : 0 < N)
    (t : ℝ) (f : (TropicalHiddenIndex m → ℝ) → ℝ) (b : OYParticleConfiguration m) :
    tropicalPoissonTerminalFiberMean N t f (poissonDysonCenter N t b) =
      dysonFiberMean b (fun q ↦ f (affineLatticePoint (rankThreeMesh N)
        (-((N:ℝ)*t)*rankThreeMesh N) q.hiddenCoordinates)) := by
  unfold tropicalPoissonTerminalFiberMean dysonFiberMean dysonFiber
  have he : tropicalPoissonTopChart N t (poissonDysonCenter N t b) = dysonChart b.level := by
    funext i
    rw [tropicalPoissonTopChart,poissonSpatialGridRank_center hN,dysonChart]
  rw [he]

/-- Product tests of the complete visible grid may be multiplied by an
arbitrary unit-bounded terminal hidden test. Its conditional mean is the
uniform mean in the fiber at the terminal particle configuration. -/
theorem integral_tropicalChronological_terminalFiber {d N : ℕ} (hN : 0 < N)
    (grid : TropicalDysonPhysicalGrid d) (t : ℝ≥0) (ht : tropicalDysonPhysicalTerminal grid 0 = t)
    (hGrid : grid.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1)
    (f : (TropicalHiddenIndex (d+1) → ℝ) → ℝ) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ ω, (grid.map (fun p ↦ p.2 (tropicalChronologicalDysonReadout N p.1 ω))).prod *
      f (affineLatticePoint (rankThreeMesh N)
        (-((N:ℝ)*(t:ℝ))*rankThreeMesh N) (tropicalChronologicalTerminalTriangle N t ω).hiddenCoordinates)
      ∂(tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d))) =
    ∫ ω, (grid.map (fun p ↦ p.2 (tropicalChronologicalDysonReadout N p.1 ω))).prod *
      tropicalPoissonTerminalFiberMean N (t:ℝ) f (tropicalChronologicalDysonReadout N t ω)
      ∂(tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d)) := by
  let F (q : IntegralTropicalTriangle (d+1)) := f (affineLatticePoint (rankThreeMesh N)
    (-((N:ℝ)*(t:ℝ))*rankThreeMesh N) q.hiddenCoordinates)
  let H (q : IntegralTropicalTriangle (d+1)) := tropicalPoissonTerminalFiberMean N (t:ℝ) f
    (fun i ↦ ((dysonUpperLevels q i:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N)
  have hFH (a : OYParticleConfiguration (d+1)) : dysonFiberMean a F = dysonFiberMean a H := by
    have he (q : IntegralTropicalTriangle (d+1)) (hq : q ∈ dysonFiber a) :
        H q = dysonFiberMean a F := by
      unfold H
      rw [dysonUpperLevels_eq_of_mem_dysonFiber a hq]
      exact tropicalPoissonTerminalFiberMean_center hN (t:ℝ) f a
    have hConst : dysonFiberMean a (fun _ ↦ dysonFiberMean a F) = dysonFiberMean a F := by
      unfold dysonFiberMean
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (dysonFiber_card_pos a).ne'
    exact hConst.symm.trans (by
      unfold dysonFiberMean
      congr 1
      exact Finset.sum_congr rfl (fun q hq ↦ (he q hq).symm))
  have h := integral_markedChronologicalWordGridValue_zero_congr
    F H (fun _ ↦ hf _) (fun _ ↦ tropicalPoissonTerminalFiberMean_unit N (t:ℝ) f hf _)
    hFH (tropicalDysonPhysicalWordGrid N grid 0) (tropicalDysonPhysicalWordGrid_unit N grid hG 0)
  have hRead (J : IntegralTropicalTriangle (d+1) → ℝ) (ω : ℕ → TropicalWord d) :=
    markedChronologicalWordGridValue_eq_physical N J ω grid 0 hGrid (fun _ _ ↦ zero_le)
  simp only [poissonDriverVertex, NNReal.coe_zero,mul_zero,Int.floor_zero,Int.toNat_zero,ht] at hRead
  simp only [hRead] at h
  exact h

end HalfSpaceKPZ.Polymer
