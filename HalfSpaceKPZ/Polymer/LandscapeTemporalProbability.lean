module

public import HalfSpaceKPZ.Polymer.LandscapeTemporalIncrement
public import HalfSpaceKPZ.Polymer.LandscapeSpatialModulus
public import HalfSpaceKPZ.Polymer.LandscapeLargeSlabScale
public import HalfSpaceKPZ.Polymer.LandscapeShortSlabCentering

/-! # Combining the spatial and short-time probability estimates -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The temporal increment fails its combined threshold only when spatial
oscillation, the centered short-slab mass, or cut retention fails. -/
theorem measure_landscapeSHE_terminalTime_increment_gt_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (a b : SpaceTime) (r u v J K ε : ℝ) (har : a.2 < r) (hrb : r < b.2)
    (huv : u < v) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) :
    let σ := landscapeSHESpatialScale T
    let β := landscapeSHEInverseTemperature T
    let A : SpaceTime := (σ*a.1,T*a.2)
    let B : SpaceTime := (σ*b.1,T*b.2)
    let H := landscapeSHEHeight Z hT ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩
    let F (z : ℝ) := landscapeSHEHeight Z hT ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩
    let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩
    let M (ω : NoiseTests → ℝ) := compactLaplaceValue β u v (fun z => G z ω)+Real.log σ/β
    let q := fullSHECutMassRatio Z A B (T*r)
      (mul_lt_mul_of_pos_left har hT) (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v))
    whiteNoiseLaw {ω | J+K+2*ε/β < |H ω-F b.1 ω|} ≤
      whiteNoiseLaw {ω | ∃ z ∈ Icc u v, J < |F z ω-F b.1 ω|} +
      whiteNoiseLaw {ω | K < |M ω|} + whiteNoiseLaw {ω | q ω < 1-ε} := by
  intro σ β A B H F G M q
  let U := {ω | ∃ z ∈ Icc u v, J < |F z ω-F b.1 ω|}
  let V := {ω | K < |M ω|}
  let W := {ω | q ω < 1-ε}
  have hBad : ∀ᵐ ω ∂whiteNoiseLaw,
      ω ∈ {ω | J+K+2*ε/β < |H ω-F b.1 ω|} → ω ∈ (U ∪ V) ∪ W := by
    filter_upwards [ae_abs_landscapeSHE_terminal_increment_sub_compact_short_mass_le_of_retention Z]
      with ω hω hωBad
    by_contra hn
    have hU : ∀ z ∈ Icc u v, |F z ω-F b.1 ω| ≤ J := by
      intro z hz
      exact le_of_not_gt fun h => hn (Or.inl (Or.inl ⟨z,hz,h⟩))
    have hV : |M ω| ≤ K := le_of_not_gt fun h => hn (Or.inl (Or.inr h))
    have hW : 1-ε ≤ q ω := le_of_not_gt fun h => hn (Or.inr h)
    have h := hω T hT a b r u v J ε har hrb huv hε hε₁ hW hU
    change |H ω-F b.1 ω-M ω| ≤ J+2*ε/β at h
    have habs : |H ω-F b.1 ω| ≤ |H ω-F b.1 ω-M ω|+|M ω| := by
      have h' := abs_sub_le (H ω-F b.1 ω) (M ω) 0
      simpa only [sub_zero] using h'
    change J+K+2*ε/β < |H ω-F b.1 ω| at hωBad
    linarith
  calc
    _ ≤ whiteNoiseLaw ((U ∪ V) ∪ W) := measure_mono_ae hBad
    _ ≤ whiteNoiseLaw (U ∪ V)+whiteNoiseLaw W := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_union_le _ _) le_rfl

end HalfSpaceKPZ.Polymer
