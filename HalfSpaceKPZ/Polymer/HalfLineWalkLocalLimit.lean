module

public import HalfSpaceKPZ.Heat.Kernels
public import HalfSpaceKPZ.Polymer.SimpleWalkLocalLimit
import Mathlib.Tactic.Ring

/-! # Dirichlet and unweighted reflected local limits, including endpoints on the wall -/

public section

open Filter
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_image_kernels {n : ℕ → ℕ} {i j : ℕ → ℤ} {t : ℝ≥0} {x y : ℝ}
    (ht : 0 < (t : ℝ)) (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 (t : ℝ)))
    (hi : Tendsto (fun N : ℕ ↦ (i N : ℝ) / Real.sqrt N) atTop (𝓝 x))
    (hj : Tendsto (fun N : ℕ ↦ (j N : ℝ) / Real.sqrt N) atTop (𝓝 y))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + (j N - i N))) :
    Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * simpleWalkMass (n N) (j N - i N)) atTop
      (𝓝 (heatKernel t (y - x))) ∧
    Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * simpleWalkMass (n N) (j N + i N)) atTop
      (𝓝 (heatKernel t (y + x))) := by
  have hminus : Tendsto (fun N : ℕ ↦ ((j N - i N : ℤ) : ℝ) / Real.sqrt N) atTop (𝓝 (y - x)) := by
    simpa only [Int.cast_sub, sub_div] using hj.sub hi
  have hplus : Tendsto (fun N : ℕ ↦ ((j N + i N : ℤ) : ℝ) / Real.sqrt N) atTop (𝓝 (y + x)) := by
    simpa only [Int.cast_add, add_div] using hj.add hi
  have hpar' : ∀ᶠ N in atTop, Even ((n N : ℤ) + (j N + i N)) := by
    filter_upwards [hpar] with N hN
    obtain ⟨k, hk⟩ := hN
    exact ⟨k + i N, by omega⟩
  rw [heatKernel_apply, heatKernel_apply]
  exact ⟨tendsto_simpleWalkMass_diffusive ht hn hminus hpar,
    tendsto_simpleWalkMass_diffusive ht hn hplus hpar'⟩

/-- The killed local limit allows nonnegative endpoint sequences, including wall visits. -/
theorem tendsto_killedWalkMass_diffusive {n : ℕ → ℕ} {i j : ℕ → ℤ} {t x y : ℝ≥0}
    (ht : 0 < (t : ℝ)) (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 (t : ℝ)))
    (hi : Tendsto (fun N : ℕ ↦ (i N : ℝ) / Real.sqrt N) atTop (𝓝 (x : ℝ)))
    (hj : Tendsto (fun N : ℕ ↦ (j N : ℝ) / Real.sqrt N) atTop (𝓝 (y : ℝ)))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + (j N - i N)))
    (hclosed : ∀ᶠ N in atTop, 0 ≤ i N ∧ 0 ≤ j N) :
    Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * walkTransitionMass .killed (n N) (i N) (j N)) atTop
      (𝓝 (dirichletHeatKernel t x y)) := by
  obtain ⟨hminus, hplus⟩ := tendsto_image_kernels ht hn hi hj hpar
  unfold dirichletHeatKernel
  refine (hminus.sub hplus).congr' ?_
  filter_upwards [hclosed] with N hN
  rw [walkTransitionMass_killed_nonneg hN.1 hN.2]
  ring

/-- The unweighted reflected limit keeps the doubled normalization for lattice endpoints at zero.
The limit holds even when the sequence alternates between zero and positive sites. -/
theorem tendsto_reflectedWalkMass_diffusive {n : ℕ → ℕ} {i j : ℕ → ℤ} {t x y : ℝ≥0}
    (ht : 0 < (t : ℝ)) (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 (t : ℝ)))
    (hi : Tendsto (fun N : ℕ ↦ (i N : ℝ) / Real.sqrt N) atTop (𝓝 (x : ℝ)))
    (hj : Tendsto (fun N : ℕ ↦ (j N : ℝ) / Real.sqrt N) atTop (𝓝 (y : ℝ)))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + (j N - i N)))
    (hclosed : ∀ᶠ N in atTop, 0 ≤ i N ∧ 0 ≤ j N) :
    Tendsto (fun N : ℕ ↦ (if j N = 0 then Real.sqrt N else Real.sqrt N / 2) *
      walkTransitionMass .reflected (n N) (i N) (j N)) atTop (𝓝 (neumannHeatKernel t x y)) := by
  obtain ⟨hminus, hplus⟩ := tendsto_image_kernels ht hn hi hj hpar
  unfold neumannHeatKernel
  refine (hminus.add hplus).congr' ?_
  filter_upwards [hclosed] with N hN
  rw [normalized_walkTransitionMass_reflected hN.1 hN.2]
  ring

end HalfSpaceKPZ.Polymer
