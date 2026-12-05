module

public import HalfSpaceKPZ.Polymer.TropicalFiberLatticeLimit
public import HalfSpaceKPZ.Polymer.RankThreeDysonMarkedLimit

/-! # The moving terminal fiber test in the physical Poisson chart -/

noncomputable section
public section

open Filter MeasureTheory Real Set HalfSpaceKPZ
open scoped Topology

namespace HalfSpaceKPZ.Polymer

open IntegralTropicalTriangle

/-- Remove the staircase from the ceiling-grid particles in descending
shape coordinates. -/
@[expose] def tropicalPoissonTopChart {m : ℕ} (N : ℕ) (t : ℝ)
    (y : Fin m → ℝ) (i : Fin m) : ℤ :=
  (m:ℤ)-1-oyPoissonSpatialGridRank N t (y i.rev)

/-- The average of a hidden-row test over the exact terminal lattice
fiber. Empty cells contribute zero. -/
@[expose] def tropicalPoissonTerminalFiberMean {m : ℕ} (N : ℕ) (t : ℝ)
    (f : (TropicalHiddenIndex m → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  let p := tropicalPoissonTopChart N t y
  let h := rankThreeMesh N
  (∑ q ∈ fiber m p,
    f (affineLatticePoint h (-((N:ℝ)*t)*h) q.hiddenCoordinates)) / ((fiber m p).card:ℝ)

theorem measurable_tropicalPoissonTerminalFiberMean {m : ℕ} (N : ℕ) (t : ℝ)
    (f : (TropicalHiddenIndex m → ℝ) → ℝ) :
    Measurable (tropicalPoissonTerminalFiberMean N t f) := by
  let h := rankThreeMesh N
  let A (p : Fin m → ℤ) := (∑ q ∈ fiber m p,
    f (affineLatticePoint h (-((N:ℝ)*t)*h) q.hiddenCoordinates)) / ((fiber m p).card:ℝ)
  have hChart : Measurable (tropicalPoissonTopChart (m := m) N t) := by
    apply Measurable.of_eval
    intro i
    unfold tropicalPoissonTopChart oyPoissonSpatialGridRank
    have mY : Measurable (fun y : Fin m → ℝ ↦ y i.rev) := measurable_pi_apply _
    exact measurable_const.sub (((mY.const_mul (√(N:ℝ))).const_add ((N:ℝ)*t)).ceil)
  exact (measurable_of_countable A).comp hChart

/-- The actual Poisson hidden mean converges for any convergent sequence
of strictly ordered macroscopic terminal queries. -/
theorem tendsto_tropicalPoissonTerminalFiberMean {m : ℕ}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (t : ℝ)
    {Y : ℕ → Fin m → ℝ} {y : Fin m → ℝ} (hY : Tendsto Y atTop (𝓝 y))
    (hy : StrictMono y) {f : (TropicalHiddenIndex m → ℝ) → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun k ↦ tropicalPoissonTerminalFiberMean (N k) t f (Y k)) atTop
      (𝓝 ((∫ z in tropicalHiddenFiber (fun i ↦ y i.rev), f z) /
        volume.real (tropicalHiddenFiber (fun i ↦ y i.rev)))) := by
  let h (k : ℕ) := rankThreeMesh (N k)
  let s (k : ℕ) := -((N k:ℝ)*t)*h k
  let p (k : ℕ) := tropicalPoissonTopChart (N k) t (Y k)
  have hp (k : ℕ) : 0<h k := by
    unfold h rankThreeMesh
    exact inv_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))))
  have hInv : Tendsto (fun k ↦ (√(N k:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have hMesh : ∀ᶠ k in atTop, h k=(√(N k:ℝ))⁻¹ := by
    filter_upwards [hN.eventually_ge_atTop 1] with k hk
    simp only [h,rankThreeMesh,max_eq_left hk]
  have hz : Tendsto h atTop (𝓝 0) := hInv.congr' (hMesh.mono fun _ he ↦ he.symm)
  have hRow (k : ℕ) (i : Fin m) : particleRow (p k) i.val =
      oyPoissonSpatialGridRank (N k) t (Y k i.rev)-(i.rev.val:ℤ) := by
    unfold p particleRow tropicalPoissonTopChart
    rw [dite_eq_left i.isLt]
    change (i.val:ℤ)-((m:ℤ)-1-oyPoissonSpatialGridRank (N k) t (Y k i.rev)) = _
    have he : (i.val:ℤ)+(i.rev.val:ℤ) = (m:ℤ)-1 := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    omega
  have hTop : Tendsto (fun k ↦ affineLatticePoint (h k) (s k)
      (fun i : Fin m ↦ particleRow (p k) i.val)) atTop (𝓝 (fun i ↦ y i.rev)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hR : Tendsto (fun k ↦ poissonDysonRound (N k) t (Y k) i.rev-Y k i.rev) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hInv
      filter_upwards [hN.eventually_gt_atTop 0] with k hk
      simpa only [sub_zero,Real.norm_eq_abs] using abs_poissonDysonRound_sub_le hk t (Y k) i.rev
    have hC : Tendsto (fun k ↦ poissonDysonRound (N k) t (Y k) i.rev) atTop (𝓝 (y i.rev)) := by
      simpa only [sub_add_cancel,zero_add] using hR.add (tendsto_pi_nhds.mp hY i.rev)
    have hQ := hC.sub (hz.const_mul (i.rev.val:ℝ))
    rw [mul_zero,sub_zero] at hQ
    apply hQ.congr'
    filter_upwards [hMesh] with k hk
    simp only [affineLatticePoint,hRow,s,hk,poissonDysonRound,Int.cast_sub,Int.cast_natCast,
      div_eq_mul_inv]
    ring
  exact tendsto_integralTropicalTriangle_uniformMean hp hz hTop
    (fun _ _ hij ↦ hy (Fin.rev_lt_rev.mpr hij)) hf hM hB

end HalfSpaceKPZ.Polymer
