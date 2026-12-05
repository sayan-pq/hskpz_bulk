module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialMarginalSum
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonGridStrip
public import HalfSpaceKPZ.Polymer.OConnellYorPinnedOccupationBound

/-! # Fixed-cut spatial convergence of the actual coalescing bridge occupation -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- The continuous spatial occupation density, tested at one coordinate per
cut, in the physical descending convention. -/
@[expose] def oyGaussianBridgeStripOccupation (m : ℕ) {r : ℕ}
    (u : Fin (r+1) → ℝ) (t x : ℝ) (z : Fin (r+1) → ℝ) : ℝ :=
  ∑ i : Fin (r+1) → Fin (m+1),
    ∫ v, oyGaussianCylinderDensity u t x (oyInsertCutCoordinates i (fun j ↦ -z j) v)

private theorem prod_indicator_one_eq {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∏ j, (if P j then (1:ℝ) else 0)) = (if ∀ j, P j then 1 else 0) := by
  classical
  by_cases h : ∀ j, P j
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (mem_univ j) (ite_eq_right hj)

/-- The normalized exact strip occupation is the sum over assignments of one
particle rank per cut, retaining its lattice coordinate and integrating all
other ceiling-cell coordinates. -/
theorem oyPoissonBridgeStripOccupation_scaled_eq_integral {m r N k L : ℕ}
    (hN : 0 < N) (hL : L ≤ N^2) (u : Fin (r+1) → ℝ) (hu : StrictMono u)
    {t : ℝ} (hT : u (Fin.last r) < t)
    (a b : ↥(oyBoundedConfigurations (m+1) L))
    (ha : a.val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : b.val = oyConsecutiveParticleConfiguration (m+1) k)
    (z : Fin (r+1) → ℝ) :
    (√(N:ℝ))^(r+1) * oyPoissonBridgeStripOccupation (N:ℝ≥0) t u a b (N^2)
      (fun j ↦ (oyDiffusivePoint N (z j,u j)).1) =
        ∑ i : Fin (r+1) → Fin (m+1),
          ∫ v, oyPoissonCylinderStepDensity N k u t (oyInsertCutCoordinates i (fun j ↦ -z j) v) := by
  classical
  have hk : ∀ i : Fin (m+1), (oyConsecutiveParticleConfiguration (m+1) k).level i ≤ L := by
    rw [← hb]
    exact mem_oyBoundedConfigurations.mp b.property
  simp_rw [integral_oyPoissonCylinderStepDensity_insertCutCoordinates_eq_sum hN u hu hT hk,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  unfold oyPoissonBridgeStripOccupation
  apply Finset.sum_congr rfl
  intro c _
  let M := oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t a.val b.val (fun j ↦ (c j).val)
  let S (j : Fin (r+1)) (i : Fin (m+1)) :=
    oyPoissonSpatialGridRank N (u j) (-z j) = ((c j).val.level i:ℤ)
  have hs (j : Fin (r+1)) (i : Fin (m+1)) :
      (oyDiffusivePoint N (z j,u j)).1 ∈ oySpatialStrip (N^2-(c j).val.level i) ↔ S j i :=
    mem_oyDiffusivePoint_oySpatialStrip_iff_gridRank
      ((mem_oyBoundedConfigurations.mp (c j).property i).trans hL) _ _
  change M * (∏ j, oyConfigurationStripOccupation (N^2) (c j).val
      (oyDiffusivePoint N (z j,u j)).1) =
    ∑ i : Fin (r+1) → Fin (m+1), if ∀ j, S j (i j) then _ else 0
  simp only [← ha,← hb]
  simp_rw [oyConfigurationStripOccupation,hs]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [prod_indicator_one_eq,mul_ite,mul_one,mul_zero]
  by_cases h : ∀ j, S j (i j)
  · simp only [ite_eq_left h,M]
  · simp only [ite_eq_right h]

/-- The eventual microscale terminal block stays above the bottom line of
the raw strip representation. -/
theorem eventually_oyPoissonTerminalBox_le_sq (m : ℕ) {t : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t)) :
    ∀ᶠ N in atTop, k N+m ≤ N^2 := by
  have hT := hk.eventually_lt_const (lt_add_one t)
  have hL := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop).eventually_ge_atTop (t+2)
  filter_upwards [hT,hL,eventually_ge_atTop m,eventually_gt_atTop (0:ℕ)] with N hT hL hM hN
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hK := (div_lt_iff₀ hN₀).mp hT
  have hM' : (m:ℝ) ≤ N := by exact_mod_cast hM
  have hSq := mul_le_mul_of_nonneg_right hL hN₀.le
  exact_mod_cast (show (k N:ℝ)+(m:ℝ) ≤ (N:ℝ)^2 by nlinarith only [hK,hM',hSq])

/-- The actual physical strip occupation tensor has the Gaussian rank
marginal limit at fixed strictly increasing cuts and every spatial tuple. -/
theorem tendsto_oyPoissonBridgeStripOccupation_scaled {m r : ℕ}
    {t x : ℝ} {k L : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N in atTop, L N ≤ N^2)
    (a b : ∀ N, ↥(oyBoundedConfigurations (m+1) (L N)))
    (ha : ∀ N, (a N).val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : ∀ N, (b N).val = oyConsecutiveParticleConfiguration (m+1) (k N))
    (z : Fin (r+1) → ℝ) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^(r+1) * oyPoissonBridgeStripOccupation (N:ℝ≥0) t u
      (a N) (b N) (N^2) (fun j ↦ (oyDiffusivePoint N (z j,u j)).1))
      atTop (𝓝 (oyGaussianBridgeStripOccupation m u t x z)) := by
  unfold oyGaussianBridgeStripOccupation
  have h := tendsto_finsetSum (s := (univ : Finset (Fin (r+1) → Fin (m+1))))
    (fun i _ ↦ tendsto_integral_oyPoissonCylinderStepDensity_insertCutCoordinates u hu h₀ hT hk hx i
      (fun j ↦ -z j))
  apply h.congr'
  filter_upwards [hL,eventually_gt_atTop (0:ℕ)] with N hLN hN
  exact (oyPoissonBridgeStripOccupation_scaled_eq_integral hN hLN u hu hT (a N) (b N) (ha N) (hb N) z).symm

end HalfSpaceKPZ.Polymer
