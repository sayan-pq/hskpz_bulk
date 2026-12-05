module

public import HalfSpaceKPZ.Polymer.StationaryWindowLimit
public import HalfSpaceKPZ.Polymer.PolymerWindowMesh

/-! # Exact mesh integration of the stationary evolution -/

public section

open Filter MeasureTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem cast_natFloor_round {N : ℕ} (x : ℝ≥0) :
    (⌊(x : ℝ)*sqrt (N : ℝ)/2⌋₊ : ℤ) = ⌊(x : ℝ)*sqrt (N : ℝ)/2⌋ := by
  rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]

theorem approximateEvenSite_zero_eq_stationaryGammaInitialSite (N : ℕ) (x : ℝ≥0) :
    approximateEvenSite N (x,0) = stationaryGammaInitialSite ⌊(x : ℝ)*sqrt (N : ℝ)/2⌋₊ := by
  apply Subtype.val_injective
  unfold approximateEvenSite stationaryGammaInitialSite
  simp [cast_natFloor_round]

/-- Even lattice time corresponding to continuum time `t`. -/
@[expose] noncomputable def stationaryDiffusiveTime (t : ℝ) (N : ℕ) : ℕ :=
  2 * ⌊t*(N : ℝ)/2⌋₊

theorem not_odd_stationaryDiffusiveTime (t : ℝ) (N : ℕ) :
    ¬Odd (stationaryDiffusiveTime t N) := by
  exact Nat.not_odd_iff_even.mpr (even_two_mul _)

theorem approximateEvenSite_eq_stationaryGammaProfileSite (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ≥0) :
    (approximateEvenSite N (y,t)).val =
      stationaryGammaProfileSite (stationaryDiffusiveTime t N) ⌊(y : ℝ)*sqrt (N : ℝ)/2⌋₊ := by
  have he : (⌊t*(N : ℝ)/2⌋₊ : ℤ) = ⌊t*(N : ℝ)/2⌋ := by
    rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  unfold approximateEvenSite stationaryGammaProfileSite stationaryDiffusiveTime
  simp [cast_natFloor_round,he]

private theorem stationaryGammaLatticeProfile_initial_eq_prod (θ α : ℝ)
    (z : StationaryGammaSample) (n : ℕ) :
    stationaryGammaLatticeProfile θ α z (stationaryGammaInitialSite n).val =
      ∏ j ∈ Finset.range n, z.1 (true,j) / z.1 (false,j) := by
  have hsite : (stationaryGammaInitialSite n).val = stationaryGammaProfileSite 0 n := by
    simp [stationaryGammaInitialSite,stationaryGammaProfileSite]
  rw [hsite,stationaryGammaLatticeProfile_apply_profileSite,stationaryGammaProfile]
  rfl

/-- The positive spatial integral of the stationary initial profile times
the omitted-source kernel agrees exactly with the evolved lattice height
in diffusive normalization. -/
theorem integral_stationaryRounded_weight_kernel_eq_scaledProfile {N : ℕ} (hN : 0 < N)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ≥0) (z : StationaryGammaSample)
    (hz : ∀ i, 0 < z.1 i)
    (hw : ∀ n, halfWeights (bulkWeight z.2) (boundaryWeight (latticeTheta N) α z.2)
      (stationaryGammaInitialSite n).val ≠ 0) :
    (∫ x in Ioi (0 : ℝ), stationaryRoundedInitialWeight N x.toNNReal z.1 *
      stationaryRoundedRobinKernel N α t x.toNNReal y z.2) =
      (N : ℝ) ^ (stationaryDiffusiveTime t N / 2) *
        stationaryGammaLatticeProfile (latticeTheta N) α z (approximateEvenSite N (y,t)).val := by
  let q := approximateEvenSite N (y,t)
  let M := q.val.1.toNat
  let p := stationaryGammaInitialSite
  let P n := normalizedLogGammaPartition N .reflected α (p n) q z.2
  let R n := robinPartitionSourceFactor N α (p n) z.2
  let K n := normalizedRobinPartitionAfterStart N α (p n) q z.2
  let F n := stationaryGammaLatticeProfile (latticeTheta N) α z (p n).val * K n
  have hR n : R n ≠ 0 := by
    apply mul_ne_zero _ (hw n)
    have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
    positivity
  have hDiv n : K n = P n / R n := by
    apply (eq_div_iff (hR n)).mpr
    rw [mul_comm]
    exact (normalized_robin_partition_eq_source_mul N hN α (p n) q z.2).symm
  have hzero n (hn : M < n) : F n = 0 := by
    have hnp : ¬(p n).val ≤ q.val := by
      intro hle
      have hi : (n : ℤ) ≤ q.val.1 := hle.1
      dsimp [M] at hn
      omega
    have he : P n = 0 := by
      unfold P normalizedLogGammaPartition
      rw [partition_eq_zero_of_not_le _ hnp,mul_zero]
    simp [F,hDiv,he]
  have hI : (fun x : ℝ ↦ stationaryRoundedInitialWeight N x.toNNReal z.1 *
      stationaryRoundedRobinKernel N α t x.toNNReal y z.2) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ F ⌊x * sqrt (N : ℝ) / 2⌋₊ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 ≤ x := le_of_lt hx
    have hstart := approximateEvenSite_zero_eq_stationaryGammaInitialSite N x.toNNReal
    rw [Real.coe_toNNReal _ hx₀] at hstart
    simp only [stationaryRoundedInitialWeight,stationaryRoundedRobinKernel,
      Real.coe_toNNReal _ hx₀,F,K,q,p,
      stationaryGammaLatticeProfile_initial_eq_prod]
    rw [hstart,Real.exp_log (Finset.prod_pos (fun j _ ↦ div_pos (hz _) (hz _)))]
  have htime : time q.val = stationaryDiffusiveTime t N := by
    unfold q
    rw [approximateEvenSite_eq_stationaryGammaProfileSite N ht,time_stationaryGammaProfileSite]
  have hM : q.val.1 ≤ M := by dsimp [M]; omega
  rw [integral_congr_ae hI,integral_polymerEvenCell_finite_sum hN M F hzero]
  rw [stationaryGammaLatticeProfile_eq_normalized_kernel_sum N hN α z _ M q htime hM hw]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact congrArg (_ * ·) (hDiv n)

end HalfSpaceKPZ.Polymer
