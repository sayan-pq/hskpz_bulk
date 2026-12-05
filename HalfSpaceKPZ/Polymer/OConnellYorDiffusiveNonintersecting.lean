module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveDeterminant
import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingPositivity
import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaosL2

/-! # The nonintersecting diffusive limit at distinct fixed endpoints -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology Classical

namespace HalfSpaceKPZ.Polymer

private theorem eventually_strictAnti_oyDiffusiveRanks {m : ℕ} (s : ℝ) (x : Fin m → ℝ)
    (hx : StrictAnti x) : ∀ᶠ N : ℕ in atTop, StrictAnti (fun i ↦ oyDiffusiveRank N (x i) s) := by
  unfold StrictAnti
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases hij : i < j
  · have hp : 0 < x i-x j := sub_pos.mpr (hx hij)
    have hS : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hGap : ∀ᶠ N : ℕ in atTop, 1 < √(N:ℝ)*(x i-x j) := by
      filter_upwards [hS.eventually_gt_atTop (1/(x i-x j))] with N hN
      exact (div_lt_iff₀ hp).mp hN
    filter_upwards [hGap] with N hN _
    have hPoint : (oyDiffusivePoint N (x j,s)).1+1 < (oyDiffusivePoint N (x i,s)).1 := by
      simp only [oyDiffusivePoint]
      rw [mul_sub] at hN
      linarith
    change ⌊(oyDiffusivePoint N (x j,s)).1⌋ < ⌊(oyDiffusivePoint N (x i,s)).1⌋
    have hFloor := Int.floor_le (oyDiffusivePoint N (x j,s)).1
    have hLeap : ⌊(oyDiffusivePoint N (x j,s)).1⌋+1 ≤ ⌊(oyDiffusivePoint N (x i,s)).1⌋ := by
      rw [Int.le_floor,Int.cast_add,Int.cast_one]
      linarith
    omega
  · exact Eventually.of_forall fun _ h ↦ (hij h).elim

private def oyDiffusiveLineBound {m : ℕ} (N : ℕ) (t : ℝ) (x y : Fin m → ℝ) : ℕ :=
  (∑ i, (oyDiffusiveRank N (x i) 0).toNat) + ∑ i, (oyDiffusiveRank N (y i) t).toNat

private def oyDiffusiveConfiguration {m : ℕ} (N L : ℕ) (t : ℝ) (z : Fin m → ℝ) :
    OYParticleConfiguration m :=
  if h : StrictMono (fun i ↦ L-(oyDiffusiveRank N (z i) t).toNat) then
    ⟨fun i ↦ L-(oyDiffusiveRank N (z i) t).toNat,h⟩ else ⟨Fin.val,Fin.val_strictMono⟩

/-- The actual finite multipath partition at strictly separated fixed
spatial endpoints in the common noise coordinates, with the deterministic
lattice normalization. The finitely many small mesh sizes at which the
endpoint levels coincide can be assigned the fallback ordered configuration. -/
def oyDiffusiveNonintersectingPartition {m : ℕ} (N : ℕ) (t : ℝ) (x y : Fin m → ℝ)
    (ω : NoiseTests → ℝ) : ℝ :=
  let L := oyDiffusiveLineBound N t x y
  let a := oyDiffusiveConfiguration N L 0 x
  let b := oyDiffusiveConfiguration N L t y
  (∏ i, √(N:ℝ)*exp (-(N:ℝ)*t-t*(oyDiffusiveTemperature N)^2/2) * (N:ℝ)^(L-a.level i)) *
    oyNonintersectingLinePartition (oyDiffusiveTemperature N)
      (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) L a b 0 t *
    (∏ j, ((N:ℝ)^(L-b.level j))⁻¹)

/-- At fixed separated endpoint configurations the actual normalized finite
nonintersecting partition converges in probability to the determinant of the
continuous full-space SHE kernels. Endpoint indices are in descending order
to match the orientation of the original O'Connell–Yor line numbers. -/
theorem tendstoInMeasure_oyDiffusiveNonintersectingPartition {m : ℕ}
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t)
    (x y : Fin m → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦ oyDiffusiveNonintersectingPartition N t x y ω) atTop
      (fun ω ↦ (Matrix.of fun i j ↦
        F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω).det) := by
  refine (tendstoInMeasure_det_oyDiffusiveHeatScaledPartition F ht x y).congr' ?_ (ae_of_all _ (fun _ ↦ rfl))
  have hNX : ∀ᶠ N : ℕ in atTop, ∀ i, 0 ≤ oyDiffusiveRank N (x i) 0 := by
    rw [eventually_all]
    intro i
    exact (eventually_oyDiffusiveEndpointRanks ht (x i) 0).mono (fun _ h ↦ h.2.1.trans h.2.2)
  have hNY : ∀ᶠ N : ℕ in atTop, ∀ j, 0 ≤ oyDiffusiveRank N (y j) t := by
    rw [eventually_all]
    intro j
    exact (eventually_oyDiffusiveEndpointRanks ht 0 (y j)).mono (fun _ h ↦ h.2.1)
  have hCross : ∀ᶠ N : ℕ in atTop, ∀ i j, oyDiffusiveRank N (y j) t ≤ oyDiffusiveRank N (x i) 0 := by
    simp only [eventually_all]
    exact fun i j ↦ (eventually_oyDiffusiveEndpointRanks ht (x i) (y j)).mono (fun _ h ↦ h.2.2)
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_strictAnti_oyDiffusiveRanks 0 x hx,
    eventually_strictAnti_oyDiffusiveRanks t y hy,hNX,hNY,hCross] with N hN hx' hy' hx₀ hy₀ hxy
  let L := oyDiffusiveLineBound N t x y
  have hLX (i : Fin m) : (oyDiffusiveRank N (x i) 0).toNat ≤ L := by
    have h : (oyDiffusiveRank N (x i) 0).toNat ≤ ∑ j, (oyDiffusiveRank N (x j) 0).toNat :=
      single_le_sum (f := fun j ↦ (oyDiffusiveRank N (x j) 0).toNat) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    exact h.trans (Nat.le_add_right _ _)
  have hLY (j : Fin m) : (oyDiffusiveRank N (y j) t).toNat ≤ L := by
    have h : (oyDiffusiveRank N (y j) t).toNat ≤ ∑ i, (oyDiffusiveRank N (y i) t).toNat :=
      single_le_sum (f := fun i ↦ (oyDiffusiveRank N (y i) t).toNat) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    exact h.trans (Nat.le_add_left _ _)
  have hSX : StrictMono (fun i ↦ L-(oyDiffusiveRank N (x i) 0).toNat) := by
    intro i j hij
    have hRank : oyDiffusiveRank N (x j) 0 < oyDiffusiveRank N (x i) 0 := hx' hij
    change L-(oyDiffusiveRank N (x i) 0).toNat < L-(oyDiffusiveRank N (x j) 0).toNat
    have hi := hLX i
    have hj := hLX j
    have hxi := hx₀ i
    have hxj := hx₀ j
    omega
  have hSY : StrictMono (fun i ↦ L-(oyDiffusiveRank N (y i) t).toNat) := by
    intro i j hij
    have hRank : oyDiffusiveRank N (y j) t < oyDiffusiveRank N (y i) t := hy' hij
    change L-(oyDiffusiveRank N (y i) t).toNat < L-(oyDiffusiveRank N (y j) t).toNat
    have hi := hLY i
    have hj := hLY j
    have hyi := hy₀ i
    have hyj := hy₀ j
    omega
  let a := oyDiffusiveConfiguration N L 0 x
  let b := oyDiffusiveConfiguration N L t y
  have hA (i : Fin m) : a.level i = L-(oyDiffusiveRank N (x i) 0).toNat := by
    simp only [a,oyDiffusiveConfiguration,dite_eq_left hSX]
  have hB (j : Fin m) : b.level j = L-(oyDiffusiveRank N (y j) t).toNat := by
    simp only [b,oyDiffusiveConfiguration,dite_eq_left hSY]
  have ha (i : Fin m) : a.level i ≤ L := by rw [hA]; exact Nat.sub_le _ _
  have hb (j : Fin m) : b.level j ≤ L := by rw [hB]; exact Nat.sub_le _ _
  have hA' (i : Fin m) : (L-a.level i:ℕ) = oyDiffusiveRank N (x i) 0 := by
    have hli := hLX i
    rw [hA]
    rw [← Int.toNat_of_nonneg (hx₀ i)]
    omega
  have hB' (j : Fin m) : (L-b.level j:ℕ) = oyDiffusiveRank N (y j) t := by
    have hlj := hLY j
    rw [hB]
    rw [← Int.toNat_of_nonneg (hy₀ j)]
    omega
  have hab (i j : Fin m) : a.level i ≤ b.level j := by
    rw [hA,hB]
    exact Nat.sub_le_sub_left (Int.toNat_le_toNat (hxy i j)) L
  exact ae_of_all _ (det_oyDiffusiveHeatScaledPartition_eq_nonintersecting hN ht x y L a b ha hb hA' hB' hab)


/-- All of the deterministic mesh and endpoint factors preserve the positivity
of the finite nonintersecting partition. -/
theorem oyDiffusiveNonintersectingPartition_nonneg {m : ℕ} (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin m → ℝ) (ω : NoiseTests → ℝ) :
    0 ≤ oyDiffusiveNonintersectingPartition N t x y ω := by
  simp only [oyDiffusiveNonintersectingPartition,oyNonintersectingLinePartition]
  refine mul_nonneg (mul_nonneg ?_ (mul_nonneg (mul_nonneg ?_ ?_) ?_)) ?_
  · positivity
  · positivity
  · exact oyNonintersectingJumpKernel_nonneg _ (fun _ _ ↦ (Real.exp_pos _).le) ht _ _
  · positivity
  · positivity

/-- For a fixed pair of strictly ordered real endpoint configurations at
times zero and t, the continuous SHE determinant is almost surely nonnegative. -/
theorem ae_det_continuousSHEVersion_full_nonneg_at_zero {m : ℕ}
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t)
    (x y : Fin m → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ (Matrix.of fun i j ↦
      F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω).det := by
  obtain ⟨ns,_,hAe⟩ := (tendstoInMeasure_oyDiffusiveNonintersectingPartition F ht x y hx hy).exists_seq_tendsto_ae
  exact hAe.mono (fun ω hw ↦ ge_of_tendsto hw
    (Eventually.of_forall fun n ↦ oyDiffusiveNonintersectingPartition_nonneg (ns n) ht.le x y ω))

end HalfSpaceKPZ.Polymer
