import AHMeasureCompat
import AggarwalHuang.MonotoneCountVarianceInterpolation
import AggarwalHuang.MonotoneHalfGrid

/-!
# Variance bounds from a monotone half-integer grid

A half-integer target need not locate a unique threshold. Comparing the
observation with the selected grid threshold chooses the neighboring
grid point on the required side, including on a plateau. Constants zero
and the total count supply the two outer endpoints.
-/
namespace AggarwalHuang
open Set MeasureTheory ProbabilityTheory
noncomputable section

set_option maxHeartbeats 600000

theorem exists_halfGrid_unit_cell {N : ℕ} (hN : 0 < N) {z : ℝ}
    (hz : z ∈ Icc 0 (N : ℝ)) :
    ∃ j : Fin N, (j.val : ℝ) ≤ z ∧ z ≤ (j.val : ℝ) + 1 := by
  let j := min (Nat.floor z) (N - 1)
  have hjN : j < N := (min_le_right _ _).trans_lt (by omega)
  refine ⟨⟨j,hjN⟩,?_,?_⟩
  · change (j:ℝ) ≤ z
    have hjFloor : (j:ℝ) ≤ (Nat.floor z:ℝ) := by
      exact_mod_cast (min_le_left (Nat.floor z) (N-1))
    exact hjFloor.trans (Nat.floor_le hz.1)
  · change z ≤ (j:ℝ)+1
    by_cases hFloor : Nat.floor z ≤ N-1
    · have hj : j = Nat.floor z := min_eq_left hFloor
      rw [hj]
      exact (Nat.lt_floor_add_one z).le
    · have hj : j = N-1 := min_eq_right (le_of_not_ge hFloor)
      have hEq : ((N-1 : ℕ) : ℝ)+1 = (N:ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hN)
      simpa only [hj,hEq] using hz.2

/-- Actual random variables at all thresholds are controlled by their
half-integer grid values. No strict monotonicity of the target is needed. -/
theorem variance_le_of_antitone_halfGrid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (X : ℝ → Ω → ℝ) (g : ℝ → ℝ) {V E : ℝ}
    (hLp : ∀ s, MemLp (X s) 2 μ)
    (hX : ∀ ω, Antitone (fun s => X s ω))
    (hRange : ∀ s ω, X s ω ∈ Icc 0 (N:ℝ))
    (hg : Antitone g) (hgRange : ∀ s, g s ∈ Icc 0 (N:ℝ))
    (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hGrid : ∀ i : Fin N, ∃ q : ℝ,
      g q = (i.val:ℝ)+1/2 ∧ variance (X q) μ ≤ V ∧
        |(∫ ω, X q ω ∂μ)-((i.val:ℝ)+1/2)| ≤ E)
    (s : ℝ) : variance (X s) μ ≤ 6*V+6*E^2+3 := by
  obtain ⟨j,hjLow,hjHigh⟩ := exists_halfGrid_unit_cell hN (hgRange s)
  obtain ⟨q,hq,hqVar,hqMean⟩ := hGrid j
  have hConstVar (c : ℝ) : variance (fun _ : Ω => c) μ ≤ V := by
    rw [←covariance_self aemeasurable_const,covariance_const_left]
    exact hV
  have hConstMean (c : ℝ) : |(∫ _ : Ω,c ∂μ)-c| ≤ E := by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul,sub_self,abs_zero] using hE
  by_cases hs : s ≤ q
  · by_cases hjNext : j.val+1 < N
    · obtain ⟨r,hr,hrVar,hrMean⟩ := hGrid ⟨j.val+1,hjNext⟩
      have hrBelow : r ≤ s := by
        by_contra! hBad
        have hOrder := hg hBad.le
        rw [hr] at hOrder
        push_cast at hOrder
        linarith only [hOrder,hjHigh]
      apply variance_le_of_monotone_bracket_common_bounds μ (hLp q) (hLp s) (hLp r)
        (ae_of_all _ (fun ω => hX ω hs)) (ae_of_all _ (fun ω => hX ω hrBelow))
        (by push_cast; linarith : (j.val:ℝ)+1/2 ≤ ((j.val+1:ℕ):ℝ)+1/2)
        (by push_cast; linarith : (((j.val+1:ℕ):ℝ)+1/2)-((j.val:ℝ)+1/2) ≤ 1)
        hqVar hrVar hqMean hrMean
    · have hjLast : j.val+1 = N := by omega
      have hGap : (N:ℝ)-((j.val:ℝ)+1/2) ≤ 1 := by
        have hEq : (j.val:ℝ)+1 = (N:ℝ) := by exact_mod_cast hjLast
        linarith only [hEq]
      exact variance_le_of_monotone_bracket_common_bounds μ (hLp q) (hLp s)
        (memLp_const (N:ℝ)) (ae_of_all _ (fun ω => hX ω hs))
        (ae_of_all _ (fun ω => (hRange s ω).2))
        (by have hEq : (j.val:ℝ)+1 = (N:ℝ) := by exact_mod_cast hjLast
            linarith only [hEq])
        hGap hqVar (hConstVar N) hqMean (hConstMean N)
  · have hqs : q ≤ s := le_of_not_ge hs
    by_cases hjZero : j.val = 0
    · have hTarget : (j.val:ℝ)+1/2 = 1/2 := by rw [hjZero]; norm_num
      exact variance_le_of_monotone_bracket_common_bounds μ (memLp_const (0:ℝ))
        (hLp s) (hLp q) (ae_of_all _ (fun ω => (hRange s ω).1))
        (ae_of_all _ (fun ω => hX ω hqs))
        (by rw [hTarget]; norm_num) (by rw [hTarget]; norm_num)
        (hConstVar 0) hqVar (hConstMean 0) hqMean
    · have hjPrev : j.val-1 < N := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      obtain ⟨r,hr,hrVar,hrMean⟩ := hGrid ⟨j.val-1,hjPrev⟩
      have hPrevEq : ((j.val-1:ℕ):ℝ)+1 = (j.val:ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ j.val by omega))
      have hsBelow : s ≤ r := by
        by_contra! hBad
        have hOrder := hg hBad.le
        rw [hr] at hOrder
        linarith only [hOrder,hjLow,hPrevEq]
      exact variance_le_of_monotone_bracket_common_bounds μ (hLp r) (hLp s) (hLp q)
        (ae_of_all _ (fun ω => hX ω hsBelow)) (ae_of_all _ (fun ω => hX ω hqs))
        (by linarith only [hPrevEq]) (by linarith only [hPrevEq])
        hrVar hqVar hrMean hqMean

end
end AggarwalHuang
