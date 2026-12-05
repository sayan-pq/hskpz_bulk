module

public import HalfSpaceKPZ.Polymer.OConnellYorSpatialInterpolation

/-! # The polygonal interpolation has the same fixed-point coupling limit -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyPoissonizedBrownianProfile_eq_of_rank (N : ℕ) (t x y w : ℝ)
    (h : oyDiffusiveRank N y t = oyDiffusiveRank N w t) :
    oyPoissonizedBrownianProfile N t x y = oyPoissonizedBrownianProfile N t x w := by
  unfold oyPoissonizedBrownianProfile oyDiffusivePoissonMean oyDiffusiveCount
  rw [h]

theorem oyInterpolatedBrownianProfile_grid {N : ℕ} (hN : 0 < N) (t x : ℝ) (j : ℤ)
    (ω : NoiseTests → ℝ) :
    oyInterpolatedBrownianProfile N t x (oyTerminalGridPoint N t j) ω =
      oyPoissonizedBrownianProfile N t x (oyTerminalGridPoint N t j) ω := by
  have hS := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have he : (oyDiffusivePoint N (oyTerminalGridPoint N t j,t)).1 = (j:ℝ) := by
    unfold oyDiffusivePoint oyTerminalGridPoint
    change (N:ℝ)^2+√(N:ℝ)*(((j:ℝ)-(N:ℝ)^2+(N:ℝ)*t)/√(N:ℝ))-(N:ℝ)*t = (j:ℝ)
    field_simp [hS]
    ring
  rw [oyInterpolatedBrownianProfile,he,linearInterpolate_of_mem _ j ⟨le_rfl,by linarith⟩]
  ring

private theorem tendsto_inv_sqrt_nat : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Between neighbouring vertices, the difference from the actual
uninterpolated partition vanishes in probability. -/
theorem tendsto_measure_oyInterpolatedBrownianProfile_dist_to_grid {t : ℝ} (ht : 0 < t)
    (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ whiteNoiseLaw {ω | ε ≤ dist (oyInterpolatedBrownianProfile N t x y ω)
      (oyPoissonizedBrownianProfile N t x y ω)}) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBound⟩ := exists_lp_oyInterpolatedBrownianProfile_increment ht x (|y|+1) 1 (by decide)
  have hLim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((B*((√(N:ℝ))⁻¹)^(1/4:ℝ))^2/(ε/2)^2)) atTop (𝓝 0) := by
    have h := (((Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4:ℝ))).continuousAt.tendsto.comp
      tendsto_inv_sqrt_nat).const_mul B).pow 2 |>.div_const ((ε/2)^2)
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hBound,eventually_gt_atTop (0:ℕ),tendsto_inv_sqrt_nat.eventually_lt_const (by norm_num : 0 < (1:ℝ))]
    with N hN hn hMesh
  let j := oyDiffusiveRank N y t
  let w := oyTerminalGridPoint N t j
  have hw : |w-y| ≤ (√(N:ℝ))⁻¹ := by
    have hS : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hj₀ := Int.floor_le (oyDiffusivePoint N (y,t)).1
    have hj₁ := Int.lt_floor_add_one (oyDiffusivePoint N (y,t)).1
    change (j:ℝ) ≤ (oyDiffusivePoint N (y,t)).1 at hj₀
    change (oyDiffusivePoint N (y,t)).1 < (j:ℝ)+1 at hj₁
    have hw : w-y = ((j:ℝ)-(oyDiffusivePoint N (y,t)).1)/√(N:ℝ) := by
      unfold w oyTerminalGridPoint oyDiffusivePoint
      field_simp [hS.ne']; ring
    rw [hw,abs_div,abs_of_pos hS,← one_div]
    apply div_le_div_of_nonneg_right _ hS.le
    rw [abs_le]
    exact ⟨by linarith,by linarith⟩
  have hWin : |w| ≤ |y|+1 := by
    calc
      |w| = |w-y+y| := by rw [sub_add_cancel]
      _ ≤ |w-y|+|y| := abs_add_le ..
      _ ≤ _ := by linarith
  have hGrid : oyInterpolatedBrownianProfile N t x w = oyPoissonizedBrownianProfile N t x y := by
    funext ω
    rw [oyInterpolatedBrownianProfile_grid hn t x j ω]
    exact congrFun (oyPoissonizedBrownianProfile_eq_of_rank N t x w y (oyDiffusiveRank_oyTerminalGridPoint hn t j)) ω
  let _ : Fact (1 ≤ ((2*1:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨F,hF,hNorm⟩ := hN y w (by linarith) hWin
  rw [hGrid] at hF
  refine (measure_mono (show {ω | ε ≤ dist (oyInterpolatedBrownianProfile N t x y ω)
    (oyPoissonizedBrownianProfile N t x y ω)} ⊆ {ω | ε/2 < dist (oyInterpolatedBrownianProfile N t x y ω)
      (oyPoissonizedBrownianProfile N t x y ω)} from fun ω hω ↦ (half_lt_self hε).trans_le hω)).trans ?_
  have hMarkov := measure_lt_dist_le_of_ae_eq_Lp (k := 2) (by decide) F hF (half_pos hε)
  refine hMarkov.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  rw [abs_sub_comm] at hNorm
  exact pow_le_pow_left₀ (norm_nonneg F) (hNorm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num)) hB)) _

/-- The spatial interpolant converges at every fixed point in the
same-noise coupling to the SHE profile. -/
theorem tendstoInMeasure_oyInterpolatedBrownianProfile
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyInterpolatedBrownianProfile N t x y) atTop
      (F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩) := by
  let A (N : ℕ) := oyInterpolatedBrownianProfile N t x y
  let B (N : ℕ) := oyPoissonizedBrownianProfile N t x y
  let C := F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hA := tendsto_measure_oyInterpolatedBrownianProfile_dist_to_grid ht x y (half_pos hε)
  have hB := tendstoInMeasure_iff_dist.mp (tendstoInMeasure_oyPoissonizedBrownianProfile F ht x y) (ε/2) (half_pos hε)
  have hSum := hA.add hB
  simp only [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ ↦ zero_le) (fun N ↦ ?_)
  have hSub : {ω | ε ≤ dist (A N ω) (C ω)} ⊆
      {ω | ε/2 ≤ dist (A N ω) (B N ω)} ∪ {ω | ε/2 ≤ dist (B N ω) (C ω)} := by
    intro ω hω
    by_contra hh
    change ¬(ε/2 ≤ dist (A N ω) (B N ω) ∨ ε/2 ≤ dist (B N ω) (C ω)) at hh
    rw [not_or] at hh
    exact hω.not_gt ((dist_triangle (A N ω) (B N ω) (C ω)).trans_lt
      (by linarith [lt_of_not_ge hh.1,lt_of_not_ge hh.2]))
  exact (measure_mono hSub).trans (measure_union_le _ _)

end HalfSpaceKPZ.Polymer
