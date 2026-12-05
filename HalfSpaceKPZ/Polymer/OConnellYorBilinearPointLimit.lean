module

public import HalfSpaceKPZ.Polymer.OConnellYorBilinearInterpolation

/-! # Fixed endpoint pairs for the bilinearly interpolated coupling -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyInterpolatedBrownianProfile_eq_of_source_rank (N : ℕ) (t x w y : ℝ)
    (h : oyDiffusiveRank N x 0 = oyDiffusiveRank N w 0) :
    oyInterpolatedBrownianProfile N t x y = oyInterpolatedBrownianProfile N t w y := by
  unfold oyInterpolatedBrownianProfile oyPoissonizedBrownianProfile oyDiffusivePoissonMean oyDiffusiveCount
  simp only [h]

private theorem oyBilinearBrownianProfile_source_grid {N : ℕ} (hN : 0 < N) (t y : ℝ) (i : ℤ)
    (ω : NoiseTests → ℝ) :
    oyBilinearBrownianProfile N t (oyTerminalGridPoint N 0 i) y ω =
      oyInterpolatedBrownianProfile N t (oyTerminalGridPoint N 0 i) y ω := by
  have hS := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have he : (oyDiffusivePoint N (oyTerminalGridPoint N 0 i,0)).1 = (i:ℝ) := by
    dsimp only [oyDiffusivePoint,oyTerminalGridPoint]
    field_simp [hS]; ring
  rw [oyBilinearBrownianProfile,he,linearInterpolate_of_mem _ i ⟨le_rfl,by linarith⟩]
  ring

private theorem tendsto_measure_oyBilinearBrownianProfile_dist_to_source_grid {t : ℝ} (ht : 0 < t)
    (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ whiteNoiseLaw {ω | ε ≤ dist (oyBilinearBrownianProfile N t x y ω)
      (oyInterpolatedBrownianProfile N t x y ω)}) atTop (𝓝 0) := by
  let R := max |x| |y|+1
  obtain ⟨B,hB,hBound⟩ := exists_lp_oyBilinearBrownianProfile_increment ht R 1 (by decide)
  have hMeshLim : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hLim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((B*((√(N:ℝ))⁻¹)^(1/4:ℝ))^2/(ε/2)^2)) atTop (𝓝 0) := by
    have h := (((Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4:ℝ))).continuousAt.tendsto.comp
      hMeshLim).const_mul B).pow 2 |>.div_const ((ε/2)^2)
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hBound,eventually_gt_atTop (0:ℕ),hMeshLim.eventually_lt_const (by norm_num : 0 < (1:ℝ))]
    with N hN hn hMesh
  let i := oyDiffusiveRank N x 0
  let w := oyTerminalGridPoint N 0 i
  have hw : |w-x| ≤ (√(N:ℝ))⁻¹ := by
    have hS : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have h₀ : (i:ℝ) ≤ (oyDiffusivePoint N (x,0)).1 := Int.floor_le _
    have h₁ : (oyDiffusivePoint N (x,0)).1 < (i:ℝ)+1 := Int.lt_floor_add_one _
    have h : w-x = ((i:ℝ)-(oyDiffusivePoint N (x,0)).1)/√(N:ℝ) := by
      dsimp only [w,oyTerminalGridPoint,oyDiffusivePoint]
      field_simp [hS.ne']; ring
    rw [h,abs_div,abs_of_pos hS,← one_div]
    apply div_le_div_of_nonneg_right _ hS.le
    rw [abs_le]
    exact ⟨by linarith,by linarith⟩
  have hWin : |w| ≤ R := by
    calc
      |w| = |w-x+x| := by rw [sub_add_cancel]
      _ ≤ |w-x|+|x| := abs_add_le ..
      _ ≤ R := by unfold R; linarith [le_max_left |x| |y|]
  have hX : |x| ≤ R := (le_max_left ..).trans (by unfold R; linarith)
  have hY : |y| ≤ R := (le_max_right ..).trans (by unfold R; linarith)
  have hGrid : oyBilinearBrownianProfile N t w y = oyInterpolatedBrownianProfile N t x y := by
    funext ω
    rw [oyBilinearBrownianProfile_source_grid hn t y i ω]
    exact congrFun (oyInterpolatedBrownianProfile_eq_of_source_rank N t w x y (oyDiffusiveRank_oyTerminalGridPoint hn 0 i)) ω
  let _ : Fact (1 ≤ ((2*1:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨F,hF,hNorm⟩ := hN (x,y) (w,y) hX hY hWin hY
  change ⇑F =ᵐ[whiteNoiseLaw] fun ω ↦ oyBilinearBrownianProfile N t x y ω-oyBilinearBrownianProfile N t w y ω at hF
  rw [hGrid] at hF
  refine (measure_mono (show {ω | ε ≤ dist (oyBilinearBrownianProfile N t x y ω)
    (oyInterpolatedBrownianProfile N t x y ω)} ⊆ {ω | ε/2 < dist (oyBilinearBrownianProfile N t x y ω)
      (oyInterpolatedBrownianProfile N t x y ω)} from fun ω hω ↦ (half_lt_self hε).trans_le hω)).trans ?_
  have hMarkov := measure_lt_dist_le_of_ae_eq_Lp (k := 2) (by decide) F hF (half_pos hε)
  refine hMarkov.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,abs_sub_comm] at hNorm
  exact pow_le_pow_left₀ (norm_nonneg F) (hNorm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num)) hB)) _

/-- Bilinear interpolation preserves the fixed-endpoint limit in the
common white noise. -/
theorem tendstoInMeasure_oyBilinearBrownianProfile
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyBilinearBrownianProfile N t x y) atTop
      (F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩) := by
  let A (N : ℕ) := oyBilinearBrownianProfile N t x y
  let B (N : ℕ) := oyInterpolatedBrownianProfile N t x y
  let C := F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hA := tendsto_measure_oyBilinearBrownianProfile_dist_to_source_grid ht x y (half_pos hε)
  have hB := tendstoInMeasure_iff_dist.mp (tendstoInMeasure_oyInterpolatedBrownianProfile F ht x y) (ε/2) (half_pos hε)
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
