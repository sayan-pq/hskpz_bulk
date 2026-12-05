module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonizedIncrementMoment
public import HalfSpaceKPZ.Probability.LinearInterpolationMoments
public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveLimit

/-! # The actual Brownian endpoint grid and its spatial interpolation -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The finite Brownian partition with the deterministic Poisson mean in
place of its annealed mean, on the same white-noise space as the SHE. -/
@[expose] noncomputable def oyPoissonizedBrownianProfile (N : ℕ) (t x y : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  let β := oyDiffusiveTemperature N
  let k := oyDiffusiveCount N 0 x t y
  oyDiffusivePoissonMean N t x y*
    (oyPartition β (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)))
      (oyDiffusiveRank N y t).toNat k 0 t/(Real.exp (t*β^2/2)*(t^k/(k.factorial:ℝ))))

/-- This Brownian profile is the actual Poissonized Wick partition. -/
theorem ae_oyPoissonizedWickPartitionL2_eq_BrownianProfile {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ⇑(oyPoissonizedWickPartitionL2 N t x y) =ᵐ[whiteNoiseLaw] oyPoissonizedBrownianProfile N t x y := by
  unfold oyPoissonizedWickPartitionL2
  filter_upwards [Lp.coeFn_smul (oyDiffusivePoissonMean N t x y) (oyRescaledWickPartitionL2 N
      (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t),
    ae_oyRescaledWickPartitionL2_eq_normalized hN (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
      (oyDiffusiveCount N 0 x t y) le_rfl ht] with ω h₁ h₂
  simp only [sub_zero] at h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂]
  rfl

/-- The coordinate of a terminal grid point in rescaled space. -/
@[expose] noncomputable def oyTerminalGridPoint (N : ℕ) (t : ℝ) (j : ℤ) : ℝ :=
  ((j:ℝ)-(N:ℝ)^2+(N:ℝ)*t)/√(N:ℝ)

theorem oyDiffusiveRank_oyTerminalGridPoint {N : ℕ} (hN : 0 < N) (t : ℝ) (j : ℤ) :
    oyDiffusiveRank N (oyTerminalGridPoint N t j) t = j := by
  have hS := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  unfold oyDiffusiveRank oyDiffusivePoint oyTerminalGridPoint
  change ⌊(N:ℝ)^2+√(N:ℝ)*(((j:ℝ)-(N:ℝ)^2+(N:ℝ)*t)/√(N:ℝ))-(N:ℝ)*t⌋ = j
  rw [show (N:ℝ)^2+√(N:ℝ)*(((j:ℝ)-(N:ℝ)^2+(N:ℝ)*t)/√(N:ℝ))-(N:ℝ)*t = (j:ℝ) by field_simp [hS]; ring,
    Int.floor_intCast]

private theorem oyTerminalGridPoint_affine {N : ℕ} (hN : 0 < N) (t y : ℝ) (j : ℤ) :
    oyTerminalGridPoint N t j-y = ((j:ℝ)-(oyDiffusivePoint N (y,t)).1)/√(N:ℝ) := by
  have hS := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  unfold oyTerminalGridPoint oyDiffusivePoint
  field_simp [hS]
  ring

/-- Polygonal interpolation of the actual point-to-point finite partition. -/
@[expose] noncomputable def oyInterpolatedBrownianProfile (N : ℕ) (t x y : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  linearInterpolate (fun j ↦ oyPoissonizedBrownianProfile N t x (oyTerminalGridPoint N t j) ω)
    (oyDiffusivePoint N (y,t)).1

theorem continuous_oyInterpolatedBrownianProfile (N : ℕ) (t x : ℝ) (ω : NoiseTests → ℝ) :
    Continuous (fun y ↦ oyInterpolatedBrownianProfile N t x y ω) :=
  (continuous_linearInterpolate _).comp (by unfold oyDiffusivePoint; fun_prop)

/-- Every bounded terminal window is eventually within the nonnegative
lattice ranks and strictly below the initial rank. -/
theorem eventually_oyDiffusiveWindowRanks {t : ℝ} (ht : 0 < t) (x R : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ y, |y| ≤ R →
      0 ≤ oyDiffusiveRank N y t ∧ oyDiffusiveRank N y t < oyDiffusiveRank N x 0 := by
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRoot := Real.tendsto_sqrt_atTop.comp hCast
  filter_upwards [hCast.eventually_gt_atTop (max (1:ℝ) (R+|t|+1)),
    hRoot.eventually_gt_atTop (max (1:ℝ) ((|x|+R+1)/t))] with N hN hS
  have hN₁ : (1:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN₀ : 0 < (N:ℝ) := zero_lt_one.trans hN₁
  have hS₁ : (1:ℝ) < √(N:ℝ) := (le_max_left _ _).trans_lt hS
  refine ⟨Nat.cast_pos.mp hN₀,fun y hy ↦ ⟨?_,?_⟩⟩
  · have hR : √(N:ℝ) ≤ (N:ℝ) := Real.sqrt_le_iff.mpr ⟨hN₀.le,by nlinarith⟩
    have hY : -(N:ℝ)*|y| ≤ √(N:ℝ)*y := by
      calc
        _ ≤ -(√(N:ℝ))*|y| := mul_le_mul_of_nonneg_right (neg_le_neg hR) (abs_nonneg _)
        _ ≤ _ := by rw [neg_mul,← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Real.sqrt_nonneg _)
    have hN' : R+|t|+1 < (N:ℝ) := (le_max_right _ _).trans_lt hN
    have hT := mul_le_mul_of_nonneg_left (le_abs_self t) hN₀.le
    have hP := mul_nonneg hN₀.le (show 0 ≤ (N:ℝ)-|y|-|t| by linarith)
    apply Int.floor_nonneg.mpr
    change 0 ≤ (N:ℝ)^2+√(N:ℝ)*y-(N:ℝ)*t
    nlinarith only [hP,hY,hT]
  · have hSep : |x|+R+1 < √(N:ℝ)*t := (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hS)
    have hxy : y-x+1 < √(N:ℝ)*t := by linarith [le_abs_self y,neg_abs_le x]
    have hGap : 1 < (oyDiffusivePoint N (x,0)).1-(oyDiffusivePoint N (y,t)).1 := by
      have hMul := mul_lt_mul_of_pos_left hxy (Real.sqrt_pos.mpr hN₀)
      rw [show √(N:ℝ)*(√(N:ℝ)*t) = (N:ℝ)*t by rw [← mul_assoc,← pow_two,Real.sq_sqrt hN₀.le]] at hMul
      unfold oyDiffusivePoint
      change 1 < ((N:ℝ)^2+√(N:ℝ)*x-(N:ℝ)*0)-((N:ℝ)^2+√(N:ℝ)*y-(N:ℝ)*t)
      linarith only [hMul,hS₁]
    unfold oyDiffusiveRank
    have hc : (⌊(oyDiffusivePoint N (y,t)).1⌋:ℝ) < (⌊(oyDiffusivePoint N (x,0)).1⌋:ℝ) := by
      linarith only [hGap,Int.floor_le (oyDiffusivePoint N (y,t)).1,Int.lt_floor_add_one (oyDiffusivePoint N (x,0)).1]
    exact Int.cast_lt.mp hc

/-- At fixed time the polygonal interpolant has a uniform moment modulus on
every bounded spatial window, with the exact common Brownian realization. -/
theorem exists_lp_oyInterpolatedBrownianProfile_increment {t : ℝ} (ht : 0 < t)
    (x R : ℝ) (p : ℕ) (hp : p ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ y w : ℝ, |y| ≤ R → |w| ≤ R →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
        (oyInterpolatedBrownianProfile N t x y) (oyInterpolatedBrownianProfile N t x w)
        (B*|y-w|^(1/4:ℝ)) := by
  obtain ⟨B,hB,hBound⟩ := exists_lp_oyPoissonizedWickPartitionL2_increment ht p hp
  let _ : Fact (1 ≤ ((2*p:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*p by omega)⟩
  refine ⟨3*B,by positivity,?_⟩
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_oyDiffusiveWindowRanks ht x (R+1),hCast.eventually_gt_atTop 1] with N hN hNr
  intro y w hy hw
  wlog h : w ≤ y generalizing y w
  · rw [abs_sub_comm]
    exact (this w y hw hy (le_of_not_ge h)).symm
  let u := (oyDiffusivePoint N (w,t)).1
  let v := (oyDiffusivePoint N (y,t)).1
  let X (j : ℤ) := oyPoissonizedBrownianProfile N t x (oyTerminalGridPoint N t j)
  have hS : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN.1)
  have hS₁ : 1 ≤ √(N:ℝ) := (Real.one_le_sqrt).mpr hNr.le
  have huv : u ≤ v := by dsimp [u,v,oyDiffusivePoint]; linarith [mul_le_mul_of_nonneg_left h hS.le]
  have hDiff : (√(N:ℝ))⁻¹*(v-u) = y-w := by dsimp [u,v,oyDiffusivePoint]; field_simp [hS.ne']; ring
  have hWin (j : ℤ) (hlo : ⌊u⌋ ≤ j) (hhi : j ≤ ⌊v⌋+1) : |oyTerminalGridPoint N t j| ≤ R+1 := by
    have hLo : u-1 ≤ (j:ℝ) := by linarith [Int.lt_floor_add_one u,(Int.cast_le.mpr hlo : (⌊u⌋:ℝ) ≤ j)]
    have hHi' : (j:ℝ) ≤ (⌊v⌋:ℝ)+1 := by exact_mod_cast hhi
    have hHi : (j:ℝ) ≤ v+1 := by linarith [Int.floor_le v]
    have hL := oyTerminalGridPoint_affine hN.1 t w j
    have hH := oyTerminalGridPoint_affine hN.1 t y j
    have hδ₁ : -(1:ℝ) ≤ ((j:ℝ)-u)/√(N:ℝ) := (le_div_iff₀ hS).mpr (by linarith)
    have hδ₂ : ((j:ℝ)-v)/√(N:ℝ) ≤ 1 := (div_le_iff₀ hS).mpr (by linarith)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le w],by linarith [le_abs_self y]⟩
  have hI (i j : ℤ) (hi : ⌊u⌋ ≤ i) (hi' : i ≤ ⌊v⌋+1) (hj : ⌊u⌋ ≤ j) (hj' : j ≤ ⌊v⌋+1) :
      HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞) (X i) (X j)
        (B*((√(N:ℝ))⁻¹*|(i:ℝ)-(j:ℝ)|)^(1/4:ℝ)) := by
    let a := oyTerminalGridPoint N t i
    let b := oyTerminalGridPoint N t j
    have ha := hN.2 a (hWin i hi hi')
    have hb := hN.2 b (hWin j hj hj')
    have hRa : oyDiffusiveRank N a t = i := oyDiffusiveRank_oyTerminalGridPoint hN.1 t i
    have hRb : oyDiffusiveRank N b t = j := oyDiffusiveRank_oyTerminalGridPoint hN.1 t j
    have h' := (hBound N hN.1 x a b ha.1 hb.1 ha.2 hb.2).of_ae_eq
      (ae_oyPoissonizedWickPartitionL2_eq_BrownianProfile hN.1 ht x a)
      (ae_oyPoissonizedWickPartitionL2_eq_BrownianProfile hN.1 ht x b)
    simpa only [X,hRa,hRb,div_eq_inv_mul] using h'
  have hP := hasLpIncrement_linearInterpolate X hB (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)
    (inv_nonneg.mpr hS.le) huv hI
  rw [hDiff,← abs_of_nonneg (sub_nonneg.mpr h)] at hP
  exact hP

/-- The rescaled Poisson mean converges locally at each fixed endpoint to
the heat kernel at the same time and displacement. -/
theorem tendsto_oyDiffusivePoissonMean {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ oyDiffusivePoissonMean N t x y) atTop (𝓝 (heatKernel t.toNNReal (y-x))) := by
  obtain ⟨hRank,hRatio,hShift⟩ := oyDiffusiveCount_scaling (x := x) (y := y) ht
  rw [show y-x = -(x-y) by ring,heatKernel_neg]
  have h := tendsto_sqrt_mul_poissonMeasure_real_singleton ht
      (by simpa only [sub_zero] using hRatio) (by simpa only [sub_zero] using hShift)
  apply h.congr'
  filter_upwards [hRank] with N hN
  rw [oyDiffusivePoissonMean,oyPoissonAtom,ite_eq_left (sub_nonneg.mpr hN.le)]
  rfl

/-- The Poissonized partition at a fixed endpoint converges in `L²` to the
unnormalized SHE kernel. -/
theorem tendsto_oyPoissonizedWickPartitionL2 {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ oyPoissonizedWickPartitionL2 N t x y) atTop
      (𝓝 (sheChaosKernel (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht)) := by
  have h := (tendsto_oyDiffusivePoissonMean ht x y).smul (tendsto_oyRescaledWickPartitionL2 ht x y)
  have hne := (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' (y-x)).ne'
  simpa only [oyPoissonizedWickPartitionL2,smul_smul,mul_inv_cancel₀ hne,one_smul] using h

/-- The actual Poissonized profile has the unnormalized SHE limit at each
fixed endpoint in the same noise. -/
theorem tendstoInMeasure_oyPoissonizedBrownianProfile
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyPoissonizedBrownianProfile N t x y) atTop
      (F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩) := by
  apply TendstoInMeasure.congr' _ _ (tendstoInMeasure_of_tendsto_Lp (tendsto_oyPoissonizedWickPartitionL2 ht x y))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact ae_oyPoissonizedWickPartitionL2_eq_BrownianProfile hN ht x y
  · exact F.ae_eq ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩

end HalfSpaceKPZ.Polymer
