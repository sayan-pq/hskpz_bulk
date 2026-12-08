import AggarwalHuang.CriticalWatermelonWallRigidity

/-!
# Explicit grid and snapshot scales for the critical wall estimate
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def criticalRigidityPower (m : ℕ) : ℝ := criticalCount m^(1/12:ℝ)

def criticalRigiditySnapshotTolerance (m : ℕ) : ℝ := (criticalRigidityPower m^5)⁻¹/16

def criticalRigidityGrid (m : ℕ) : ℕ := (m+1)^12

private theorem criticalCount_tendsto : Tendsto criticalCount atTop atTop := by
  unfold criticalCount
  simpa [Function.comp_def] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem criticalRigidityPower_tendsto : Tendsto criticalRigidityPower atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp criticalCount_tendsto

private theorem criticalRigidityPower_pow (m k : ℕ) :
    criticalRigidityPower m^k = criticalCount m^((k:ℝ)/12) := by
  rw [criticalRigidityPower,← Real.rpow_mul_natCast (criticalCount_pos m).le]
  congr 1
  ring

private theorem scaled_inv_pow_le {W a : ℝ} {k l : ℕ} (hW : 1 ≤ W) (ha : a*16 ≤ W)
    (hkl : k+1 ≤ l) : a*(W^l)⁻¹ ≤ (W^k)⁻¹/16 := by
  have hW' : 0 < W := zero_lt_one.trans_le hW
  rw [← div_eq_mul_inv,← one_div,div_div]
  apply (div_le_div_iff₀ (pow_pos hW' _) (by positivity)).mpr
  calc
    _ = (a*16)*W^k := by ring
    _ ≤ W*W^k := mul_le_mul_of_nonneg_right ha (pow_nonneg hW'.le _)
    _ ≤ _ := by simpa only [← pow_succ',one_mul] using pow_le_pow_right₀ hW hkl

theorem criticalWatermelon_dimension_bound {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4))
    (hMin : criticalCount m^(-(1/10:ℝ)) ≤ δ) :
    ((m+1+criticalWatermelonLowerCount m δ+1:ℕ):ℝ) ≤ 4*(criticalCount m)^2 := by
  rw [criticalWatermelon_dimension hδ]
  let T := criticalRadius m δ
  let N := criticalCount m
  have hT : 0 < T := div_pos (criticalTimeScale_pos _) hδ.1
  have hT' : T ≤ N^(1/2:ℝ) := criticalRadius_le_count_sqrt hMin
  have hN : 1 ≤ N := by unfold N criticalCount; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hσ : criticalSemicircleStretch δ ≤ 2 := by
    unfold criticalSemicircleStretch
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ δ ≤ 1^2 from
      ⟨zero_le_one,by linarith [hδ.2]⟩)
    linarith
  calc
    _ ≤ criticalSemicircleStretch δ^2*T^3 := Nat.floor_le (by positivity)
    _ ≤ 2^2*(N^(1/2:ℝ))^3 := mul_le_mul
      (pow_le_pow_left₀ (by unfold criticalSemicircleStretch; positivity) hσ _)
      (pow_le_pow_left₀ hT.le hT' _) (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (criticalCount_pos m).le,← Real.rpow_natCast N 2]
      norm_num only [Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (show (3/2:ℝ) ≤ 2 by norm_num))
        (show (0:ℝ) ≤ 4 by norm_num)

private theorem criticalWatermelon_amplitude_ge {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    Real.sqrt (criticalCount m) ≤
      criticalSemicircleStretch δ*criticalRadius m δ*Real.sqrt (criticalRadius m δ) := by
  let T := criticalRadius m δ
  let N := criticalCount m
  have hT : 0 < T := div_pos (criticalTimeScale_pos _) hδ.1
  have hTc : criticalTimeScale m ≤ T :=
    (le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right (criticalTimeScale_pos _).le (by linarith [hδ.2]))
  have hN : N ≤ T^3 := by
    change criticalCount m ≤ T^3
    rw [← criticalTimeScale_cube m]
    exact pow_le_pow_left₀ (criticalTimeScale_pos _).le hTc _
  calc
    _ ≤ T*Real.sqrt T := by
      refine (Real.sqrt_le_sqrt hN).trans_eq ?_
      rw [pow_succ,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hT.le]
    _ = 1*T*Real.sqrt T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hT.le)
      (Real.sqrt_nonneg _)

theorem eventually_criticalWatermelonFloorBudget_half {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) :
    ∀ᶠ m in atTop,
      let T := criticalRadius m (δ m)
      let N := m+1+criticalWatermelonLowerCount m (δ m)+1
      let A := criticalSemicircleStretch (δ m)*T*Real.sqrt T
      let γ := Real.sqrt (N:ℝ)*semicircleLocation (criticalSemicircleRank m (δ m))
      criticalRigiditySnapshotTolerance m+
        18*criticalCount m*(N:ℝ)*((criticalRigidityGrid m:ℝ)⁻¹)^(1/3:ℝ)+
        |γ| * Real.sqrt ((criticalRigidityGrid m:ℝ)⁻¹)+A⁻¹ ≤
        criticalCount m^(-(1/6:ℝ))/Real.sqrt (T-(-T))/2 := by
  filter_upwards [criticalRigidityPower_tendsto.eventually_ge_atTop (1152:ℝ),
    eventually_ge_atTop (2^(20:ℕ))] with m hm hmMin
  intro T N A γ
  let W := criticalRigidityPower m
  have hW : 1 ≤ W := (by norm_num : (1:ℝ) ≤ 1152).trans hm
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hDim : (N:ℝ) ≤ 4*W^24 := by
    rw [show W^24 = criticalCount m^2 by rw [criticalRigidityPower_pow]; norm_num]
    exact criticalWatermelon_dimension_bound (hδ m) (hMin m hmMin)
  have hCount : W^12 = criticalCount m := by rw [criticalRigidityPower_pow]; norm_num
  have hK : (criticalRigidityGrid m:ℝ) = W^144 := by
    unfold criticalRigidityGrid
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,← criticalCount,← hCount,← pow_mul]
  have hThird : ((criticalRigidityGrid m:ℝ)⁻¹)^(1/3:ℝ) = (W^48)⁻¹ := by
    rw [hK,Real.inv_rpow (pow_nonneg hW'.le _),← Real.rpow_natCast_mul hW'.le,
      show (↑(144:ℕ):ℝ)*(1/3:ℝ) = (48:ℕ) by norm_num,Real.rpow_natCast]
  have hHalf : Real.sqrt ((criticalRigidityGrid m:ℝ)⁻¹) = (W^72)⁻¹ := by
    rw [Real.sqrt_eq_rpow,hK,Real.inv_rpow (pow_nonneg hW'.le _),← Real.rpow_natCast_mul hW'.le,
      show (↑(144:ℕ):ℝ)*(1/2:ℝ) = (72:ℕ) by norm_num,Real.rpow_natCast]
  have hMod : 18*criticalCount m*(N:ℝ)*((criticalRigidityGrid m:ℝ)⁻¹)^(1/3:ℝ) ≤
      72*(W^12)⁻¹ := by
    rw [hThird,← hCount]
    calc
      _ ≤ 18*W^12*(4*W^24)*(W^48)⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDim (by positivity)) (by positivity)
      _ = _ := by field_simp; norm_num
  have hR := (criticalSemicircleRank_le (m := m) (hδ m)).1
  have hLoc : |semicircleLocation (criticalSemicircleRank m (δ m))| ≤ 2 := by
    apply abs_le.mpr (semicircleLocation_spec ⟨hR.1,hR.2.trans ?_⟩).1
    have hχ := pow_le_pow_left₀ (hδ m).1.le (hδ m).2.le 3
    norm_num at hχ
    linarith
  have hγ : |γ| ≤ 4*W^12 := by
    unfold γ
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul (Real.sqrt_le_sqrt hDim) hLoc (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [show 4*W^24 = (2*W^12)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hGrid : |γ| * Real.sqrt ((criticalRigidityGrid m:ℝ)⁻¹) ≤ 4*(W^60)⁻¹ := by
    rw [hHalf]
    refine (mul_le_mul_of_nonneg_right hγ (inv_nonneg.mpr (pow_nonneg hW'.le _))).trans_eq ?_
    field_simp
  have hAmp : A⁻¹ ≤ (W^6)⁻¹ := by
    apply inv_anti₀ (pow_pos hW' _)
    rw [criticalRigidityPower_pow,show (↑(6:ℕ):ℝ)/12 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact criticalWatermelon_amplitude_ge (hδ m)
  have hPhys : (W^5)⁻¹/2 ≤ criticalCount m^(-(1/6:ℝ))/Real.sqrt (T-(-T)) := by
    have hT : 0 < T := div_pos (criticalTimeScale_pos _) (hδ m).1
    have hT' : T ≤ W^6 := by
      rw [criticalRigidityPower_pow,show (↑(6:ℕ):ℝ)/12 = 1/2 by norm_num]
      exact criticalRadius_le_count_sqrt (hMin m hmMin)
    have hD : Real.sqrt (T-(-T)) ≤ 2*W^3 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [show (2*W^3)^2 = 4*W^6 by ring]
      linarith only [hT', pow_nonneg (zero_le_one.trans hW) 6]
    rw [Real.rpow_neg (criticalCount_pos m).le,← show W^2 = criticalCount m^(1/6:ℝ) by
      rw [criticalRigidityPower_pow]; norm_num]
    calc
      _ = (W^2)⁻¹/(2*W^3) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hD
  have h₁ : 72*(W^12)⁻¹ ≤ (W^5)⁻¹/16 := scaled_inv_pow_le hW (by norm_num; exact hm) (by decide)
  have h₂ : 4*(W^60)⁻¹ ≤ (W^5)⁻¹/16 := scaled_inv_pow_le hW (by linarith) (by decide)
  have h₃ : (W^6)⁻¹ ≤ (W^5)⁻¹/16 := by
    simpa only [one_mul] using scaled_inv_pow_le (a := 1) hW (by linarith) (by decide : 5+1 ≤ 6)
  have hPos : 0 < (W^5)⁻¹ := by positivity
  change (W^5)⁻¹/16+_+_+_ ≤ _
  linarith [hMod.trans h₁,hGrid.trans h₂,hAmp.trans h₃]

theorem eventually_criticalWatermelonFloorBudget {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) :
    ∀ᶠ m in atTop,
      let T := criticalRadius m (δ m)
      let N := m+1+criticalWatermelonLowerCount m (δ m)+1
      let A := criticalSemicircleStretch (δ m)*T*Real.sqrt T
      let γ := Real.sqrt (N:ℝ)*semicircleLocation (criticalSemicircleRank m (δ m))
      criticalRigiditySnapshotTolerance m+
        18*criticalCount m*(N:ℝ)*((criticalRigidityGrid m:ℝ)⁻¹)^(1/3:ℝ)+
        |γ| * Real.sqrt ((criticalRigidityGrid m:ℝ)⁻¹)+A⁻¹ <
        criticalCount m^(-(1/6:ℝ))/Real.sqrt (T-(-T)) := by
  filter_upwards [eventually_criticalWatermelonFloorBudget_half hδ hMin] with m hm
  intro T N A γ
  have hT : 0 < T := div_pos (criticalTimeScale_pos m) (hδ m).1
  have hη : 0 < criticalCount m^(-(1/6:ℝ))/Real.sqrt (T-(-T)) :=
    div_pos (Real.rpow_pos_of_pos (criticalCount_pos m) _) (Real.sqrt_pos.mpr (by linarith only [hT]))
  exact hm.trans_lt (half_lt_self hη)

/-- The unscaled reference location in one Hermitian snapshot. -/
def criticalGUESnapshotLocation (m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((m+1+criticalWatermelonLowerCount m δ+1:ℕ):ℝ)*
    semicircleLocation (criticalSemicircleRank m δ)

def criticalGUESnapshotFailure (m : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  let N := m+1+criticalWatermelonLowerCount m δ+1
  let i := (criticalWatermelonWallRank m δ).cast (Fintype.card_fin N).symm
  standardGaussianCoordinates (HermitianCoordinate N)
    {z | 2*criticalRigiditySnapshotTolerance m <
      |sortedEigenvalues (hermitianOfCoordinates z) i-criticalGUESnapshotLocation m δ|}

/-- The two deterministic count inequalities and a variance margin are
sufficient for the one-site estimate at the critical reference rank. -/
theorem criticalGUESnapshotFailure_le_of_count (m : ℕ) (δ rPlus rMinus s : ℝ)
    (hPlus : let N := m+1+criticalWatermelonLowerCount m δ+1
      let x := criticalGUESnapshotLocation m δ+2*criticalRigiditySnapshotTolerance m
      (gueCountGram N x).trace+rPlus ≤ (m:ℝ)+2 ∧ gueCountVarianceProxy N x+s ≤ rPlus)
    (hMinus : let N := m+1+criticalWatermelonLowerCount m δ+1
      let x := criticalGUESnapshotLocation m δ-2*criticalRigiditySnapshotTolerance m
      (m:ℝ)+1+rMinus ≤ (gueCountGram N x).trace ∧ gueCountVarianceProxy N x+s ≤ rMinus) :
    criticalGUESnapshotFailure m δ ≤ ENNReal.ofReal (2*Real.exp (-s)) := by
  let N := m+1+criticalWatermelonLowerCount m δ+1
  let i := (criticalWatermelonWallRank m δ).cast (Fintype.card_fin N).symm
  have hI : (i.val:ℝ) = (m:ℝ)+1 := by simp [i,criticalWatermelonWallRank]
  have hp : (m:ℝ)+2 = (i.val:ℝ)+1 := by linarith
  have hTail := standardGUE_rank_tail_of_count i (criticalGUESnapshotLocation m δ)
    (2*criticalRigiditySnapshotTolerance m) rPlus rMinus (hPlus.1.trans_eq hp)
    (by rw [hI]; exact hMinus.1)
  refine hTail.trans ?_
  rw [show 2*Real.exp (-s) = Real.exp (-s)+Real.exp (-s) from two_mul _,
    ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hPlus.2])))
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hMinus.2])))

set_option maxHeartbeats 800000 in
/-- Exponential one-time GUE control survives the polynomial grid and
implies the rigidity input for the joint watermelon approximation. -/
theorem tendsto_criticalWatermelonFloorFailure_of_snapshot {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hSnapshot : ∀ᶠ m in atTop, criticalGUESnapshotFailure m (δ m) ≤
      ENNReal.ofReal (C*Real.exp (-c*criticalRigidityPower m))) :
    Tendsto (fun m => criticalWatermelonFloorFailure m (δ m)) atTop (𝓝 0) := by
  let E (m : ℕ) := 128*(criticalCount m)^4*Real.exp (-criticalCount m)
  let F (m : ℕ) := (2*C)*(criticalRigidityPower m)^144*Real.exp (-c*criticalRigidityPower m)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp criticalCount_tendsto).const_mul 128
    simpa only [E,Function.comp_apply,mul_zero,mul_assoc] using h
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (144:ℕ) c hc).comp
      criticalRigidityPower_tendsto).const_mul (2*C)
    simpa only [F,Function.comp_apply,mul_zero,mul_assoc,Real.rpow_natCast] using h
  have hEF : Tendsto (fun m => ENNReal.ofReal (E m) + ENNReal.ofReal (F m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_add, Function.comp_def] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp hE).add ((ENNReal.continuous_ofReal.tendsto 0).comp hF)
  refine tendsto_const_nhds.squeeze' hEF (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_criticalWatermelonFloorBudget hδ hMin,hSnapshot,
    criticalCount_tendsto.eventually_ge_atTop (5:ℝ),eventually_ge_atTop (2^(20:ℕ))]
    with m hm hSnap hQ hM
  let N := m+1+criticalWatermelonLowerCount m (δ m)+1
  let W := criticalRigidityPower m
  have hW : 1 ≤ W := by
    exact Real.one_le_rpow (by linarith only [hQ]) (by norm_num)
  have hK : 0 < criticalRigidityGrid m := by unfold criticalRigidityGrid; positivity
  have hT : 0 ≤ criticalRigiditySnapshotTolerance m := by
    unfold criticalRigiditySnapshotTolerance criticalRigidityPower
    positivity
  have hBound := criticalWatermelonFloorFailure_le hK (hδ m) hT hQ hm hSnap
  refine hBound.trans (add_le_add ?_ ?_)
  · apply ENNReal.ofReal_le_ofReal
    have hDim := criticalWatermelon_dimension_bound (hδ m) (hMin m hM)
    have hA := pow_le_pow_left₀ (Nat.cast_nonneg N) hDim 2
    have hExp : -(criticalCount m)^2/2 ≤ -criticalCount m := by
      nlinarith only [mul_nonneg (show 0 ≤ criticalCount m-2 by linarith only [hQ]) (criticalCount_pos m).le]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hA (show 0 ≤ (8:ℝ) by norm_num))
      (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)
    exact h.trans_eq (by unfold E; ring)
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hCount : W^12 = criticalCount m := by rw [criticalRigidityPower_pow]; norm_num
    have hGrid : (criticalRigidityGrid m:ℝ) = W^144 := by
      unfold criticalRigidityGrid
      rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,← criticalCount,← hCount,← pow_mul]
    rw [Nat.cast_add,Nat.cast_one,hGrid]
    have hOne := one_le_pow₀ (n := 144) hW
    calc
      _ ≤ (2*W^144)*(C*Real.exp (-c*W)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold F; ring

end
end AggarwalHuang
