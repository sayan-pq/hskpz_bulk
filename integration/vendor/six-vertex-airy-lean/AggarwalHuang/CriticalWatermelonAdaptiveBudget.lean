import AggarwalHuang.CriticalWatermelonRigidityBudget

/-!
# Transferring critical snapshot errors at the physical wall scale
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

def criticalNormalizedWallTolerance (m : ℕ) (δ : ℝ) : ℝ :=
  criticalCount m^(-(1/6:ℝ))/Real.sqrt (criticalRadius m δ-(-criticalRadius m δ))

def criticalAdaptiveSnapshotTolerance (m : ℕ) (δ : ℝ) : ℝ :=
  criticalNormalizedWallTolerance m δ/16

theorem criticalNormalizedWallTolerance_pos (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < criticalNormalizedWallTolerance m δ := by
  have hT : 0 < criticalRadius m δ := div_pos (criticalTimeScale_pos _) hδ
  exact div_pos (Real.rpow_pos_of_pos (criticalCount_pos _) _)
    (Real.sqrt_pos.mpr (by linarith only [hT]))

def criticalAdaptiveSnapshotFailure (m : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  let N := m+1+criticalWatermelonLowerCount m δ+1
  let i := (criticalWatermelonWallRank m δ).cast (Fintype.card_fin N).symm
  standardGaussianCoordinates (HermitianCoordinate N)
    {z | 2*criticalAdaptiveSnapshotTolerance m δ <
      |sortedEigenvalues (hermitianOfCoordinates z) i-criticalGUESnapshotLocation m δ|}

private theorem eventually_criticalAdaptiveSnapshot_budget {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) :
    ∀ᶠ m in atTop,
      let T := criticalRadius m (δ m)
      let N := m+1+criticalWatermelonLowerCount m (δ m)+1
      let A := criticalSemicircleStretch (δ m)*T*Real.sqrt T
      let γ := criticalGUESnapshotLocation m (δ m)
      criticalAdaptiveSnapshotTolerance m (δ m)+
        18*criticalCount m*(N:ℝ)*((criticalRigidityGrid m:ℝ)⁻¹)^(1/3:ℝ)+
        |γ| * Real.sqrt ((criticalRigidityGrid m:ℝ)⁻¹)+A⁻¹ <
        criticalNormalizedWallTolerance m (δ m) := by
  filter_upwards [eventually_criticalWatermelonFloorBudget_half hδ hMin] with m hm
  intro T N A γ
  have h₀ : 0 ≤ criticalRigiditySnapshotTolerance m := by
    unfold criticalRigiditySnapshotTolerance criticalRigidityPower
    exact div_nonneg (inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg (criticalCount_pos m).le _) _))
      (by norm_num)
  have hε := criticalNormalizedWallTolerance_pos m (hδ m).1
  change criticalRigiditySnapshotTolerance m+
    18*criticalCount m*(N:ℝ)*((criticalRigidityGrid m:ℝ)⁻¹)^(1/3:ℝ)+
      |γ| * Real.sqrt ((criticalRigidityGrid m:ℝ)⁻¹)+A⁻¹ ≤
    criticalNormalizedWallTolerance m (δ m)/2 at hm
  change criticalNormalizedWallTolerance m (δ m)/16+_+_+_ < _
  linarith only [hm,hε,h₀]

set_option maxHeartbeats 800000 in
/-- A stretched-exponential tail at any positive power survives the
polynomial grid in the time-uniform estimate. -/
theorem tendsto_criticalWatermelonFloorFailure_of_adaptive_snapshot {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m)
    {p c C : ℝ} (hp : 0 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hSnapshot : ∀ᶠ m in atTop, criticalAdaptiveSnapshotFailure m (δ m) ≤
      ENNReal.ofReal (C*Real.exp (-c*criticalCount m^p))) :
    Tendsto (fun m => criticalWatermelonFloorFailure m (δ m)) atTop (𝓝 0) := by
  let E (m : ℕ) := 128*(criticalCount m)^4*Real.exp (-criticalCount m)
  let F (m : ℕ) := (2*C)*(criticalCount m)^12*Real.exp (-c*criticalCount m^p)
  have hCount : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hCount).const_mul 128
    simpa only [E,Function.comp_apply,mul_zero,mul_assoc] using h
  have hF : Tendsto F atTop (𝓝 0) := by
    have hU := (tendsto_rpow_atTop hp).comp hCount
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12/p) c hc).comp hU).const_mul (2*C)
    simp only [mul_zero] at h
    refine h.congr (fun m => ?_)
    change (2*C)*((criticalCount m ^ p)^(12/p)*Real.exp (-c*criticalCount m^p)) = F m
    rw [← Real.rpow_mul (criticalCount_pos m).le,show p*(12/p) = (12:ℕ) by
      push_cast; field_simp,Real.rpow_natCast]
    unfold F
    ring
  have hEF : Tendsto (fun m => ENNReal.ofReal (E m) + ENNReal.ofReal (F m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_add, Function.comp_def] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp hE).add ((ENNReal.continuous_ofReal.tendsto 0).comp hF)
  refine tendsto_const_nhds.squeeze' hEF (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_criticalAdaptiveSnapshot_budget hδ hMin,hSnapshot,
    hCount.eventually_ge_atTop (5:ℝ),eventually_ge_atTop (2^(20:ℕ))]
      with m hRoom hSnap hQ hM
  let N := m+1+criticalWatermelonLowerCount m (δ m)+1
  have hCount₁ : 1 ≤ criticalCount m := by linarith only [hQ]
  have hK : 0 < criticalRigidityGrid m := by unfold criticalRigidityGrid; positivity
  have hT : 0 ≤ criticalAdaptiveSnapshotTolerance m (δ m) :=
    div_nonneg (criticalNormalizedWallTolerance_pos m (hδ m).1).le (by norm_num)
  have hBound := criticalWatermelonFloorFailure_le hK (hδ m) hT hQ hRoom hSnap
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
    have hGrid : (criticalRigidityGrid m:ℝ) = (criticalCount m)^12 := by
      unfold criticalRigidityGrid
      rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,← criticalCount]
    rw [Nat.cast_add,Nat.cast_one,hGrid]
    have hOne := one_le_pow₀ (n := 12) hCount₁
    calc
      _ ≤ (2*(criticalCount m)^12)*(C*Real.exp (-c*criticalCount m^p)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hOne]) (by positivity)
      _ = _ := by unfold F; ring

end
end AggarwalHuang
