import AggarwalHuang.CriticalWatermelonAdaptiveBudget
import AggarwalHuang.GUESemicircleShift

/-!
# Geometry of the two critical Hermite count thresholds
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem criticalRadius_le_count_thirteenThirtieth {m : ℕ} {δ : ℝ}
    (hMin : criticalCount m^(-(1/10:ℝ)) ≤ δ) :
    criticalRadius m δ ≤ criticalCount m^(13/30:ℝ) := by
  let N := criticalCount m
  have hN : 0 < N := criticalCount_pos m
  calc
    _ ≤ criticalTimeScale m/N^(-(1/10:ℝ)) :=
      div_le_div_of_nonneg_left (criticalTimeScale_pos _).le (Real.rpow_pos_of_pos hN _) hMin
    _ = _ := by
      change N^(1/3:ℝ)/N^(-(1/10:ℝ)) = N^(13/30:ℝ)
      rw [Real.rpow_neg hN.le,div_inv_eq_mul,← Real.rpow_add hN]
      congr 1
      norm_num

private theorem criticalRadius_four_le {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    4 ≤ criticalRadius m δ := by
  have hN : 1 ≤ criticalCount m := by unfold criticalCount; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hR : 1 ≤ criticalTimeScale m := Real.one_le_rpow hN (by norm_num)
  exact (le_div_iff₀ hδ.1).mpr (by linarith only [hδ.2,hR])

theorem criticalWatermelon_dimension_sharp_bound {m : ℕ} {δ : ℝ}
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hMin : criticalCount m^(-(1/10:ℝ)) ≤ δ) :
    ((m+1+criticalWatermelonLowerCount m δ+1:ℕ):ℝ) ≤ 4*criticalCount m^(13/10:ℝ) := by
  rw [criticalWatermelon_dimension hδ]
  let T := criticalRadius m δ
  let N := criticalCount m
  have hN : 0 < N := criticalCount_pos m
  have hT : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 4).trans (criticalRadius_four_le hδ)
  have hσ : criticalSemicircleStretch δ ≤ 2 := by
    unfold criticalSemicircleStretch
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ δ ≤ 1^2 from
      ⟨zero_le_one,by linarith [hδ.2]⟩)
    linarith only [h]
  calc
    _ ≤ criticalSemicircleStretch δ^2*T^3 := Nat.floor_le (by positivity)
    _ ≤ 2^2*(N^(13/30:ℝ))^3 :=
      mul_le_mul (pow_le_pow_left₀ (by unfold criticalSemicircleStretch; positivity) hσ _)
        (pow_le_pow_left₀ hT (criticalRadius_le_count_thirteenThirtieth hMin) _)
        (by positivity) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN.le,show (13/30:ℝ)*↑(3:ℕ) = 13/10 by norm_num]
      norm_num
      rfl

private theorem criticalWatermelon_dimension_ge_time_cube {m : ℕ} {δ : ℝ}
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    (criticalRadius m δ)^3/2 ≤ ((m+1+criticalWatermelonLowerCount m δ+1:ℕ):ℝ) := by
  rw [criticalWatermelon_dimension hδ]
  let T := criticalRadius m δ
  have hT : 4 ≤ T := criticalRadius_four_le hδ
  have hQ : 2 ≤ T^3 := (by norm_num : (2:ℝ) ≤ 4^3).trans
    (pow_le_pow_left₀ (by norm_num) hT 3)
  have hσ : 1 ≤ criticalSemicircleStretch δ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hSig : T^3 ≤ (criticalSemicircleStretch δ)^2*T^3 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hσ)
  have h := Nat.lt_floor_add_one ((criticalSemicircleStretch δ)^2*T^3)
  change _ < (criticalSemicircleCount m δ:ℝ)+1 at h
  linarith only [h,hSig,hQ]

private theorem criticalAdaptiveSnapshot_shift_le_one {m : ℕ} {δ : ℝ}
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) : 2*criticalAdaptiveSnapshotTolerance m δ ≤ 1 := by
  have hT := criticalRadius_four_le (m := m) hδ
  have hD : 1 ≤ Real.sqrt (criticalRadius m δ-(-criticalRadius m δ)) :=
    Real.le_sqrt_of_sq_le (by linarith only [hT])
  have hN : 1 ≤ criticalCount m := by unfold criticalCount; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hI : criticalCount m^(-(1/6:ℝ)) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : -(1/6:ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
  have h := (div_le_one (zero_lt_one.trans_le hD)).mpr (hI.trans hD)
  unfold criticalAdaptiveSnapshotTolerance criticalNormalizedWallTolerance
  linarith only [h]

theorem criticalSemicircleRank_eq_div_size {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    criticalSemicircleRank m δ = (criticalCount m+1)/((m+1+criticalWatermelonLowerCount m δ+1:ℕ):ℝ) := by
  rw [criticalWatermelon_dimension hδ]
  rfl

theorem criticalSemicircleRank_mem_half {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    criticalSemicircleRank m δ ∈ Icc (0:ℝ) (1/2) := by
  have h := (criticalSemicircleRank_le (m := m) hδ).1
  have hB := pow_le_pow_left₀ hδ.1.le hδ.2.le 3
  norm_num at hB
  exact ⟨h.1,h.2.trans (by linarith only [hB])⟩

theorem eventually_criticalSnapshot_threshold_geometry {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) :
    ∀ᶠ m in atTop,
      let M := m+1+criticalWatermelonLowerCount m (δ m)+1
      let S := Real.sqrt (M:ℝ)
      let γ := criticalGUESnapshotLocation m (δ m)
      let b := 2*criticalAdaptiveSnapshotTolerance m (δ m)
      let d := 2*S-γ
      0 < b ∧ b ≤ d/2 ∧ S ≤ γ-b ∧ 8 ≤ 2*S-(γ+b) ∧ S ≤ 2*criticalCount m := by
  have hCount : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hSmall : Tendsto (fun m => 4*(δ m)^3) atTop (𝓝 0) := by
    simpa using (hδ₀.pow 3).const_mul 4
  have hSurv : 0 < semicircleSurvival (3/2) := by
    rw [← semicircleSurvival_two]
    exact semicircleSurvival_strictAnti (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hCount.eventually_ge_atTop (16000:ℝ),hSmall.eventually_lt_const hSurv,
    eventually_ge_atTop (2^(20:ℕ))] with m hN hSm hM
  intro M S γ b d
  let N := criticalCount m
  let j := N+1
  let q := criticalSemicircleRank m (δ m)
  have hDim := criticalWatermelon_dimension_bound (hδ m) (hMin m hM)
  have hSize : 2*N ≤ (M:ℝ) := by
    dsimp only [M]
    rw [criticalWatermelon_dimension (hδ m)]
    exact (criticalSemicircleRank_le (m := m) (hδ m)).2
  have hN₀ : 0 < N := criticalCount_pos _
  have hM₀' : (0:ℝ) < M := (by positivity : 0 < 2*N).trans_le hSize
  have hM₀ : 0 < M := by exact_mod_cast hM₀'
  have hS : 0 < S := Real.sqrt_pos.mpr hM₀'
  have hSle : S ≤ 2*N := (Real.sqrt_le_sqrt hDim).trans_eq (by
    rw [show (4:ℝ)*N^2 = (2*N)^2 by ring,Real.sqrt_sq (by positivity)])
  have hS₁ : 2 ≤ S := Real.le_sqrt_of_sq_le (by linarith only [hSize,hN])
  have hq : q ∈ Icc (0:ℝ) (1/2) := criticalSemicircleRank_mem_half (hδ m)
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans (by norm_num)⟩
  have hLoc : 3/2 ≤ semicircleLocation q := by
    by_contra! h
    have hB := semicircleSurvival_strictAnti (semicircleLocation_spec hq').1
      (show (3/2:ℝ) ∈ Icc (-2:ℝ) 2 by norm_num) h
    rw [(semicircleLocation_spec hq').2] at hB
    exact (not_lt_of_ge hB.le) (((criticalSemicircleRank_le (hδ m)).1.2).trans_lt hSm)
  have hγ : (3/2)*S ≤ γ := by
    change (3/2)*S ≤ S*semicircleLocation q
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hLoc hS.le)
  have hb₀ : 0 < b := by
    have h := criticalNormalizedWallTolerance_pos m (hδ m).1
    change 0 < 2*(criticalNormalizedWallTolerance m (δ m)/16)
    positivity
  have hb₁ : b ≤ 1 := criticalAdaptiveSnapshot_shift_le_one (hδ m)
  have hqE : q = j/(M:ℝ) := criticalSemicircleRank_eq_div_size (hδ m)
  have hd : 0 ≤ d ∧ j^2 ≤ S*d^3 := by
    have hqIn : j/(M:ℝ) ∈ Icc (0:ℝ) (1/2) := hqE ▸ hq
    have h := unscaledSemicircle_depth_mul_cube_ge hM₀ hqIn
    dsimp only at h
    rw [← hqE] at h
    exact h
  have hd₁ : 19 ≤ d := by
    by_contra! h
    have hD := pow_le_pow_left₀ hd.1 h.le 3
    have hProd := mul_le_mul hSle hD (pow_nonneg hd.1 3) (show 0 ≤ 2*N by positivity)
    have hN' := mul_le_mul_of_nonneg_right hN hN₀.le
    dsimp only [j] at hd
    norm_num at hProd
    nlinarith only [hd.2,hProd,hN']
  exact ⟨hb₀,by linarith only [hd₁,hb₁],
    by linarith only [hγ,hS₁,hb₁],by linarith only [hd₁,hb₁,show d = 2*S-γ from rfl],
    hSle⟩

/-- The physical shift produces a margin of order (n^{1/6})
for the mean number of GUE eigenvalues above the threshold. -/
theorem criticalAdaptiveSnapshot_margin_le {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    let M := m+1+criticalWatermelonLowerCount m δ+1
    let S := Real.sqrt (M:ℝ)
    let γ := criticalGUESnapshotLocation m δ
    let d := 2*S-γ
    let b := 2*criticalAdaptiveSnapshotTolerance m δ
    criticalCount m^(1/6:ℝ)/(32*Real.pi) ≤ b*Real.sqrt (S*d)/(2*Real.pi) := by
  intro M S γ d b
  let N := criticalCount m
  let j := N+1
  let T := criticalRadius m δ
  let R := Real.sqrt (T-(-T))
  let ρ := Real.sqrt (S*d)
  have hN : 0 < N := criticalCount_pos m
  have hT : 0 < T := div_pos (criticalTimeScale_pos _) hδ.1
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith only [hT])
  have hM₁ := criticalWatermelon_dimension_ge_time_cube (m := m) hδ
  have hM₀' : (0:ℝ) < M := (by positivity : 0 < T^3/2).trans_le hM₁
  have hM₀ : 0 < M := by exact_mod_cast hM₀'
  have hS : 0 < S := Real.sqrt_pos.mpr hM₀'
  have hS₂ : S^2 = (M:ℝ) := Real.sq_sqrt hM₀'.le
  have hR₂ : R^2 = T-(-T) := Real.sq_sqrt (by linarith only [hT])
  have hqE := criticalSemicircleRank_eq_div_size (m := m) hδ
  have hq := criticalSemicircleRank_mem_half (m := m) hδ
  have hqIn : j/(M:ℝ) ∈ Icc (0:ℝ) (1/2) := hqE ▸ hq
  have hd : 0 ≤ d ∧ j^2 ≤ S*d^3 := by
    have h := unscaledSemicircle_depth_mul_cube_ge hM₀ hqIn
    dsimp only at h
    rw [← hqE] at h
    exact h
  have hρ₂ : ρ^2 = S*d := Real.sq_sqrt (mul_nonneg hS.le hd.1)
  have hρ₆ : ρ^6 = (M:ℝ)*(S*d^3) := by
    rw [show ρ^6 = (ρ^2)^3 by ring,hρ₂,← hS₂]
    ring
  have hN₂ : N^2 ≤ j^2 := pow_le_pow_left₀ hN.le (by unfold j; linarith) 2
  have hρ : R*N^(1/3:ℝ)/2 ≤ ρ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by decide : (6:ℕ) ≠ 0)).mp
    rw [hρ₆,div_pow,mul_pow,← Real.rpow_mul_natCast hN.le,
      show (1/3:ℝ)*↑(6:ℕ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast,
      show R^6 = 8*T^3 by rw [show R^6 = (R^2)^3 by ring,hR₂]; ring]
    have h1 := mul_le_mul hM₁ (hN₂.trans hd.2) (sq_nonneg _) hM₀'.le
    have h2 : 0 ≤ T^3*N^2 := by positivity
    nlinarith only [h1,h2]
  have hRho : N^(1/3:ℝ)/2 ≤ ρ/R := by
    apply (le_div_iff₀ hR).mpr
    exact (show N^(1/3:ℝ)/2*R = R*N^(1/3:ℝ)/2 by ring).le.trans hρ
  have hScaled := mul_le_mul_of_nonneg_left hRho (Real.rpow_nonneg hN.le (-(1/6:ℝ)))
  have hAl : N^(-(1/6:ℝ))*(N^(1/3:ℝ)/2) = N^(1/6:ℝ)/2 := by
    rw [← mul_div_assoc,← Real.rpow_add hN,show -(1/6:ℝ)+1/3 = 1/6 by norm_num]
  rw [hAl] at hScaled
  change N^(1/6:ℝ)/(32*Real.pi) ≤ b*ρ/(2*Real.pi)
  have h := mul_le_mul_of_nonneg_right hScaled (show 0 ≤ 1/(16*Real.pi) by positivity)
  refine _root_.le_trans ?_ (h.trans_eq ?_)
  · ring_nf
    rfl
  · change N^(-(1/6:ℝ))*(ρ/R)*(1/(16*Real.pi)) =
        (2*(N^(-(1/6:ℝ))/R/16))*ρ/(2*Real.pi)
    ring

end
end AggarwalHuang
