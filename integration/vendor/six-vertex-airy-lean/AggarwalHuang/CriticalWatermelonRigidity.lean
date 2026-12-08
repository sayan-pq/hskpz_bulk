import AggarwalHuang.CriticalWatermelonSnapshotGeometry
import AggarwalHuang.GUECountChernoff
import AggarwalHuang.GUECountMeanEstimate
import AggarwalHuang.GUECountVarianceEstimate

/-!
# Uniform rigidity of the critical reference wall in Section 19.1
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Asymptotics
open SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

private theorem eventually_log_mul_le_rpow {b p c : ℝ} (hb : 0 < b) (hp : 0 < p) (hc : 0 < c)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    ∀ᶠ m in atTop, Real.log (b*N m) ≤ c*N m^p := by
  have h := (isLittleO_log_rpow_atTop hp).comp_tendsto (hN.const_mul_atTop hb)
  have hB : 0 < b^p := Real.rpow_pos_of_pos hb _
  filter_upwards [h.bound (div_pos hc hB),hN.eventually_ge_atTop (1:ℝ)] with m hm hm₁
  have hX : 0 ≤ N m := zero_le_one.trans hm₁
  change ‖Real.log (b*N m)‖ ≤ c/b^p*‖(b*N m)^p‖ at hm
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hb.le hX) _),
    Real.mul_rpow hb.le hX] at hm
  exact (le_abs_self _).trans (hm.trans_eq (by field_simp))

set_option maxHeartbeats 1200000 in
/-- A quantitative one-time rigidity estimate at the rank of the
first curve excluded from the top critical Gibbs block. -/
theorem criticalAdaptiveSnapshotFailure_bound {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) :
    ∃ c > 0, ∀ᶠ m in atTop, criticalAdaptiveSnapshotFailure m (δ m) ≤
      ENNReal.ofReal (2*Real.exp (-c*criticalCount m^(1/30:ℝ))) := by
  let c := 1/(4*2000000*(128*Real.pi)^2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  have hCount : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [eventually_criticalSnapshot_threshold_geometry hδ hδ₀ hMin,
    eventually_log_mul_le_rpow (show (0:ℝ) < 4 by norm_num) (show (0:ℝ) < 1/6 by norm_num)
      (show (0:ℝ) < 1/1664 by norm_num) hCount,
    eventually_log_mul_le_rpow (show (0:ℝ) < 4 by norm_num) (show (0:ℝ) < 3/10 by norm_num)
      (show (0:ℝ) < 1/2 by norm_num) hCount,
    eventually_ge_atTop (2^(20:ℕ))] with m hGeo hLogMean hLogVar hM
  let M := m+1+criticalWatermelonLowerCount m (δ m)+1
  let N := criticalCount m
  let j := N+1
  let S := Real.sqrt (M:ℝ)
  let γ := criticalGUESnapshotLocation m (δ m)
  let b := 2*criticalAdaptiveSnapshotTolerance m (δ m)
  let d := 2*S-γ
  let r := N^(1/6:ℝ)/(128*Real.pi)
  let P := N^(3/10:ℝ)
  let q := criticalSemicircleRank m (δ m)
  have hN : 0 < N := criticalCount_pos m
  have hN₁ : 1 ≤ N := by unfold N criticalCount; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hM₀ : 0 < M := by unfold M; omega
  have hM' : (0:ℝ) < M := by exact_mod_cast hM₀
  have hS : 0 < S := Real.sqrt_pos.mpr hM'
  have hj : 0 < j := by unfold j; positivity
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hN _) (by positivity)
  have hP : 0 < P := Real.rpow_pos_of_pos hN _
  have hP₁ : 1 ≤ P := Real.one_le_rpow hN₁ (by norm_num)
  have hqE : q=j/(M:ℝ) := criticalSemicircleRank_eq_div_size (hδ m)
  have hq : j/(M:ℝ) ∈ Icc (0:ℝ) (1/2) := hqE ▸ criticalSemicircleRank_mem_half (hδ m)
  change 0 < b ∧ b ≤ d/2 ∧ S ≤ γ-b ∧ 8 ≤ 2*S-(γ+b) ∧ S ≤ 2*N at hGeo
  obtain ⟨hb,hbd,hLeft,hRight,hSle⟩ := hGeo
  have hRatio : 3*(M:ℝ)/j ≤ 12*P := by
    have hSize := criticalWatermelon_dimension_sharp_bound (hδ m) (hMin m hM)
    have hId : N^(13/10:ℝ) = N*P := by
      unfold P
      calc
        _ = N^(1+3/10:ℝ) := by norm_num
        _ = N^(1:ℝ)*N^(3/10:ℝ) := Real.rpow_add hN _ _
        _ = _ := by rw [Real.rpow_one]
    change (M:ℝ) ≤ 4*N^(13/10:ℝ) at hSize
    rw [hId] at hSize
    apply (div_le_iff₀ hj).mpr
    have h := mul_le_mul_of_nonneg_left (show N ≤ j by unfold j; linarith) (by positivity : 0 ≤ P)
    nlinarith only [hSize,h]
  have hLogM : Real.log ((M:ℝ)+1) ≤ P := by
    have hSize := criticalWatermelon_dimension_bound (hδ m) (hMin m hM)
    change (M:ℝ) ≤ 4*N^2 at hSize
    have hCmp : (M:ℝ)+1 ≤ (4*N)^2 := by nlinarith only [hSize,sq_nonneg N,hN₁]
    have h := Real.log_le_log (by positivity : 0 < (M:ℝ)+1) hCmp
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    change Real.log (4*N) ≤ (1/2)*P at hLogVar
    linarith only [h,hLogVar]
  have hrP : r ≤ P := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hN₁ (show (1/6:ℝ) ≤ 3/10 by norm_num)
    unfold r
    apply (div_le_iff₀ (by positivity : 0 < 128*Real.pi)).mpr
    have hπ : 1 ≤ 128*Real.pi := by linarith only [Real.pi_gt_three]
    have h2 := le_mul_of_one_le_right hP.le hπ
    exact h1.trans h2
  have hPoint (x : ℝ) (hx : x ∈ Icc (γ-b) (γ+b)) :
      |(gueCountGram M x).trace-unscaledSemicircleCount M x| ≤ N^(1/6:ℝ)/(64*Real.pi) ∧
      gueCountVarianceProxy M x+r ≤ 2000000*P := by
    let g := 2*S-x
    have hxL : S ≤ x := hLeft.trans hx.1
    have hxR : 8 ≤ g := by unfold g; linarith only [hx.2,hRight]
    have hg : 0 < g := (by norm_num : (0:ℝ) < 8).trans_le hxR
    have hxEdge : x < 2*S := by unfold g at hg; linarith only [hg]
    have hA := hermiteWaveAction_le_one_of_edge_distance hM₀ hxL hxR
    have hMean := gueCountGram_trace_semicircle_error hM₀ (hS.le.trans hxL) hxEdge hA
    have hScaleLog : Real.log (2*S/g) ≤ Real.log (4*N) := by
      apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ hg).mpr
      have hCmp := mul_le_mul_of_nonneg_left hxR (show 0 ≤ 4*N by positivity)
      nlinarith only [hCmp,hSle,hN]
    have hE := mul_le_mul_of_nonneg_left hScaleLog (by positivity : 0 ≤ 26/Real.pi)
    change |(gueCountGram M x).trace-unscaledSemicircleCount M x| ≤ (26/Real.pi)*Real.log (2*S/g) at hMean
    have hLgM := mul_le_mul_of_nonneg_left hLogMean (by positivity : 0 ≤ 26/Real.pi)
    have hExpr : (26/Real.pi)*(1/1664*N^(1/6:ℝ)) = N^(1/6:ℝ)/(64*Real.pi) := by ring
    refine ⟨hMean.trans (hE.trans (hLgM.trans_eq hExpr)),?_⟩
    have hV :
        gueCountVarianceProxy M x ≤ 100000*(1+Real.log ((M:ℝ)+1)+S*Real.sqrt (S*g)/g^2) := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hM₀.ne'
      have h₁ : Real.sqrt ((k+1:ℕ):ℝ) ≤ x := by rw [← Nat.succ_eq_add_one,← hk]; exact hxL
      have h₂ : 8 ≤ 2*Real.sqrt ((k+1:ℕ):ℝ)-x := by rw [← Nat.succ_eq_add_one,← hk]; exact hxR
      have h := gueCountVarianceProxy_le_edge_distance k x h₁ h₂
      dsimp only [S,g]
      rw [hk,Nat.succ_eq_add_one]
      exact h
    have hC : S*(2-semicircleLocation (j/(M:ℝ)))/2 ≤ g := by
      rw [← hqE,show S*(2-semicircleLocation q) = d by unfold d γ criticalGUESnapshotLocation; ring]
      unfold g
      have hd : d=2*S-γ := rfl
      linarith only [hx.2,hbd,hd]
    have hDV := unscaledSemicircle_variance_ratio_le hM₀ hj hq hg hC
    have hRatio' : S*Real.sqrt (S*g)/g^2 ≤ 12*P := hDV.trans hRatio
    nlinarith only [hV,hRatio',hLogM,hP₁,hrP]
  have hPlus := hPoint (γ+b) ⟨by linarith only [hb],le_rfl⟩
  have hMinus := hPoint (γ-b) ⟨le_rfl,by linarith only [hb]⟩
  have hShift := unscaledSemicircleCount_shift_margin (b := b) hM₀ hq
  dsimp only at hShift
  rw [← hqE] at hShift
  have hShift' := hShift hb.le hbd (hS.le.trans hLeft)
  have hMargin := criticalAdaptiveSnapshot_margin_le (m := m) (hδ m)
  dsimp only at hMargin
  change N^(1/6:ℝ)/(32*Real.pi) ≤ b*Real.sqrt (S*d)/(2*Real.pi) at hMargin
  let i := (criticalWatermelonWallRank m (δ m)).cast (Fintype.card_fin M).symm
  have hIndex : (i.val:ℝ)=N := by simp [N,criticalCount,i,criticalWatermelonWallRank]
  have hErr : N^(1/6:ℝ)/(64*Real.pi) = 2*r := by unfold r; ring
  have hMarg : N^(1/6:ℝ)/(32*Real.pi) = 4*r := by unfold r; ring
  rw [hErr] at hPlus hMinus
  rw [hMarg] at hMargin
  change unscaledSemicircleCount M (γ+b)+b*Real.sqrt (S*d)/(2*Real.pi) ≤ j ∧
    j+b*Real.sqrt (S*d)/(2*Real.pi) ≤ unscaledSemicircleCount M (γ-b) at hShift'
  have hp : (gueCountGram M (γ+b)).trace+r ≤ (i.val:ℝ)+1 := by
    rw [hIndex]
    change _ ≤ j
    linarith only [(abs_le.mp hPlus.1).2,hShift'.1,hMargin,hr]
  have hm : (i.val:ℝ)+r ≤ (gueCountGram M (γ-b)).trace := by
    rw [hIndex]
    have h := (abs_le.mp hMinus.1).1
    have hjN : j=N+1 := rfl
    linarith only [h,hShift'.2,hMargin,hr,hjN]
  have hTail := standardGUE_rank_tail_bernstein i γ b r r hr hr hp hm
  change criticalAdaptiveSnapshotFailure m (δ m) ≤ _
  refine hTail.trans ?_
  have hRate (x : ℝ) (hx : gueCountVarianceProxy M x+r ≤ 2000000*P) :
      c*N^(1/30:ℝ) ≤ r^2/(4*(gueCountVarianceProxy M x+r)) := by
    have hx₀ : 0 < gueCountVarianceProxy M x+r :=
      add_pos_of_nonneg_of_pos (gueCountVarianceProxy_nonneg _ _) hr
    refine _root_.le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)))
    have he : r^2 = N^(1/3:ℝ)/(128*Real.pi)^2 := by
      unfold r
      rw [div_pow,← Real.rpow_mul_natCast hN.le,show (1/6:ℝ)*↑(2:ℕ) = 1/3 by norm_num]
    rw [he]
    unfold c P
    have hRe : N^(1/3:ℝ) = N^(1/30:ℝ)*N^(3/10:ℝ) := by
      rw [← Real.rpow_add hN,show (1/30:ℝ)+3/10 = 1/3 by norm_num]
    rw [hRe]
    exact le_of_eq (by field_simp)
  have hpRate := hRate (γ+b) hPlus.2
  have hmRate := hRate (γ-b) hMinus.2
  rw [show 2*Real.exp (-c*criticalCount m^(1/30:ℝ)) =
    Real.exp (-c*criticalCount m^(1/30:ℝ))+Real.exp (-c*criticalCount m^(1/30:ℝ)) from two_mul _,
    ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact add_le_add
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      simpa only [N,neg_div,neg_mul] using neg_le_neg hpRate)))
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      simpa only [N,neg_div,neg_mul] using neg_le_neg hmRate)))

/-- The actual deterministic semicircle floor in the critical lower
comparison is uniformly approximated by the indicated watermelon rank. -/
theorem hasCriticalWatermelonFloorRigidity : HasCriticalWatermelonFloorRigidity := by
  intro δ _ hδ hδ₀ hMin
  obtain ⟨c,hc,ht⟩ := criticalAdaptiveSnapshotFailure_bound hδ hδ₀ hMin
  exact tendsto_criticalWatermelonFloorFailure_of_adaptive_snapshot hδ hMin
    (by norm_num : (0:ℝ) < 1/30) hc (by norm_num) ht

end
end AggarwalHuang
