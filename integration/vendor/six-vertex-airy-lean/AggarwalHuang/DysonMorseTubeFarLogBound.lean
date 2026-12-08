import AggarwalHuang.DysonMorseTubeFarPair
import AggarwalHuang.DysonMixedPhaseLogDistance
import AggarwalHuang.DysonMixedSteepSourceRadius
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds

/-! # Source-controlled logarithmic pole geometry for a complex Morse-tube point -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_pair_log_ratio_cutoff_budget_of_phase_gap {n : ℕ} (x : Fin n → ℝ)
    {t E B H a q ε : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hH : 0 < H)
    (ha : 0 ≤ a) (hE : |E| ≤ B) {w z : ℂ}
    (hw : ‖w‖ ≤ B+q) (hz : ‖z‖ ≤ B+q)
    (hwIm : H*Real.exp (-a*q) ≤ w.im) (hzIm : H*Real.exp (-a*q) ≤ z.im)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hCut : ε ≤ q)
    (hGap : q/2 ≤ ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖) :
    0 < ‖w-z‖ ∧ 0 < ‖w-star z‖ ∧
      |Real.log (‖w-star z‖/‖w-z‖)| ≤
        max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))+
          max (Real.log (2*B)) (-Real.log H)+Real.log 2-Real.log ε+(2*a+3)*q := by
  have hq : 0 < q := hε.trans_le hCut
  have hSame := dyson_pair_log_distance_cutoff_budget_of_phase_gap (q:=q) (r:=0) x ht hB hH ha hE
    (by simpa only [add_zero] using hw) (by simpa only [add_zero] using hz)
    (by simpa only [add_zero] using hwIm) (by simpa only [add_zero] using hzIm)
    hε hεOne (by simpa only [add_zero] using hCut) (by simpa only [add_zero] using hGap)
  have hHeight : 0 < H*Real.exp (-a*q) := mul_pos hH (Real.exp_pos _)
  have hCross := dyson_cross_pair_log_distance_budget hB hH ha hq.le hw hz hwIm
    ((hHeight.trans_le hzIm).le)
  have hPos := (dyson_pair_log_distance_bound_of_phase_gap (q:=q) (r:=0) x ht
    (by linarith only [hB,hq] : 0 < B+q) hHeight (hE.trans (le_add_of_nonneg_right hq.le))
    hw hz hwIm hzIm (by simpa only [add_zero] using hq) (by simpa only [add_zero] using hGap)).1
  refine ⟨hPos,hCross.1,?_⟩
  rw [Real.log_div hCross.1.ne' hPos.ne']
  have hTri := abs_sub (Real.log ‖w-star z‖) (Real.log ‖w-z‖)
  simp only [add_zero] at hSame
  nlinarith only [hTri,hSame,hCross.2]

theorem dysonMorse_tube_far_descent_log_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P r q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hX : ∀ i,|x i| ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹)
    {z w : ℂ} (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (hq : 100*(P^2)⁻¹ ≤ q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ))
    (hwHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im) :
    0 < ‖z-w‖ ∧ 0 < ‖z-star w‖ ∧
      |Real.log (‖z-star w‖/‖z-w‖)| ≤
        2*Real.log 3072+26*Real.log P+Real.log 2+11*q := by
  let E := dysonGraphEdge t x u v
  let B := 1024*P^6
  let H := Real.sqrt t/8
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hP0)
  have hq0 : 0 < q := by linarith only [hq,hε]
  have hP6 : P ≤ P^6 := by
    calc P ≤ P*P^5 := le_mul_of_one_le_right hP0.le (one_le_pow₀ hP1)
         _ = _ := by ring
  have hP36 : P^3 ≤ P^6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hPhaseCap := norm_dysonSaddlePhase_le_commonCap x ht hv hMass hP1 hN hT hInv hP0.le le_rfl hX hE
  have hRadius := dysonPhasePairRadiusBase_le_commonCap_cube hP1 hN' hT hP0.le le_rfl hE hPhaseCap
  have hwNorm := norm_steep_point_le_source_radius x ht hP0.le hX hq0.le
    (by norm_num : |(-1:ℝ)|=1) (c:=finiteDysonPhase t E x (stieltjesSpectralPoint u v))
    (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hPhase)
  dsimp only [E] at hwNorm
  have hZData := dyson_band_morse_source_point_commonCap_bounds x ht hv hMass rfl k
    (hBand.trans (by norm_num)) hP1 hN hT hInv hE hz
  have hB : 1 ≤ B := by dsimp only [B];nlinarith only [one_le_pow₀ hP1 (n:=6)]
  have hWB : ‖w‖ ≤ B+q := hwNorm.trans (by dsimp only [B];linarith only [hRadius,hP36,hP6,hP0])
  have hZB : ‖z‖ ≤ B+q := hZData.1.trans (by dsimp only [B];nlinarith only [hP6,hP0,hq0])
  have hEB : |E| ≤ B := hE.trans (by dsimp only [B];nlinarith only [hP6,hP0])
  have hH : 0 < H := by dsimp only [H];positivity
  have hRoot := (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv hMass k
    (hBand.trans (by norm_num : (1/4:ℝ) ≤ 1/2))).le
  have hIm := (Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)).trans_lt
    (by simpa only [Metric.mem_ball,dist_eq_norm] using hz)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  have hZHeight : H*Real.exp (-4*q) ≤ z.im := by
    have hExp : Real.exp (-4*q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq0])
    have hMul := mul_le_mul_of_nonneg_left hExp hH.le
    dsimp only [H] at hMul ⊢
    nlinarith only [hMul,(abs_lt.mp hIm).1,hRoot,hv]
  have hGap := dysonMorse_tube_far_descent_phase_gap x ht hv hMass hr hε hScale hz hCoord hq hPhase
  have hLog := dyson_pair_log_ratio_cutoff_budget_of_phase_gap (q:=q) x ht hB hH
    (by norm_num : (0:ℝ) ≤ 4) hEB hZB hWB hZHeight hwHeight hε
    ((inv_le_one₀ (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP1]))
    (by linarith only [hq,hε] : (P^2)⁻¹ ≤ q)
    (by simpa only [norm_sub_rev] using hGap)
  have hHCap : H⁻¹ ≤ 1024*P^(6:ℝ) := by
    have h := inv_sqrt_time_quarter_le_four_commonCap hP1 hInv
    have hEq : H⁻¹=2*(Real.sqrt t/4)⁻¹ := by dsimp only [H];field_simp;norm_num
    rw [hEq]
    have hNat : 2*(Real.sqrt t/4)⁻¹ ≤ 1024*P^6 := by nlinarith only [h,hP6,hP0]
    convert hNat using 1
    norm_num
  have hPref := dyson_phase_log_prefactors_le hP1 (by norm_num : (1:ℝ) ≤ 1024)
    (by norm_num : (0:ℝ) ≤ 6) hB ht hH
    (by norm_num;exact hN'.trans hP6)
    (by norm_num;exact le_rfl : B ≤ 1024*P^(6:ℝ))
    (by norm_num;exact hInv.trans hP6) hHCap
  have hLogCut : -Real.log ((P^2)⁻¹)=2*Real.log P := by rw [Real.log_inv,Real.log_pow];ring
  refine ⟨hLog.1,hLog.2.1,?_⟩
  have h := hLog.2.2
  rw [show (3:ℝ)*1024=3072 by norm_num,show (2:ℝ)*6=12 by norm_num] at hPref
  nlinarith only [h,hPref.1,hPref.2,hLogCut]

end
end AggarwalHuang
