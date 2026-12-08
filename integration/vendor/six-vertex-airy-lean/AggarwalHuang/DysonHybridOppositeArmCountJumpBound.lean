import AggarwalHuang.DysonOppositeArmCountJumpBound

/-! # The opposite-arm observation jump on the true two-color hybrid contour -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

private theorem norm_count_jump_mul_corner_le_one {t P a b : ℝ}
    (ht : 0 < t) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |a-b|=(10000*P^10)⁻¹) (w z : ℂ)
    (hw : ‖w‖ ≤ 3*P) (hz : ‖z‖ ≤ 3*P) :
    ‖((2*Real.pi*I:ℂ)*(((b-a)/t:ℝ):ℂ))*reflectedCauchyCorner w z‖ ≤ 1 := by
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hCorner := norm_reflectedCauchyCorner_le_polynomial_log hP2 w z hw hz
  let δ := |a-b|/t
  have hδ : 0 ≤ δ := div_nonneg (abs_nonneg _) ht.le
  have hC : ‖(2*Real.pi*I:ℂ)*(((b-a)/t:ℝ):ℂ)‖ ≤ 8*δ := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_of_pos ht,abs_sub_comm b a]
    dsimp only [δ]
    nlinarith only [Real.pi_lt_four,div_nonneg (abs_nonneg (a-b)) ht.le]
  have hGain : δ*P^2 ≤ (1/10000:ℝ) := by
    have hStep : δ ≤ (10000*P^10)⁻¹*P := by
      dsimp only [δ]
      rw [hShift,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    have hId : ((10000*P^10)⁻¹*P)*P^2=(10000*P^7)⁻¹ := by field_simp
    have hPow : 1 ≤ P^7 := one_le_pow₀ hP1
    calc
      _ ≤ ((10000*P^10)⁻¹*P)*P^2 := mul_le_mul_of_nonneg_right hStep (sq_nonneg P)
      _ = (10000*P^7)⁻¹ := hId
      _ ≤ (1/10000:ℝ) := by
        rw [one_div]
        exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith only [hPow])
  have hLog : Real.log P ≤ P := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have hBudget : δ*P*Real.log P ≤ δ*P^2 := by
    have h := mul_le_mul_of_nonneg_left hLog (mul_nonneg hδ hP0.le)
    simpa only [mul_pow] using h.trans_eq (by ring)
  rw [norm_mul]
  have hProduct := mul_le_mul hC hCorner (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤8) hδ)
  nlinarith only [hProduct,hBudget,hGain]

theorem reflected_cauchy_two_color_real_caps_eq_cutoff_corner
    {S_a S_b : ℝ → ℂ} {G H : VerticalGraph} {r_a r_b T : ℝ}
    (Ca : DysonRealCappedFarArcPair S_a G H r_a T)
    (Cb : DysonRealCappedFarArcPair S_b H G r_b T) :
    nativeReflectedCauchyRectangle Cb.leftArc Ca.rightArc=reflectedCauchyCorner (S_a r_a) (S_b (-r_b)) := by
  have hLeft : -T-1 ≤ -r_b := by linarith only [Cb.order]
  have hRight : r_a ≤ T+1 := by linarith only [Ca.order]
  have hSlit : ∀ e f : Bool,∀ p ∈ Icc (-T-1) (-r_b),∀ q ∈ Icc r_a (T+1),
      (if f then conj (Ca.rightArc.path q) else Ca.rightArc.path q)-
        (if e then conj (Cb.leftArc.path p) else Cb.leftArc.path p) ∈ Complex.slitPlane := by
    intro e f p hp q hq
    have hL := Cb.left_data p hp
    have hR := Ca.right_data q hq
    cases e <;> cases f
    · exact sub_mem_slitPlane_of_graph_straddling G hR.2.1 hL.2.2.le
    · exact conj_sub_mem_slitPlane_of_nonnegative_graph_straddling G hR.1 hL.1 hR.2.1 hL.2.2.le
    · exact sub_conj_mem_slitPlane_of_nonnegative_graph_straddling G hR.1 hL.1 hR.2.1 hL.2.2.le
    · have h := sub_mem_slitPlane_of_graph_straddling G hR.2.1 hL.2.2.le
      rcases Complex.mem_slitPlane_iff.mp h with hRe|hIm
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [ite_true,Complex.sub_re,Complex.conj_re] using hRe))
      · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [if_true,←map_sub,Complex.conj_im,neg_ne_zero] using hIm))
  rw [Cb.leftArc.reflected_cauchy_real_caps_eq_finite_corner hLeft hRight Ca.rightArc
    (by rw [Cb.left_start];exact Complex.ofReal_im _) (by rw [Ca.right_end];exact Complex.ofReal_im _) hSlit,
    Cb.left_end,Ca.right_start]

theorem dyson_hybrid_capped_opposite_arm_count_difference_jump_norm_le_one {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb P T : ℝ} (ht : 0 < t) (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (ka kb : ℕ)
    (hBanda : |(finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)).im-
      Real.pi*((ka:ℝ)+1/2)| ≤ 1/4)
    (hBandb : |(finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)).im-
      Real.pi*((kb:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x ua va| ≤ P) (hb : |dysonGraphEdge t x ub vb| ≤ P)
    (hShift : |dysonGraphEdge t x ua va-dysonGraphEdge t x ub vb|=(10000*P^10)⁻¹)
    (S_a S_b : ℝ → ℂ) (hUa : ∀ p,0 < (S_a p).im) (hUb : ∀ p,0 < (S_b p).im)
    (hPa : ∀ p,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a p)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*p^2/2:ℝ):ℂ))
    (hPb : ∀ p,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b p)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*p^2/2:ℝ):ℂ))
    (G H : VerticalGraph)
    (Ca : DysonRealCappedFarArcPair S_a G H (dysonResidueRadialCutoff x ua va P) T)
    (Cb : DysonRealCappedFarArcPair S_b H G (dysonResidueRadialCutoff x ub vb P) T) :
    ‖((2*Real.pi*I:ℂ)*(((dysonGraphEdge t x ub vb-dysonGraphEdge t x ua va)/t:ℝ):ℂ))*
      nativeReflectedCauchyRectangle Cb.leftArc Ca.rightArc‖ ≤ 1 := by
  have hP0 : 0 < P := by linarith only [hP]
  let ra := dysonResidueRadialCutoff x ua va P
  let rb := dysonResidueRadialCutoff x ub vb P
  have hScalea := (dysonResidueRadialCutoff_properties x ua hva hP0).2
  have hScaleb := (dysonResidueRadialCutoff_properties x ub hvb hP0).2
  have hε : 0 ≤ (P^2)⁻¹ := by positivity
  have hA : ‖S_a ra‖ ≤ 3*P := by
    apply norm_dyson_small_ascent_point_le_three_commonCap x ht hva hMassa rfl ka hBanda hP hN hT hInv ha
      hε le_rfl (hUa _)
    rw [hPa,hScalea]
  have hB : ‖S_b (-rb)‖ ≤ 3*P := by
    apply norm_dyson_small_ascent_point_le_three_commonCap x ht hvb hMassb rfl kb hBandb hP hN hT hInv hb
      hε le_rfl (hUb _)
    rw [hPb,neg_sq,hScaleb]
  rw [reflected_cauchy_two_color_real_caps_eq_cutoff_corner Ca Cb]
  exact norm_count_jump_mul_corner_le_one ht hP hInv hShift (S_a ra) (S_b (-rb)) hA hB

end
end AggarwalHuang
