import AggarwalHuang.NativeReflectedCauchyRectangle
import AggarwalHuang.DysonCappedFarRectangleBounds
import AggarwalHuang.DysonResidueStripEndpointBudget
import AggarwalHuang.NonnegativeGraphStraddlingSlit

/-! # The genuine reflected opposite-arm observation jump has a source bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem DysonRealCappedFarArcPair.reflected_cauchy_eq_cutoff_corner
    {S : ℝ → ℂ} {G H : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S G H r T) :
    nativeReflectedCauchyRectangle C.leftArc C.rightArc=reflectedCauchyCorner (S r) (S (-r)) := by
  have hLeft : -T-1 ≤ -r := by linarith only [C.order]
  have hRight : r ≤ T+1 := by linarith only [C.order]
  have hSlit : ∀ e f : Bool,∀ p ∈ Icc (-T-1) (-r),∀ q ∈ Icc r (T+1),
      (if f then conj (C.rightArc.path q) else C.rightArc.path q)-
        (if e then conj (C.leftArc.path p) else C.leftArc.path p) ∈ Complex.slitPlane := by
    intro e f p hp q hq
    have hL := C.left_data p hp
    have hR := C.right_data q hq
    cases e <;> cases f
    · exact sub_mem_slitPlane_of_graph_straddling G hR.2.1 hL.2.1.le
    · exact conj_sub_mem_slitPlane_of_nonnegative_graph_straddling G hR.1 hL.1 hR.2.1 hL.2.1.le
    · exact sub_conj_mem_slitPlane_of_nonnegative_graph_straddling G hR.1 hL.1 hR.2.1 hL.2.1.le
    · have h := sub_mem_slitPlane_of_graph_straddling G hR.2.1 hL.2.1.le
      rcases Complex.mem_slitPlane_iff.mp h with hRe|hIm
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [ite_true,Complex.sub_re,Complex.conj_re] using hRe))
      · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [if_true,←map_sub,Complex.conj_im,neg_ne_zero] using hIm))
  rw [C.leftArc.reflected_cauchy_real_caps_eq_finite_corner hLeft hRight C.rightArc
    (by rw [C.left_start];exact Complex.ofReal_im _) (by rw [C.right_end];exact Complex.ofReal_im _) hSlit,
    C.left_end,C.right_start]

theorem dyson_capped_opposite_arm_count_difference_jump_norm_le_one {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v E P a b T : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hGraph : dysonGraphEdge t x u v=E) (k : ℕ)
    (hBand : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hE : |E| ≤ P) (hShift : |a-b|=(10000*P^10)⁻¹)
    (S : ℝ → ℂ) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t E x (S p)=finiteDysonPhase t E x (stieltjesSpectralPoint u v)+
      ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (G H : VerticalGraph)
    (C : DysonRealCappedFarArcPair S G H (dysonResidueRadialCutoff x u v P) T) :
    ‖((2*Real.pi*I:ℂ)*(((b-a)/t:ℝ):ℂ))*nativeReflectedCauchyRectangle C.leftArc C.rightArc‖ ≤ 1 := by
  let r := dysonResidueRadialCutoff x u v P
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨_,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  have hε : 0 ≤ (P^2)⁻¹ := by positivity
  have hPoint (sgn : Bool) : ‖S (if sgn then -r else r)‖ ≤ 3*P := by
    apply norm_dyson_small_ascent_point_le_three_commonCap x ht hv hMass hGraph k hBand hP hN hT hInv hE
      hε le_rfl (hUpper _)
    rw [hPhase]
    congr 2
    cases sgn <;> simpa only [Bool.false_eq_true,if_false,if_true,neg_sq] using hScale
  have hCorner := norm_reflectedCauchyCorner_le_polynomial_log hP2 (S r) (S (-r)) (hPoint false) (hPoint true)
  rw [C.reflected_cauchy_eq_cutoff_corner]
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

end
end AggarwalHuang
